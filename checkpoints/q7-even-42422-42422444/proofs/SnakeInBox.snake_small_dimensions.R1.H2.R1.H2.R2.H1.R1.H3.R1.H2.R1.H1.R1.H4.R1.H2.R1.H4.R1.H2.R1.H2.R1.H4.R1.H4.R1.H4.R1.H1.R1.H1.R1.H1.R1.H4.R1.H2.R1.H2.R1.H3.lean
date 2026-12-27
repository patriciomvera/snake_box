import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s29577 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 702645107438092312) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 8264961094718503436332) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1958091) (lf 1144026463994478664) (lf 1958091) (lf 1958091)) (node (lf 16712130743) (lf 828755801064947750) (lf 16712130743) (lf 16712130743))) (node (node (lf 95118293049477) (lf 9371900836136794882072) (lf 95118293049477) (lf 95118293049477)) (node (lf 91882494649641645491191824) (lf 1144016568389681204) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16711950551) (lf 9150612001129799385178) (lf 16711950551) (lf 16711950551)) (lf 3277077)) (node (node (lf 47832447049751) (lf 1116978477548437532) (lf 47832447049751) (lf 47832447049751)) (node (lf 855786745484361882) (lf 1117019159478976564) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15369789603) (lf 7453277314084833198088) (lf 15369789603) (lf 15369789603)) (lf 3260753)) (node (node (lf 87971467575444) (lf 117653516124200) (lf 87971467575444) (lf 87971467575444)) (node (lf 1026937276964839556) (lf 9150566947541339553850) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131407411962027) (lf 891813891221798932) (lf 131407411962027) (lf 131407411962027)) (lf 3506559))) (node (node (node (lf 1597603) (lf 1035911484024356888) (lf 1597603) (lf 1597603)) (node (lf 3288670217) (lf 1144008871808335916) (lf 3288670217) (lf 3288670217)) (node (lf 131956429430988) (lf 1117015860944044104) (lf 131956429430988) (lf 131956429430988)) (node (lf 1720444884563640382) (lf 8781650069469870669862) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5435957261) (lf 9371972893730832941080) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 119852807815220) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275482) (lf 9150666047623862812768) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277089)) (node (node (lf 18143619768329) (lf 837764092583575592) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576148527) (lf 918834384642506806) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892455) (lf 5534689831825006821388) (lf 1892455) (lf 1892455)) (lf 3162463)) (node (node (lf 35736342732825) (lf 1053958868151468072) (lf 35736342732825) (lf 35736342732825)) (node (lf 5436416071) (lf 1026932871938015296) (lf 5436416071) (lf 5436416071)) (node (lf 13503521126143666995246) (lf 909828289865531414) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 918834384642424843))) (node (node (node (lf 11074117765) (lf 1116976278525083672) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 8855419034664868462636) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 9150539935839179931724) (lf 1744981) (lf 1744981)) (node (lf 139654621692128) (lf 999903583229689918) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 10403094675) (lf 1144000075715117084) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 1026937269984591924) (lf 101717107859607) (lf 101717107859607)) (node (lf 12913153249393756520478) (lf 9372063010803357253738) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3309875)) (node (node (lf 12416393365) (lf 125351036878888) (lf 12416393365) (lf 12416393365)) (node (lf 5033746499) (lf 9150548930943806783542) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720617126) (lf 7453160222693544607756) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3441003)) (node (node (lf 2885984291) (lf 1144037459110920232) (lf 2885984291) (lf 2885984291)) (node (lf 120410282221763) (lf 1035945568885194816) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584210993) (lf 7674728324857902694426) (lf 7584210993) (lf 7584210993)) (lf 131948912050187))) (node (node (node (lf 79791760605864921497911300) (lf 954846689523990552) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228243499) (lf 963870381587218484) (lf 4228243499) (lf 4228243499)) (node (lf 14967038163) (lf 8412697199984778100822) (lf 14967038163) (lf 14967038163)) (node (lf 3260681) (lf 7674755369545411149892) (lf 3260681) (lf 3260681))) (node (node (lf 86321931657363) (lf 1080949679992504348) (lf 86321931657363) (lf 86321931657363)) (node (lf 136901614297241) (lf 1053962166686400564) (lf 136901614297241) (lf 136901614297241)) (node (lf 193520556703776) (lf 7231844327605877866504) (lf 193520556703776) (lf 193520556703776)) (lf 3227975)) (node (node (lf 119857237680274) (lf 1053944574500093992) (lf 119857237680274) (lf 119857237680274)) (node (lf 55531042086981) (lf 1008908577555349562) (lf 55531042086981) (lf 55531042086981)) (node (lf 8120999977) (lf 891813890684928012) (lf 8120999977) (lf 8120999977)) (lf 3506547)) (node (node (lf 55528894341157) (lf 94562832252972) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495239061920055308) (lf 1144037459110920256) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1859763) (lf 7674728328156437577760) (lf 1859763) (lf 1859763)) (lf 1026938369496236043)))) (node (node (node (node (lf 155659) (lf 8412417942723020161048) (lf 155659) (lf 155659)) (node (lf 126456052375714) (lf 9150422824656682041388) (lf 126456052375714) (lf 126456052375714)) (node (lf 1071978771065159878) (lf 981902372551442504) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16577781975) (lf 7453277330577507614758) (lf 16577781975) (lf 16577781975))) (node (node (lf 94568470126724) (lf 8855401009271242670104) (lf 94568470126724) (lf 94568470126724)) (node (lf 16107577516) (lf 117653516058676) (lf 16107577516) (lf 16107577516)) (node (lf 15101239449) (lf 9372063002007264231514) (lf 15101239449) (lf 15101239449)) (lf 3277079)) (node (node (lf 84023517546408279781031942) (lf 8486457122796149047324) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 483357) (lf 1144042956669141044) (lf 483357) (lf 483357)) (node (lf 15772442819) (lf 891813890416492552) (lf 15772442819) (lf 15772442819)) (lf 3391829)) (node (node (lf 2214846491) (lf 126450682888232) (lf 2214846491) (lf 2214846491)) (node (lf 12027664485213765386246) (lf 112155286896704) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 130857656139946) (lf 7674755343157132083220) (lf 130857656139946) (lf 130857656139946)) (lf 94561490010119))) (node (node (node (lf 1409359877) (lf 774702703086764056) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 1116987273641525292) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107619411) (lf 1117018059967332424) (lf 6107619411) (lf 6107619411)) (node (lf 17114783935) (lf 1071957877793341482) (lf 17114783935) (lf 17114783935))) (node (node (lf 3288604689) (lf 774704900767809564) (lf 3288604689) (lf 3288604689)) (node (lf 3557187621) (lf 128649974579252) (lf 3557187621) (lf 3557187621)) (node (lf 122060489244874) (lf 9150621013826612281444) (lf 122060489244874) (lf 122060489244874)) (lf 3227943)) (node (node (lf 101715094462613) (lf 1026915279751708712) (lf 101715094462613) (lf 101715094462613)) (node (lf 140200551866551) (lf 1026920777310011446) (lf 140200551866551) (lf 140200551866551)) (node (lf 61029808365639) (lf 6124985642184786214924) (lf 61029808365639) (lf 61029808365639)) (lf 3375457)) (node (node (lf 53330676293657) (lf 1117010363385823272) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120437257) (lf 963886874261880896) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192090855) (lf 8191210135125922136086) (lf 132507192090855) (lf 132507192090855)) (lf 102258876825611))) (node (node (node (lf 13221798021) (lf 9371765728147973521432) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292621) (lf 8486511174787770613804) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531270608053633044) (lf 9150593979034708475980) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227907) (lf 936856486981271620) (lf 3227907) (lf 3227907))) (node (node (lf 12013723795) (lf 819740897712701468) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 1117009263874179124) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101321431) (lf 7453115184498247565320) (lf 15101321431) (lf 15101321431)) (lf 3424567)) (node (node (lf 12416393353) (lf 136347495333928) (lf 12416393353) (lf 12416393353)) (node (lf 15235326147) (lf 9371954895824997842998) (lf 15235326147) (lf 15235326147)) (node (lf 6913040457) (lf 7305604284502109274124) (lf 6913040457) (lf 6913040457)) (lf 3162479)) (node (node (lf 12013838499) (lf 1117018059967332392) (lf 12013838499) (lf 12013838499)) (node (lf 15772246211) (lf 1008926169741606976) (lf 15772246211) (lf 15772246211)) (node (lf 16175194321) (lf 6494001599448057430048) (lf 16175194321) (lf 16175194321)) (lf 123151745351691))) (node (node (node (lf 10201669764) (lf 1080947480969412632) (lf 10201669764) (lf 10201669764)) (node (lf 7449600047) (lf 1053942375476805684) (lf 7449600047) (lf 7449600047)) (node (lf 16577716439) (lf 8855446079352376918102) (lf 16577716439) (lf 16577716439)) (node (lf 3195149) (lf 8781650087062056714310) (lf 3195149) (lf 3195149))) (node (node (lf 117108525703317) (lf 837755296893321244) (lf 117108525703317) (lf 117108525703317)) (node (lf 136351858475160) (lf 1026943867054456884) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101321377) (lf 828752500516749320) (lf 15101321377) (lf 15101321377)) (lf 3162443)) (node (node (lf 18143888236565) (lf 116553870213160) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681115941660810297348) (lf 1116994970222854202) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7583899689) (lf 7453376395475658784780) (lf 7583899689) (lf 7583899689)) (lf 3424633)) (node (node (lf 125355869642914) (lf 981879282806980652) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912724033677) (lf 1144039658134208576) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523817079) (lf 8191291205416773091360) (lf 8523817079) (lf 8523817079)) (lf 1008926169741606923)))) (node (node (node (node (lf 548883) (lf 9371648634557661675544) (lf 548883) (lf 548883)) (node (lf 22542605918217) (lf 963864884029161516) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192781) (lf 1144031961552699464) (lf 62128917192781) (lf 62128917192781)) (node (lf 2039929) (lf 855785095410728998) (lf 2039929) (lf 2039929))) (node (node (lf 253969) (lf 9371927857734559154200) (lf 253969) (lf 253969)) (node (lf 3691421747) (lf 126450682822708) (lf 3691421747) (lf 3691421747)) (node (lf 123159665344664) (lf 9371972933313251541088) (lf 123159665344664) (lf 123159665344664)) (lf 3195163)) (node (node (lf 118209782145171) (lf 8412724189696705167388) (lf 118209782145171) (lf 118209782145171)) (node (lf 434221) (lf 837769591081353270) (lf 434221) (lf 434221)) (node (lf 55531981545509) (lf 1071957875511640072) (lf 55531981545509) (lf 55531981545509)) (lf 3359063)) (node (node (lf 2080595991) (lf 139646433034280) (lf 2080595991) (lf 2080595991)) (node (lf 14430036163) (lf 123151745351744) (lf 14430036163) (lf 14430036163)) (node (lf 62129856929895) (lf 828750302432985110) (lf 62129856929895) (lf 62129856929895)) (lf 4295393291))) (node (node (node (lf 4630618117) (lf 837753097467363352) (lf 4630618117) (lf 4630618117)) (node (lf 129205167022243) (lf 9371864818334892130348) (lf 129205167022243) (lf 129205167022243)) (node (lf 14295916739) (lf 1117019159478976584) (lf 14295916739) (lf 14295916739)) (node (lf 140203773386943) (lf 891813893100847152) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1543675923) (lf 85766202261532) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 954875276826345524) (lf 1499191) (lf 1499191)) (node (lf 999919527894007962) (lf 9150666049822886068324) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195179)) (node (node (lf 10805780631) (lf 1144008871808172072) (lf 10805780631) (lf 10805780631)) (node (lf 17047216310) (lf 1116992771199598646) (lf 17047216310) (lf 17047216310)) (node (lf 127008828350631) (lf 7010429357724455305228) (lf 127008828350631) (lf 127008828350631)) (lf 3514795)) (node (node (lf 123705863938201) (lf 1035947767908483112) (lf 123705863938201) (lf 123705863938201)) (node (lf 58829979623499) (lf 1035944469373550656) (lf 58829979623499) (lf 58829979623499)) (node (lf 17114734831) (lf 7674611231267590848538) (lf 17114734831) (lf 17114734831)) (lf 1053944574500093963))) (node (node (node (lf 581639) (lf 1008889885857677336) (lf 581639) (lf 581639)) (node (lf 96768634470540) (lf 8855473077860397006892) (lf 96768634470540) (lf 96768634470540)) (node (lf 14295916693) (lf 9150666036628746534988) (lf 14295916693) (lf 14295916693)) (node (lf 3350935) (lf 999907981276201030) (lf 3350935) (lf 3350935))) (node (node (lf 7748434236364146507923) (lf 918820090991247388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322647) (lf 1035945568885194804) (lf 135802505322647) (lf 135802505322647)) (node (lf 17114587351) (lf 6124994647185017716744) (lf 17114587351) (lf 17114587351)) (lf 3350935)) (node (node (lf 85232590831888008332066826) (lf 100060390408232) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 9371981917422762115126) (lf 14161633475) (lf 14161633475)) (node (lf 7584145449) (lf 828750301761896460) (lf 7584145449) (lf 7584145449)) (lf 3342703)) (node (node (lf 15235080355) (lf 1144040757645852712) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 1080983764853276736) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 855785095008075808) (lf 974947) (lf 974947)) (lf 1008918473160097803))) (node (node (node (lf 106507) (lf 7896125281440327368728) (lf 106507) (lf 106507)) (node (lf 35737416605737) (lf 102258876825652) (lf 35737416605737) (lf 35737416605737)) (node (lf 16577650839) (lf 9150666042126304673878) (lf 16577650839) (lf 16577650839)) (lf 3162383)) (node (node (lf 7822122132367603810436) (lf 954848888547180572) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015911276715) (lf 1117015860944044084) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101206689) (lf 7010510420318724866056) (lf 15101206689) (lf 15101206689)) (lf 3342667)) (node (node (lf 18143888187405) (lf 125351036977192) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377247941) (lf 1035930175722291258) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925227) (lf 828744804740546580) (lf 1925227) (lf 1925227)) (lf 3187075)) (node (node (lf 125355869642884) (lf 1053936877918650412) (lf 125355869642884) (lf 125355869642884)) (node (lf 112713499443340) (lf 1144040757645852736) (lf 112713499443340) (lf 112713499443340)) (node (lf 8523800679) (lf 828755800930730020) (lf 8523800679) (lf 8523800679)) (lf 1144034160575987723)))) (node (node (node (node (lf 1335429) (lf 83567715876888) (lf 1335429) (lf 1335429)) (node (lf 2751782921) (lf 1035922479140831276) (lf 2751782921) (lf 2751782921)) (node (lf 12396716473473078755344) (lf 1117012562409111624) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2039993) (lf 936849888703545382) (lf 2039993) (lf 2039993))) (node (node (lf 385055) (lf 9150593950447406153752) (lf 385055) (lf 385055)) (node (lf 3691405331) (lf 139646432968756) (lf 3691405331) (lf 3691405331)) (node (lf 1794139) (lf 9371981940512506298464) (lf 1794139) (lf 1794139)) (lf 3326235)) (node (node (lf 117659959222418) (lf 9371954881531346681884) (lf 117659959222418) (lf 117659959222418)) (node (lf 35738356244535) (lf 8264979114614571089974) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369781444) (lf 8191237149027105013768) (lf 15369781444) (lf 15369781444)) (lf 3391835)) (node (node (lf 6375596055) (lf 1080976068271767592) (lf 6375596055) (lf 6375596055)) (node (lf 126458200121538) (lf 131948912115776) (lf 126458200121538) (lf 126458200121538)) (node (lf 69826438324327) (lf 828759098526138390) (lf 69826438324327) (lf 69826438324327)) (lf 128649974415371))) (node (node (node (lf 10000343173) (lf 1026904284635496472) (lf 10000343173) (lf 10000343173)) (node (lf 1053944578930204834) (lf 9371909854331165917228) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14430134419) (lf 1144042956669141064) (lf 14430134419) (lf 14430134419)) (node (lf 2089185) (lf 882809992917844030) (lf 2089185) (lf 2089185))) (node (node (lf 1812127763) (lf 1008892084880736284) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957927) (lf 1117004865827602484) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690034719) (lf 9150666050922397696102) (lf 53332690034719) (lf 53332690034719)) (lf 3211569)) (node (node (lf 88520954912905) (lf 116553870114856) (lf 88520954912905) (lf 88520954912905)) (node (lf 1441187619047604256) (lf 8855355989767643299894) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1108016365720846534) (lf 7674512144379207122956) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3506533)) (node (node (lf 15033704600) (lf 1035951066443415592) (lf 15033704600) (lf 15033704600)) (node (lf 12175328519691862294538) (lf 1144030862041055296) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 17114718439) (lf 999900282681540634) (lf 17114718439) (lf 17114718439)) (lf 123151745286155))) (node (node (node (lf 40134926016521) (lf 1080947480969347096) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719399) (lf 837769590141796404) (lf 3288719399) (lf 3288719399)) (node (lf 1761367) (lf 9150611997831264501844) (lf 1761367) (lf 1761367)) (node (lf 3383707) (lf 999913478834339920) (lf 3383707) (lf 3383707))) (node (node (lf 46732801155093) (lf 1008892084880834588) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 1144031961552699444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520556818512) (lf 7231817306008113594376) (lf 193520556818512) (lf 193520556818512)) (lf 3195205)) (node (node (lf 120407060603027) (lf 1144014369366392872) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042021443) (lf 918836583665762362) (lf 55531042021443) (lf 55531042021443)) (node (lf 8121098341) (lf 828755799320117260) (lf 8121098341) (lf 8121098341)) (lf 3482023)) (node (node (lf 1351717) (lf 1144050653250650152) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 1035951066443415616) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 936849888300892192) (lf 2023651) (lf 2023651)) (lf 963886874261880843))) (node (node (node (lf 1155085) (lf 9150503878454858579992) (lf 1155085) (lf 1155085)) (node (lf 62125695672337) (lf 1026922976333217844) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798001593970114710) (lf 8486511200076538052698) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293455)) (node (node (lf 954848893111279748) (lf 1026906483658850332) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 104466155454634) (lf 1117018059967332404) (lf 104466155454634) (lf 104466155454634)) (node (lf 7181492323) (lf 8781397851398063046664) (lf 7181492323) (lf 7181492323)) (lf 3490125)) (node (node (lf 88521223397517) (lf 136347495432232) (lf 88521223397517) (lf 88521223397517)) (node (lf 1026937276964839618) (lf 8855355991966666555450) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1630363545429098538) (lf 828753600833699860) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3383707)) (node (node (lf 88858040197222780681601030) (lf 819749694476828716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1827025) (lf 1144046255204073536) (lf 1827025) (lf 1827025)) (node (lf 7986798647) (lf 891813892295540772) (lf 7986798647) (lf 7986798647)) (lf 1080989262411497483))))) (node (node (node (node (node (lf 155653) (lf 702645108243398680) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 8633895976193365557292) (lf 127005875298467) (lf 127005875298467)) (node (lf 1827015) (lf 1035944469373550664) (lf 1827015) (lf 1827015)) (node (lf 17114783975) (lf 828759099599880230) (lf 17114783975) (lf 17114783975))) (node (node (lf 112710479093893) (lf 8043744270026546003992) (lf 112710479093893) (lf 112710479093893)) (node (lf 91882494649641645491159056) (lf 4832362548) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 15101255833) (lf 9371972930014716657754) (lf 15101255833) (lf 15101255833)) (lf 3162391)) (node (node (lf 84022336846697872777953286) (lf 1144000075715313692) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 532539) (lf 1144040757645852724) (lf 532539) (lf 532539)) (node (lf 15772475619) (lf 8191147077034557440008) (lf 15772475619) (lf 15772475619)) (lf 3293521)) (node (node (lf 87971467575436) (lf 119852807815208) (lf 87971467575436) (lf 87971467575436)) (node (lf 1630279) (lf 9371972912422530613306) (lf 1630279) (lf 1630279)) (node (lf 131407411765419) (lf 936849887495585812) (lf 131407411765419) (lf 131407411765419)) (lf 702645106632753159))) (node (node (node (lf 106663500726404) (lf 1053925882802274328) (lf 106663500726404) (lf 106663500726404)) (node (lf 1400875) (lf 981879282807144492) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 1144037459110920264) (lf 1728595) (lf 1728595)) (node (lf 1720444884563509310) (lf 828759099868315690) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214731785) (lf 8855473066865280729112) (lf 2214731785) (lf 2214731785)) (node (lf 12550824099) (lf 123151745351732) (lf 12550824099) (lf 12550824099)) (node (lf 1558297154224209946) (lf 9372026976508780085344) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326241)) (node (node (lf 18143619751945) (lf 94562295316520) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823216705591) (lf 954863182198341686) (lf 69823216705591) (lf 69823216705591)) (node (lf 7449927751) (lf 5682263784414951669772) (lf 7449927751) (lf 7449927751)) (lf 3277151)) (node (node (lf 53328528777241) (lf 1117009263874179112) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535120453641) (lf 1035940071326974016) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503584177088541573166) (lf 936849887629803542) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 1008906378532012043))) (node (node (node (lf 13221601413) (lf 1143997876691959832) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 9150566939844758159404) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734814781461) (lf 8855401037858544992332) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162371) (lf 1071961177267748926) (lf 3162371) (lf 3162371))) (node (node (lf 12013707411) (lf 774704901304713244) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 1035944469373550644) (lf 135802102669479) (lf 135802102669479)) (node (lf 12913288357932669026334) (lf 9372063014101892137072) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3391797)) (node (node (lf 101715631349897) (lf 126450682724392) (lf 101715631349897) (lf 101715631349897)) (node (lf 13356277955) (lf 9371909859828724056118) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 6272586616372495335436) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457387)) (node (node (lf 2886000675) (lf 1035953265466703912) (lf 2886000675) (lf 2886000675)) (node (lf 129206375243971) (lf 1053959967663112256) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856716849) (lf 7674755346455666966554) (lf 62129856716849) (lf 62129856716849)) (lf 136347495432203))) (node (node (node (lf 79791760605869319544422404) (lf 981868287690866712) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7449468971) (lf 981884780365135924) (lf 7449468971) (lf 7449468971)) (node (lf 14430134471) (lf 8855419057754612645974) (lf 14430134471) (lf 14430134471)) (node (lf 3293449) (lf 8191291225207982391364) (lf 3293449) (lf 3293449))) (node (node (lf 117108257235091) (lf 1116978477548339228) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416630936) (lf 1080983764853276724) (lf 12416630936) (lf 12416630936)) (node (lf 15101321425) (lf 7305631303900850290696) (lf 15101321425) (lf 15101321425)) (lf 3260743)) (node (node (lf 119859250954395) (lf 1116994970222805032) (lf 119859250954395) (lf 119859250954395)) (node (lf 55531042021381) (lf 1026922976333267002) (lf 55531042021381) (lf 55531042021381)) (node (lf 6778593321) (lf 909828289194442764) (lf 6778593321) (lf 6778593321)) (lf 3252619)) (node (node (lf 125905692565667) (lf 918828887084269612) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724082885) (lf 1035953265466703936) (lf 114912724082885) (lf 114912724082885)) (node (lf 1728691) (lf 7674737335355692335136) (lf 1728691) (lf 1728691)) (lf 1053959967663112203)))) (node (node (node (node (lf 286731) (lf 8486204919017992585240) (lf 286731) (lf 286731)) (node (lf 15436529831) (lf 94562832351276) (lf 15436529831) (lf 15436529831)) (node (lf 1712209) (lf 1008923970718318664) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 7674638259462424887334) (lf 16577781943) (lf 16577781943))) (node (node (lf 112160656171140) (lf 9371909843336049639448) (lf 112160656171140) (lf 112160656171140)) (node (lf 1966257) (lf 119852807749684) (lf 1966257) (lf 1966257)) (node (lf 16711852185) (lf 8486529217773582450784) (lf 16711852185) (lf 16711852185)) (lf 3293463)) (node (node (lf 100615582834835) (lf 8855392004271011168284) (lf 100615582834835) (lf 100615582834835)) (node (lf 532533) (lf 1117024657037197364) (lf 532533) (lf 532533)) (node (lf 15772442787) (lf 909828288926007304) (lf 15772442787) (lf 15772442787)) (lf 3424597)) (node (node (lf 2214846487) (lf 128649974579240) (lf 2214846487) (lf 2214846487)) (node (lf 12027736542807803314182) (lf 116553870278720) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130857655943338) (lf 8191264177221939052564) (lf 130857655943338) (lf 130857655943338)) (lf 94561490010123))) (node (node (node (lf 2483101701) (lf 8412490000317058220056) (lf 2483101701) (lf 2483101701)) (node (lf 102815948431523) (lf 8043699245025388494892) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839151123) (lf 1144039658134208584) (lf 5839151123) (lf 5839151123)) (node (lf 17114718399) (lf 8191264189316566958122) (lf 17114718399) (lf 17114718399))) (node (node (lf 5436088337) (lf 85765396955164) (lf 5436088337) (lf 5436088337)) (node (lf 3557187605) (lf 131948912115764) (lf 3557187605) (lf 3557187605)) (node (lf 122060489244826) (lf 9371981942711529554020) (lf 122060489244826) (lf 122060489244826)) (lf 3260711)) (node (node (lf 10268893333) (lf 1035922479140667432) (lf 10268893333) (lf 10268893333)) (node (lf 12819316918) (lf 1035927976698970166) (lf 12819316918) (lf 12819316918)) (node (lf 61029808136231) (lf 6272559594774731063308) (lf 61029808136231) (lf 61029808136231)) (lf 3408225)) (node (node (lf 87045020344130017658339344) (lf 1144031961552699432) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4899512329) (lf 981901273039798336) (lf 4899512329) (lf 4899512329)) (node (lf 16175194347) (lf 8191291199919214952470) (lf 16175194347) (lf 16175194347)) (lf 918836583665713163))) (node (node (node (lf 73735) (lf 9371783742546483036184) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 8855446056262632734764) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531270608053633044) (lf 9371954907919625748556) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3252619) (lf 999906881764573252) (lf 3252619) (lf 3252619))) (node (node (lf 14161207443) (lf 837755296490618908) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 1144030862041055284) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967070935) (lf 6124985639985762959368) (lf 14967070935) (lf 14967070935)) (lf 3522871)) (node (node (lf 6789122479188201341064) (lf 139646432870440) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 13624729795) (lf 8634103147273783115830) (lf 13624729795) (lf 13624729795)) (node (lf 6913040425) (lf 7453178237092054122508) (lf 6913040425) (lf 6913040425)) (lf 3260783)) (node (node (lf 15235063971) (lf 1144039658134208552) (lf 15235063971) (lf 15235063971)) (node (lf 15772377291) (lf 1026940568519524416) (lf 15772377291) (lf 15772377291)) (node (lf 16175194289) (lf 828753601639006240) (lf 16175194289) (lf 16175194289)) (lf 128649974579211))) (node (node (node (lf 1122436) (lf 1116976278525247512) (lf 1122436) (lf 1122436)) (node (lf 1450033) (lf 1080963973643681844) (lf 1450033) (lf 1450033)) (node (lf 14967038103) (lf 9150593984532266614870) (lf 14967038103) (lf 14967038103)) (node (lf 3244301) (lf 8191291228506517274698) (lf 3244301) (lf 3244301))) (node (node (lf 117108257235077) (lf 9150422815860589019164) (lf 117108257235077) (lf 117108257235077)) (node (lf 16644513944) (lf 1035951066443415604) (lf 16644513944) (lf 16644513944)) (node (lf 1843409) (lf 8781388844198808289288) (lf 1843409) (lf 1843409)) (lf 3195211)) (node (node (lf 18143888236557) (lf 117653516058664) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289283) (lf 1144016568389730362) (lf 117111747289283) (lf 117111747289283)) (node (lf 8120770601) (lf 7674755338759085572108) (lf 8120770601) (lf 8120770601)) (lf 3449251)) (node (node (lf 1026915284114751620) (lf 1008900880973856812) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114362968260804) (lf 1053968763756265536) (lf 114362968260804) (lf 114362968260804)) (node (lf 8121147495) (lf 8781587015776552484896) (lf 8121147495) (lf 8121147495)) (lf 1026940568519524363)))) (node (node (node (node (lf 548899) (lf 774702701744554008) (lf 548899) (lf 548899)) (node (lf 2751782949) (lf 981879282807078956) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192777) (lf 1008926169741606984) (lf 62128917192777) (lf 62128917192777)) (node (lf 25233924214) (lf 882806693175001126) (lf 25233924214) (lf 25233924214))) (node (node (lf 385041) (lf 8412724187497681911832) (lf 385041) (lf 385041)) (node (lf 3959857203) (lf 128649974513716) (lf 3959857203) (lf 3959857203)) (node (lf 136353804877976) (lf 8634112177562782056544) (lf 136353804877976) (lf 136353804877976)) (lf 3244315)) (node (node (lf 100065759912082) (lf 8486511165991677591580) (lf 100065759912082) (lf 100065759912082)) (node (lf 434205) (lf 7527109351664846848054) (lf 434205) (lf 434205)) (node (lf 6778560549) (lf 7305793433487435923464) (lf 6778560549) (lf 6778560549)) (lf 3424599)) (node (node (lf 4228112411) (lf 954875276826345512) (lf 4228112411) (lf 4228112411)) (node (lf 15503777987) (lf 125351037042752) (lf 15503777987) (lf 15503777987)) (node (lf 69826572574827) (lf 828752501456273430) (lf 69826572574827) (lf 69826572574827)) (lf 125351036878859))) (node (node (node (lf 2483200005) (lf 83567179104280) (lf 2483200005) (lf 2483200005)) (node (lf 102266125508770) (lf 8043735273822407524396) (lf 102266125508770) (lf 102266125508770)) (node (lf 14295916691) (lf 1144040757645852744) (lf 14295916691) (lf 14295916691)) (node (lf 1148553160883421374) (lf 936849889374634032) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1812111379) (lf 85766739132444) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 1008918473160097844) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 9372026978707803340900) (lf 1826911) (lf 1826911)) (lf 3309867)) (node (node (lf 101715094462601) (lf 102258474123304) (lf 101715094462601) (lf 101715094462601)) (node (lf 139650796044470) (lf 981884780365283382) (lf 139650796044470) (lf 139650796044470)) (node (lf 135805726941351) (lf 7231790286609372577804) (lf 135805726941351) (lf 135805726941351)) (lf 3375461)) (node (node (lf 10805805208) (lf 1117012562409111592) (lf 10805805208) (lf 10805805208)) (node (lf 12175256454401242972170) (lf 1053958868151468096) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 140203773485287) (lf 7674638252865355120666) (lf 140203773485287) (lf 140203773485287)) (lf 1080966172666970123))) (node (node (node (lf 1122313) (lf 1026904284635594776) (lf 1122313) (lf 1122313)) (node (lf 95119165653132) (lf 9150620983040286703660) (lf 95119165653132) (lf 95119165653132)) (node (lf 117112149942421) (lf 9372026965513663807564) (lf 117112149942421) (lf 117112149942421)) (node (lf 3449251) (lf 1071965575314260038) (lf 3449251) (lf 3449251))) (node (node (lf 1220629) (lf 954848888547082268) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 1053959967663112244) (lf 135801968320663) (lf 135801968320663)) (node (lf 1144037465621479638) (lf 6493929528659879837704) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3408193)) (node (node (lf 85232590957989897477251082) (lf 981884780365135912) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235375299) (lf 8855491097756464660534) (lf 15235375299) (lf 15235375299)) (node (lf 8121016393) (lf 7453205258689818394636) (lf 8121016393) (lf 8121016393)) (lf 3375473)) (node (node (lf 12013887651) (lf 1117021358502264872) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921925) (lf 1117012562409111616) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 882806692772347936) (lf 974931) (lf 974931)) (lf 1053954470104891403))) (node (node (node (lf 221195) (lf 8265060162915189489688) (lf 221195) (lf 221195)) (node (lf 26941055115281) (lf 102259413696564) (lf 26941055115281) (lf 26941055115281)) (node (lf 122609976631495) (lf 9372026971011221946454) (lf 122609976631495) (lf 122609976631495)) (lf 3211535)) (node (node (lf 954848893111279762) (lf 963856087936139292) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 105015911276699) (lf 1144037459110920244) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859683) (lf 7453232278088559411208) (lf 1859683) (lf 1859683)) (lf 3375437)) (node (node (lf 2214830101) (lf 126450682822696) (lf 2214830101) (lf 2214830101)) (node (lf 117111747289221) (lf 1053944574500208698) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030076801067) (lf 828747003763834900) (lf 61030076801067) (lf 61030076801067)) (lf 3219847)) (node (node (lf 30239321546787) (lf 1080958476085526572) (lf 30239321546787) (lf 30239321546787)) (node (lf 114362968211596) (lf 1117021358502264896) (lf 114362968211596) (lf 114362968211596)) (node (lf 8523800663) (lf 828759099465662500) (lf 8523800663) (lf 8523800663)) (lf 1053965465221333003)))) (node (node (node (node (lf 1597573) (lf 954846689523728408) (lf 1597573) (lf 1597573)) (node (lf 26940786647049) (lf 1053936877918748716) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396716473473078722576) (lf 1144034160575987784) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2089087) (lf 999900283486847014) (lf 2089087) (lf 2089087))) (node (node (lf 9961448981879765155846) (lf 9371954879332323426328) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 92484965266054652776169490) (lf 112155286896692) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 52232909905995) (lf 8855491120846208843872) (lf 52232909905995) (lf 52232909905995)) (lf 3178785)) (node (node (lf 1253401) (lf 8855464061865049227292) (lf 1253401) (lf 1253401)) (node (lf 69823350956091) (lf 8412553067204515938358) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369781412) (lf 7674737322161552801800) (lf 15369781412) (lf 15369781412)) (lf 3440987)) (node (node (lf 6375858207) (lf 1117004865827602472) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453701) (lf 136347495497792) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076833839) (lf 855785094336987158) (lf 61030076833839) (lf 61030076833839)) (lf 131948911951883))) (node (node (node (lf 11074084997) (lf 1035911484024455192) (lf 11074084997) (lf 11074084997)) (node (lf 128655344099490) (lf 8265123224305089069100) (lf 128655344099490) (lf 128655344099490)) (node (lf 14698569923) (lf 1117024657037197384) (lf 14698569923) (lf 14698569923)) (node (lf 2040049) (lf 891817192172601406) (lf 2040049) (lf 2040049))) (node (node (lf 5570224147) (lf 1026906483658653724) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091751) (lf 1144026463994478644) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825498701911) (lf 9372026979807314968678) (lf 69825498701911) (lf 69825498701911)) (lf 3244337)) (node (node (lf 101715631349909) (lf 117653515960360) (lf 101715631349909) (lf 101715631349909)) (node (lf 1597507) (lf 9150503894947532996662) (lf 1597507) (lf 1597507)) (node (lf 1108016365720846502) (lf 8191020978444014092300) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3309929)) (node (node (lf 123156108116120) (lf 1053965465221333032) (lf 123156108116120) (lf 123156108116120)) (node (lf 13758980291) (lf 981902372551442496) (lf 13758980291) (lf 13758980291)) (node (lf 1144046262788374758) (lf 1071957876719599642) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 125351036977163))) (node (node (node (lf 40134926082057) (lf 1116976278525181976) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228259887) (lf 100059853537332) (lf 4228259887) (lf 4228259887)) (node (lf 52232641372183) (lf 9150639019429028773972) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 1071971072872398928) (lf 3178761) (lf 3178761))) (node (node (lf 46732801187861) (lf 1026906483658752028) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 1008926169741606964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193520556818464) (lf 7674539163777948139528) (lf 193520556818464) (lf 193520556818464)) (lf 3227973)) (node (node (lf 120409073885339) (lf 102258876825640) (lf 120409073885339) (lf 120409073885339)) (node (lf 46734412161093) (lf 954865381221597242) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584129097) (lf 7453250294686092181516) (lf 7584129097) (lf 7584129097)) (lf 3359091)) (node (node (lf 29140078370853) (lf 819749693805723692) (lf 29140078370853) (lf 29140078370853)) (node (lf 1495239061920104516) (lf 1053965465221333056) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023635) (lf 999900283084193824) (lf 2023635) (lf 2023635)) (lf 1080980466318344203))) (node (node (node (lf 80999653353768227677749252) (lf 8412670144302153367576) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446953) (lf 1053944574500094004) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101255893) (lf 8855446081551400173658) (lf 15101255893) (lf 15101255893)) (lf 3326223)) (node (node (lf 1237015) (lf 1035913683047809052) (lf 1237015) (lf 1237015)) (node (lf 104466155454618) (lf 1144039658134208564) (lf 104466155454618) (lf 104466155454618)) (node (lf 15504023779) (lf 828755799051681800) (lf 15504023779) (lf 15504023779)) (lf 3178833)) (node (node (lf 86322065875085) (lf 139646432968744) (lf 86322065875085) (lf 86322065875085)) (node (lf 954875284410613892) (lf 9150503897146556252218) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1630363545428901930) (lf 828759098391920660) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3408255)) (node (node (lf 88859811084653856798556166) (lf 819749695013699628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1958097) (lf 1144050653250650176) (lf 1958097) (lf 1958097)) (node (lf 7986667575) (lf 936849888569327652) (lf 7986667575) (lf 7986667575)) (lf 1144039658134208523))))) (node (node (node (node (node (lf 286725) (lf 702645109048705048) (lf 286725) (lf 286725)) (node (lf 12215181474) (lf 9371765739143089799212) (lf 12215181474) (lf 12215181474)) (node (lf 1958087) (lf 1080980466318344264) (lf 1958087) (lf 1958087)) (node (lf 17114783959) (lf 7010555472807673069606) (lf 17114783959) (lf 17114783959))) (node (node (lf 112711552835717) (lf 8265105198911463276568) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450156) (lf 112155286831156) (lf 1450156) (lf 1450156)) (node (lf 16711868569) (lf 8855473103149164445786) (lf 16711868569) (lf 16711868569)) (lf 3211543)) (node (node (lf 84023517438318590189256710) (lf 1035913683047874588) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 483381) (lf 1080992560946430004) (lf 483381) (lf 483381)) (node (lf 15504007363) (lf 855785093397463048) (lf 15504007363) (lf 15504007363)) (lf 3342673)) (node (node (lf 86321998758028) (lf 123151745351720) (lf 86321998758028) (lf 86321998758028)) (node (lf 56630687899719) (lf 9150620990736868098106) (lf 56630687899719) (lf 56630687899719)) (node (lf 129207851638955) (lf 999900282278887444) (lf 129207851638955) (lf 129207851638955)) (lf 85765396856843))) (node (node (node (lf 1089541) (lf 1080947480969150488) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 1008900880974020652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839167571) (lf 1035953265466703944) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884026638398) (lf 855785095679164458) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 3288473609) (lf 9150638986443679940632) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 125351037042740) (lf 12550824083) (lf 12550824083)) (node (lf 1558295504352788506) (lf 9372063005305799114848) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162407)) (node (node (lf 88520954929301) (lf 94562832187432) (lf 88520954929301) (lf 88520954929301)) (node (lf 96111964126363120197550110) (lf 963870381587300406) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7449927719) (lf 5903624713299868942348) (lf 7449927719) (lf 7449927719)) (lf 3318163)) (node (node (lf 53328528777233) (lf 1026938369496236072) (lf 53328528777233) (lf 53328528777233)) (node (lf 4899528713) (lf 1080976068271767616) (lf 4899528713) (lf 4899528713)) (node (lf 13503584177088541540398) (lf 999900282413105174) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 1053942375476805643))) (node (node (node (lf 11074183301) (lf 6863008534118911098904) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 9371927868729675431980) (lf 26941055082509) (lf 26941055082509)) (node (lf 186922681647172) (lf 9150548943038434689100) (lf 186922681647172) (lf 186922681647172)) (node (lf 3187075) (lf 891820490707484740) (lf 3187075) (lf 3187075))) (node (node (lf 14161191059) (lf 774704902110019612) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 1053958868151468084) (lf 135802102669463) (lf 135802102669463)) (node (lf 12913288357932668993566) (lf 5460866824533992112136) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 3424565)) (node (node (lf 10805780617) (lf 128649974415400) (lf 10805780617) (lf 10805780617)) (node (lf 13624713411) (lf 9150566945342316298294) (lf 13624713411) (lf 13624713411)) (node (lf 7584145509) (lf 828747003226963980) (lf 7584145509) (lf 7584145509)) (lf 3506539)) (node (node (lf 11208532131) (lf 1053967664244621352) (lf 11208532131) (lf 11208532131)) (node (lf 129207314784459) (lf 1080981565829988416) (lf 129207314784459) (lf 129207314784459)) (node (lf 7583965233) (lf 8781587012478017601562) (lf 7583965233) (lf 7583965233)) (lf 139646432968715))) (node (node (node (lf 79791760605869320014209030) (lf 1008889885857742872) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 4228243495) (lf 1008906378532012084) (lf 4228243495) (lf 4228243495)) (node (lf 14430134423) (lf 9150566962934502342742) (lf 14430134423) (lf 14430134423)) (node (lf 3326217) (lf 7674755370644922777670) (lf 3326217) (lf 3326217))) (node (node (lf 117108525670547) (lf 1144000075715215388) (lf 117108525670547) (lf 117108525670547)) (node (lf 16644513974) (lf 1117012562409111604) (lf 16644513974) (lf 16644513974)) (node (lf 1843423) (lf 7674566185375712411656) (lf 1843423) (lf 1843423)) (lf 3293511)) (node (node (lf 119859250946194) (lf 1144016568389681192) (lf 119859250946194) (lf 119859250946194)) (node (lf 97926090784102505085681668) (lf 1035930175722225722) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8121098313) (lf 936849886958714892) (lf 8121098313) (lf 8121098313)) (lf 3375481)) (node (node (lf 125905692565637) (lf 954857684640104492) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724082829) (lf 1080989262411497536) (lf 114912724082829) (lf 114912724082829)) (node (lf 135255098540210) (lf 8191246169420499304480) (lf 135255098540210) (lf 135255098540210)) (lf 1080981565829988363)))) (node (node (node (node (lf 548875) (lf 8855139800492854706200) (lf 548875) (lf 548875)) (node (lf 126456052375714) (lf 918828887084367916) (lf 126456052375714) (lf 126456052375714)) (node (lf 53331750395977) (lf 1026938369496236104) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577650871) (lf 8191147093527231856678) (lf 16577650871) (lf 16577650871))) (node (node (lf 112161729912964) (lf 8265123213309972791320) (lf 112161729912964) (lf 112161729912964)) (node (lf 16107577516) (lf 123151745286196) (lf 16107577516) (lf 16107577516)) (node (lf 16711950489) (lf 8855464099248444571744) (lf 16711950489) (lf 16711950489)) (lf 3326231)) (node (node (lf 118207768879251) (lf 9371900838335818137628) (lf 118207768879251) (lf 118207768879251)) (node (lf 532525) (lf 1144046255204073524) (lf 532525) (lf 532525)) (node (lf 8634112179769926238370) (lf 936849886690279432) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473749)) (node (node (lf 4228128799) (lf 131948912115752) (lf 4228128799) (lf 4228128799)) (node (lf 12027736550504451858438) (lf 117653516124224) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 129207784521898) (lf 7010456384819777716246) (lf 129207784521898) (lf 129207784521898)) (lf 94562295316491))) (node (node (node (lf 4630585349) (lf 8855211858086892765208) (lf 4630585349) (lf 4630585349)) (node (lf 129204227498147) (lf 8265060173910305767468) (lf 129204227498147) (lf 129204227498147)) (node (lf 14430150867) (lf 1053968763756265544) (lf 14430150867) (lf 14430150867)) (node (lf 17114587327) (lf 855785096081817648) (lf 17114587327) (lf 17114587327))) (node (node (lf 5436219409) (lf 819740897712603164) (lf 5436219409) (lf 5436219409)) (node (lf 3557072917) (lf 136347495497780) (lf 3557072917) (lf 3557072917)) (node (lf 122060489179290) (lf 9150639028225121796196) (lf 122060489179290) (lf 122060489179290)) (lf 3309863)) (node (node (lf 88520954929289) (lf 1080958476085461032) (lf 88520954929289) (lf 88520954929289)) (node (lf 139650796044470) (lf 1053942375476887606) (lf 139650796044470) (lf 139650796044470)) (node (lf 131407143526599) (lf 6493920523659648335884) (lf 131407143526599) (lf 131407143526599)) (lf 3440993)) (node (node (lf 87046200935750735069642768) (lf 1008926169741606952) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5436416009) (lf 1008922871206674496) (lf 5436416009) (lf 5436416009)) (node (lf 140203907735783) (lf 828750302701420570) (lf 140203907735783) (lf 140203907735783)) (lf 981886979388424203))) (node (node (node (lf 188423) (lf 83567716073496) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 9150593961442522431532) (lf 97318390243469) (lf 97318390243469)) (node (lf 186922681532436) (lf 9150611993433217990732) (lf 186922681532436) (lf 186922681532436)) (node (lf 3260675) (lf 1071964475802632260) (lf 3260675) (lf 3260675))) (node (node (lf 12013756563) (lf 85766202359836) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 981902372551442484) (lf 105015642742935) (lf 105015642742935)) (node (lf 140202699612375) (lf 6493920521460625080328) (lf 140202699612375) (lf 140202699612375)) (lf 3244351)) (node (node (lf 1269787) (lf 837769590141796392) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 9371972910223507357750) (lf 14161600707) (lf 14161600707)) (node (lf 8121098343) (lf 7674539165976971395084) (lf 8121098343) (lf 8121098343)) (lf 3285391)) (node (node (lf 11476983971) (lf 1080990361923141672) (lf 11476983971) (lf 11476983971)) (node (lf 129207314768067) (lf 1035947767908483136) (lf 129207314768067) (lf 129207314768067)) (node (lf 16174948529) (lf 7674593220167616217120) (lf 16174948529) (lf 16174948529)) (lf 139646433034251))) (node (node (node (lf 10201669764) (lf 1143997876692123672) (lf 10201669764) (lf 10201669764)) (node (lf 35737416622121) (lf 1116992771199516724) (lf 35737416622121) (lf 35737416622121)) (node (lf 16577650887) (lf 8855464093750886432854) (lf 16577650887) (lf 16577650887)) (lf 3260685)) (node (node (lf 117108525670533) (lf 85766739329052) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 1053965465221333044) (lf 1531963) (lf 1531963)) (node (lf 15101206689) (lf 6272640657369000624136) (lf 15101206689) (lf 15101206689)) (lf 3244363)) (node (node (lf 15944730714125) (lf 119852807749672) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311491) (lf 918836583665827898) (lf 125907840311491) (lf 125907840311491)) (node (lf 13282160192310947151912) (lf 8191264172823892541452) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3506553)) (node (node (lf 125355399856260) (lf 1026915279751774252) (lf 125355399856260) (lf 125355399856260)) (node (lf 936861435992506508) (lf 1080990361923141696) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147479) (lf 828753601907441700) (lf 8121147479) (lf 8121147479)) (lf 1053962166686400523)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83566373699608) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 1008900880973955116) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396644407632368042000) (lf 1035947767908483144) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2040055) (lf 891813892429758502) (lf 2040055) (lf 2040055))) (node (node (lf 385035) (lf 8486511163792654336024) (lf 385035) (lf 385035)) (node (lf 3959873587) (lf 131948912050228) (lf 3959873587) (lf 3959873587)) (node (lf 136354475983000) (lf 8855473106447699329120) (lf 136354475983000) (lf 136354475983000)) (lf 3277083)) (node (node (lf 117657945956498) (lf 8855446047466539712540) (lf 117657945956498) (lf 117657945956498)) (node (lf 368669) (lf 7822257256844736544822) (lf 368669) (lf 368669)) (node (lf 1603336999258325028) (lf 7453367386077380771848) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3490135)) (node (node (lf 6375596059) (lf 1008918473160097832) (lf 6375596059) (lf 6375596059)) (node (lf 127008023044291) (lf 126450682888256) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826572574823) (lf 6494001593950499291158) (lf 69826572574823) (lf 69826572574823)) (lf 126450682724363))) (node (node (node (lf 4630683653) (lf 83567715975192) (lf 4630683653) (lf 4630683653)) (node (lf 128654404575394) (lf 9150539918246993887276) (lf 128654404575394) (lf 128654404575394)) (node (lf 14698602707) (lf 1080992560946430024) (lf 14698602707) (lf 14698602707)) (node (lf 2089209) (lf 999900284157935664) (lf 2089209) (lf 2089209))) (node (node (lf 3422724115) (lf 954848888546983964) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544503578646) (lf 1026932871938015284) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690034775) (lf 9372063007504822370404) (lf 53332690034775) (lf 53332690034775)) (lf 3326251)) (node (node (lf 10268893321) (lf 4295393320) (lf 10268893321) (lf 10268893321)) (node (lf 35738356162593) (lf 1026920777310076982) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143297191) (lf 7305577262904345001996) (lf 131407143297191) (lf 131407143297191)) (lf 3424613)) (node (node (lf 123156108116120) (lf 1144034160575987752) (lf 123156108116120) (lf 123156108116120)) (node (lf 12175328511995280900106) (lf 1080980466318344256) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040943847) (lf 882806692369694746) (lf 16040943847) (lf 16040943847)) (lf 112155286831115))) (node (node (node (lf 22541666164741) (lf 1035911484024553496) (lf 22541666164741) (lf 22541666164741)) (node (lf 96768634421388) (lf 9150638997438796218412) (lf 96768634421388) (lf 96768634421388)) (node (lf 14295802005) (lf 9372062994310682837068) (lf 14295802005) (lf 14295802005)) (node (lf 3514795) (lf 936859785516154954) (lf 3514795) (lf 3514795))) (node (node (lf 29139004497941) (lf 963856087936040988) (lf 29139004497941) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 1080981565829988404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 828744803935240200) (lf 1843297) (lf 1843297)) (lf 3522881)) (node (node (lf 85232590957989897410068490) (lf 1008906378532012072) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8338874188302428700867) (lf 9372062982216054931510) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8121016361) (lf 828753600296828940) (lf 8121016361) (lf 8121016361)) (lf 3408241)) (node (node (lf 15235113123) (lf 1144042956669141032) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 1144034160575987776) (lf 44535388921869) (lf 44535388921869)) (node (lf 811091) (lf 891813892027105312) (lf 811091) (lf 811091)) (lf 1080976068271767563))) (node (node (node (lf 352267) (lf 8412634115505134338072) (lf 352267) (lf 352267)) (node (lf 62125695672361) (lf 981886979388424244) (lf 62125695672361) (lf 62125695672361)) (node (lf 118211661586583) (lf 9372062999808240975958) (lf 118211661586583) (lf 118211661586583)) (lf 3244303)) (node (node (lf 954846693886673028) (lf 981870486714056732) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911211163) (lf 1053967664244621364) (lf 105015911211163) (lf 105015911211163)) (node (lf 6913040483) (lf 7674593206973476683784) (lf 6913040483) (lf 6913040483)) (lf 3391821)) (node (node (lf 1946329101) (lf 128649974513704) (lf 1946329101) (lf 1946329101)) (node (lf 125907840311429) (lf 1080966172667084858) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076604459) (lf 828750302298767380) (lf 61030076604459) (lf 61030076604459)) (lf 3416479)) (node (node (lf 56627600613411) (lf 1116987273641361452) (lf 56627600613411) (lf 56627600613411)) (node (lf 1712331) (lf 1144042956669141056) (lf 1712331) (lf 1712331)) (node (lf 8523800631) (lf 855785095276511268) (lf 8523800631) (lf 8523800631)) (lf 1080987063388209163)))) (node (node (node (node (lf 1335443) (lf 1008889885857480728) (lf 1335443) (lf 1335443)) (node (lf 3288670245) (lf 1080958476085624876) (lf 3288670245) (lf 3288670245)) (node (lf 15101206733) (lf 1026943867054456904) (lf 15101206733) (lf 15101206733)) (node (lf 69826438225983) (lf 1071957877524906022) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1140957193) (lf 8486529178191163850776) (lf 1140957193) (lf 1140957193)) (node (lf 12550856883) (lf 116553870278708) (lf 12550856883) (lf 12550856883)) (node (lf 52232909840411) (lf 9150639026026098540640) (lf 52232909840411) (lf 52232909840411)) (lf 3211553)) (node (node (lf 18143619768341) (lf 8855473069064303984668) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356211759) (lf 9150422830154240180278) (lf 35738356211759) (lf 35738356211759)) (node (lf 125909249589412) (lf 7674755336560062316552) (lf 125909249589412) (lf 125909249589412)) (lf 3473755)) (node (node (lf 1318945) (lf 1026937269984591912) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 139646433034304) (lf 4899528773) (lf 4899528773)) (node (lf 13503584177088541573222) (lf 882806692101259286) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 136347495333899))) (node (node (node (lf 13221568645) (lf 1053925882802372632) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 8412697176895033917484) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 1144046255204073544) (lf 14698569875) (lf 14698569875)) (node (lf 2040033) (lf 909831590682116158) (lf 2040033) (lf 2040033))) (node (node (lf 3422773267) (lf 1035913683047612444) (lf 3422773267) (lf 3422773267)) (node (lf 105015777091735) (lf 981901273039798324) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701855) (lf 9372063008604333998182) (lf 69825498701855) (lf 69825498701855)) (lf 3309873)) (node (node (lf 10805780629) (lf 119852807651368) (lf 10805780629) (lf 10805780629)) (node (lf 4765294659) (lf 9150539923744552026166) (lf 4765294659) (lf 4765294659)) (node (lf 1071983720075411622) (lf 8781316788803793485836) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359083)) (node (node (lf 1335331) (lf 1080987063388209192) (lf 1335331) (lf 1335331)) (node (lf 14698520779) (lf 1008923970718318656) (lf 14698520779) (lf 14698520779)) (node (lf 1974385) (lf 7674701303260138422298) (lf 1974385) (lf 1974385)) (lf 126450682822667))) (node (node (node (lf 79790579942186610048679940) (lf 1143997876692058136) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449485359) (lf 100060390408244) (lf 7449485359) (lf 7449485359)) (node (lf 12618104422856248672326) (lf 9150666041026793046100) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211529) (lf 1071978769453793374) (lf 3211529) (lf 3211529))) (node (node (lf 83417800140907063963435012) (lf 1035913683047710748) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651826838) (lf 1026940568519524404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457250336) (lf 6125039683181291503624) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3162439)) (node (node (lf 120409073868947) (lf 963872580610506792) (lf 120409073868947) (lf 120409073868947)) (node (lf 55530505183301) (lf 963872580610555962) (lf 55530505183301) (lf 55530505183301)) (node (lf 7584129065) (lf 855785093665898508) (lf 7584129065) (lf 7584129065)) (lf 3391859)) (node (node (lf 55528357437477) (lf 837764092583641132) (lf 55528357437477) (lf 55528357437477)) (node (lf 1495239061920104460) (lf 1080987063388209216) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023603) (lf 1071957877122252832) (lf 2023603) (lf 2023603)) (lf 1144030862041055243))) (node (node (node (lf 81000833945388945089052676) (lf 8486457120597125791768) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62125695639569) (lf 1080966172666970164) (lf 62125695639569) (lf 62125695639569)) (node (lf 16711868629) (lf 9150593986731289870426) (lf 16711868629) (lf 16711868629)) (lf 3195157)) (node (node (lf 47830836387863) (lf 1053928081825726492) (lf 47830836387863) (lf 47830836387863)) (node (lf 104466155389082) (lf 1053968763756265524) (lf 104466155389082) (lf 104466155389082)) (node (lf 15772459235) (lf 828759097586614280) (lf 15772459235) (lf 15772459235)) (lf 3211601)) (node (node (lf 88521223348365) (lf 112155286896680) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026932878448541828) (lf 9371900854828492554298) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1630361895557480490) (lf 855785094202769428) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3441023)) (node (node (lf 88859811120682653817520134) (lf 7822239236948668891180) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663175) (lf 1026932871938015304) (lf 1663175) (lf 1663175)) (node (lf 16712130791) (lf 999900283352629284) (lf 16712130791) (lf 16712130791)) (lf 1080992560946429963))))) (node (node (node (node (node (lf 548869) (lf 8043483061248158040088) (lf 548869) (lf 548869)) (node (lf 15436406946) (lf 837764092986343468) (lf 15436406946) (lf 15436406946)) (node (lf 1958111) (lf 1117009263874179144) (lf 1958111) (lf 1958111)) (node (lf 17114783927) (lf 7305703377987562766374) (lf 17114783927) (lf 17114783927))) (node (node (lf 112711552966797) (lf 8412679151501408124952) (lf 112711552966797) (lf 112711552966797)) (node (lf 16107577516) (lf 116553870213172) (lf 16107577516) (lf 16107577516)) (node (lf 16711950549) (lf 9372026973210245202010) (lf 16711950549) (lf 16711950549)) (lf 3227927)) (node (node (lf 84023517546408279848181766) (lf 1116978477548503068) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 483373) (lf 1117021358502264884) (lf 483373) (lf 483373)) (node (lf 15504007331) (lf 882806691161735176) (lf 15504007331) (lf 15504007331)) (lf 3375445)) (node (node (lf 87971467526284) (lf 125351037042728) (lf 87971467526284) (lf 87971467526284)) (node (lf 56630687883331) (lf 9372062984415078187066) (lf 56630687883331) (lf 56630687883331)) (node (lf 130857656139978) (lf 1071957876316946452) (lf 130857656139978) (lf 130857656139978)) (lf 85766202163211))) (node (node (node (lf 872488965) (lf 774702702281457688) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 1035922479140896812) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107603027) (lf 1080989262411497544) (lf 6107603027) (lf 6107603027)) (node (lf 17114783983) (lf 999900283755282474) (lf 17114783983) (lf 17114783983))) (node (node (lf 5435957257) (lf 9372026936926361485336) (lf 5435957257) (lf 5435957257)) (node (lf 837769598262853778) (lf 126450682888244) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 120410684874907) (lf 8855473108646722584676) (lf 120410684874907) (lf 120410684874907)) (lf 3211559)) (node (node (lf 84122774184073) (lf 1008900880973791272) (lf 84122774184073) (lf 84122774184073)) (node (lf 96114251522628260181950494) (lf 981884780365217846) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6912794663) (lf 6051198665889813790732) (lf 6912794663) (lf 6912794663)) (lf 3342687)) (node (node (lf 53330676293661) (lf 1035945568885194792) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436416069) (lf 1117004865827602496) (lf 5436416069) (lf 5436416069)) (node (lf 13503584176538450182190) (lf 1071957876451164182) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 1080963973643681803))) (node (node (node (lf 13221666949) (lf 819738699360550936) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292645) (lf 8412724198492798189612) (lf 97318390292645) (lf 97318390292645)) (node (lf 186922681647124) (lf 8486511192379956658252) (lf 186922681647124) (lf 186922681647124)) (node (lf 3195139) (lf 909834889216999492) (lf 3195139) (lf 3195139))) (node (node (lf 10403111059) (lf 8412490002516081475612) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 1080980466318344244) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101321435) (lf 828739306377019400) (lf 15101321435) (lf 15101321435)) (lf 3359031)) (node (node (lf 12416458905) (lf 131948911951912) (lf 12416458905) (lf 12416458905)) (node (lf 14161584323) (lf 8855446061760190873654) (lf 14161584323) (lf 14161584323)) (node (lf 8121016421) (lf 7231817308207136849932) (lf 8121016421) (lf 8121016421)) (lf 3539307)) (node (node (lf 11476967587) (lf 1080989262411497512) (lf 11476967587) (lf 11476967587)) (node (lf 14698504387) (lf 1117010363385823296) (lf 14698504387) (lf 14698504387)) (node (lf 1657386792661942320) (lf 828752502127362080) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 112155286896651))) (node (node (node (lf 10201669764) (lf 1026904284635660312) (lf 10201669764) (lf 10201669764)) (node (lf 7449468967) (lf 1026920777309929524) (lf 7449468967) (lf 7449468967)) (node (lf 14967038151) (lf 8412724221582542372950) (lf 14967038151) (lf 14967038151)) (node (lf 3178765) (lf 8781587036667273412678) (lf 3178765) (lf 3178765))) (node (node (lf 86321931657349) (lf 819740898383806492) (lf 86321931657349) (lf 86321931657349)) (node (lf 136351858475160) (lf 1144034160575987764) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101321377) (lf 8191075019440519381000) (lf 15101321377) (lf 15101321377)) (lf 3342663)) (node (node (lf 1286173) (lf 4832362536) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 1080966172667019322) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121098281) (lf 7453340366678639755276) (lf 8121098281) (lf 8121098281)) (lf 3408249)) (node (node (lf 94569074278532) (lf 963864884029063212) (lf 94569074278532) (lf 94569074278532)) (node (lf 112713566560397) (lf 1117018059967332416) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 8781541979780278698016) (lf 2023543) (lf 2023543)) (lf 1144031961552699403)))) (node (node (node (node (lf 286739) (lf 9150287705672744402968) (lf 286739) (lf 286739)) (node (lf 26940786663461) (lf 954857684640202796) (lf 26940786663461) (lf 26940786663461)) (node (lf 62127843418185) (lf 1080981565829988424) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372063017957162926262) (lf 8781442903887011250214) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 139275) (lf 9150566928849641881624) (lf 139275) (lf 139275)) (node (lf 1466419) (lf 125351036977204) (lf 1466419) (lf 1466419)) (node (lf 136354475983060) (lf 9150612004428334268512) (lf 136354475983060) (lf 136354475983060)) (lf 3162395)) (node (node (lf 118209782161559) (lf 8855419025868775440412) (lf 118209782161559) (lf 118209782161559)) (node (lf 532509) (lf 1144050653250650164) (lf 532509) (lf 532509)) (node (lf 1876069) (lf 999900281473581064) (lf 1876069) (lf 1876069)) (lf 3490133)) (node (node (lf 6375612447) (lf 136347495497768) (lf 6375612447) (lf 6375612447)) (node (lf 12027736550504384708614) (lf 119852807815232) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1957999) (lf 8191048005539336503318) (lf 1957999) (lf 1957999)) (lf 102258474123275))) (node (node (node (lf 1409392645) (lf 9371720692151699734552) (lf 1409392645) (lf 1409392645)) (node (lf 129205167038635) (lf 9150503889449974857772) (lf 129205167038635) (lf 129205167038635)) (node (lf 14698586323) (lf 1080990361923141704) (lf 14698586323) (lf 14698586323)) (node (lf 140204310388959) (lf 882806693846089776) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1204243) (lf 837755296490520604) (lf 1204243) (lf 1204243)) (node (lf 1387137825643986964) (lf 139646433034292) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 120410617757850) (lf 9371999957110039068772) (lf 120410617757850) (lf 120410617757850)) (lf 3326247)) (node (node (lf 101715631349911) (lf 1116987273641295912) (lf 101715631349911) (lf 101715631349911)) (node (lf 17047216314) (lf 1080963973643763766) (lf 17047216314) (lf 17047216314)) (node (lf 131407143526567) (lf 828743704692031500) (lf 131407143526567) (lf 131407143526567)) (lf 3490145)) (node (node (lf 87046201075363972919787536) (lf 1026940568519524392) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1663051) (lf 1026937269984591936) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 828753601236353050) (lf 16175194343) (lf 16175194343)) (lf 1026922976333217803))) (node (node (node (lf 319495) (lf 963853888912883736) (lf 319495) (lf 319495)) (node (lf 96768634470564) (lf 8855464070661142249516) (lf 96768634470564) (lf 96768634470564)) (node (lf 14295916741) (lf 8855473095452583051340) (lf 14295916741) (lf 14295916741)) (node (lf 3318163) (lf 936857586492899398) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 85766739230748) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322663) (lf 1008923970718318644) (lf 135802505322663) (lf 135802505322663)) (node (lf 17114587355) (lf 828743704423596040) (lf 17114587355) (lf 17114587355)) (lf 3277119)) (node (node (lf 85231410240267290920763402) (lf 100059853537320) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235342531) (lf 8855473083357955145782) (lf 15235342531) (lf 15235342531)) (node (lf 7584145481) (lf 8191048000041778364428) (lf 7584145481) (lf 7584145481)) (lf 3309935)) (node (node (lf 12013854883) (lf 1117019159478976552) (lf 12013854883) (lf 12013854883)) (node (lf 1053962173263995074) (lf 1053962166686400576) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 132507124760752) (lf 828759099197227040) (lf 132507124760752) (lf 132507124760752)) (lf 981896874993221643))) (node (node (node (lf 1245321) (lf 7822338305145354944536) (lf 1245321) (lf 1245321)) (node (lf 62126769446959) (lf 1144014369366392884) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430036119) (lf 9371972927815693402198) (lf 14430036119) (lf 14430036119)) (lf 3326221)) (node (node (lf 702645114753925252) (lf 918820090991345692) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 34638576050203) (lf 1080987063388209204) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843361) (lf 828753600028393480) (lf 1843361) (lf 1843361)) (lf 3260747)) (node (node (lf 1946378261) (lf 123151745286184) (lf 1946378261) (lf 1946378261)) (node (lf 125908377182403) (lf 963872580610621498) (lf 125908377182403) (lf 125908377182403)) (node (lf 13282196226605658472488) (lf 8781559983183671934988) (lf 13282196226605658472488) (lf 13282196226605658472488)) (lf 3539321)) (node (node (lf 1026915284114751620) (lf 1035922479140732972) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114362968260748) (lf 1117019159478976576) (lf 114362968260748) (lf 114362968260748)) (node (lf 8121147447) (lf 8781397866791225835556) (lf 8121147447) (lf 8121147447)) (lf 1080983764853276683)))) (node (node (node (node (lf 1204357) (lf 83567179005976) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 1026915279751872556) (lf 3288670247) (lf 3288670247)) (node (lf 12396716465226405969936) (lf 1080983764853276744) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16712130745) (lf 909828290939273254) (lf 16712130745) (lf 16712130745))) (node (node (lf 385031) (lf 8855446045267516456984) (lf 385031) (lf 385031)) (node (lf 3691405347) (lf 136347495432244) (lf 3691405347) (lf 3691405347)) (node (lf 136354475966616) (lf 9150621011627589025888) (lf 136354475966616) (lf 136354475966616)) (lf 3293467)) (node (node (lf 117659959230615) (lf 9150593952646429409308) (lf 117659959230615) (lf 117659959230615)) (node (lf 1564735) (lf 8043618185729653817398) (lf 1564735) (lf 1564735)) (node (lf 125909316706469) (lf 7674728314962298044424) (lf 125909316706469) (lf 125909316706469)) (lf 3359067)) (node (node (lf 4228112407) (lf 1026932871938015272) (lf 4228112407) (lf 4228112407)) (node (lf 15503909063) (lf 128649974579264) (lf 15503909063) (lf 15503909063)) (node (lf 62129856897071) (lf 828753600967917590) (lf 62129856897071) (lf 62129856897071)) (lf 128649974415367))) (node (node (node (lf 9463472261) (lf 963853888912785432) (lf 9463472261) (lf 9463472261)) (node (lf 128655344107691) (lf 8043744281021662281772) (lf 128655344107691) (lf 128655344107691)) (node (lf 14430134467) (lf 1117021358502264904) (lf 14430134467) (lf 14430134467)) (node (lf 2089201) (lf 1071957878195994672) (lf 2089201) (lf 2089201))) (node (node (lf 5570207763) (lf 963856087935942684) (lf 5570207763) (lf 5570207763)) (node (lf 11437512780695877238806) (lf 1080976068271767604) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701915) (lf 9150639029324633423974) (lf 69825498701915) (lf 69825498701915)) (lf 3178801)) (node (node (lf 12416393367) (lf 4832264232) (lf 12416393367) (lf 12416393367)) (node (lf 4362477601) (lf 8265060179407863906358) (lf 4362477601) (lf 4362477601)) (node (lf 135805189808295) (lf 7453151215494289850380) (lf 135805189808295) (lf 135805189808295)) (lf 3457381)) (node (node (lf 15033704604) (lf 1026943867054456872) (lf 15033704604) (lf 15033704604)) (node (lf 12175328519691929477130) (lf 1117009263874179136) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 17114718443) (lf 936849887898239002) (lf 17114718443) (lf 17114718443)) (lf 119852807749643))) (node (node (node (lf 40133852209157) (lf 1053925882802470936) (lf 40133852209157) (lf 40133852209157)) (node (lf 3288719403) (lf 9372026947921477763116) (lf 3288719403) (lf 3288719403)) (node (lf 117112082825364) (lf 9150548947436481200212) (lf 117112082825364) (lf 117112082825364)) (node (lf 3547567) (lf 999910180299456586) (lf 3547567) (lf 3547567))) (node (node (lf 46731190542357) (lf 981870486713958428) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 1117010363385823284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332689952801) (lf 828747002958528520) (lf 53332689952801) (lf 53332689952801)) (lf 3547567)) (node (node (lf 102814874558611) (lf 1035927976698888232) (lf 102814874558611) (lf 102814874558611)) (node (lf 1613893) (lf 102259413745722) (lf 1613893) (lf 1613893)) (node (lf 6912811049) (lf 7453232280287582666764) (lf 6912811049) (lf 6912811049)) (lf 3441009)) (node (node (lf 8338730055520019054755) (lf 1117024657037197352) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336231399437) (lf 1026943867054456896) (lf 42336231399437) (lf 42336231399437)) (node (lf 1666396739890462770) (lf 909828290536620064) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1144026463994478603))) (node (node (node (lf 614411) (lf 8855355973274968883224) (lf 614411) (lf 614411)) (node (lf 62126769446957) (lf 1008908577555300404) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976533143) (lf 8412724223781565628506) (lf 122609976533143) (lf 122609976533143)) (lf 3260687)) (node (node (lf 954848892909928580) (lf 1008892084880932892) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 102816351084699) (lf 1080989262411497524) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181475939) (lf 8191102041038283653128) (lf 7181475939) (lf 7181475939)) (lf 3457357)) (node (node (lf 88521223397525) (lf 131948912050216) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377182341) (lf 1116994970222919738) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545429098570) (lf 828752501322055700) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3359103)) (node (node (lf 56628540153895) (lf 1144008871808237612) (lf 56628540153895) (lf 56628540153895)) (node (lf 1712327) (lf 1117024657037197376) (lf 1712327) (lf 1712327)) (node (lf 7986798679) (lf 882806693040783396) (lf 7986798679) (lf 7986798679)) (lf 1144037459110920203)))) (node (node (node (node (lf 1597587) (lf 1026904284635398168) (lf 1597587) (lf 1597587)) (node (lf 2751766537) (lf 1116987273641459756) (lf 2751766537) (lf 2751766537)) (node (lf 16174948557) (lf 1035951066443415624) (lf 16174948557) (lf 16174948557)) (node (lf 1720444884563640414) (lf 8191246172719034187814) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2214731789) (lf 8855464059666025971736) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 117653516124212) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275530) (lf 9371999954911015813216) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244321)) (node (node (lf 13745439023113) (lf 94561490010152) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823350956087) (lf 100060390490166) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369535652) (lf 8191291192222633558024) (lf 15369535652) (lf 15369535652)) (lf 3490139)) (node (node (lf 53328528793625) (lf 1035944469373550632) (lf 53328528793625) (lf 53328528793625)) (node (lf 40136939708425) (lf 1008918473160097856) (lf 40136939708425) (lf 40136939708425)) (node (lf 110621361578709332567834670) (lf 891813891356016662) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 139646432870411))) (node (node (node (lf 10000375941) (lf 1080947480969248792) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 8486484153190006341676) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043744303020015894674) (lf 1144050653250650184) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1974497) (lf 936853188446388286) (lf 1974497) (lf 1974497))) (node (node (lf 10134659219) (lf 1116978477548240924) (lf 10134659219) (lf 10134659219)) (node (lf 135802505339063) (lf 1008922871206674484) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825364451415) (lf 9150666053121420951658) (lf 69825364451415) (lf 69825364451415)) (lf 3326257)) (node (node (lf 10268876937) (lf 123151745187880) (lf 10268876937) (lf 10268876937)) (node (lf 5033730115) (lf 9371900852629469298742) (lf 5033730115) (lf 5033730115)) (node (lf 1108012517094375590) (lf 5682272791614206427148) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391851)) (node (node (lf 2617548835) (lf 1117015860944044072) (lf 2617548835) (lf 2617548835)) (node (lf 15772262603) (lf 1026938369496236096) (lf 15772262603) (lf 15772262603)) (node (lf 7584211025) (lf 8191210137324945391642) (lf 7584211025) (lf 7584211025)) (lf 128649974513675))) (node (node (node (lf 79791760533807327459983364) (lf 918817891968155672) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154468903) (lf 954863182198259764) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856248672278) (lf 9372062998708729348180) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227913) (lf 7674737355146901635140) (lf 3227913) (lf 3227913))) (node (node (lf 83418980732527781374738436) (lf 1053928081825628188) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 1035947767908483124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457250336) (lf 828750301493461000) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3211591)) (node (node (lf 102265051635858) (lf 1026922976333217832) (lf 102265051635858) (lf 102265051635858)) (node (lf 55531042054213) (lf 981886979388473402) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121000009) (lf 882806691430170636) (lf 8121000009) (lf 8121000009)) (lf 3424627)) (node (node (lf 55528894308389) (lf 94562295382060) (lf 55528894308389) (lf 55528894308389)) (node (lf 1495237412451287052) (lf 1117015860944044096) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859795) (lf 7305793446681575456800) (lf 1859795) (lf 1859795)) (lf 1008923970718318603))) (node (node (node (lf 81000834017446539126980612) (lf 8855392002071987912728) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91882494582086001678942224) (lf 1116994970222805044) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430150809) (lf 9371954915616207143002) (lf 14430150809) (lf 14430150809)) (lf 3227925)) (node (node (lf 47832447000599) (lf 1080949679992602652) (lf 47832447000599) (lf 47832447000599)) (node (lf 102816283967642) (lf 1080990361923141684) (lf 102816283967642) (lf 102816283967642)) (node (lf 15369789635) (lf 7305703361494888349704) (lf 15369789635) (lf 15369789635)) (lf 3244369)) (node (node (lf 720662262378037388) (lf 116553870278696) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1026937276495052932) (lf 9371909862027747311674) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13355938164155175485482) (lf 882806691967041556) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3473791)) (node (node (lf 88859811120685952419553286) (lf 8043600165833586163756) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1827019) (lf 1117004865827602504) (lf 1827019) (lf 1827019)) (node (lf 16712130775) (lf 1071957877390688292) (lf 16712130775) (lf 16712130775)) (lf 1144046255204073483))))))
set_option maxRecDepth 524288 in
private def p29577 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8020fdc04f03f504260268108820b01340824107809a041a081c04d02050ece03b83b2876f01dc1db407d80e201f23a4c41107b508a603a8228877301dc1dc47438ed61d7a389c76b0e251cd63b587348deb1dd437a46498ec6192233fc7630cfd1cc63b88f508c871dc432146e98ee21d2236bc7710dd11b5636b86d48e5f1cc4397471f8e621c7a38ac7310e291c3e398870e8df31cc437c473d8eb21d0a37bc7590ded1cde3ac87368c9b1de432647278ef21cf2368c6d10ea11c9636887268e0b1b44382429b8e4a0a6a39dc7250e9d1c8e392873a8db31d3439146a18e9a1a82323c7730c8d1b063b986d88baf1d842eb464d8eb6175a14dc6c10535005632680148c93192400a46478c8e0052321c64300293cfe051804b1e7d3b860278ee09deb02e40268ef49f0700dc0334f81807a3a22790c0371e413cfe79f805c9eff04943554f7d8a12008a367c12d02250c9e25f86cf064d1b3678186cc9ef710d42574da19c2e0acc6d04f79897628da378c6d10de1049e01c81268d1f1dc43474f7781620474081467782160342034c03d00d1050e2018542813719dc04d403b8076050a7bac48300d13cde0278f369ee71a9403f4687825a045400b8f20824f049c03346818e9a1a0233ac04b0136012c33a87630d0e3d640814f718dba196a328c04b00ee19447b24f6f8d221b7a7adc3411eb507fe0ff809a9dc3097c77046eb8ee61baa338c04b013619c43b8865b00c200140f84f0181363c040824f6d859a0cca7b5c3a908293da6013807e9ea702947a94f6580960d047b24f6780963d961d1838a9ec702942938f529ec3026c33a865f00c119ee33d809a9ebf115409584969ebb012c09081049eb715d41dc4f59856208127abc4d71d053d5632f86fe9ea708841d2864b8096192a7a8c671013507c60f881fa8d9f1b3c04d475d8eea1d742eb494d863625327a7c04b042200ac02e4f4d8cbe1aea345c1210146085412c868a9e13012c01683ab00bd3bfe19a82829ddf135c20d46ad8b7a0a2a345c04b0d161c9435681f9001e0014777468b8096198c3458f0883ff3bfc0ff46cf8cee1d343674f378172064403a82ef0566053c79b8f4b9e061a4a359c7250d653d2623581148db71d8c36d4f4783da3d160e382508dcf1b4437346a58d4a026a7a1c04104963d060e381e68ce719cc04d4e838136106c74186709e7f3c5c0d54ef7838a3bda79ec13b05d53cee025809d00f6017c79cc65f0cd53cde05c8102844b0bbc1124b7f95b20c145bf4f35885212d42504f33896a3242798c42708893cbe03a82249e5b0c0c53d4f2b8e0a1b443374f29849a0a12786c24d1e19193e32787049d9f109c76746558caa1c3a793c77b0e331dd438c4f2589b63a7430947698ed61da233cc67901351c263ba87089e4717cc25d86228eef1de43bb8ec69e4304b40334f1f838a079a78ec2bd02253c6e1858a209e3300ec03646a98ec61aa278bc69f0cbf1d8c32f4f15809a026c78081088d7313b40dc46b18d621ae413f4139807204e2334c7730cd13c4e76e827e9e1b010404446a780ea013c0e18f0d044e1a9c788c7730d613bfe77f86a89df7013c78646a58ce21dc433346518dce193e04d86510cf5191635286ad0c8a193c32d86e51df51b8633a809a8c97026c33886750c8a192c32d86e11df73bec0304f0f8ec61b82786c1c303f53c2e1a0845b071d3c2602e800302053c1e01d806a8d731dcc35c4f059e02026a77ecefd01353c0e3b186869e031a1c77fc7630ce93bf633b8e8d02051af632786bc9df7001c1c546838ee21a0a77cc11b00cd3b6e02e809b1db6196a77bc2bb04091a563a686949dd73bac3524ef58322040a779c7710d491a463b986909de3071c11d46dd8ee21b7234dc69b03591aae05f81128d131a243a686aa9ddf040c02e8eed8d063bae3b8865a9dd31a7433ec7730cf93b9e32786ac9dcb0ff423c4ee38ef61cfe3ba873e83e31ab404d864f0cf107a60f4801903e13b860e181f89dbf031c0b24edd81361adc76dc7710ce13b660e282049daf07141034ed580363b4e01081e69da300f403546cb88160faa32bc6570d95073e0e781d10bc93b3e2238ecd8e1e184c32ac6550ed9196632c87769d97068c26d4ec9821e0b6a763c5e90c451b0e3ba86c28cb319643b286129d8b104c26c4ec38bee0e1422e4ec18bd2184a75fce8b00453af638584469d7717d431146c78ef21b1a75cc4d90e121dd43954eb7833a03a40c04eb5942e3ace18589ec9d63109c2234e678b2a0e14733475f8ebe175a385c76b0e153abe38387178ef21c5a364c7170ef21d92329c6530d920ad2756c5d70e361dac3af47118ef21c42755c2fb05fa0a8c11a46c58ed61b12754c01d003e1432753c1d504693a962fd8ea381fe117a750c37107d53a7e3bb87790ea53a763b4876b0e593a6e21284449d33005c00f837a9d2f07240e382fe9d2b0bfc0e382349d27049405f80ee9d2309fc35287710d6d04e609c80689d1f1b8c746c74d0d113a2e0e481cb0bc9137625b84dc8287050c0334e89828a01a2743c13d092d1c863b887209d0b049405f80f09d071dc437d4e818762129273fc0c5019e060273ec6211cf71d9473cc7790eed39de2f686129ceb033c0b04e738bde184a738c4310866008a737c1cd041939b625a8429093d312620784131891) (ReplayFast.packedGroup 6 0x19e286cc437216b0d4c2f246b5803203ba092c12502291a9e12f820088eb073411a427d819611d408c40f982f603e213cc197021109ce1de8fcc844f01dc2ba81c3044e07c40fd86a70d5e09e436885a0844f09cc11386b51e221b44339827d0b4109ce13a8273216a168286bc30b14f943560c1818701820592869c73d0e394346216860d0bc9433625b90cd0baa174c867c5771dc6187a866c4b720be431a221c5d508861452865c3c507e11ce637c8738a087146c28c8049208543261df83eea18f12dc24f50c58b2213e42bb50c3810e0942860ccef1c260e7c70a50bf9c02385c2ba8e1ca17b366470182b31c5942ee20883b11ca942e62eb870f088935ce6ba8d7302d634ba85bc5a5216b1cec33c50b3876215da858c3b1093d42be1d8857ca15b10bc2574657804e017215ac5ef0569194e329877c856b0ad430986570edd42ae3b68e72a15312dc25050a78e861df2852c1cd040d428e021808c932726744c9835d12fd42860e981d50bc9427e151909d8bca075417f509b80ea095c33c50998a560e3284bc0770e614256132819b0dc1424e124808c82bf0bd40af50918be21882847c247038e08ca846c54d0aa6151c61347778eee1d92845c4270941422621a9012a10f13dc28a508580923e6a83fd07f05d1420e38587409fa33f441c450819e4e128283fc63d03713f761d18fdd07191ac62ba86b0a0fb009c1ea807ca0f712741d95079808a03d20a7c1910172053a83bcf3900f541d606681649e0301347804f4b8322053c7a58104a0e7012401150718a0a182c2f2506f8a460e2a836c207003201aa835c5c3050541a606381189e0b062c7828106a0cf0bd4195506585ea08ca831c57920c30c5c11182f8a0bf1c7c3c0871d0e7a164c2bb85d10c3d417619782f31f49416e23d837aa0b30a7417c5057810e061a829d05320ab41544a4855d15f141562b385591281414e58589470ac22bda540cb6b06162a02828c425088d41262129048a09f12ec791904d89b6412e3978780a0933c8c22390478e161df207cc0c102bd03ce07c801701e5405e2c986208703405c1ef437986f2006c1c0504580860f9c821c34506f5410637b83dea07f12dc26d503d884a1c24222503b885e115a801c087200540e60ad8184a06f163c30f50358dea1caa819c10f2063183423c502f8c1a0b62816d017203d40ae385844ca0531c2c22250278e7a15f2812c5df0a361464024834706f5408e1b8851ca04308bc17f501f8b2615ea80ec4fd0b0d406e18b82faa0330f1425450178e4e1bca80ac72b09b1404e0ad84aaa0231404011500f896e128a75ecebd0e3540363b38612a01703b422b50098a02401e27f8022a00b111c22280d306ae400e0c383f3033a102c2705001885e12a27ffc7691ce51ef611785888f2b1ef418587949ffb05040c04ffb89fa146a7fcc22f05f13fde37b871c9feb01dc03883dc9fe701dc03a8fe89fe31da43a043dd88220f727f7cf351fdb1c6c7f5c7690c253fa627b857c9fcf109c2524fe58c0a18ca6dfc04f0dca3c3c77386e1001607ea6d4c01703cd1a760d5869d00f5363e021808a9b1b36340c88da89b1b363c6c681991b7d363e0cb81930336363a6d4c195032636a27f1c6690dbd3f861a083a51fbf0e2c7eecf7100c13f6e026845b1e163a3c0844751805e013404f8fd70ea23f6634186669faf05c403d432584b60cd41924fd58a06161a7e9c02d073e0e2c7e8cf7100bd35a66b7852b1ad13f3e01b808a8d9f031c3674fcd89963f2e21a84a89f93031c0af4fc78b7e148c2d04fc588ca12a20f7c5e51d16008c27f81ee9f870cd40c68f3e80ff028401883d900fd058e0af8163019e12a2358c23f03821ac27ddc17d1f753f06013816b00f93efe2858f7c9f7b0d3c1a685e49dd70e9429380631dd607ea770c2b301623b8434481029b43368471e4fbb89e206ea7dccf5106f53ede2e6828a9f6b1d0c38d849e9f67109c24f4fb1862203727d7c02707520f6402f8fad9e7201f27d5c4fd0a313d8e12f81c300ea013c7b14fa98c7e0a2a7d3c2630dc13e961978fa386620a7417f4fa1867a0e227cfc0bf02313e76024837a8d3b19a434e4f9b9ea20dfa7ccc4fd0b193e5e78b81ac9f2b0f6403e4f939d1607b27c8c34306f53e3e010837c9d23096429285c11d2207ea7c6c45b02111a6e398869a9f173a5c0f34f638cf23b9c3598f629f130af41954f8788d6045a7b1c1f91ec608a27c2c65f00c13dde19e838a8d63095c35882269ee7079c0e5858c9ed718ac19746318c620cc27b4c7150bad3d8e1588f5d85da0caa7adc3e901193d4e1a1837e9ddb3bb402e4f5186920d1c2f24f3b8c560cc277fc03900cd1de639784d88eeb0b7408a4773884e0d6c22242dd8c1a0b5a16ac2d50bba0b723b8c0711ee507c602781f083ff013c0ff476b80ee3d4a3b1c2591ec519160288644844b01d41124761814e3daa3afc25b1dfd1d6e03b8f5a8eb301c479d475183163dda3a7c18b1eb91a2e0c5868a8e9b01c47b446a784be1a9a030c04b00c10176025805c80c7012c031405f8096017a032c04b00c9053e039814e83f3013c0fc407f80e201fa113c075044d0546039815082ab01cc0aa438b80a20e2a03dc07100f50ed603b83b4871301441c4438f80a20e3a1c6c0510719054e039815283fb013c0fe4201809e)) (q (ReplayFast.packedGroup 6 0x173c1fe81b71bca17528d0c479021a125a673c42719ce3f9a6f2c24907e6091c31d91a10a36177c2ec8de4a3f32a5c8fbc9350ad62a0a8d0c01706fd3abe5708aed1612109c8638ce79d5e11122eac24907e60d5c31d822b07fa088c1d7802302c20dd4023803d19ce23f48d088f1062e0c2c8d885d506261dec47a8901120612dc76351a1845643ac17288f1061646c48d0831312023ffe2b088b099cf18ec11188f119ce465c7ff8331091e125c306810f08f2108c2ef84450a721c3439e91bd061e475c46e4fff8456088c17d90eb0bc60a3c2ee848f08f203ec7ff4de59bca45161989031091d379615282fb018e4512673cae111be2a4c5768b09155212dc0d38de519cd40c621c8111206147d606d80d9100947b618591ed23e213dc2be83130e8a23d447991f38e3e39b28f8c31311f147be2e683f2a3d739e48c64fffa3d613dc2be830f0e82238c7ff88c8a34323e406d91a0a3d72bec57c8a67063e0ad25f5c30b23d525d65f98beb0aaa25d28f6c31311ed47ae189890123d323b42af88f8a3cf1c5c39451e591b6478e2af88cea3c3006c0f65027a04e2a1a8efc7171fcd409e5458a8f1fce13dc813871ca3bb256c2aa8b64a3b70c2c5b451d9866204ec16d47778eee184a8ebc4f90b3215fa61ac1c70a3930b66168c34a3ab0c4c18588f91202156447f51d380920fca8e8c5e9239f196479151cd91c20c3c54a51cba03e164c8e4c73d238f1dfc31051c5951e2a5c8e1c5591529470673d8e72a37f2a344668a89209205cc82751bd91ca0c3c54c51bb86ea46e60f2851ca36f35f46c3861d1b0946d61ba83f2a36746bc8d8c313061623da8d7c8d9061e2a32782c04d1e0946b62f4859909f23fc42bf51ab95ea2aa48d4c55f160d469e30a85e4a34b233c1878a82a347175480648e98aca458a2eac7090e7e11142ea857c919723a446548538346214a8d0cd831aea135c6c2519f951e467618788daa33707b412a48f1a3360c4c18588f0a337234c1878a86a333237c1878a92a32f2a0c547855f152d464e0e6823aa05340a43a048e986160c4c18288e891fb0c2c18988fc9197464c1878303119529be7398a6e92670c0c49951958ac224d28c9c8cd061229c28c8ca83060629ca7cbc0a31f2d3bae10c8eeaa1e7029c879506b815a41aa84ac04f21293f760538fdc9fb706647ed4ee1832e3b82748c2171d2119460538650a19b164c86650dd832a43727cac0a11f293d2e05c8f4a9faf00bc7eb4faf81423eba112c26104493bbe0558eee8ebf02a43af4f0b80a23c2a3acc0270eb1463e0a2806ea26700bc89950e7818e439a8c6c31f1d751d3604e874c9d4f00dc03545818b023a9a8c5d185011946261a28456a30f04c40da5185803208d28c1c52b0c8946060ad84aca2ff056c8bec4ab0bc60bfa8bdc41109b145e618583050f511e3618583110f191f8e03b87e31cda1fb28bbc15b22a545d614e82d6a2e7007400b81ec841307141044ff19fe2184a0fecfdf03f945c62f0853ea2df178c16d4fc3824600a47e146459fbe1912353c1c30d4d45b602280f6a2d70d84843515d8ab645728b4c55b0a9e15946545167985a30cc2c88c38985b16542c98c2ca2cb182c27d8538a2c7458c2a685671311458e4c785511861458617f82471d29457e8ae8c290ace261a8aec5690aca27224bec36106be25f28adc5450ab61564618508d9852423461248c7804e231a8acc1351f05455e0df826503f145561168252a2a710bc255477181421dc28a8c5e51ea2453e2838022a0ef0cfc1e983b2918f027483b805c9043033c2538164833f26e40cf8820915322a48a788c303be231a8a7c1db03ba236a454c8a9117607844554fa99f5206e2741c25b015a1714741514d8492010c04450e58a5643928a5c1790115452632c861e9bd306fc6f451478c320baa8a2c479091d450e0f3851ca28300bc0b8869d813e1a7289fc249050d44f672e8e570aea389a89dc19908b6041289cc199020544de186827e9cbf0eac72f5135861606aa899c171013e01f2898c60d05bd44be33f8692a25b1464895c5df08ad44a61b891269a3710b422b4d179a2e344c1d38d1a9a2f0e8468b468b85661a2a7cbc1211f2e017272fc3ad1cbd449e27d85188c9f193c20c46558caa1112892c0a5042a09643988f010cb6000c02e5123838607c277dc25f1df543c615883309bd3083c8784de59bd20e8c6f250fda1fa1d9a890c4fb0a35345e1ce8d168a8313ec28e453d8a82176429e511f9b3a04846e9511d873e392288dc3ad1a11446632a8e9aa22f17a430f5115878a161a889c08707e544460a08455092d443e0a381b8a21b0c6c763510b86820eca884d1051a113f7e00980051fbd441e016805f06ce1b0432e510587460ea472251039fc601f27e9c33d1fa544063608364a1ff047466a4d71a1fe04840918d70a1ff35d408f8d908d13080434481089c4339a470f85231c4139a629385251cd11de630f87790f0143f6384844ca1f708641108dc8a1f308541088df2a1ef13ec29f50f5842237e2879c6610dc60e8c1c4800700bd0c960c68324a1e309640f846458c8a07ea877c5df0bc6075a876c0cd01860602875c23b21d30a7417d50e788de04d408a50e584ce07ea7c2cf850dfd438e09881b8a1c316d42818538a1bf073c10250dd893a055286dc04d0332) (ReplayFast.packedGroup 6 0x48bc1d78f7f17b618f45d44bdb86162f6a7bfc42720062fd61858bf4995f18d45d4c30b17e527561de816f0af608ac1fe8223075e48d431b89d5195e48b491f924317522ebe1858bae9753021c11184f70afa0c2c3a2873d0e3e1dfc5d4863f17592ea625b90c7201e39b488b8ec7084605345d48599062e06140c18bb121d618247bf8478a48717a404383af2477109c91d4ecf81b23b3a91fd23f06162ee291fc3af249248f6185857d09ee2fa2916c63b244e48b491cc30b176d48b61d792491fd218ec1d792290c7e323a914c4272005489e1858bfa995f08ac91a8caf240617a411183af06162f2c27b920d9fe215f2901c30b17a932be31d8c9d86162f4a4eac3bd02de18dc115857b14be48bc91a863f084e021c1d78c9d247a32bc2b089d4993b109c31d83af193a3304801c4b7218e1c6c38c870b0e56136c223819d01a6415a52fc57b121f0c2c5e7457b84560ff411183af121e48d480184010af6379c901920d158e2b2c564901f0b261cf4543877f248a297c2a69165158548361d79249241a48fc80f8565155d4836585901f161d480e5728ae315ce407c2c9873d0efe2a2c9228a630a9a459456f4de7960a1b24583457ba46a10041fe83af246618f46f3922d241a49242bd857d240613e4581520d8c7a48d404383af15c62b9c5458adb244e407c2c991130e7e102c906875504f6171a801c22b121e021c31c9230990b0d4c28c490f84460ebc4879003247232149219247249248a2923c57d09ee2bec80f8af6990b0ebc31e8de7248e49242be84f715d2321457b5249884e021c1d787410e8a1c2c38f8fe7029a0614069844b06ae4892923cadd15c62b9c56d855d241949162fa831f0c4148e657a9005960a15744a25003921e088c1d786352006100447e92430c724014914cac1158e15645645005810e48e4213900514ce48a4574500589ee15f43a087450e161cbc802855915dd48e6213808724722be2921cadd15ca15645715003921e18d457a8b050ab22c1a487c22b04460ebc31d8637121e400c5608abd15962b2427b857d150e1d1439e871f0efe490c31f8abea48712dc8078ec7231a053418b90eb14bd400e31f8087075e490c21390031d5e2ba491cc4f70afa1d043a2870b0e3e48e2801cafb15e613dc2be87410e8a1c2c80152438c762b7457292418ac224f2487cae1121e2b1291fc427010e2c3491ec5e92477184c3b387090e3248e62238fe701a605340c25235810e18fc918d227244948a68cc8e7291fb0ca447e522786da0dd40118157030a060c07081b8a44b0fd488951998ece1db438490038e5e4012757c42723fe1c6c38c870b0e5640126f5d1ff096e247638f87810c3d243e1d7863f16122bb475791ff1bd60d5c38c80d30e56400a0b7c16f119523f630386328bab07540e3851a82df0ef411183af0baa243c48e816f11fa23c26f3cabd1bce2b1247ed02b242a466447e920f203e17a47f852098bd2475e7f691fea33346648de901f0e821c2c90b842723ae488427d9208a44323741878a90a42f487c46b5215a402420a8ebc5f10b32475c90a91c78e7a0c5c8e35215884e13e42f891d70e821d143a1871f051e48d47f35209888a0d5c28c50c585b23d2e06381609d5b0c7c53446c98aca2aa20b7c3af0c72486c0b78313061646c4478890111ea109c20086c90c663f942f386070c0623cc47388fb1cda0a4427c8eac8d93109c17683170652239c14885ef056a184c3b387090e32111c7f38e6d1e9505be90d908311e218e411583fd04460ebc8e6816f11ae236486286050c0e23544648e6d0d9239ca862c3fd04460ebc20086330652232473987670e7e43142be920911b905be1878a8b02de43142bd857d1522163c904c4f3241105be21387410e8a1c2c38f816ea413180c2a18633065208127a5c0d91e95247648785d5077a2472900c31323ab0c2c480508391c60c3c54b502ba42a4732813c33105f53af6189890a9bd747fc2138ebc9bcf489c5654c8595ba433457d416f9fce05bc223491d844647541d788f12332473448e88e30ab2236a48ec30f151e2a2c81384f7084e05bc2be9083088d243e2ea83bd07fa088c1d7863507ea100431e81b7240248cc91c923b241223c491991b1242e243c25b91ff0e3a1c6439e872b23ae2fb448e8c17834e136a487cbd1182e243c64281a701b616648eb8de71bd61d041cd902aa41348a491892092442489291dd20f237948e61fe92330c7a18d41d788fd245948de18b9235829a0bea919c4fb2439480631e863504460ebc90d9223236223c4907921724020c4c48d523195462bac2a78aeea45f0c2c5d9522595c6489457f522d95da2c145848ac515c22bf425b91ff1e4e48ae2f885950c3d48a655e9227958e433455f5225a3fe434c8eb520189ee15f418987452402243a90cd219244746bc8de91cd24124886866921f861e2a2a90ec5fd0a71486e47e9198a43346c49079215242f4334908c313242148561899213861623fa908c30b11e9483e189830b120548364a390cd1279482e2c98599185d0ade0fb82b6a413235c86688e0a40f164c2cc8c94a40b036c06c8810a1b30d4400f85ff08f2436414e8112a407164c2cc8afe8bab0ef42ea52018e3e47fe21390c6a3fb111422e839b09b147ee01182a51bcb10e42f245d588020eec20f86370c7e))) (q (q (ReplayFast.packedGroup 6 0x283450b88d51189239e46690892051236646881750d8e07548c5822306160ebc46c830d13e1236618689ed13c6230c46ac3611fd2056c0c287410956034c3858423089523460ba830f0626232618a89de8d8f007411a41d5a30a0754010857386a60d148a141d5804607540e3837b0a3905d631d817523a90ade0ef897882eb18dc15b917d02ea18fc46c41758c7e05d215bd17d243623448be84d523d223dc1fe81751192240c48088cd116217a430987651cf21b1c46a88e705ca0a442b988f306620be42ee82a3054a11e492880fb056e23ea2b9ce790bd2109425d864d222e15cc71348f78bc6129c17f48d5920217a414e82ff05f2129c18b8f230c4223cc2cc924d11f52326464830b11c5232618588e50bd2184c3b28e7911ee232418f92451e46163c2cc88d511ba13ec92348f7853a0bfc17c84a7062e3c8c31088d50b32493446e417591a245141fe917d061e495418983af15322a1449a88f714b639cc3b3817506b62a0a47bc29d05fe129c8df85552441236647b830b11b147a68be91e9242949561898a96a3d345f48f2d25523d2479292ac30f0626494e8ca8a8ea3d30c2c8f451bf853a0be418b91bf249b182c23c810f092d48361a9850c91a318dc468480586162012468c63b11a147568be88f091a323448be921a91a32344926822b044645f41d7924b24a20c4c8ea920d061623ea906c4f90bd64832928c4fb0a3614640f2924f868a008a926c8d1228a45f411183af237a420c8d6922109f6410a925c43d02ba12aa0bac6f50e1205d2477c07904a9234631b917d11e22344111914522fa0ebc90d830b062623e44778fe90e821cd48b581df1161234631d88d0a49310341ed51a386c23a6a468c3af228a45f411188f111a22a1454788cd15260d847f487410e8a1c2c37c8175889a05d41ef48d1a106486c8de830f0bd2234446d83612345491e3048538a4870a748384ead9d5a2c22814ca85151e2a2454983611fd2109481452238bc60bea848c943129625142cc9090a2fb056c255917d087a0d44115863f004602040c2818301ce06e28a2c16f22fe3e8e911863702de45147d1523d853a0cc28a2d2230c6e18fc31d83bd07fa45140b0522d8c7e123a911c16f077a0be417e82a502c148660b08fa2a42f058417f51f387ca173412851ed85ca052a8e2c609091d46c6042825096a72d4c3cf519d8c0a17928b4c56b0aa6270a8adc1a70342224a15ad22304560ad40438bcf244942368ce915b22d242328d7c545196946766588c3b0a9232e28cdc0e500454626043822b244632165e791130b9a466a5e7c34508aa008c0ab8184856b0ad41b8851f0496484a15ac2b50c7e18f48ce48f5897e127a15ad21b056a08ac1de92231ce2088c1d791b111ea47b48d7919f238a3fa418792170e8a47cc46a48f584560ef49118e712362486c1d7863524310ad647a822b244639c41fe847f08fa11ec8c491b1054a40c417d8317190a181423c80fb242a2f3c185831311ce0a4415a522386e60214909c3f507e5462601180ef231146c647a822b0c6e18ec8e68c85092a08ac1dd91b0a41f0c2c0ef896690a7214c47c51b180460a9407182fb01a2042c1984c8587fa11fc64291b0a39b0dcc042841f07e546c607791b0990b0ff464251b188ae0d140118c85854a40c481348f584560ef49168e71190a23d4243919c91eb321447a919d979e0c2c18988ed242615944804bcfa39a420c2b291a491eb0ef490d8c8505ee053411183af0c6a18542f284f30afa1d1438f9223061646c49078313201e23d25e1cbcf1cda2f0a642c3bd245a18ec6428beb97d6420c8d2855f2339318625d8c60a33b46748cb4c8584560dc422b80c1190a008a916c01702c146469169190a0170dcc805522d8616480e1828b568af7415c22a911282df0ef40b780870af6480c0b28185030604f491652398c221902918c30b16cf0c145b3522d81ea006411d5203803a08ea8edc7192029431e18291daa007007c00d80f49d9f29dc1818a8c96d729fc1818a9696a70c2c4ea4a5f860a2da24eac30516d5215e185863b17e515ee0b783bd0af627545a9885714be0c2c2b28b8a94bf0c2c5da485796a6215c2bd822b04460ebc91c922d2006431c901924914be407c2be85d11d9e0c2c42e4a5f810e297a901ccaf24061d043b4830b1d822f52901d01f240548b604383af245a49247f49231203e48fa918c3af14bf297c918523996a6215c2bd808704460ebc31c9003245a49242be85d1247548b6657830b0ab22f2a7bfc30b179532be1858bd096a7215c2bd83af16a632bc1858bb5176e2eac5dc863d219a2eb2657cb530af618d491c4b5390ae15ec11183af195e400c7bf8639193a4924913901f16a532be42b857b04460ebc657922d249248f480f830b1fd22f9291fc30b17d148c61858bf8a45b0c2c5e88bcb0aba25b2657c223075e18d464e92490afa13dc5f3c30b17cd2d4e1858bf696970a4415748578af648bc2bd8caf010e0ebc42b90030c72243c5fa8a5f8bd248ea42bc57b195e08ac04383af14be2d2c5a98bdb17ea17a476790c70616215a5a9ceaf17e92d2e52f84270af632bc043840111fa18e45ed919916a615647398b4a96a739cc5a950c78362415c07380e109d6008c1a29112a00708ac04392309eff08ac043863d246132be2bd8caf121e) (ReplayFast.packedGroup 6 0xdcc1f9525ba016008c1a283f3201b05ec22b4fff846a0bfa5d1c37107ea29245d183f3053a020c1dd4ba386e20fd42b98a4907e60bfc041815700450c5618a86c78c6e1b1a510c6130ece0c4438c8a15142639b450846c78c7e1ce451083cf06a60d4420083fd075e1b1c185925b0bd2151c80680210e7e3fa411190d90abe2e52363c73914420f3c1a2835308020ff41858fff068a0d4c1d792890bd2184c3b3876d0ed21cfc39786c706a60d4401083af17462f2c5f1922f248641625d1c8c917462f345ca84b7081a1362944c51917d14a1e70c82151a193ffe28c8bd6944318dc510850f02de1ce431f831307fa3ffc1859271239a021c15a90c323e6094c2e5911303b207b40e281cb1d2e0d5c84382a30a7a053439982f90e2e0cc4868854717b22f3479a8bc0a4e30c2c93852858abe259a938c55f24bf0c445054fff86163ffa510c63f0c6e05bc189873906164a14510922512e2495e2b58b92944323441d792711442495c92f84b70622499c50c528591f249c447d8555116148961b89224a5070a7486852818a0e49f417c85db066249fe1018542a4fb0074151915105f2182c1984c67897e319a8cbd17323b13fc62f082f8919b0dc41fa83f31492022400b91d88e7305bc8bb9215232e05bc8bb927f2502233439c816f22ee492c1d7927d0c6e23ec7f88902a5030c2c0b79177062a05bc8bb924b075e49f431b88dd11ca3fc62f58ff0a4ff0c4c0b791772496465c1d7830f062a18dc54c85e924fa2a447f8cff10d8d49f689081e324a149ee30485e4a4ef076c4db519782de45dc8cb9277240149e665286c7192d49de8cb816f22ee0c2c8f883131ffd49d61fa91e38802173a8cbc16f22ee420c8cb816f22ee467c18791e2a4e710bc91bc049008a115a917c4b70e361df48078175a46e3b1a0b7c16f02ea48bc56241758c7605d2935c29d0c021792524ca49046949a62ee853e82eb18dc0b7817524d618fc9348bab17722eb425b83fd075e10044649267176149c61fe8401119149be25b9266a4d30c2c934526d86620be2935c16f24d249ac1858bb702de15844b443bb8776008c19882a505f149ae0b78baf24d318fc31b817502de2af455f8acb096e49a41fe83af080223249338ac2a4d305bc5648ac102de158449c52678d8e3b8c7d1416f8c6e05ba930c7390629230e0f081df12450c5618a88c28e730c2c189873893df2a4418689eea1b3490c19882f920b317745d4c2050a8505be31d816e973f121486c416f8c7e05ba524c501186905be0ba816f075e29245cf890f17b629245cf920917512e7e5708b0724122bb2524cbf5161105be31d816e8aff0c2c5cf416f8c7e05ba15bc30b24c105be0ba82b702de0ff420088c923ae0ebc934857f193a499c5e4457f875e49a42bf831114921554493457fa4120c442f48a13147e13e42cc86130ece1d9439f8e790afe4914310822313fe0c5c82c5269a45248ec8ff84b724121c7c58087811f4548ee91d8a8ca4cf47fc25b871f0f023e8c1858bee9f4716642f8861e82df0adc0ba816f079e0d4c821416f82de3e8a91acb030aa62aba0b7d23502de021c0f18252a4cb0a44931c75d2019495621384f70bd247fc25b871b0e3a1c7c3a1873d0f020a3c7f490611d8d0ade15b817524a949861888a1ea4bf0c4450a5255875e475c92a925d06160c4450a9209143d497618592578622284a92ad229232e48ec904923f861a27d291dc30d13d548a6545830d13d1475e757916b861628861888a209d5f27dc39bc30d15310ade0ba923f24520adc39b8bc902ea0ebc7d1816f010e094c0ec8be7193a47fc38d8735210e0c2c1af8b9a8e6f1cdc0ba83af1f46021c757830b0ac225ba757c5e9247631da39bc175075e3e8c0438eaf24a90ade1d78737056e2f261858bde856f2f9c64e91ff0e361cd41858ba7056e45aa39bd1d71792109c92b830b0e6e2e7a92bc30b17ad2f261858bc8a3af17a48eb92559efe0c2c2b0896ca45348fc0ba83af24aa3e8c92b8ae524522bc292bc175075e3e8c04392411d5e2ba42b0893ea483490456e5255875e495457c8ab924ae2b9292ad25515d22acc92b8adaa4ab17a492a91d7248149562f491d715b948fe92a9227247e0c2c92dc56112f549661858be0a4af109c39b525595f62c3c926c56112951cde1b084450e1a1cdc37b873d22d60f7c7f481d900f2088c1294a058bba409a417ca05147203fc4175217853a485a90cc5ff0bc947f606b8842a3d30a3c17f51d982c2486417e51d5861a2a3a8dfc2231fd1462e1868a84a30b12ec30f517d87ea0a142e750118a3e146c1ba90108e2b1cbc38a870f0be6109425d91fca28b178474a5143853a42d630582daa053287c47bc311152d236e18588da91cf0c2c47b48d18622285a462c9f1061a2a4a0bac3bd02e91ce618888c483ab0f7c39c851482eb05d40ea917f11a2230c188830b1189230e461830d1199234e1a890b49193448429e91651db115ce010801b0ae51b1e27c85990aed0c5618788c883a71b1c8c2918b08ea056c8448183078e008c25581851d56074c2ed80f5024a47620eac17503aa0c5446988d9861623561888a0e91a705d436391852316234c0ad8183030a04f407a4315862605d40ea831513c9075646881750d8e07548c58223075e236447388d511ef0c4450d48d58622)) (q (ReplayFast.packedGroup 6 0x2c9422b80e901ca0c5461a8635092a18147358ee51ffe178428c4ee582f6044c77283f0964b0c5431a8b24964f0c2c18888e71426283450e90d914212c9615b8315186a18dc2168f9f195a0c2c5104b2183720602510cb210bde2882590cb2716422c945978b2d21b3104484f4a4581d206147ff80190119288618888e714422914509509f87622eea7cfc315085a178c2ef8c35204618d474a8f9f0929403690983f09f3f03a421690690c6a177c811900d1e0e3e7c1f84c35853a0ca430382f9046a30d4850508382b618b4755505986aa008a81ac29d0652181c8ea82dea037178c52482f88b030a7447e83290c0e0be42c085e49dd3037c77481ac986b178c2ef8329186a0be2806c0e908ae177c8118c6120d20fd478383f31f3f05e48f64315862a3a76217815b095e0ffc8bb4e6b854614042f24dab8762433218ac31522d52eee25a91db1cd91de62f98778862b0c541b88357195a239c92e84b706160c445068a0b076210341ed903509b129161d88a0c947310347354315862a32b451c912711ce291492e4a5789762eea522c4b706160c445068a19147f0ec49334a3987e2146428f85df0bc2403474a4a378bbe1404518c4ff2336115a4e9c519228a147a417c53f080a14ea18ac3ff11ce210c1d7917707fa32b41888e9d08fa274c1e783f508020d441a983452466115c935848b1f3e0c5452b8a45147220bc51884b5082236aa18ad01b146e0c5451f501b896e43349338a509d3b0c4478d8311195a45dc47388431d3a290c520856514453a761d790cd061628724e9c37113a614626f0c429097e417c24f4cb5897e187a4e9c5df13a532b6188830b1429323e0a684a49903100491948f5885223d2363c601053a0be417d847502ae1b1a630c40111f92fd6069819d03012f6e14e832905f52f3e14e832905f12f0e80d8f2283a745fc1de81d297470d141e74a058e261c6a4e9c37108ae17842808fff01820fd492d816090af00fc04448438c7e0ad442b8843121f18ec5834843856a210c42b8c8f15da2b841e7834506a205bc48786371611243e54985e9096e486c22b80e9140a20f242bc2b510ae210c15a8bdb0c6e0ad4647890f056a2fd464783cf068a0d4400f83fd056a05bc1d785e90616486c22b80e90c261d9c3b48719245e2f0c2ee829d119b044c23c4843919a210c15a863b2355210e31b8c61056a2fd446682b50c76210c65689d30ac630da421cba3010e05bc64791cd056a0ebc2f48c8122262f3c151822b05fe0be40a6831717b6243c25b884297470ad447348cd8c6e323c1fa816f06e20ad44669113243523361b888cd190a2e8a647c16f22ee318615a921a95bf37446ee861d1bb50ad631d82b48e7312dc63046c785be45d417081148ae707840ef8926862b12ec93342b58c7e18dc39c82b5079e0d141a983510042100418a83fd075e15cc5728af1161e12dc9338b01224e490c5d48af914da17743048ad71cda1c7438f873d0f023fa48308eba8ae71ce418a82b5079e0d141a98351004210041fe816f075e15cc22b80e9193a489c56f830b17be49bc5f742b58c6e0c5439c86c715ca2bc40b783fd075e2c3c25b8c8f239a0ad48f99083010e430c88982530b962f3c0e292670a7a2c02647c3150d8e2bee91f8a968d8f18dc0b785730d8e2bec20f844f22252bee2b986c7010e05bc39c91cd062a0ebc57d8c8122260d5c5e782a30456094c17f927d03b2053464e90870e661c5c39384a324f20c2c25b8bfa990305bc912918895f705bc9128087239a0ebc6408cb5191e12dc15a91f304a6444c5e782a31d163a5c17c85e7029a0c5c421c6231e4e403a363c315056d15ce18a9200877712fc25b8c6a862b18dc31f86c70e720c541e7834506a60d44010840107ea0ff40b783bb0ae6115c07481b91086151c5488adfa4862ea43048494952317a45488aeb15be20ec25b8a0583523c92421ca9915762bcc42181a9155e0d742068de08ae70f3c1a98351003e008420083fd02c2151c9109243140a2ea21ddc6c70e720c541e7834506a60d441fa816f0776115c07481b90ae6146456e8a8f15d220e425b81a909b627b674e8ec08ae72a6455d8af3108606a4557840d05d637621ddc7390d8e0c541e7801f077647648de83cf003e00842b99251233d15ce11183af235a48821ddc6c70e720c541e7835306a2008420083fd0ae608d44f6854721b227ba18ac63702de1b1c39c863f07fa0ebc1dd801d0546107c20083150456476404392252226094c1ab81d9038a14f457d924120b2151c8438aeb0e6a48ba82ccaa50ad6250257dd24d15f50c561dd8401083e0a8c00c816f0d8e0ff418a9059213e151c8e389eea13f0a8c20083fd07e6151c84f85db0bbe46944f751d588ea0be284fc45702f63aac84f83310c1627ba82cd05913d9471e94084750a7946962a191a508ea49b28d2c5df0bb649fa82cc371190b140428c43bb82de41648e683bb010e48946425189a31247ca1ddc16f0e72416436382b50776157c8d243bba33e4734738837108ae0eec14e921701820bfa82cc16f0d8e0c545d1928b07ea27b475792891ce2151c2f484f7201641644f749eda3aa27b282cd05907ce2f3a82cd00b07fa0ebc1f9845701ca05ec011835320b2163c2bb91c71d55416682c8ffea5170a741fa8fff02ae496c73892898106) (ReplayFast.packedGroup 6 0x1952514c1471ff9249e2c88c988ea71d4c50a827b124d1d4e13b827512dd17463aa87530e7e39e430f86250ba2418a512c5930bea187a511c3311d5527fe52482fe862b0b9c1f0831513fd074e0ad81d3095927fe0ad8a392086409425748d981b23ac234ec22323d10f8618a83e105ce2ac446c869d15722ab45648ae513f62c1a34ec3e1062a0b9c55888d913fe48a44f191d5084e0d6c34e8f3107621c3c8558a689403109c1ad840d0d3a3cc41d8870923da40524ffc3e105ce2b3246ccab3154629945788abf16062b6a1f0cab1062a059c46c8a0106220f845218a55145e28a44fdc42714591a761ad840d14490f86185831113f628ac4ff8a230bde0d6c20686130ece1db437a87090e5e0f8422684d909c200bc06c818f0d3927ee1858311141a27ec2f786130ece1c24798835b141527ee21389fb140628b61ad840d0762289622283db0dee1c32500c311149a28b45128a0114762c0e1ad85ef1d9a3cc2558c31505ce2ac45248bce95632eac14e8315156248ec5818ab9161e2ab45728b0707620d6c20691ff20373fdc1ed4b03a4522c0c38d8eaf118a278c5ddc3b123fd2c0e3b4870b1e620d5c30985e90bd6449c5814ab185ce2ac45658a9d157a2b1455f83b1096e10345dd91cc97572eac15b4f8b811a061274ac10f22612eee0a68bba9cd7109c7404a49949208d461ac01900420dea5d5c31517562f6c0a688d906220c2c4738a0d1416284c1d8835b19cd2eee51c8e950a352eae18a88d922d60c441858cad11ce283450983b124112d4621390a895f72eec2a9855512fd29be28084ff2035236617388d88c572a8451c8f8b0a3511261858b90862b112418a8aa116a20db431586050bbe4622315c62b13a70adc57d462b862a112431b8aa116a20db45378bab06ae181428d81e713a60714745862b084614ec8d284450e1e1db4309830b0bde17ac5954bab85ce2eaa5ddcc030ad6267a5d5c8d9159929be81a8a6f021e0baa5a8caa10a32147c28081e6964b020c8da4aa181060dd480649d39e82079c396c2a305f1112632089d3089228e428d8e950bc617741ba836d0e5928e62f085011ffd1cb62f28e6b1869195607a8b2088930c5432089d306da055c1ba8a392022112417382e50c1a1cb41ab851703ce3a2c21184630a7e2a8457d8acd0caa17a42f58b02959b27941868a8695430adc46c86550bd217ac1858bf08cab19543094a3987fe0fe4203901107de3ca42e74449862a19044e9836d06ea28e422491890bba183493649ef955a2c042ab894888931904173816f089113764b7855517b1112618a864113a60db41ba8a390bc60be418b85df0a36176c211815b06ae0b9c24b846308ca2a841f785c9248e0fbc20581e7038a0b6c22480d3030e067426e91f9247e185c30987651cf242442aa89ee89bb0adc30b830b0c261d9c3b687090e5e11145d58bb909ba2eb2224cacd23f248fc30b86130ece1d943848e79089242442aa8ac2959b0adc65686170c26466446c4aa182f605e4753814a8e5b0aec39649d393a60b9c55083ff07f20faa550c15702de0fc404185190a3e177c2f085d903dd2a6e1fc83bd07d52a461de918094df0ca4303872d22e928e62ea901a8e5b11d4364cee505f1185e2f485ef0bd62d4218ac48f05cf0c5423e83150c6a2c941b883150c76108474e837706de0b9c26991ad1472436451f844f203639ac30b8e58862b2c9474e837706de1cb48cd8b2506e23a74396863705ce0c544f18bbb147e1b245838ae5213e2b5a364c6c9177529161d892288d931b242b28aa0947f10442098a9a8e5b0b9c592837706de0dc45228acd085a11fc51f923b0e5a475251fd1210c123a2c80d472d93c610343968b07161e2b9458084b7147d1cb68f984d90e5a1da45378553152147ce75784b7245147b658484b715c12b36592837105ce48ec566814d092a03a48518184948b2c941bb836f053a2914216860d231129161738b2506e248ec566814d148a1252566d0d913c6475420691ed159a2b4c1d891cc97772b5455b8ae3160a2aac1d8840d177547b6914918b9e6a12d48ed4315862a2bc24f1d18b13c529862f785ed14c147564f0830d1505473626c91e70945471e4f3830d151146f61ff84ae990315942a78b00947343648de8a3907fa320251ccab715c62c1455583b11471436686c8ae7096a2b628decad5156e2b8c5828b0d15fe12d451f50d9897612dc5664aa195362a7c86c8aa0964b44b40768b24946f115c0768a36a35b2b6c5678ab315da2bcc5778de18762378248fc935061a247a8d5c9f3061a2a528d2ca210aca159c49b4a21928e15ac55546c98d922c1218acaa30aca2bba173c31505ce133c8bb42e7862a18d4173837706de0c54510919b885a18148c4ce6b203528865108494a1773b9417d4a2186160c54173837106ee0dbc23f8cad056e18dc510829d0652406c2ea82f8a10710b48ce501b9dca008c0ab8ffe9f3f2f6c0ab811520693b961518c35854a008a593c50103ad0b9e18a82e7210645da173c31505ce134418a8635164e0c5461a8cad0c6e3e7a593c2e7062a18b480d900b164b28dc28c42e7862a32b431b8ee505ce11f459342e7862a18dc7728b2508ae03a40728c35195a0b9c7cf860508420c2c8a2831111ce284c50690bb143945161fe88cc9f3f0c2c51082b69dcb)))) (q (q (q (ReplayFast.packedGroup 6 0x1dde30485e50e2714148a74175897e05d205ec0bd14451c361b584568d8f18248a840bd817a49c415b469d8e0a1a8a32cc30b0622248a250c4a1085232b418589f889430c2c50841758ece1d9438c8e7902ea12822c0c9e713ca11fc41340bd918a1a7415b80bd0cb211fc38689df104e06a4363858113ee17a425b8f248d8f277c23f88270352276c739876d0e5e136c27084b713ee278420986c68e1b1a5c15b46cb861a18dc541856523551a5e18691948cb31a7415b89310bd212dc8ca830d13ca0a6c18b82fb029a3aaa14dc5e90eed02f634e82b70cb22ac415884f7093243648eb85e9238e278c214816705da2eb4791814d0ef61df47ff875d0e2606f405e845f05361a5c0a746598d3a0adc53086cb0e6e1c341868a890cb23c8c4f1c31705f60534534473793ce276c25a84291ce629a43b2876d029a1c443978ea509b63adc413470d8e6e0c3431b8a950aca2a0a365c69d09320adc0b38931159a495438689e30d9600564ef8015063e276a365c3af14c20c3454486cb0cb205345e1458188fe160234ec69d20c62eaa34ec9310d3a497415b815b05f60c5c18885e90616473c508469d941e24c4914861b02b60bec18b869d13ce27948278bf520811a760ad82fb062e0c348e3869d150d283e74e922893fb32745724581a06a3e7c216846b0b0127c650789fd23824632498c2b703a624c42b08311129524c62b0893091ef046c1744681852217d43a143638bc6424214cc4b716a23c9c75d41d3943a074c75a81d3143a0c3414c43598616299a14cc311151d0a5e50d8a1313f213dc2138cac802b27a44f8878b0f12277c4ed842709ee17bc73987670eda1dbc384875d0e5e1b542af8f31088e0a5c14c836106b20d8c32480150dfe1a0406e81a90672136c27084b9015a105c13786e08d8f18dc8d5443f861a1b1a15bc43f056e0c3421f88f6856f0adc4fa4ee38dae199a755cfed2115339e05685c304ba3c4a656c5ef24c9287650e830b156310fc0e9863720a51b2e25a918b0d962ac250eccad0c6e470c1888559143932b621f902893ff27fc8434c6381361b642604bad8be610a425f90810c452a461858aee94b7020c0c34a23995a48ea21fc43f195a288a493d207124e328a512c30b1759288e21f923a94070a442fd874294034134311469da09e2fd48244655a13a3b8c312443f83a6234431d843f144618ec52d443f887e0c2c34e443f887e121432a469d8aba247a32ad09f087e2a4450188291426286c4ef84f708fa283c06c869d1d6227e4383829d0e2e280432a4a038aba0c4448f469d884e110425b85f5144a1dec38c875d16a20a3c0a68654887f10fc0a6863b1522427c501869d14b70c2c8d54a41861a290234ec30d1d56339c34e830b13cd280e5018a239fde2a52501ca57144628445098a031435288e52b86c70622471c4628a038be63cd42c9891c8d8f0c44545469d8be63cd438f8781231a3c8c30f83170b261b1c501462b896e12ec631443f9d6610fc548862b0c6a2a4421f909f0d3a18ec511831705f60a3c1858a57062227e45088a1d1426286c2fa8a5a944718d4548843f213e1a7431d830b14453aae25b8f7894473fbc4738a5709ee164c312877b0efa1cfc84e822305fe0a3c18889f91422284c2fa84290e851a7634e862b853a1804245862a8d3b288c34e4a5b89ee289421490a68d3b436431d88c514b60c3427b89e913b627cc4f385f50d3a463252dc4f71516296c54a8a890bea3aec34ec59308521dec39f875d0d3a4272441c4b70976220a52bc4b714ad288e18b8eaa887f18d4511843ea13f18d48eb5015a392427221fc43f0c2a405221fca9116423ffc010801d08a210fa84ec4f70af13e2e1858bec952318d45488f8b20c7132c8444f8b82b642442ed85e3085e10f47ff82ff20c6006423a8f8b204e0b8404682db024a060a511c29d1445405684e8ffe9523056c0e990150bc610bc21d8fff00320dfc54d8a90a123056c8de9012a0c7056c32a504193ee41244f3501582b60ef42574ffd83ba20527f7c3111439195632a8ffe9da7006400e80f49d9b3f9c75cd0d30aed2ac6558908a9d67074c4684eaf954a0c2c5c94e7d82b642b2581cb031cf92a861d883da91a32a844688a8e9cfb497c5414ce7861627a2581c30b16051c361d883611e62339c386814d0e7a46fc17f4baba4ba48a255ec8e711892a861868eb2945728341888a848c573ffc17f801d0c5527fe38b87328c57008421f90a087c328f41868bca862b410438e42e78a3201240f341d387c2056c315831507c218d40ad82e703a627fc5154a9d9cfa184a534c5ed1fdd1b2e1ab86ca87c329a41f04a49886e4672502ca051cd917468ed849e87c317441f04a2f886e1792500c14d16a11746524923b14022a8431d8a2f06da29241738bab13ca2b1454e8ac715962af454384130b2609dc25b8ee50ba2171a5d5ca01145e0d5c52492291492109c22287070e2e3abc5a8814d0c5528065008a4913c5280652482e7247648a45668a0123a92c0e18689e095670d6c2068eb91e612ac638d870b1e6129be25d922a94d318d418a4a6580860612526c429096a3a92524c31506220c2c31d8a1d141615a44914a438822171a51cc593248928be5508a6f0a3128b60248ed306f528ae81385e3237927fe0ad82e7053a27fa32ac019003a) (ReplayFast.packedGroup 6 0x11a459085e502f243b401142278066093431f824b03c6021c8128497044e123a312c5e91539179e20383f90b9d089e08d804306f60d0c74c8ea702ce179c1fd83f9040e0cbc254903302ca0a9c7a882e508b211c46c6888d1436089c4aa90bd1b4201dc312861d1c2234145958d9a8c4b36ec7148e1d1c863cdc6d342279c36395c7138e5d1c6a013c2928267044d179e2f385ce8c3f0c2c55745e78b1e010c1bd83431d320d5c7538b110c3e12a45f8832d04120b941538f510bce11c43128b130c262b3458e8e2d1c2238f46828d9b1c7601dc0cc876296271d9c3b287091cf23ad43108a8b16460c147988b5e8c4b390458c8b1d1599187e2c784b31632187c5898c21192e155c4df461f8c3e18942f88b8506362fba58cc5e922912c4e5898b189657013c8924b1996f60c1455c4b138f021cbc63f4b1193aa0c2c62b419fa4b22bca019c08700863fec0199045068a0f3c1ff842f0956056401185010a3500ce31f8f9f0b9a2cb424a8f9f049241245968feb1d4e059c22a8b1105d6146c2808207081211bc0dc832f111a46dc58c9029162618746fa8e111ba234146cd80330a4a084c0cf84d71f2d2c4e70e8dff1a22369c7218b131c512c6670d8dfd1c4e343c6d28e411627084c6b88ee0962312cc8248459165a3fec0438feb1d4e1154233846b08d20bac28d85e10a02081c16d832d1b0e22345898b1112ea2cac2cc832316c92c465888b1c962738ec6fa8e3f1c2235f46828523042600cc7ee4b118bd2184c3b2876d1cf21cbc8c68ec7063621145898b19162206a42704d879c3a37fc7298d111cb6361c109904d8a4e00a47ee4f9f9ff63e7c1274c4b96d20c8c5984b499692312c6d044e1881a1382824cb2d208318fc24b4c658976319264fc4d718952cb60218feb193e093c596836f08fe173428d85df0a0218fc1cc9035804610242698159095d327e7fd8f9e98ff136420691909897327c62583b118fd2cb6021808706f613fc28d4b2b965a166459550299cb6187471f468b9b4a386c71a8d0f1c821a2c6ed4fef82f2031c0a54fed8436083c6774feb9ff63e7c7f2c5cb049d3e7e2ea823a94c310e40638a6108f2179c75a83030efa3fac4b14f798c1a10e415085e49d6b188475a861e92ab254c25b895489bb16ac26e4a6194c224d2566cacd17bd3c9e2a98936911b22344ec8c3f0aae32f2446c88d06162abc2b5894a9e37252475dc30b12f13ade30990fd15f53ad6922831b163212dc58b4eb38c1a3b22755c08707dd3a9608782d497e3125c819848e959b314c566488d97f62fc42a98b9c89bb13f426e851a90970c6442548839106223425f888491232244445c4b511153a8e70190f919f92a5e1538f5094ff011c07a4a5f94be0c2c1818a7e94bf297c54b4ce783621902591cb5b06462c8a58ec31f06362c72629cbd3096e2f7a54ccc3d081a314a4eac9d515312f562fa9245063e194a499c0c3018a179226ecbab126613741258bd50182038431e81b903052f565d584dd04962f545d5893309ba092c27e8185193b03348d344a18bd21282499ca0f12652f5606781849787051c0c34ab785420b5a558c0c50309286e50d8e03043233f226ec5b509b923a60c1813d030913765d5824b141e07942c1822d09fa081c2038023080a0cbc28c836d068e0dbc254816517862f5426e9033091e0b8416a812b0262060226ec2a70bca2f0c30a8ab70616297c26e88e915612ade62b8ab7190332048b14c57a46a2c3a5facb5716be2d645598b5a97ab03d40dc817e9787059486a8185036241e25d5c4fd13ed2dae1108cf095cf03040c14acd974e2f4c5db8ab317352ac65fc8ba517322ed45588bd0956f2b8c5778aab158e2ac455b4a8b951a2a0c5458a85150e2ac625b8ab294cf10f42554933926648c4863856714cd24ce5588b6b0ace24cc49a4ab194fa0c0c54a4a6786162986182895a943b0c2c4bb4a1b842e08846774a0f89fa27fe11789f98b1227de200858c93e32adc2068aaa93cf0c7c14c49e59e760be24f1cbd506162b9a25cc0150c7e12e44f189e18ab227824f1c559062246aa4f0c5611259276e1ff82b492630c2c92f48e782b612ba122c245118d193e2e1864e918b27fc740478986860e6239bc4f70aed1b2e2af85610ab226322c0c4bf0b011a5e305853a8baf15844bb458188523a8a1b1c36106c512e624d89d2894317cc2fa8b40893718f400a443f8be612fc21490810c3d0d8e1af8bfe856f109c2148c56852f434c74041d3863e2eb200aceb3144600544738015118902f61ff9144802b128415b80bd06c60054938829d03a648a434b89df13ee276c18f84b70535074e220845909ee0a7414786cb13be27a43c5878913b6160473985ef03521d9c3b6876f0e7e1d7439786d509b6138425984b9093615dc2c78fe5062e18dc19c91ab04f6339a00ac0bd06c60adc14e81d3002a10fc92e8f1b096e0c2c14b89f0887f0c4400ac1d3017a0d8c15b829d02ce10fc4fb801513c910fe05e836303a60adc147843f09ee475c2f4830d150e109c85c835f1505128625080bd053a0adc49885d70e6e298427b828f087e471c21492628e6f1cdc4f445d78bae128649882b709ee02f414e925d062212822ebc1d312620adc27b80bd053a0a3c0b38acd23ae0054530843f061a109c54485d70e2a2a0a498c3630179)) (q (ReplayFast.packedGroup 6 0x746d44b1d8e2e403a58bc3cf09fe0d1428e4a8d98be2a346524b1397020c8c5a24b118162041256cc4fd0b561622546ccc1187e31544fd8c889453045416d4033806628a428f476389fa1d8a514ca8d03c601045148033146314642ef8a30951b01045464abb963a0eec89e8bf295672e6c1858aac909b21341858834953b0b5c09b82de94a7081c7594a2994a601045148a8d806632140f34a81970e0c645aa4a69863e187458b908b162929561e6901c8eeb1dd416a4a298c7e28a2519ca3b004528a65148a330a020204529824d091e29542ec85df0046179c8d04a5587ee10142e74a538066147a51dc43d02b246f42558a3582b2008a519c4ff145300cc28c4955860a2a32019c95506e200cc85149e587fe210a019c03312aa0dbc31f804313ca078c50fcee5134339c44d049e5806625541b7863f0086146c2ef85e10a02268601180e502ae03440c0813116412556019863f208a255489089a1049600544d9c5a92039268627d9121208a18fc0218f99002a021c0f1824d06f640944d38343248627941029268924b0a4c492499f8aaa289a4aac0330c7e255400a9045008611124aac0330086021c1bd83470c7e13fc28d824d049626cc1a1802112aa17241fc8207133e0be45f88330933f3a9c0b3905d05fa05e40bd8a1b092e046c44691b71342267c30e8e251c5a341471d8e1104c6029401483a50a563f7c775499f9c8238d46878fc31bb525560198043010e0dec31f84ff0a36093412589b30042283c2e7858f040e25547a889e50c1a123a4aac04306f60d1c82288e7051e177414e804306f60d1c1a18ea7091e125c22c888d1436287c4cf817b029603ec2358b1312aa2f540f749b385ca0a747a882bf05f1268671b8e431a223f0c6ee499f86ae123c50f818101a63d7c23c84b313663b0458c87670e1211344cf85991341287e24b848f033a04c423c84b3137626ce4c789a3137e26cc559899a93773b0458c876d0e5e136c4dc8599137507be4b784b712d900ce31f81ef06e2428c019912103c609342d789a69413182c4d8c68b0bc9269e2e783f70a7a45941024959963a312a270cb551982315464483b11b4108261968b49232213841048a8089c339cc2b5895884131db4397830509c22aea0f7c033091e182427d9121008608240f3801d039207140f784630a7d0826019848f0c1213ec021808706f60d0c2d78538806718fc019823d04120dc4851496592ce0c2c49b4963860a47da230c02900bd0826019823d050a00cc11e89a70b9e010c046836d0412259411e804303ce07140e490450b1e3a9c23089b114120b9450d896294130cbc49749b186ae3a9c2f486130ece1d943848e790c420c5c49782e51d6a2bec50d8f3112d9259620289b088c3123c2308fca92c70c1c4b1495b92b2259418c897a929b256c4a6894e844f089c67490f91bd927d6543830516b5275616d892181961792104c23d23ad00ce019828504110a4e149856b124127068148e58936b0e8488d446188c22702497c48f1d2a125a491c60d1bc9082601989a70b9e100410449218aa624aa149ca530aae24ba104c033134e18fc2e780431d4e02341b8836d052626d410482e5143624841818922938311a474549b58b9e101431f89b18a3640442ef85d9080e4684247444589fa16347a0851a8527163c02183571362146c0f38f411ee60724203848f1f9618342f28423111a0a4c2f48afb0c262c643b38709088a3cc451d49b18bbe10142038bf0935b287c1818a0893570c144ef468b853e1a2a4d3c0431eb511c623884650bc9111625b844514650a4e52a8a53141227d451a84f90be20a4c85c42279fda3a8a019c033049a49d4113476397561622345c2a10045089e019824b1f32145c12681e3010e010c113836f1ce218fc34584950c7e179c254839900863a9c0b3811b01d21d8c1fd8023040e0cbc4d58fef030204c456c8a1b134e2a7458849ab89520b9409b8a29028e0ac40a689ad135626c44da89c10c3a27545bf8a6904422caa534ce0708b636524e0cb6b1c0926ae4d58a9d134d26d64d88cf90442383a4d8c217165926b64e089b5134e26b42918e691c3d26b64dc89cf14d226c23b1c11b0c7e179c25483991d4e059c2e78207135a286c0118fef030204c47b58d8d05aa2c4456c895512b642f46d08e111a0a38ec03b876295b3389c70d8da51b723cdc72049ad840e163c25483991d4e0b9409b8a29028e0ac40a689c115b22d9425f84bb182631e42ab89ac96cb2d944d3c9a91302154c4d34b6596ca088410b8cf519e633446768ccb015a01dc0cc80b104ae3c525b2cb2d1c16381c6e484d70742302a596c2191a0233fc6698ccd0a4e02c47ed4ad9829a081c1cc8ea713aa26ac7b58a6115b2088410b8cf116570cd466e4ad995b2086487d8e0b193e382256cccff08b6334a54ec4bf097626b2530c30b15b127064da89ab163226cc21f89a8935726ac4e049b594c238341108cf6935726ac4ec8a691369298610b82191a051a2e23f82eb08b2010c7538455153a12a453083f707f6008c0dc9031040e0cbc59080c70d16286c58891b712aa256c85e8da11b3638446828dd100ee2caa530c2eb1d4e173c2c784051622081c50d8023206229845904b2b809a066408e912492b70c7c191895a9627386c7288e591a1e361410c904c953b) (ReplayFast.packedGroup 6 0xfc24d9c09f1fad049605f81249363013477e49a783162c424d0c3a9005a017a4bac12121e60e8c746874f0022000c7e84963808e3a640784953808e0dea497c11105b5249624e910a92471a2c491488d8bb61774068484589fe0dbc28c460f8bc2176416c44dd8d221972104c5330bc9079e213844a82df0c6c422403383ce00cc0b7820909ba0dc44ee81e3111913761b883f1141e2792104c63f09ba05bc8938033041211542eac1b9030d08260f3816f09ba449c1bb912103c60dbc27d820909c3182c73889b0841305bc0f3803301d2061426e912103c6449c1bb836f004605642d7816f08fe134c26e912703ce00cc07481871da244840f1860f030a41a4492832d033a046c11e8167134e2d1476c85d5211e25d4497820909c124be4a6892f0ad64642497cabb162524960f384dd2242078c0b7912706ee0dbc31f8a1e8edf03a45e144dd83ce00cc3b784dd13ba078c0b7888d83ca28c226ec63f111a1372307c2eb01d2183a446c1e702de00cc1b788e906ee1dbc01180e5030a031c307832f040e0b52307cbc305d513760b7876f03ce00cc474860f04a208ec49284dd07ea173a307c1e706de0ddc01988e9004603940c280cd02b2061c73885cd0b963ea423f860f073240d42f284fd079d1dbe31f816f03ce1dbc14e88e9111a147c28c81e509fe2682446c16f06ee0dbc0f388e90ede18fc44648e98a02078c28d488d853a26823b7c1e70ede147c28c81e503c613fc4f4476f83ce05bc019836f06ee22343b78250911b283c3b7825303c628ba3b7c22b13d1185e8c9853b0b5208ea2eac3fd0ba905be30b803302de2dfc363416f83ce185c0b785cd0baa0ff4755461782de13ec82189b3224e079c89081e506f60d0c0f180330c2e08ec2ea82508c2f449c89081e506f60d0c27d902503c618fc9218205238a14fa2eac5cb119105be0b790408777061c0c180c120f10a4e1dd8c6518f905be0b7829288d32a045fd41ef86162b220b7d22d03de05bc0f3803308d2078c2ea86170476094230bc1ef006647bc01981e703de05bc234863f03c607941b683571dae3c1c08d823d02ce26ec474814d065e3a944ba8a350c2e184c3b389630e3222344a9831b14d11756019841f219111a60f380330ba905be31f848f0066079c507846902de0fc2234c1e7006611a40f181e5141e0db43b78251214a24bc50689e9866228b2497c2e5125e0a74545476f8b9a3aac0b7c3ff02dd11a628d84ff142a40420f7d22d0c7e00cc0f381ef0baa078c0f2811b047a059c23485190bc2176427f8f071dae1dbc764832d12ea28cc4468a4513d11dbe4f782e488d300cc0f381ef0ede17540f181e51d32145c821823b04a23b5c2e685cb13760cbc75282a71f7211a450549bba2222f0a3b7c4fd208624922eac2530a36175427e899e83df18fc24781e714c607940f181ef0a3213fc50a802283df298c54281e7141e18fc11e803306ae145c812904311ce1dbc12890a5141a185c1ab811b02ce184c3b387650e1239e457d8eb71e62034c0c2818720ce06747688975143622340f789530c3a26ea3b7c26b1dae283457d888d0c2e3b0475b87670eca1dbc06987091cf21b540c38f311426067452c8338950b079c0f181e5141e00cc172829d0c1a3ee44978a8504a24294545c2f51d292a168b0851902ae401a531c1e7141e18fc08d823d0066059c12990a50a36147c2f084ff06ae0dec073803d030a056c17a8e9505ca185c4ba8afb0c261d9c3b287091cf23cc44468a5983de0c7c1858a62948b0c2c181831f14b128be772802302ae4582516c02302ae42ea515c43706a928562f085df02ae038408680d094272bec79881ee92eb35747088d050432231a0f7c975179a07bc7d14a0d853a3aca505c46d081127be1978e9493d32a2c1828b6116be12dc5fa49dd84a6147428084fd047526ae3068a2e8cef038433b499f8476094a492c4dd20391bd618189dc8bcf35c466f90ff199d079e31f81e685270a4c18589ee85272e6c5f7855712f1079e8eb81e70526449c89084fb06ae0dc41bb8f4112ba267c37a9001050a179a37ac9d3002a1bd41868ec10eca39e45b5831b060a3b1c4f584b713d11bd67608767002a1bd4492495d8b521622149c9d312ba0a4a4cfc40122f91bd637a8abd14560c44522495d933e3eaa4aac95d0ad62dba37ac6f51356255437a8305150a492454149ab96b22d849248b56933f079c1bb84fd15b2146a492c76d0e5e28345058a151356103426c84b3096e45dc50944458c1237920f3c9d303ce1112363c41f07dd079e8908a2d224e0dd40f381c505ce2cac27d8b650d8d1116222829385260054186896285270a4c4cf892496ff107c8f14b7b87f212b2497c1831e7a0612222c28509fa111428d851920860b9c1ba83e3078a079c7a085cf038a163c2d48b7b062e0be4446831706ae3b042f48b190eca39e45bf892f1d692dfe76087670e1207bc7988afa96f718948eb49ab9356281a5b5c30b13b92d761828b5c96cb176c41746c78d8e123a5adc3fd0a79258e4b191dc969317341f74a6782b2299a5a2c4fd224216a48478588945b449c5169120888b13f428d84451667012428c49539d822bec3b387650e1239e47989245166615ac4a94ad99e822b620f7cb8f0ad607ba018c0311f290b9e2f081c905cd2cb606381129657))) (q (q (ReplayFast.packedGroup 6 0x34dc1d680a7050212f420d4edd829233124eecee11a623b744ee8d2a9dc309a47644edd84c63b261fd8d3c83fb0e9410c852703f93b1e08d81030316051c6924eb98c7e307275bce5f043e349c69782c11db11a260cb804d0566002c3708f150d52003c100400b8012002c3444e839a420b346984921819224820e0c1c104be08440fd46cf88b2116c74140ad833206540c78d211a46349436780ad19893ad630582c70a621792759c57104753a9637186e51d1a3b9c082800f03f53a8e2de828c9d2301d413086e09c3f3d448394e079a5e22461608d208d7b031c09a8f488b3f381c6974149829201b213fc39b0b3d02b672180511a5a02b410d802b00c2196c36e8ef304fe34a412c81bf0d7607e469e82b1080e100469d8d37212e298c0cc819508b234848348d2284ff390c69680ad043600ac03086630d7a196c36e8e910a4209fc69e8407080234ec69b807714c6116422d8d210262224448c82cd1a4634c40c98e1e84ff34b410d80ad04ba170c852827f047e34aa748cf651a6e100401d8d3c9d0704646904e69a0ce34aa72fc0a700c1396e05685c50835390e1d1839b198a3e046994e3f858234ba71ec13500d127765af86e9857634ba2cfced11a650a26178861b048e458414485710b6e16f42cf8d3c8d7f01d4891420f841e085423a8d268293052469746bb815a099c10a83a3230508de2e08525042e0964338807500e6002c6958d231d2207ec17a823d0d5e08dc36885710b4119c612c804f03e219e478981bd03861cec11e8d2b0b424194119857105e23ffa23acf0719890a0603b8670807701441d086bb0d7e27741108217043a33146978d291a4e00ec77b8d251a620634140906f001a0d047418d3709ae38f2140c6bb0d7e277410e8d2704423314697803b1a4a085c6948ef71a6206342e180ad04ba0a0411e80510dca3c3c39d86e11f8e01d42b884751a551afe35f8221042e08746628d2f1a52349c01d8ef71a4a0cd469846bf8d7609742e180ad226d1aee29183a104ba170c05686bb0d6e1afc78786e90e0a41bc1c685a508360d0425d8d371c7b0ffc69d4d739f0e04dc6974c5798ae3494097907e98af0624691813716592d363188d3c963714ac19e838e94e3052478c4959940e0c1c1868a7090bb315c6b94319969a2fa418c8b829097212c594832316c5212e18f831b1635212623684630bc905be0b7884b10b905be0b7884888d325642344e2d9ce62d32440c8e5110138a6345902e9c4f10a46f24a0786160c441828a069c4b447c6834d899c4a36241eb8d389c4b0f641e98d369c3f096c5404e0f814e3e1467541078242041a4a0c30b128122ee4b8830f1175383602380f699d70f4c20b4c018c3a30025dcc30b15492df6795841692130bac81748dd868a0dfa423c0110711084e4238219042633a2423cded043e33ba405c80b1212036446e416f82de211a472d20523fa2392173c2e703d12076109821919d52006400881d0352068c458481d92de068445c4801903a205c0d38800967f2cfc5be83191771382e49a88c312e138265ca830b154d381e0a4806e9c0b123424284d29bfb0064010837e9beb10b493d4de587623ae424f4dc98bba178429c4d9b9ba204846cd4dbb874a397a6dcc63b051536b62ee91709b533c2c7b790dc9b4b0ff41fb83ee9b43008400f82a699e713ec6794d9586e244ac8114d8d81d2415a6c3cd8704561b226c3c02302ba42ea6c2c377237135f61178d718116094a3a6cf390e992ba65748ac899ef02c40cc810495d30d8455c4a4782ce33da4f5c93f15d207744f545738ae649dc5234d5d9ee2298a681c30b10b53406334913299ff0fa46c74cf78142298c1ea9102977b2b3c1858bbc9343029c4d048918226007410648839106224444d4b6b815a2daa67ac5030b1108c6117823103d533ce5af854299e30c2c4284ced85b62754868811499bb428411a4cd384560bfa668c0191f1d248e4918022999b0f148c04ccb880e0ffc7ea4cb18c0616cc29d4c9f814a02a40568ce4992f012c0528257013531f6058818b1dd1319621490b092bb140c4ae4c5798fa315c6324c85818203142554c7f8b523f5263ec17118c931e60c680ab0cf531966a881691a89315e0b68dac989742345facbf51896271c2a689c29897151c2ac89cc97eb15542b08567194d2fc62b18cb097c308840324bd58056017a5e6c20b040e0b0c0e74bc3803a03ba05cc0b902092eae17a8162970f12640b04b8586920df25c0c34107152dfe013805e952f005c54b4b6f80ea01cc6a14b6b84ba3b744ee4a97803e0df2489c021003e2a5a47dc913101606a447d4b5f839a081248cc0c7022900e601c80f49207003400981f0902320445f0885d0346240a408c8111232068444d48118352069c4084b59878a12ba5a2c5df162746f42554afba14e188a56cc3cd09512af6024924e957713347e54a8ba176031c0114a8582f60582540c04b1ec129a601480b302d2028c26ec15109ba017a531c34107112966059818902a129160cc8f8c946b140c3de46538be6194c7914a3382b6488a22fca3305bd10ae058842b08bd28ce18b829a8357028c0d58f1700bd28c670a845b1c3528be2f085d905b5285614e8ff8942744647604a0b8f7a08bc7f849ef8b9609524f4d0a121d5277612e906a934f04744d349bb810e) (ReplayFast.packedGroup 6 0x3a341048a45080e34ea12fc88d1b9214e42ef80d0846f0fdc69c4149809e34847c283011a5205246628219009e348412f82b31a62025415e8521056208dc696832b07ee34e47958331009a1afc69590671a4601cc0f88679037e1cec1448d26846f101479b804f1a42097c1598d31046e34f2180c20904bd052600b8148857b097c158804f1a420254057801708060ff41fb8d3b1a6e34e40cc80771e5634bc15e8f010236019c83f8cc5058b048469242bd803e11641cc425f809e348404a80af003e100c1fe83f71a7634dc69c819900ee3cac78a84590732100c69d804f1a4206641fb8d391e5602bc04a83fd1a6e01dc78a89b10236013433d87050cf21cec2028d3d002e14840338cc5075a16fc20d84bb0b4908c635c8d24844b018400281f8841300747ac41eb88060ff469d849d1a6d069679b852b1bd23bf209bce4323063312086c2ed21b9013e0868d31018e032409b804f1a5e0bfc7c4419387fe34da09bcf2b1a72167c66280a31ed63492027c10d1a62013c69782bd18ad013e12f8d29009e031c6918073012a005c04d86790dc219ec34a8ee70e763c3c37881371a7a064c1fe83ff07ea34d469c852b034a004c872820f1a5a07ac2b886ad0b4107ae00e823b10860a2a0d2cf67198a04d40334193818e348c039809504be34a4027809b0d2a19ec37881371a7a1b8478780af002e007469b819304760bb486e8d3b08060fe469a8d390a563d946628d730216019a0c9cd371a7a01cc04a804f0cf61bc43708f0f0cf21cec2b8901d0326127469d840307f234d469c852b068216841c5840f0769064e00f801707720edc19f83d106fa34ca09bc0af003a101420384011a6a34ec69b849d21ba0d04104410d84be34a402780c71a4601cc0648095015e007418b8193021a04cc0d28695080a101c200867b1a6a34ec69b86f1093a43741a082ef026e0ee20d2c10d0266031c691819304be34a40278073012a026a0a8c62f0bc904ce79583fb1a7104360638d2303260c5c12f8d2901920254057801d1a7a04347958d3907ee0fe41fa8d351a7634dc295861d093a04cc3a586ef0b4e1d6c09bc571066634aa099cf2b1a720fe469d83f51a6e127434a86d902a2130c0b384d5034a461c692410d9a7a031c691819304be34a40278073012a07ac3708f0f02661164086846f1a6a2c6c84c8d3300d20e946624133818e348c03980950326097c694804f0cf21cec773801f026e34ec099852b073234d2099c61d062e097c69480c9018e025400e85a70ae20ccc69586a7056204cc08b4137880634d46978225026e045a112c25f1a5214ac02780c71a4601cc04a81930cf23b9c18b80cb0192005c00e82b1058a1a9c10081ff0bca34ac0df820f21d6349c69684fd0462423a0f5c25f1a52013c063852103d618243058117026615c42908d3d1a46064c03980950cf21cec2d3861d199634ea099c0c71a46064c18b825f1a52013c0648095003a0ccc69581c30a6e0894697823d0266331435f82111656349a0f5c5211a7a031c6918193062e097c694804f0196032404a8017003a179428184fb066634ac18081c305de14dc1128229047a15d469b86bf03d6349c1ff81dd1a7618cc30e8b828a6f01cc04a8f110ce50cce17d823a84bf38fc12f427f8a6214dc2f2420987720bb4759409584fe34f410485b5012a0b4e00e820684ff025400e820504d234c4374809484bf00741024209812a00741028095041234f41348f16821309fc0844209812a02bc00e83fb080a101c2008d391a6a34ec69b8209041a0ac411a825f1a42116c522827f9d1e298a12fc01d012a082410680c701960b4c1668d3113d23dca11ac3a304fe3312104c4051a6a100469b8341080e34ec1fd8d39012a02bc00f80170a420e841c586df0d2208241768ee521ba025c0678d22841316e429084011a6e101c69d84051a6a0254057801d047634ac1308d3106663db415880999fb6348204bc52f0411025669482651a62026419782671a7a100469b84051a6a0d042038d3b1d9234e412f8d2b04b234b41328d31012e0254057801f002e0bb477282f51a46127486e86930d321bc41dc90770ae234cc8b08d27037e19240158ed1198902661338d3d080234dc2028d350682101c69d8ec91a72097c69582591a5a09946988099012e0254057801d0c3616dc11a823b048e0bb417a8d271a4606fc24e90dd0d261a6432487250056130c66284d71ebd3b261338ec88d5f066c62b82bd1a6112f60c78f5683f71494133821903f61abc38286d1097909f62ba8d2a8383148400e80191e563ce46908119022609f4304811b21423a2c0e78d2b1a4e34a40358cc51de6070279ccf2b0a4201347c28f871a520734695807504c616fc33c873b0b4215d479c4f879f0a3e1c7a7c0771e713bce779865b1e9d3e1e133804d1e5606f437086790d521acc39d8201056634c4195833105da186c2d285bd051a08f41158f2f1a553e160cc84031a753dce1308d2a9ee309a43704f6f823606e22d8c28b0b620cc27b5c1310d7108fe03a823f1e253d8638284149e57029c0558f2a9ebf463c6924f5b87363e8279ed0a104753ce61fe8d369e6f02a40528f2b9a4a463c6624f178dd234c277ecd2f14e2349a775c45b07193ba60068d2b071e3b8629090a4897b099c10c840307ee0ff42d28d3b1a72)) (q (ReplayFast.packedGroup 6 0x3c3c03b84071a760eb479585b9032634a429980991d6e017c690811b1f520b1204cc59f198a002c001802d005634cc6938ed9038a387c15882cb0131064e2cf8cc5212a07f48788d3082930974370413787363dda056c26b1a7a101c69d80511e5607140e68d271a56095c05685c5047d02b608080ac826734b42e28f37080a0ff469e8d37040e07140e68d271a56087435841018332066c74140fd9dae349c015840507fa34f469b83ad043e16fc7078d3306860e642318bcd1a5d02560908e06811f04c408a404f8146349402781471a5d013e7958d39014608c2009c3a520dd00360c790968017002c69d80fd001634ec0478013029234d40278d21012a02bc00b83f91a720034692818b12ea33141ff80671a6e046c03b8f00801b04cc0058d3b020234b41fc8d39002600346948095029234d4295918f1c8633141ff8285051642641088d370b7a1b94693873b048e09f42d04133801634ec1fc8d39029234d40068d290a56023c009804f1a42025412f818b1a4a463c09b4101829234d40068d290a56002c69d808f0026013c6908095041e097c0c58d25231e0fe466286bb1a71004e0058d3b011e052469a804f1a420034694800b1a7602bc009818b020234948c784e7080e33141ff8d3d1a6e14ac1a083f91a723d9c3718e8d03723b1c69740138266013c690800d1a52004c69782b1032634c40a48d35001634ec0d28d23009a025433d86730da23c440cb81f503e6080469686311a7a419c19583311a560bb430d8f2f0b4a08f475142019bd2085411a8d2683eb003469481a51a46025435f8e68832f0ac42958b4c8027052469a800d1a52082469e83250a4e004a0c9c1491a6a013c690800d1a52013404a80af0566082469e83250dc219cc4d8865f0d52046c0098385070e064c8ab8225032e349a0c9c11b001a34a40278d21009a02bc00b81f50c8e01540c94013809e348404a80af1362046c02686e10d523c3c0068d29029234d40ff8201002606fc1c58d2700b6065a104c00d1a52002c69d81491a6a013c690804d012a02bc29581330dc226c478786a90236080400981bf07f20e2c6938d390746065e78c8cc4832701b466240fd880e34f2006c0fd001a052469a804f1a4202bc00e859f198a0e8c1698521071a1b8c7468205056209e478b40fd801a002c69d81491a6a013c6908095003a064c07e859f198a0ffc69b82090ca1064e0c9859f1989064e0278d21001634ec0478095015e00740998675032e34c400e82888267002c69d807703250036005800d1a75023e795800d87f234e2005c01d001634a47ac800b1a52023c0278d210332052469a845b034a348c06780cd012a02bc00e8a450d1a1b9c0998f1500ea01dc0068d2b1a6e0e3c17a8521232608342c282cf0bc904ce00e82bc811f002c694801d011e04cc15ec2bd0413148410341339a6204cc0a48d35015e013c690808f148a1a34373800b1a52066422d81a51a46033404a801d1e2a00341c78521064a083469e82d9205e181c30e87e68267052469a80af009e34840478a450d1a1b9c781800b1a52066422d804d012a04cc78a8e911dd104ce0d28d23019e2f3429082bc811f002c1048d288017013c690800b0566023c698400b829234d40998d3d0a56013c690819908b6025405782bd00163c52047c08f1a4a052469a81a51a46013c6908095015e005c1588d2f20ce0cc4695863500ea0c040518edc8603066422d88f71e01023e0a48d35026634f4295804f1a42066422d81a51a4602541808075011e002c69586890562419c6984301829234d40998d3d0a56013c690847506020af415882b3065634c223ac1a51a46055c8c78cc5029234d40998d3d0a56013c690819908b602541808f2b1a720fd469b82191e1606cc08d8ea48603052469a83011a5a013c690819908b602540578f0102363ea2099c133064b01dc2008d3682670c046968133009e34840cc81491a6a116c04a80af1e2a0ac415985b11a610c060278d210332052469a845b012a02bc00b8f37060233148c78d2508ea34f41928ef91e010c9600e807500ee34ac69b83250a6f160c11d44759e6e013c6908199029234d422d80950a56083c12f4325834a348c0a48d35009e348405782ed05ea34c41598a450d9a0c92180cf37009e34840cc81491a6a116c04a82150a4e097e6df8903071d08d65388cc4834b069469e8133034a34f40278d21032201cc0a48d35009a025433d86e70802101c1fd8d371a7634e41a0845b046a0e220d2c1491a6a097c694852b009e34840578301034a3cac15e8d3905660fe41fa8d311a7634dc7ae8da8834b052469a825f1a5214ac0278d21032201cc02680950cf219ec77386e708ea14dc696820f034a43946628013000a0e3c07f8eda8a6f013c690825f1a5211d41598d31029234d40c8809500e6013433c873b060214ac198861b0d5a169223ac1491a6a013c6908191012a01cc026867b0dce19e4773825f1a5214ac05789b103fe080400981bf0716349c02d84748603052469a825f1a5214ac0278d21032201cc0268095015e0ac415e86790cf63c5477386e708b6080469d801307f20e2c1d08d38857b052469a804f1a4202bc7958d3907f20fd469d8fdb1a6d097e12f82d285131ba4102425f809e05240a6825f026634840c880731a6a013404a80af0136) (ReplayFast.packedGroup 6 0x2bb40d48f25160d11ce569900515ea11cc6f3456f853a1792239cb05161211cc57e922b0f021cbc2628aed1d8a2aa2239c5ff09f615bc1ca84732242449c2f28a9300923b94796456f89f6101c90e41d78406075a2b6cf4b05f514ce3038bdb053a0ca4862452b87fa0faa262c63f160a251431e8567160d128e1dd8254893f188474f85c688eb11d465c8599197d11d62c98595196d11b665e8cc30b2233021c9cd9b1a090e3e6ee8da7024234421c3c77502250d4e1e58fcc864b076c0ee8af68603140c283823a84f3115413c42d389f649ea167c1fb05b50b166e58d97024233ba14bc3b1052e15da161cad3152629ec15fc31b1e450af67a381e885673efc2c6428988d62462133c3a704cd0a06076845520b109f60c581ac84b3048c53441c38386143475486b4847f08fc12c899684f3011c801837e84cf0f642898bfc84bf00740108c3520220dfa12cc993047e0d6c4c3423f92fa264a11bc80b046e035c06d883a846f21f406a8ac2846b010c7cd42318b264272114c183007e0602112c0450082061210fc0c102c1085601f808a84233ef41cc420f93221584615420d89b6479c24f420985263292100c2010a8a153c4c342019312156c4e141ff827e3bfa0fec63709a507e6117825283eb0d4c1e741f3903a33e410f8dee83e316a451a41eb86e6115a0e6c505072a14e20e1c01f003603ba0e0c1c101ae036447041c19216035456341bf896a31ca0d2cc7b0c56321a0cbc5db0bc60b620c9c3b120be128a0bac3b1203631920a4d01d170a161a099c6370065042621481748203289455f40fd8bfa123a056c3af1d5502a627b8cac813308bc2c64095857e18a41984063878a1632027c5e10bb20b5a01dc11b01e6179a012c0c11509004e0548148801f02ac398400b93ee16ea002c1c51c3d000e01d8d350006100c0128d3a8007002c69c803b1a6a004c0018d2904b2167c66282151e6e0014699802d07523d3c5404005807634d400980031a5209642cf8cc51e6e012c1a180051e9e1b82002c6a9001634e401d8d350b3e331400980031a52085479b840507fa34f469b85c300ee003c1cc8521000a19c4698400f8b3e331402580131e6e000c6948259007634d41fe8d3700ee19cc3488215009e34ac22c80631a62025430d8331065e0ac417682f503f2348c00781eb02a9025600980031a52096479b859f198a012c01d8d3507fa34dc03b867b0da208540058d39080a34f42e18f13047a013c69585a30ae2118c2368cdc80c7004c0018d2904b23cdc2cf8cc5009600ec69a83fd1a6e01dc33d8725042a100c69d90970d6e002c69c84051a7a170c30e875f098a34bc69284d5221d013e0058d39007634d400980031a5209642cf8cc5042a3cdc02580750386426c359873b07fa101469b8d3d0aea170c5b582290b460c6c7b18d30801700ec1fb8d34800b004c0018d2904b2167c66282151e6e012c00581f103fe001415882b31db6018c690403b8b3e33140098f37000634a412c82150a4e0732001c0031a720fd469b804f007634d2027c003046d00ee0018d3900760fe469d403b800634e4009859f198a0fec69e852304ba1dac012c04f1a5d000e009826b0b3e331411083ad012a04cc69a803b1a7a02b42038401041a34ec69b82b10202381c22d810914c6000c3738665004902562cf8cc5075a004c2e28221081609ac04a8d350a6a173c4c640958a42167c66283ad0026171479b803b1a7a101c2008d3b1a6e3d9478786e70dfe199472d8eef17c213547b78d248027004c696404f8d5e0664690402b96be3b6412940258746397a009c59f198a002c0098521034a00946948ed7032e349c015804f1a6a148c1d28d3d00c21004203865b1a6e34ec36e8a631a5e116c44886ce809f167c07e8cc4804b004c29285271a7a101469a40138b3e331400581930026086410f8d291a4e34bc76c81c505863bdc15c804f1c3e34cc1d580251a6a3f4c08d809503f900966998d311a7a100c1fe83f71a7618cc1f68d891801004e0c98d3d002606fc694401383e6064c69e859f198a009469a8dc9038234e41fa83f913ba34dc69d80131db2349c02781f480c7046c08940138b3e33141a080130dce199403b83a50c16040404c864b00c6028c08d81fd9f5234920e0c59f198a0e940058f2b03ea349c76c81c50c16387c6998137005a1b9c3328e5e804b002c1fb840307fa0e4c1cb8d391a7634dc0fe80250046080c0e041fd80ee167c66283f71a720eb42df8f2b0096397c70786630cca197c69987230e0a15bc2b68eef0836105c308850f1a4a13541e88379089e125413f81311a4206645408f7104c634c469582c705e20caa0f9c59f198a07cc6948ed71a4e065c0fa8d3501fb0fdc07e8d3883f7073c10341f58b3e33141d2802b00163f840308d370cb60ffc36e8d3b071a3bac70386ce83e7064c69e81bf84ce167c6628197039a34d41fb840307fa34e469d8d370b7e0eb414081fb032a066c0e18d231a6234ac17a908f037e349a0e6c3a50c89065e2cf804f1989064e2cf8cc507f634e479584050802101c69a8d371a763d9403b86e51e1e3b9c0cb81a51fc200ac6938ed71a52425477d81931a6234ac2db908f05ea0bc48b041a58b3e331410c821f1a523b5c693419787f634e42cf8cc5080234dc2028d351eca1b9c33286e51dce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f860768457008617525e6c5311091043e5e684b30bae043c2c785ad1632083a087c5d7021e2e0e31b820e821f1ad45c6810f08bf0e5c6e4410f979a12cc14d83170d6a1aa43058b83021e117c10181cd154a0b6423381470282491c2818be1145a2db25f0c4b30d6a1aa45b68b85970a00525c1caa50c22125a22fcbcd0c1614f4372845f158a083a554c6b5100215842b58aa91839083e5c1820e97b71ad4312831b16d92f362eb85af17992e0e2b58b8296db0c2c5b64bcd954a182c3088497021e2e7c5bc8bb9872e14e25cfc3970a792e36187830b119e15ac4554b858102061a5c1c55f13952dfe2378dac96f3177c298847896ef182c29e86e508de0b6a5bac5610ad62ee2552c63f0bad11de49b85611549117e259847708bd2dbe2cf845696db29cc2af8a7896d72efc2af8b8c96b712fc88645d796b615643088b6b0bad15b62b682de957f2afc17d4b6b8616414a5b2c29d17b60ca448c82de96b71a9c2b3861120a60c2c4b84b59861e0c4c547410b8216008a314c629145129761858a5c91bb3aac889804911b92d3621b8776968703040784b1b81020df2584c7651cf2056c8c684b32026178c813411d823a31f2583c5a3096e12fc6054b05810e060a57ecb5f16b52bd62da90e107fa3f52579ca9711c12bb65bb8309120d289e1888a2695c315546124adb9b32364c10d8cd495b305940c2491392260df23b7c14701d2115c82b876f00860df2569c28b049d2b3e48c8b2095973e0c0c34ac58c6e18d44854a498a122922561c36110bd2afe48c82d88f7b3efc3de48cf919e23b647683131505233e185830f119d2ac61fe84b0955306a44334a9f810e26ec0c283af191d2a4e0438252950b15842a3898894e32d6480c83c505ea29c2540c22f1fe20262519ca3311cd29ee2f188e694e3101c2c54363980e0d8c6144a69911a2b6401145b38b6628d2532c22b010e29941a3835107e12996516802305ea2ac252cd17f202608ac4464a4585762d7a51dc22f07f6162a512c08704a6061420f8eab077e0ffc1de8a251086267a512c01d0456059234bc2030d2d27b605f81149243248408a49eb867a0d924f4c1a909bd277604382548123024402f49d7831e06b24eac45514fd273e0238a64936308bc81082fd0bc20a7479d87bc931f10bc73a454b931e152c65485631861152e2ab854b1851263e4c789c90a92273a4d5c5e10bba178c86f853e9327264c5b6841116e9264e206841316f125f6852917492b30dc489649459266114c2cf490f8a02071428d45738ae627aa486c3eb1f9d1dd686c877515b5242e48586cb22be309c2b589c69217242c61d8bf113ad242e8ae915f0aba263a482d12106fd240e9018a8291ef2e641858aaa91cb01c403b8d4a8cf317b433c48e19ce2115a46fc9ab124522462f2888d887a10ec0114881976a0c2c56345d797ca175c5fb487da2da383428e484b808207b241ecc8d18da12ec659481d8282203622a80f29017142c11685888f3308bc1284797924e326a03fcf5b1fc601fa3bacaf3097e2b3a3b5cc6719211d7e25b84b518211d6e7398e7b24891d2e42190008e4b070440680db107d1c8e65e91af19851bbe1968ee5204d1ba61468e3288eb01d412b86e088db11d423646e58bba178429d46d1810e4032367c5f1096e188a35fc6bf154e15ac4a146cd920a155445946bf8aaa3c9a35dc8e51102243406a8aca8d6f044406846b58d6a158492b46b5a50a25c2359ce991c19195e04e86568d630c5c16c42658bc20b3a130c26504c23802357c89710b2069c40646a986360a6a353cbe506162bda18cc84b06311a2606481188cf717742f18f3c8cf317bc2f48b428bf712842fd8b548ceb0c2c1614671971a0c2c54f4663897e067a0bac4b5081a05d2075c2931911038e07180eb004509660c48258820f062c08346538be64612328c075192d16c600e85b08c97177c5b241cd8c120732324c23d12b1191e2818cb08c8b02745bf463382d22962318c177043d18be0388b6e8c530a844ea45c386962e7a2d8c017147516062f98580856b15c415a45a58abe45a22d1cc09183612ec609459f808a3afa2c1cf8308fe411205cc1910171136e021834507ce0df2262c5db22dd066e0cd861d216d11ce8848e4e864703b4072871285870c8c58286370b062c1c2628aed15262c2416184731612167c2628aed09b6160c4f68b068b3f2aa42cf8af50b0646a22cfc4c515da2a4c0d388df06462c1409985838c760c8c582457585ee46c47724473897612dc5698ae124360c0c8448a7a864725142b48aa8858712cc58485e9098a11cc22c84d30aea20f45548323160a243c2628aed08b22c2473b87650eda39e439787151d962b1446f842f05850c8e55484730646159458343239552131457684131612101c20183f91cce2bf4919855b15e90a5619182950ca515d65548575160a13142398aed1612104c2b28b070b061e0438a848b1589160e5498b05161213145768f231d5a0b844a283f904f615de1458e328aeb11cc31d8b070aea237c5548b070066157c57a42c3a1220b0a2bac4c515da39dc3b6872f182e2a4a239c4730c762c1c2ba883d08e616f45698a93098a2bb458487970f323b0458c829b0eda09a418b8ead06361cbc53d84db09b20a7463c8e950da20be477085a08aeb11cc31d8a93098a) (ReplayFast.packedGroup 6 0x6a44884775810a011c806473986be0d7443746598cb2247a37acbaf15811b361ab8a9e8d932a445ee46bf8d6a2d9c54a46b58606435a354c84b16c60c1454746798b26194a2a3ccb30a8e32ea324c7fd1fe61fe22e7c24d011916b64c782fe8ad72d6446d88f888ef0c2c4b942958e721aa2123c04502fd083e42184ac82df109c8584163886a299c46640fb940e192437a89de81a3055c0c080d109de438a054c0a9131a05bc0b180a901f5058e054898d02c605be3088133015216920b1c0a90d7e02a42b58553117903ee35f83130d9902a607d80a90c7e2bd44b340a98152058c0b7820f048e23a44b08845143d091e07d86b5061611da107c0fb232105be07d88ce82c72c0c07dc5d70c7e254431b856b0152184410784fb0066448447488451b0a03ec77288b3012e18dc33c8023204e057430987651cf2058c2c785ad222e1dd41858a5712dd058e31b8163048e2d7c2e783f70a79058e19886c881f7254410791210ad63bc407d8405012e184417285cb0b920944753898281f7025c05486370c2200cc27d8d8511d239c4422802305ca05bc89091271192058c24a80e301f5058e126897a81f700ac783853d080606dc0b1814b10ba03ec45c88b7115e22b414a88c082df0cb44229121224e13ec30489450bca032423f8959100206ec6e885e7129a05ba4c5cdbb1a2d260e4da8d0d074a393a107c55f041d25464a889378c6e184449b48c987fa23224a8c55f11a102a62eb80a90c2218dc01989510ad6233a4a8cb8d126a22c618988b091674484893804909f61824459493780664982459cf5123f502a6308890b0c6e18444858097116602a449b8c2b181a2cd45c9831f23a23ae249bc0a9041f15ac49b40a98ac2157c4bf820f1166025c2af856112a2464433c86130eca39e44a080a9231a2c2431f8b068153157c5b59253172e109405449418abe233a49bc9410d6922ce308890b0c6e083c4598aa50d6922ce04b855f0ac2464449b895112fe262c76084f70eca0c4c6568e791166109c4c190890966463435a4aa596ea25022d7c5af173d19ee28b867a952f0db428c4a13808201140c34097812e175e8d2830b0bad25de27d882e8baf175c2b28966812f18dc04b45e986de2a922ebc9670ad625da226c88d0951025e2eb898d089a025c27d860b108a2af2226c5d715c22afc2eb8ae10ad6159c555809709f6175c5708a130ad6159c6028869187a03642f4844c94272b8404b84fb0a320d5c2b385d7152e15ac6028c0f142630f254bc483152d113630987670e1214641ab844c95eb0c2c8d24ae18bae2b848d240c5818a29fa50eca1d128d2b8618589670aca25da084c29d02112afe2b38555139b3e2c57f498d939a18448b1898d0aaa30ba4e6c56b0aca154c4e64abd905e080c552851892cf259c2b38b98954b13ec1bb84e0952f48e42ebc63f0bad258600b837712c2211428c85df0bb22dba542c4fd1ef129e64b7830b127d27465ae8a88912b23ec0d081a7112919ee22785e48baf175c308867b012d22f618988bc92f733fc2e749618a3e146c1bb900892b33c64034851e92ab147c1b69010929712d464c493b908a0dc44ac85190a02038a33dc033119e15ac2a9867b1179175e2eb8611012e449c890804909f6182c49d848e8baf025c30584fb0bad24ee422882f04061382425c3030edf0c2c53c476b9d523de204bc0970b491b964b9830b128519ee18789728c4b189433d4197832e07ea358c42d08f11aa63b58c768cf7272c2aa8caa8c4b151c2b089d08b4b169454285a515c2261a2ebc5af177116b646083131295117621785e4866b40f43bd4147828e04c416d42c78bc60b2c23c4141861624ea087c94b061625ea04bc097053a175c0a085ad041e163c5ed40978bae05042d6820f0b1e2a94425810f0c160cd458c8625157e0c5c217809715390506552884b021e1ad42eb8141053a1b946e482c705720ff431b8c7f0cf6100c1079001157e390489e831b16e615ac4b04141954a212c08786b50bae050425983ff0c6e083c26986a916da1ad473e8b8c82832a94425810f0d6a182c2eb8637041e050419a86b104062bd48c9845d0a72177c28280e30ede115c20f81eb0b9e10240f6828509b6267a3b7c5df041e1ad43b7900107ea115c2e78a9706fa010c55e8253050911761078ec10eca1c442f4838307fa09fc8008423157e117435489548edf2afc3548b6c8d63182c54e83170d620a6a19acaa5021e2e0a0a0c10f0bae18dc552884b0c162bd43a58abf041e0a6c18b8b83153a0bec10188430d6a050416c90e30256376c5e683350812173471a41418c6e2bd43a58abf041e0a6c18b82fb0d6a2e0c0a38141179a14e42ef85050edd2f361fb827f0b9e39c44c7818701020a123b7cb8d0ede00525c1c61109292dde06a81a11ae92b7e6d181211a192afe1078b070ad6157c39c89b695530a7455f484b8c22043c552848e8d6318dc29e853b07fa177c254830b0ee9117e127884b04a108d61f5823507dd043e087842d0c16175c22f858f0b5a083c58c84b30d6214d423c82cb012d1ac62eb810f08be163c2d6820f0c2211fc1758625062e182c16b8b7f05a9117e08785d708fe2e0c22f861105d6182c55484b3053611ac3584aa98bae043c0e6863f16ee080c216860b179a40c423c8023059a2f840dd8aa915bd)) (q (ReplayFast.packedGroup 6 0x116c423913a92b700b402f89a101463732416c29514ad20a64ad882904f609c4416495b84ea09c442c494d929a256a483cddf074a338244bc017112d21ae5cd890710d62ddc55640399f0600e409c8ae684cf371c6a88dd304ce3762314c5db0c51050e20381428d77070435d8595046d21de26985bb10ee168c72e482588a2179a409c825102609dc40b498184562c9a132c5d904c9075e11581d692ff0a2c12a4335932226244bf89810b2a0cd25b3c8e9004607944aa4ac78c1a1a2c563802296cb07941bb851e925f183449746b785421ada59ac3fd07ee1e241f54afd89fa002a33dc68b0cf5136625d84d9209648aa514c5190a36012446f49f386da0dd4345494780d6084a496c979061e22fa457c15b05fe22bc7bd41e184f609c44f941dd83ba2bf449641dd83ba07844a348279dae28a21f8c3f10841065e300819705a9077e59a881303be209a567c9ed159d24be150892e91a7234c1e74b6381da273c22b46298bbe178c31443c3878626ea5aed00b143d0cd619a865296b32f245784b0197de0c2c58041ef83de2eda5a6cbf706162c2a391cc5506c2317a315c723194218ac61d4b3fa14235c259ac1e11ff92a7614e88fe8e4b143c39249f793ee25ea35bc4390d6d042e305868b153a0b64101810a964708ac3964b198b6a33d2365c5e311bd0af604389dd162a0af22d4c6cb0152184428785a90a95296e1bf828314b52c5604191d29253414c1888928961308b45494b0782ae0bfa508c13f028a415a459ca110bbe22ca534ca6714d129c62ba859e94230f1447348b3a22a101c666457580424782284c22f0a12282c7fc82fd0b9615d2457c3af237d21ee1e280991502177c53848759282223c459888f128222ba433c215133d218625f8e2688970d84225473990ea21ec1ad88668a0f1ce443041d78a0e075a2f6c4590bd914262848a1085030394140419b84d2066a25ec0ab09792b863038b6493c313dc6f2485b9afa2b8442d8017207627fc2f08161204124a64f089290ace293a57ec1df13e5193e12e864e95eb0f2c421444da49e1132563c111059d25f6303832912fa2f3a51bc5df146d09962ef826492230ddc1b78910956f005c0768ad883af0a7c0eb474d956e045416a40d19dca39c4011845501a1054675e8ac680c70f1488a8063045a008c44684af203203340a846578e9a195a570cd7d008607e2561c60923f52b068528ad2957f339c0c3488f9ff602a243cc88f076221e254bc3fd080a162a266cba717e60ec45e941638c0a2aec26681629203266c2ae8c5090bf268c62c855d18b9173e02085ce8613217c480830916d10d8e54b836285270a4c62849178bbe14241be845682c70ff40b148c586c22312475ccd11ea21432313c5d90c4e161a42fc30f060623aa42dcd7d007e07e2293c52710bd0ace01183cd056506860d0885b0352245a4d6c3fd0806400222ecfbf08b9216e42d81a1120125d661b8bff0762306244cc45512e9203e44c880e860f0c1c4d64abda002220a430c8611586219a4bac97505050fc61fa83f09523337c5488dd2860f0c1c1868b68956310dc90c43558bb617641aa4aab9e0e260a54fcc5d0b26317a54bca97153e3162552cb3f16460c6c18f8b14953f0d6c1af8c4c952f0d741af8c4090d3119c5584723989221a22a3c5470e4506860d181a117bd226644c81a710b52a461cf8dd4951302f41aa454d912a21522a3c5470a9a15646554a579e66320a508c3c30b19281e1ff858a93bf05f41f8429386c23172104c3c71f9903ae149820901d612d463a49bd827e019a26fc41309bd26ae1ca89aa90db218c43684b710c902f605e801f079d258e22a89628a7f212429f49b5888a2d3401149998a0637d21cbc3970811225e00f837e90e721cc2068413133121ce4de840f132921a661d8bff082230822d4c5a918fe2bf44ae485f90d2217c20888648a4f149c44b840f10e525861fe84052039127e2c9849e922b26d4677411f823e367a43bc9611229149e206841310ed14964ef85250a4e394a4efce150a4638724dace1507463862005c00b0b11263e4bd8f7d001525ee7df85888507011c1bf42439bda35541218e0080bb0a0c7a6805c92eb007c00d80f08ebf0fec29e45a3960e168c3af8c22800700a4013800292c3459c4b04951814606ba48fc91f075a0e9c683447388e6254488e8d0c92cf0dc421041bf88b6394a0d2c1bf034925869058c3c8c57103462841a598d2328c25f81a4837f18ac0df81a492a344141cd8d06928b081c16d491f9a1a0eac7244915985a30e2488d0090d16434247fd0710e26282247cc15b16891b362138eb11e62034c36648f39d4e33ba478c3b107bd23962148b8e91b70c3441348cd95120c4450848c9834220221ddc08707762772461c28b13b9200e1858802918347d447848bd861e22aa45ccd95204603b40729008916f444c9278eaa91670c2c8cf487f861e22a2401c30f10051c964618e0b03ba277a0e0c725038221fa457d1f1151d214e544831311e5202647f81a9122917ee404915b10a62f5a2d2c5d916f10b1e2ee82c68a9716942a545ed8bda17ea229c0a312e9031622980c48d2f141c34b45b1803e16c2456c4ff152d217603988e48d130b24344470d88621c32140c4510501212e0258eda84bf006412f400f831e003a404c8f91012) (ReplayFast.packedGroup 6 0x33ba16ec4551c26003c1ec8d551f0633bc1d4884c8593213c185883681d3115470982431c32110400780e91c2a07fc1fe8cef1c2e0b161d4802d13420f4c19f82c881d3115470982431c3211041cd833d058a03a4095813d027e08546cb8dcb19de35540168a1707b20b26880865c858b003c24a863b0a4d090e007824308aa0fd41fb842107f2385470d900103fe430416286710b46116c31a8d9702561252162c47f0c6e21b2139cd5d0c8909863228fbb1aa9090e1e88243027a0982121c3d1048609866e5844103fe11546778e130756028c016800f00be197436089eb0411090e22a83f513be06d2119c3a504130fdc70a41398272372a0d1c63b11ed057e49989d4801f003c6e5811b0ba103e66778027008e116420583450686385c70a8915148e3a4a07ac0bf13a9026e0508b7d00f901fe0478d96801f003c6778061823601ba012cf831aa9003e0ce811b00a6048c1628d79017e003c2378114801f0094029819d0d5e385400781231af20b1405f80a30236194c08a860d08b21194238807f1aaa00fc80489d51c2643040168fa10dce19940308a71128d01fe6d78e151c36028c0b58027017e045422c89d504b6384c7d08b930dbe01fc70b402580a60674357800f1c36063c0918d79058a02fc051804b023624641c38459004a3554038809b02ce068c7a5815f0932380463184c104c61b6470e870107f6100470c89151c2e0f5420a402582f6009413982148137246422c8e15017e009c04d8e1713aa096c7098a6307ae440a04dc91908b202fc4ea825b1c263e8436f807f8cd200c403dc3f51c31003e029819d0d5e386c0c781231af20b1405f80a30096046c2f185dd01ea355401380f905620b2414e829f1c222754709825b05ba38540078daf1dbe3f2448c8fcb02ce08241fa845900f6167c70c824300fd003e0138e1b031e028c0b58b931c2e38440138e1b0096003c03d8e0104c2026a03dc071046614dc11e8e1d00f609a435242dd88de24646d7816b17260a061fe8e1684b702fc4ea872882a70fdc70c40f980a6067408d8652801f003c708802700e2012c7d086df1e1e19a4370807b04b609a411e8e031c3a172c14340f580a606743578e1b031e048c6bc80a3009603d204dc2ef00e60c9c177807302a61a5404d40f5807e17842ee82c5017e046c329892105920a7414f82dd08b211bc70880f901de03d419d8e151b5e1154140807321820e247878e910dc2380413485371c39095e025818f09ae01d412b865108ea12f4350865f035e09ec5b64689831a062c70886891b2d225623388951c2922ce22c8f5a915b0ffc70b489588b211ac2298d969037171470c46af9b961abc677400f93aa384a000c04b0dfe1bec32f800f0002017a404ce190742385235ecdaf0d7a365a3b4c1351b2d1cbe67783a51c291ca61d58e128e2b04ac4f646af82360b14091846b13da35e2329cdcb19de0b1409186ab1af1192e48782048c4f056c4d8454d9166005226fc9cf0a39109604082548787180489384fb06ea27cc2f28891121e192a06ac8b51272035440d43bf90121aba1b6c8950a990b7634582dc80c7018c82b8b05018225540319057160a030445681e480c7018c32984fd06da24cc38a80e50c2a3a1a1b6c36d09fa46ec0f28b0900450db61b683c280c71c541e284df010e06143298715078a13f48dd8a0f084a19040318ad920ea033c2f283bf0c4d1c56329808709e24322212c087030a194c1e284fd084a033c64e4707944a230a329c8ad11d22d9c2e88653010e03840c28157019e03344cf86d10a2e469a329c8ad0ba206c4099808711d22d9c49d80e1030a055c06680cf0da2267c28b848f233a2afa2e8c4ef0371137e0438021003e006c1b683f1116d10960f288c2878b18ec09942bfa2e6172c2e68b150f790ace0ae82b2841b22ec4e389b7134a08343948e79057e25c2106c9c7136e269425d820d22f6265c21286790ca629bc4e2858f13863f541d783c5135e10a42df85d0884b27244d2877d0ed239da106c9c7136e269425d820d22f6265a106c9b7134a18d44e584bb130e08344ce863b138e25c420982bf0f021cbc4f484df103e06746c642bf8cf2194c79182bf084a2712106c9870c6a272c1068715138a1e0433c863b138d083631a89cb097625c410687071cf2194c79182bf084b163c18b8a0b12bd0836043842520a23a6c069835720ae432c4dd819d135e0ebc10647798be6164c65a41bf9cba06fc6d345f98bf217c45aa466d89761de2188c66d062226ca5c9c33f07ae41ec771807c971b00645e14b8380ea3e9a5bccb79074a0e846724b799bc60eb46714b778932134a4d5c0ed1ce126164d589b4866b0cd44c24b75837635d25b9c4fb0bfa3b6441745e98c1617a414e8fb8889311245514b6f88e62aca0f2c1e503c6008a435c0b12271000e001805e8297052c4c1886a96db028c0324a8f860a2dc22cccc31187e166461b4a178242268247dc05100ee1b82464c57303521c963928e0b151e076c50b4895823623ec44a81a317b1202640481a311922f725b5cbe51236069c6464b698092010c4cf43238646115a416cd0f093a335a14ac82d052a31ba483c907073a0eac6714aa189ee3a0414b871d0dee16fc5504ae7a14a002a556c0f31ae9295e1e9876093230e6c20b49898dae41da423c6830dba))) (q (q (ReplayFast.packedGroup 6 0x385c03283b30932087a078c16b172502ee0ff80bb19dd03861fe802c817f001c05f84eb1c3102fe0328215005a102c05f84550a5502fe0ff8cef017e02ec70940bf81c2019410a83d1007e00b41a18e0d06fe007405780bf0182365c6d7890502a90386003806510ae07fc677800f1e1a092c2728e031c0213ac70d84ef193e38646e583ad04ad00b600381ff19de13540168e19122a029c05d8e1308aa03c41e8841501c21bfa078c0bb1c26029c032800709aa003c6c789531aaa0d143228e170cca0f547b0402d9c2a001c03281ff09c6386c0168e1308aa03c40958d9708b6072435940f180ca33fc6aa8455008e001c2718e1b09da372c0078963168603c41f18daf190a385c0b5849d100d00b600384ed1b96138c70d81ff19de028c70a800f073e00b402f865b0dba211c7d08d9708b21c5205dc065000e135400780bb13423d543b04065800e1354007816700ca355401f817d02f6372c6d7818901f2384c0928e19015606b434f865f134226f467740f9800e13ac07c8ed119dd03e60328d5502fa372c0bd8daf0312001c26a800f02ce386405581ad0d461c1434f865f00a603e45b68bd51bda04142e78a1a820b0f4420a40f9875a3862032c00702ce135403c81051c2607fc67780f91b96049470c8065122a04e61a184551b4a254a032c09d001e191403286611c361a844eb412589d6001a07cc1ff19de009c0828e13008e059c003800f02ee36bc09c8d97024a13b470c80f9027a03a41e8905a827b11bc48a413989da33bc04e804b00e2049c70c8cef013a003c333865b20fa191470b83fd1229049e0c8800f0d061a3c3988ef5029e0c8415882ed06563842082c105013a027c09c8cee820b001c0828d9703fe059c26a800f19de3ebc70c84ed1b9609f4121869e820b001c0b384d5001e02fc0958f491c36049c6778faf1c3213b46e5818f035a1a7c32f825b0c8903a6322809d1f59004636e86830712004408240658156003c322865d0cd241f44564001831e02ac00786ff0e02000432f86a10c8a01945ea89511aaa09b46f68f0d1c05004e00980f681c333bc007865f0c8a01946aa8a1b1e52084a05dc3d107b208546aa400781d2003c0038e1303fe33bc05d8dcb027a124422c80e11c32268432d86dd0d063d6c70a846f1b2e02e46d781770369038607080e90176372c09e849108b2001c70981ff19de0fdc70a81ab0473196c36e8fa08357003c13040e183fe038205dc1ab03fe001c05d80e901e612140958d9704720fdc70a90c10ce2116c16ec3f91c3508e60d580071c26386417788ce835707fc67780bb000e384c0078167047238640d58faf1aa906ae1778167007e05ec6d7863b00e6062447b89bd0156003c677804b005a26840d5865b0e6209bc1458e02847302ec0ff8cef014608e46d782dd0cb61b5c31d83f908420fd470d83f71c2e38541e8892485bb001c70981ff19de09ce0078f088473001c70981ff19de00b40b3800f02f6355411c807d0cd6090e32f8f0884730f5c1fa8e168177001c70980e9091e125c743813f1b9633bc05d85bd047203a424b813f01c108e601680a308b2003c02f865b0cca1b7438282391c320fdc7d08e14847322547778e1a8177001c70980e9092e04fc677802d1d0e372c051812b1b2e123c22c80d3001e038402f865b0cba1a0c36081070e9e004405d890b0a1e441c1b483d1088e10843878e190eda39cc31540e1800e384c17781532181001e11c83f901d2001c248812b1b2e07fc67780e11c2a386c22d83a50ce108e60748007092204f46e5812b1b2e07fc67780e11c2a386448a845308b6386c70c848f0c7623dc2df80f7880e3872003c0f701c23854074845903fe33bc0038379047204f4242812b1b96365c2298e19084218dc0198e0c847303a407b8a7e800f11640708e1519de001c70c81c999de003c1f48d5507c6385c07ec3a504e5001e22c80e11c2a003c1d180071b9622542298e1b1b2e135c0958864800f003c0708e1508b243cc74680a7074603dc02380e9027a001c07886e702fa19943228d54800f0f4407b80e11c2a011c074800f14c60e2470b833b000e4114927828300be3554280865d048619a46d7807d0172059c7428d9681ef02fc6cb80c11b5e003c07b845901721a1433480e91d320f4444b80e11c2a03f424b8e87027e372c67780a308a638641f48fc11aa903f600784850bfe3bfc4998cef0a2e084c1d2881881ef03a444b80f701c238541ab8491091e04fc67786151266145c31a8213074a18ec19a88f681ef030c07480fc81c3011c0748f5306860dec1e880f71b5e0384706801d015e030c05f8d9702aa03f627d844501fa24ca0aac1910686003c1fe8399080610144b08e1708b2386c05c849d0d0a1a443758155076e0bb411d90be81c303a40238f5306860dec03181c91656038477f801d01d2011c7a9834306f6018c00782dd09fa084c00a823907fa101485f882285bb011c28d8f52839303a40238f530686008c80480e9008e3d4c12f81c910921e2424782818bfa25da07bc0e9008e0d0c1bd80c101ee05ec6d24243818205dc43e40e98486386414083d101d211fc16e42818486386422a8e1305de11040078327027e0a02193c2431c32115470982ef0882003c77f828199de00b44d0865d0d8227ac1b28e15067e0a02177c3a903fe) (ReplayFast.packedGroup 6 0x3b441198cee807b027401e800d1c7a33ba006c0011c2e000c0c780071af2003c02580290146017c32d86610dba1b5c00686a1035a0fec1fb8e1d1c2a0d045318b81096a166c1dc403d8006001c6bc800f1b2e00f467780290146017c32d8847041100f601e8069027a355467f83e9029e19c423f8f75090a0de40998420813b001c6bc816702e233fc6aa404d9a0219ca001ce1b0806000c16e808f122a004e7538d548007386c1fc800f000e35e470d809d19de00a4051805f0cca1c1432d865f009a100c70a8e19011e355402180031b2e062c00940039c3601340478d55008638640018671080638540008e170682003c0038d79013a33bc01480a300be196c36e838b0bee1994382865f00a201dc00981890d1206346d78e11018e41a420382d11c3a3d442948023037a190c05a80b71ed210aa009c0011c2e0d0436e838b00a201dc39880131c06101c70e8b830b2e38040748416813b3b44026408f800e35e40b880308117027c05188f31aa901361fc80011c2e100c70a83410006384c047804d0dfa1974045838b00a2067403b800f1c32256c0558ceb19de0274339818903161af204ec59701ed023e70980011c2e001c6bc800f09aa138c70c80ab07a600b420a8cef0dfa1c0433486a1226635544868f8302ce04d413e8d968117000c0008e17080638541a086df1e1e1bfc02684d509c6386405583d3082901360038d79006a000470b804d07f23862026c6c10dd60f4c83b83670932143c56284d28007100c70a80011c2e001c6bc845908d6298c04e8d968003000c6e580011aaa001c6bc817107ea00c2000c00101b90046007804d00961e0c6cb813519dd000600083e51c320044709839b0006372c05583d1000e35e400783ff077a386c047818f09ae06b420a816702d21bec6d788471e96365a000c0031b96004470980071af2003c1fa8e1901560ff41ff84011c2a386c0478e1d0736063c26b81ad02ce05a47e7808b1b5e33bc00b89a11fa600040b0865b1dde126439085950985027674789a6811f037400780111c261a7c32f89a119de3c3c70d8f5b004b0384037400387ea386406e800f0022384c0128cef13421994382865b0dba197c053804b013a000c6aa8137015e365c047809b002e36bc039816b0022384c37084011c3a2e0c2cb825d1c02264470180e987a2424a057c09d00fe003c0088e13004a33bc4d0865b0d06064203fc0071af202bc058807e813b0044709800f013a196c4d08cef004b0514012409d88b2004470986dd0d063d6c70a84670356386a012c0250007463c07480790022384c0078cef013a000c2338e1b03563a343308f08800733bc22c80111c26001c0078e15218208e400140e9802203a48c7817681d30fd404d8d9707fe386c0038d7901620044709800f1c32028406ec3fd1c2902861cd807ba276116c34686e71f4100460038d79001e01ec6aa801107fa38541fa8e19006202840b8816d1b9636bc7c08cef122a000c32d809b1b2e211c0aa409b818e023a03dc07b07ce428c021808b068a0dec26d8441000e35e404d8cef0052059c1fe8e15001e0e8c053805f0cba19f406f80af11d2008a04dc04300d501f66ae805e8063003c01880dd009203a4677807d1c06286c463823d013503a601880dd009201aa06ec0311da205f403ec07d0515026e1208f411c0100c670c80071af200bc0078e131f5e00c4677866b1e1e19fc04d8f0701ba0ab46f6409b800e35e405880b31b2e36bc09a90e7123222cc70a407d8b7a386405080071af200bc074812d08b206d470a809b1c263e0403480111b9604d470b8d9707aa269c7ec807c836b02840038d79005e003c233846f1c36365c0d580b10d0a19a433e803100fa037c70983d1088200f47c8412d81d216f470c80a1000e35e40178079025a38541fe8e1707aa01f4333866f0dae1c1420c81b51f02100c6e584d71c3506d626a83fd1c2e38640078e1307da41dc24c81fd1c36135c25a8dcb028a21c2096c5bd1c32001c6bc802f025a384c04dc3d90736026a096ced101d316f470c80071af200bc0078cef1f5e384c0da864501d2196c33283d50e0a385c00883fd1c2a0554050841b001e3bbc4238dcb1b2e023c063812c836b38641d68cee8357001c6bc800f08b211bc67b8d9682fb33bc6f6800f1c06089c122401187fa01ec0be8cef002211fc034417d82fa100470a8459001e001c6bc802f0142017c32d86dd0a4a0e320c8d13b02a900468228d5502fa0d1470a8459007a019c1bd83d1000e35e40078f81026a372c6cb913303160044333417d868a102c22c80071af2245401e85831f0201a423f837b1aaa372c09a83d12266365c3358f03134d05de0038d791b5e05b4677800f1c263ebc03d416b832a05561ff8e1a825b0f6470980a1000e35e46d7816d016600bc007840d025a33bc3ac805f0cba19f47d8412d825a01a209ec13d1b2d053e09c8d96827b049409cc3f707f228c2092c0071af202c40b8802f001e269c3428e8d0cfa0c4406e4105934e365a07cc45908b6038448c8d9681e3365c058913a81c3116c3b440bf87a20f541bd80431aa902ee6cb8065826a01ba016c9a11eaa295a003c02d017e001c09c8e12800f001c0ff8cef017e3554013809d001e02ec70c84ed09c6372c70d80e11c2e0cfc1eb80f11b5e019412186ec80cb)) (q (ReplayFast.packedGroup 6 0x17e2001c96d061624f2000c01319de000c70983ab0052386c00080031c26001c6bc801319de003400781ab1d1a19844d08461004a3862014c00108ce0032012c0a5013900060018e13002633bc00680011c2e003c1fb84031c32386c1d489a1005a19c432d84b51311000e006802508b2100c70d83f71c3210143c4801319de000c6e580011c2e003c03f80290262246408b86291b5e12c424e83ad10c500a600684031c36004c67783f71c32029c70e8521000e35e401480011c2e01dc0078d97033200d40188e0304ba286c42540358332004c67780a71c3a012c0008e1700ee001c6bc800f1c0242fc5c182630cbe436c33984610e761bac2d385a1097e103c1db4031801a100c70d8d970332004c67780a71c3a012c0008e1700ee001c6bc800f0062196c32f86830d1e3dc44358e110562419c195810d1b5d00c600684031c36365c0cc801319de029c29080071af200a402580011c2e01dc007846100623844134819b0b7a103c143913f047a1dc46aa4031851618dc1979143066100960068153002633bc00683ad0ce200942378d96804b003c0098cef075a001c6bc8029014e017c32d8683001a2c440cc84031c35003601280031b963dac0064025901200d40018dcb02ce00c46aa8e19001a00940538036804b000470b80251c2a298c3738665006a000c6e581670062355400680071af2003c23080379e4233ba012c025006b000c6e5800d026206ca012c4590006372c00680011c2e001c6bc800f02ce00946778029026201fc04d8daf006a139c2768e1b1c3224540ca849d014e137201ac0030372372a012c4590006372c343800d801a004e001918f1b95004617a823a801b365c70a80011c2e001c6bc800f19de00a4006872f004a298a006ccef001a365c70a845b1c360e940038d790052000470b8e150682003c1fc8e19014e017c32d86650dba1b5c3828b81076a105c2c880f6801b001c6bc8d970162000470b8e15001e003470c80111c260f5c6aa8013218201ec16e40258dc61b9c746866501222c42009c0031b9600dc74440119b2e003470c8e150006372c0098d550022000470b800f027203f2009cd97001a38641e880031b9633fc276842107f618ec29e81330a9500361e880011c2e000c6e583d507a6355470980431b1e452c0b38daf001a029c008cf8119dd003620580071af2000470b8e1500a2000c6e58077001e3e0467789150052017c093865a8007001c6bc800f0006063c0068e19011e02ac26b8d550022384c00983d11b1e059c0d6869f1e0600d470a802501e100d6001800d1c32135c055808f1aaa0044709801307a2363c0b38043011a12cc0ce80011c2e001c6bc8343017e0df42209001030200d46cb811d005223ca01acedf018e3b9406881e51301004e006808f1aaa004c02588f28027000c0068e1909ae02ac0008e17031e01dc0038d79001e004c0b9869a802700340478d550022384c0018e1909ae02ac0c7800f0026365c01a8025080a387412e82631c06380401e914d0b7a059c20c869d03590096006808f1aaa38540129159122900960008e170682197c787800d1c3202ac0038d79001e0e24012846119dd00d6006808f1aaa004470980430006386426b80ab031e12cc00080071af2003c34f86ff035a06bc20c816702d209bc0448daf1c06092412680c71e96113487784a88027004c70186ad006900f6006808f1aaa098c89f8e00806b001c6bc80b10022384c006808f1aaa000c70c84d7015600040c7800f08321bfc38187011e061cec35089a7020644ec0d681af08b20ac470a8167063a1e248a68e11080a0cc42908e1d217e186c2ce4013800e35e40588003001a386426b80ab0002385c0c78077001e193c70e801308321bfc781913b080a3852009c00d10350046006808f1aaa000c70c84d70002385c007802d11e5003601e8e130002385c0038d79001a35541eb91330cd2004c104400d801a01f401e8003031e000470b80071af20fdc70a808b11f600d47818011218100d603e80071af200f470980350006063c0008e17001e022c47d8f0f0cbe017c531802519dd004e03e80011c2e000c0c7807700a2022c339400d801a000470b803d1c260cfc00180071af2003c6d7849d0c661a4c34c8f030de241ec1eb835b1aaa096467791591b2e04e405c400d800e35e401e8e13006a000c0008e17001e00346d780b302d2127404980de801b13ac03e80011c2e00f4709833f000e35e401a8003031e01dc006842107a20fdc70a805101161b843398f030db619a41b2913321823554008d15901f20412006c07d007a384c0008e170006063c03b800f001a00446aa804d002633bc02582430dc1004e0088012809b028c479401180fa00f470980011c2e000c0c78077000e35e404f817107ae0044026400d807a000c0008007001a02bc81d84570bbe10b431b85c90c76161c05480ea801b059c01e8e1319de0eac00640af807a384c0008e17001e107c7538d5507ae04f409a886e812744bc319407d80fa024c6778209004b00940014093807a384c104800f01260e0c7e983fb0a4901f604980071af200f470980350002385c00780af1b2e02d467780b71c2a430403e40b788de0eac33840b5817602be0038d79134e02bc6778125002502be7468661012600f41398e12813b3edc701403d807a) (ReplayFast.packedGroup 6 0x2dc306842d007e346c0f5870d00ce43443b5850d214207441298a9307d22b14023807f85d6084c09340478c1a26b423782df23b20cba01fc0190296021405b860d085a434447584568033052c23e8085016e10b403f80930032006c01f899f25061434023827f02e5011e049814b007e03b4023847b00fe11f430686b107f20fcc0b0409380fe052c23e8085016e1834216806708aa11ec8688093031a073c011850d01ca16940b589090c5a19020b5c60d085a021486880b70296073c286827f0b4a12cc011847b08fa18dc17581bb00da38a42e68317065e262c0b589e50996025c6eb83eb12e9063604290d100fe11f40b9c2eb145d024e04290d100fe024c077d147145d024e04290d10a0a0084103407f831a044405b860d085a01fc049877501dd024e0b9886680ff0214868818d0222052c05b807f171a03bc0e1803f04a611ec0a5847d016e11ac049821f0a6643ac32082cd0b5d024e3a5890a80ff02148688111029602dc306842d05823c7404990e905f201fc850846f241a100429e418d8222052c23e8085085a03b447f854a829711fc0a58085085a0b4c868850109fe2d9456340c7826603bc02280c6813b2aec04e8e5482e7006459f40858bc2064428c808482d32fcc5fd84cd24cd021623e809702d202140b9842d0322115c07682a10c1a29c423f829f053a178405b82eb031a06545808207033614920b4c08502e60a7c150842d0322115c0768023072a152a042c19105420a7c14e80b7010a05a20b9c42d02e60a7c0d0d23703d905ce14e80b703220a7c216886708ad0216042847f1a36008c077834b137505a623f819102d20a8414f829d0bc202dc0428d1b004603bc5158b05078205ca0cdc023080228aa0c8c47d03220a7c1508023122215d41a1829d0bc202dc306818d0a96065630b8fe50a7106360c68c4a83230a7c14e80b716d10216216808503d601144cf418d9b5a37240c4c407058d05a623d847f0371052e23e82ea816f02dc14f82a102d2052c1e480228297052c22a8169016e0a7c15085e100460e44515417d8b9210820b4c14b016e0a7407688ca82c321d40dd816905d6099a0a5c161085a052c0b080b7053a05dc43a847d061105de0408353156d058623d80b705420a7c68d924f08fe05847e68b2102e70a8414e816482c302dc14f82a102c2008c68d834308fa11fc2f0924f0b0e11ec14e887503762bb40b483fb00ce2de20b0c0b7053e0a8468d891103d9052e024845681c7286c48f8964816f43444cc847d09fa152a036c47d002e038c23f806d08f606ec8b980b705d6058443a81691ba62a446e385131d5d038e08882a1003e005c00e80e302961adc491847f08fa0bac05b902f05ea0c020b6c1dd149d052e00e845e80d7132426883f90806101c21c82a1002e00740db814b08fe121474c8897150a0554169806b003a081c0b68b7902e6025c4bc88bf034e26fa0b9c0970aae2c020b6c96503e6025c2cc414b81c6044400b8067029618642f389831099052e071801700ce04441758097029502de08882a1003a183405b416b90220a6c0b4c1a1101d038e071880c82c310e4150827f125d038e00f801d01c6225c40e8439054200741698a5282ab27cc28b88de82a711c4817414f830e232a09ecb23002904e625085ed18e904de10689ca824f06ec0938964825b07dc59b412b84f609c4525412790022de2092c30b01bd01460ad8050823b249c649410d97ce2be2084c3131009035e18588c081ab035406b80d9115502be0578030820b18ec50e4103854219da07ec3ff15e9023e2f5808e81f3288458540f789fa245a07ac46310d103c627d88e901362b0c4da829d130903a627c90b281bf037c49f40e18e121c6436640df81be2bbc2b48aa281bf288c06f8aeb01c207c476740e18c7602a457840df81be2bc449f85510c762bba06fc555127d037618180b8818f011c28f40bf9b42292205dc829102502e653b830b16c102de1758944814f2b9456b80a7157102d65028a4c8167340c01840af8616205a055c30b10a900c60558031107d02ae41a8569102900c641a863b1082154c018883a814f3194161409f8bb6178c2198826813b21e4452409b9666146a049c29d0ad9024667d8e23043637c2047c5f10bee31d2046ce371bfe086c688407d8c1a01f203dc63f00f61534930408b825603d2012c1df004902264548573034e1c9203fc91905123f1203ec2d71d2a0baa03dc6370c7e0ef4363808500f62a6c7e680870c7601f404b921480fb0cc46c3836b091d01ee43d8843249612a4800843b0d8e0214011807b0b9a093412f83ea80f7460425684a908761b1c0428d871756492c01190010bc6176c12781e3083e08d202fc15b0b2608c439b8223075e014653d82fe809b16d451a404b812e16a201ec097009600f4571804d111e49cc5358a9501521d6c18f84fd0b1e0a6c2c48a550966071c0118303249629f2026c03d15c610bc57b809714d6250454a8e730eca39e431c8b0d231a12cc80986b4809718e4586403d8c722c347608a95091220fc01e847b15a900f63b287111cf22d6c2c08a7d021229aa01bc03f018205ec077403583ee0002018c0a910660c0c41881f111b500b6024837c805302041284025905620e40ed881e802724a44e9400f9aee35ec10d8cce801b282486f40078bd6)))) (q (q (q (ReplayFast.packedGroup 6 0x1f043ff87ef0292403c25b871d0e3e1cf43c0918d0f4e0a7487482ff20420c5c12586490d9e44843ca40bd805a021c06e8159017a1f043ea87ff11ee10340778317063e0c6c3d390e90f6503be0ac808100e601dc6e18dbd01de0cba05ec081010e01cc05e814b02c203d41978dbc81eb104407a4161810e058420887d706361eaa0b0c07300ee01d46e18db1049210046d985c11b8905661fa8b7a82971ea41828790817b189c52c85b1168a12cc01f843b24d6052c3da87bf017a1f120a5c16100ee01d40a587d30f4217d418f91ca82973fd405e86f323d61e9206ec02d0102037406a80ef87fe296206ec7b9095e10f421d803f01b900b631a863b005a03bc0ad80d502b205f40ad8087029505f60408fbf0b0e1634116840714d103be31d8635010e01dc03880ef01aa058c379814902d70f740b5416382c61edc18187ac82c71c5c0398077201e2d4a077c02d0c7618d4040808702ae05cc0b184b309a611f40bb80f702f205ec3fe87ef0fb627ec077417b80e601dc03883dd017a1bcc58e87ec82f301cc03b80710ffe1fc43ee83dd1fee422a0bbc0730fa21fcc3fa87f703261fa20b9cfbf0131058e016863b0c6a01cc03b807502c61fcc3fa87f70fd2407c2c98745087e1c7c3ef8fe708fa04020b1c08700e601dc03880f7024e17fc23e81630ffe1fc43ee83dd1fee3f9a0b1c1630fda02f43f7416382ae0204039807700ea403c25b871d1c561bdc39e824b05ee0bd41158ff50c9228b48048f510a39049e04e81270f820c2c3cd409d80e601dc03887ff0fe21f9c1ee8ff71e6900b631d8635010e0ffc01680b901ee02740fa83cf003e0d440b2926b0b86031e06381610f89031e09380c70f81049e03b807107ba02f437987170fc5031e03987ef0f4e074c3f2409d81ee056c093402d813a0ffc040802d094e29a430a8e8a805b18d404e824b0ec605ec040808702c62d4c1ff80c700e600b43dd87af0fd61f8418d8bac818f3b7c1fe85ff104211e2016c06b049618ec0168b190f2900b60ec80c711c20d1401640c7818e05ae07a87b482c702040ab84010f790586185879e818f01dc03884f503aa0d842a287da813b18d431d80c7019a027206ac0dd0f7103360408157045e0134035898e813b031c066801f01390336063863b15a605e4040822d0b0a008c73f8c9c818f18d41ff863b02f6021c05c80f7024e03dc03b807102b62e8c1e78b1701aa170c06386f31fea0f7c44083610ff1031e38b8727018e03343f140b980ee01d43dc87f30fea1fdc80f873d0efe0c0c51c80b90f46056c300829d11a5052e07b8127824e05263e083030f65049e09387b106061efa093c0bd16a503de03b87b50faa1f5c3e990cd0f9e056c07ac3030f5503be3e487cd0f8e1f2c05e88f681ab115c81d8431079d03367f987ea818f01cc03b8fe71cda1f6205fc0d5015d02f603b807100ea40b41ee40b7835240fa02bc30b17b9015602b805512c902161878784808f2fac01bc047006e11fc23d8b20806f011c01b89b108fe011c2168b6301ca115401b808508fa04cc01f80bf00ce006405480bd0e960fe405b40bd8152043455980bd0a922c0205fcb050d72444a042c47b08fa021205ec6090e260e5454440b781ea0ba45b74037806e0064196845508f611fc023842d16c6019c23e803700320ba43208133232202dc234855f063102de71c83ab1a09011e23e847b008e021601b8640808f011c0bd80e501da11fc00c842d010a00ac77f863b0266172c05e80a91f7e25ec11680b70b0d02f61718f1b042629c4304854a816f008c117809d879a0592042c04702f6095407680e500fe008c31d847f018e15d2023c019008e11f4054847f05d211ec59685d502f23e0c2f380b2808f11f423f801905d210b422b847b006e19040198085008e006c1a283430692052404c817d2322019c4c14047885a115c1be804702ee48dc0fc408588f611fc04385d4806f18e4042809d016e11fc05e80370baa05dc043824901ee27e201bc0cd016e11fc0428019013a02fc302842d01da039401b80230b3e4552066c0b7010a006404e80bf085a2d8c06680e500d6008a066c47f0c722c8205ec0b708fe18e40428019013a02fc21680bd16c601ac01180e5164102f604280b708fe006404e80bf085a033405e8456819b03b4072803700fe008a05ec0bd016e021400c809d017e18140bb80f71226420c06682a703ca08b412740bd816e181421689dd00c6402c7c940b7919602760428a0f1589021631a8084812732540fb8b46810b02a400c921508fe058c23f86390372485431b8639010a1084043905708aa0fc2042d2150c6e11fc31c8019085a15ec3158605017a0ba46ec809d1caa13340d48b5880ff3d1412a406b8a1601aa036c1ed039601ae11689f8807f008c7728cd28033183400c842d1d16052c0d0401988fe006468d803f010a052c306842d00d60954021907122a20df44ee806c80d7024c01f814b09b6010c7c1808508f611f4306842d21a241c48a8837d07d2021c03f806b072d01fe296852f00fd024e2168019007e021423d847d016e183412990d11e7a024c4f2864107fe3182049c09301de09fc1758069051617344c1884d024e40bc2358408824f0b347d485e681df14f423780ee812727bc2dc8640808f2c6c22b403f803211ec0a5847d010a) (ReplayFast.packedGroup 6 0x17602e8313243d017690888d680930c34052805c805b2a7c62d4019805a2d42002c0bd0c7a006433884490092017c54180bd0c0218d455785f30976001442681a9060629cc30c8aa9062e2802002c0bd0916001200cc05f000a00645814049825e01c405e863b00ee001405e805f0c0244848938049108a19ea002c0bd0c76001403bceaf029223da038c30b1729001604c812f017a001460f8aa718063054038884d11b21c243958635186602dc5ca4071825e00145538a27017a017c1708099025e0014553863b00ee052c1828b7100e22b04506887680ef02f431a81e3017a017c170812f000a2a9c03b8a53053a2a3a03bc005025e02f431d8099154e21dc182807116e1001605e863b0132017c890863512ca001417084851c0a168c7838d0f04420a2c71a400580be448405a8077165602f4890860109f6449c31d896501820a341738005143501de890805f09f61244893804903c628a40aa868b1f2201dc0c481cc816b02f4890805f224e01243008491016a0ae44f98076816b13ec07782031451026605e809900be05dc893912100920f0c61a85e923210266757896502c2157447b405f82f223b40bc8177017a17f4541805f01aa0264757912709f6026c1b7830516ae287c4878976813346440bc805f01aa2c7c541829102962e742fa8b91017a18ec47b8099172e005427b8593006e19c425d8679219e1dec1d7875d1cfa239204cc17702f2017c06a8a83163e2e4405e85031d3a2e3c4988037013219c41d7848b016a213202fc17915062c7c5c8814b173a05dc0bd81631d5e24c414885f500be1b140c6405f82fa1c6c3a0805f171e109c0ac91ff16a2193418b83af029a1ccc17e8a81241e088c5cb8515215e0d5c4dd8b8880bf02f431d862711ee017c5cb418d8bea24c40be87350d02483c2218b4a82fb13cc27b8b970c4e28d404c8b8f0b1e0ebc6f5416382f605e42208a8302962e740bb84fb126202f431d88f700c6283c0b190252086239a0bdc1791205056625b815882f305e40a5861e82f325941858a5d0bea0c7c05e8b032322233c0bc8eaf0aba068a0bcc0bd0c76018c50788f701720b0c13d849e82ef04bc70441718e8205ae213868082c72e5c5c78b911b562e22097c161025e23da0b0c63b017905662138afa829718d405e41498aba2592097c55112c902f65598097025e2c0c8c88a0f017a2aca09dc081053a40844ff81571f7d02e605c80de825f02a4559404b845e012a094ca0f01d902f62d48eae80d7066422d80bc802718dc03580fb0c22004c05484fd1ff6026c5958f410b6e25ea07dc0a9141e16cc5fa406b812e02a407d806b040a191c31b898c824f2e841858ab481ef21cc4b240f5a50e38ca03bc4fb00ee3e4428c40ef89f614fa076c3c5015218ec90a40e789fa08bc8218f9881bb2f041858ad081ab2e2c06a8bb50ad225a206ac63b176e03545d8855512d1035654380d5176627d40f888d481ab15c431d80a9176d031e0f181d681833c64034851c8013002478240bd80123c5205cca3f13e102867bf8adc813b32bc5714085825204bc0c3402f8246063c0b888c7005e0c3479f40778c1243da03ac22f05664082039c361062a39aa025c06321860afc549402da1a642ba00dc0c113a9002606a804b00e600b4507801b001216a405e407381520022016c02d003501c61178afc8097025c004401b801202a4004801b00961eea00dc791060a1ea4507878c8013002400d878706261e4200dc00906160212004c0090f3a002418587c2801318f4004801b005b0c343c6878a803700243c6879080130354016800900362c140c2807300e2351409d81b8803700b4038807500360bd430c8d5880372c8c0ab802d001218ec00d88b7162a25fa00dc6350c76006c1f186d08037018c03b807100ea0fbc6ad885d147608ac00883fb1ace35bc1fc8d6d0c3a1ffc3e6855b0ff50026016807700e2006c004809d05c2358a04ec02d00e201dc00480751ab608ac117885d0022359c06e809d096618ec31a84d302ee0fe423e80f71ad605e420887c1063e1e9a04ec00900ee01c40168d6d00ea356c115822f10ba004431a8d67003618ec24280dd034a027407787b9063e1e8a004c01b02360374016800900e601c41fe80c7045e0ffc1fa81f517460f3c421801f06a249ac2e18119017235246a78d471a9a028469f40b981ba18d405c40c780360374016862f018e039c036863507fe0f3c42185c3017302e409380f681cf18d419840c780e201d41708d5880db1004505401b805a1754036802d10ba18ec03b807101ba18c403a8d5b05ea055c115822f05ee18d400d8a2d01da0a2c251401b80e201dc00d80c70e260d3c3ca85bb1ad2081c6ab40c780ee01c442e86311aa62ac408a84d31a8235b444181211dfe3322036c0dd005a06e431a83ff00da07d41e783510b8649ac0c180dd0c7602e406380f680db07e4507804500d90376016807300e201d406a815b207221740c18d43045616c40dc80e7078e008a06ad1790f220c0c3c7402d8c6a18ec01640bd86161e4a016c02d010e02f406e809d01ea035403b807102c61bcc0b5409d80e601dc3fb87f10fae02747fa847d0de6477c3ee40f5805a02f406e8081010e03d409287b881eb03bc810822f0bc20a944fb40ef80ee05ec3e790cd0fa5037603980770fea)) (q (ReplayFast.packedGroup 6 0x9c408684f503b217c404b830b03b603541b08515043e1ccc3138e790466188a04bc4f504b6037c28a821f0e66189c73c86cf000501ae076821f00d6056c74b822503d901ae02281d9005a03b4086800300d605340f780a5084e2312035c21f002201ac17f80970102091a053c2a5160d025e07682a303d90116008821f2186173405340118022092417a806b028d004610f80110006011417a806b03a2060a008c22f008a03b431f80970c360014115806b0932087c03d8231021a00b4111801104aa01e40588168808b0bd40358044812f01ac17a8045012e0bd40358147043e074611780ed05e208ac17a863f11f218dc2d8808100f6083c01f889106f20ffc2018354828f060c10f4097812e087a058c4f7076242bc1ae8380812f08bc31f863700f608e2022cb05043d004612581ed008a0042035c06b00ef18dc198406b8c7e01dc035826f053a0ca47d4826b033a0c5c0db8129012e04340d791f901be00b403d83390162074c36980a1209e1c6439f81df041222bc5dd800280ef01ac13783291f520c5c31f81b7012e01da05bc5630009025e14e822f0b56257440589ff040e17640a3407782520434016807b0162028418581c903fa03540ed8077012e418c118406b8c7e443c137806b043d02960b481da80d718dc19880b70c7e01ac31b8129014e029403d800504860de472483ad1a0d06260d7817586160722058c3ff0569029e02589e51d55029631f8145037101ae31f81b9028a18fc0db80a70c6e04a41fd841f07f20fd419882b100d601ec117858a80d70fdc12183791c5e39147268e4b1a0e09747b58e87014a36746bf80b100d5029e31b832e80ff087c03dc037014e021c137807b09a6210c4dd8b4900fe05ea053c26f02ea029c0b4c30b03bd029e0ba803702d204e401680ed021a13dc74e80a706160822053c02d000603ac21483b11f6a0c2c14780a682eb00dc076810d03b607f408a802d000a0d740ba8e9d000505a613780ed005a043427b81d1006e0a7474e800313b603ac2698429014e0c2c0e481db04b205a42f9886118ca3ed4138858f0e360aa4155860b0d2e1cd428a8d8b06ae26ac0c440a7800600b405381af03be1c7438f85f307621cf43c0862320c215f20e8c03704120c2c04b402d8cea0742009c013005909d60098900821b004c086427380263aea059c013016504e6009813882d3004c0b440a78026029a138c013160109be0098a5e84db004c391426980260c1a133c013169907be00981ee84c3004c5ac425f802624b212dc01315d1096600984cc84af004c42f4251802618aa122c0130525090e009836281d7004c0754241802611b211cc013151908d600982b68467004c629423180262b32116c01313a5087e0099214842b004c638421380262d02106c01318d508260098ad683fb004c5ef41f580262fda0f9c013188107ae0098b3a83bf004c55c41dd802631120edc013174d075e0098c5083ab004c53641d380262b220e8c01317e5073e0098b30839b004c59e41cb802627620e4c01317f5071e0098cc28387004c62a41bd802631d20dac01316a906ce0098c5e835f004c58741ad8026266a0d5c0131351069e00988e2834b004c4a441a3802625e20cdc013134506660098c5c832b0bd419740d181a208ea0c9ca67000506462178002831f063c528827b1431063e138827517d9063681d800283130c8c2f2417f952608ac368817b86d605ea0bec4a9000505ce8a9800280230944008817e805b316c620802d13c1055e00e8af28053055c1178173051600a20bdc37301a105e614e81e304562b045934177861604520b1c63b084105067258e47093a36d2099ccd9093a3452093c141022b025c31d8115177e2f142ae896a822b274408a8bc5119a025c00281270a9e0372093c4fb2242449c474809b0bd22dca08ac8cd022a2efc0318852822b04544b54097978e004e04b8012822b15845e3855d0c762f1207dc9ed022a10cc22b40e18bbe1b2a054c22f080e281a009c5d7002624dc0098611007b04cc09488ca802716a4009803d23ca02a45df803711a102a601e8b290bde00140708bd70c261d9438887670e32479400980a901f6000c74e86a881f712d42148e6d1d8615941d78be318fe2f92070c03d000a18fc2b28be4807b0c0c186803d000a18dc3b780fb0aca293a01ec8d10ad60d6400980a9000a15943548627007a18940f88cb2807b0c7c01b829b052a0c2c31f803c80270014308801301521bd45f588d10d52189c0b180030ece03843848773024d058e7608e2c82c302bc4a6839282970a2c50d4149800a10847c88aaa825f01bc66a40ef88e60012060c557000902d60378d0e800702d400280030c762f442b4896c817b156c00240b782761e6205ac0030c7600141858ae30ad224f204ec36f06ee1a2a03bcf23208e468a02ec54f000900ce09d81f8800700cc4f18637000500ce03b805d0006186c04e823d00660f8204ec077016a02747bf40b5816e02d403b89fd01522b745078a74816f0c0c03b861b000601740198bca816b01dc30d800300ba00cc51e40a1810e1b1a04ec61b000600cc02e4003800602a44fe4003800602742b389fc813b02745e88a41141e1afa04ec0a1013901de4fe80770b5102864fe8559014102662b4800480ef025c4fe4071881e001202fc35f0009) (ReplayFast.packedGroup 6 0xc5c008863f021a0cc414e82ff2042088c01684f700fa1d043a387450e6a1c2c36a86f9210e02840f381f301aa06641d883db0b8a0ce2035c317000e08a40c1818101a601d403c90270dde0a94801848300d501e603c8007006a004431f810d053a04ec17f802d044613dc03e87410e8a1c2c37c81e711e207ca03ec579215e069203ac035048501ae09c80350022043411a806b20421ef414780190b1e05d4310877b0d861c243ae82af0a22079c0f7406b802208d409c80070c7e00d4086802d09ee01ac147875d00321dec133830b202e0722035c035021a00b427b8011046a04e4003863f05fe088c00c806b0af240543a081bd140606d2035c07f005900fe2f1902105fe088c2ef85db062e0044003863f006a409c0358075007e10dc1a3843100ee0434016807d02ba091203ec141057620ba03bc02d021a09c4120808f202a151a01fc0110bc64084003806b00ea00d417f822b00ee020401f84ef1cfd01de0c18185036226ac062824305d6050203ac351018d01ae2f182ff010e299420e89cf07e50046003806b030606c40088173000601d4249406b800e020404a8193000601dc01f4011812a001e01a810d00d600b4003807b00fa1904008813d05fa43a417d82230bc617742f080a900060ebc1fe84b324ce3fa403682710e7a073c5d4877f0bea40da035c00700f608bc17e80110c81001e00380e900d608bc17e801104cd01ae056800700fa00d4086802d0202004400c806b02520ec40d5412980320bf411190e909ee01b47f481cf02e20352080c26701d316f432040a1855a0062003c641029a02840e2801100fa00d4086806d03fa001c01684f701d21c6c38e873d215e088c17c801900d60a740f7816b039d001e25b801103e22a045058a1504e20ebc2c78007123a403a074c3b1201e23d4735820d006e0402068c1c3036609b40ad40ad8142190203ec1c900db0c2c00c403580fa00d40948a0f005a018c036407f84ce0c2c2c981c880db00640d58267061607240d18de100da045203ec035025202b404a8640806b18e400c812900c6283c03f81af00fa00d45e788fd044603442dc827081a3163c01684f90af2099c18582610e8a076c07486f9076209ac47783dc806b01f4094807f0c72018c00c8a0f005a0a2c12782550456020406882711cde00d207ac1d703b609ec0d640d180c6180c2a085b919e60d0c0688f90810b062472a407d83c604a403f81af0c72018c507802d003203d4138820700fa00d61728273039600d40f5407d8c0e0a745e7832912fa0b7c03e8ae10496021207ac63901ea16e447e40f585160b9413982050842094478380f483970b940008271042e03a20d7c129035e0d5c25986390032283c0168063039606ac1d8826703de3ecc38e82610dee1d220e8c42703dd072e31c8a0f06ee0dbc316813d143d06be507806307fe18e400c802d0252072c1d8840307f206bc13885411e0e094468e8e6102b239920e5c063038b00640d5c30b03b501fe03f80ad80f602b40c980030bbe0d440d540e9838a03a439f875504ce290c13041c58b22099a0d7c4b309a206bc2c8830b03e906be27c8e2702ed06ae01f81e509bd02b603d80ac814318ec008850913ca028201ec03d0e71069e03a817c834b075c2c981c28313396424e8db6801b113c1b783770bfa13ec006897682f317ec05e83be82bb157413a81cb1bc206aa082c63b02ca05e4082815d02f202dc31d842106e2329a0bcc5bd02ba026421083710401057631e815c82d305944ab8099169d059602e80c114390576138805d018218fc50e415b884e2a82002c3a1000905661cf800480b301640024147875a001207ec3a50009016e02d800481f30e9c00240f1873a0012076c3ab000903ae209800481cf0e1400240c789320f3a058c49902c9000e2558002815b12b400140a9895e000a04fc4b100050256263800280ff133c001407b82b6000a03bc43b000501d621a800280e7031c0bc400d801a07ea028c42d013d012e52d8378807b143c2834019803218dc07c80990349006601e80f904de0064028826e8083102c056403d807a02f4086403d835e0104137803d01f23204028802d09f603e40ef88e901e2026c104804b1bc2000a025c88d00962c4a036c55101e209c2035c6370c7e01ea020c0630081006610f91f90c6e06bc008863f01be01fc0e989e51466000c00c82fd05f2053414e89e703a9006600889e51466000c31b91f90c7e01fc0e9813d01be00b4076810d09ee06bc111801903aa17d418f815905320a3c0a68332803300444f28a33000618dc31f807f03a6037c01680ed021a13dc0d790e90142053400c81de80a3014407c801100da2a02028ca0f20a9012e0ad821e808f241c002404590fe1c92020c1a7061e47e2019ce8b0341004631b8033002218fc03f4011806600445078046802318fc008863712ba09c402081f91dae02a42d5858b152e0f2c0758e2080830044019804500ee0a7417f813b10b63f3c12680410096057403a845d038a025450d825e809700cc31b8011008a01dc09d885b141e465a022c04b043d00ce31b821f008a01ac0198330808b0044035825300f2011401680ed021a18dc02880031f4a05340f780a5076201ca028c21f01fa0142035c63700d5025e206800480d70114008863f062e01ac073818912ba))) (q (q (ReplayFast.packedGroup 6 0x3432006c011001a01847c08d0d015e08846dc8e32801b004431e800d007a360c03080310026200c4604013802601a401e81870022343401e8013001a0184021807d0c763e4482b80e48027059c006849108b2376401e8d8300c200c45658d0d0026028c2378da30316269c781869f2269003600680e91c9e0184018804901ce02aa024c00700c20b22006c011090e001c01e863b00ce18d4024800d00da393c01f8f831f0217540bc8dd880cf00442438007007a063431a804980c201e4024403d807a115472480ed03fe343201ec011011601840799003010a18f424884630186392489380ed007a34341f9808300cd030e4ea827901860b4a042c08b08060ff41cc81ff1a1a03b40d38e4900360212074c011000e0ff42438061080618d455e8e588117393c77f803e80c300440308dd90c7a3dba030c0611a1a048c56f8d83011603bc237871481cb02ec37440d781ae00c2070c0eb153101b6201806c81b301a477f818c81a7004431e8b74814b070405240d19bf237dc0ac8ce8819f0de411f8e48819b03ac26c40c782ca2bfc04c8942818b026405b889e801b003400840b38c6a0042058c0110416437c2ef921c800b051c07c80051a25006605880b3018a03b400c8cda818b398424e8dc08167051c07c8132816302c40a380f91a3102c668f80ed1cc502b61fc840301dd02a607580711329029e01f8d0900fb00fc03e40a583760efc55640958132025405281651f1502960b28afe812b026404a805b016e029454a8af7035225640dc8cde814b004405b805b0bfa029404c830b01aa2f9406c84fb12b2449c0af8cce814b02640b289cd016e1a9c050c011001a449a04ac0990d91023e140801081033b6410291211bf901e603c888b113501e625f807880ff016c684407d828e393a03dc63b002101e625b888480ef058c00840758c7a0042036c3fd008101362f185ac80932ddc72c4041832205f2008c011043d009e1fe83f707d5008e1708485091618d43008027007e01046848d0d07fa03e4683834300461e22020c2e1090a122c31a860101da051c7248e4f06860e641fe8023880a1a5c02083ef00863d4c34580230216241427d85e5019e0cbc7a182fe80833e748908378804f18ec31e82e1023610841e8804107ee34240768e4507d2358401383fb1ca60a2c71882210b8209740248656808318f431d842107a20b8431a848507f2122c07880fd1a0e343c1f483e3198e342c020806b01ba013422d910b19aa1bc438a81310cde333c8998cde80d7148c1fd8d10809b037425f894a808310841f18d0b0c0201042ef85e10a0613ec282817d210a0a0c44b882d01622e1c383849a80830e0c1fd8538807f03f40028d0c806f026405e8136806b37742e08dce805b17842ee853b080a36b2001c003015100a671c81591c75001e23e821f08fa00dc134847d000d006668e849d1a3d004e7248d0d02b2393a008c00704dd000e1ff8002800f08b401a810d000e18dc05e8266800f001c31f8013002200b4198813b05161e62008c0110026001c0ca807b0c7e006423d803f005206642138040807f18fc14590c28053001c00c847b006a043427b801100f605340688593014a0ec476681ee803300640bb8013062e004403d814d06162eb40e44013800e004c23d801100f600a4214806d022900a6003801308f6004403d814d0c7e00d4086806b05f21cb42f1828f053a04e4014804d005a068401f404d89ee1d0c38d877d1d020132035c00708f6004403d814d0c7e00d40868223045e00b427b806b00fa1d1439e871f0efe3a040ee81c30ef2075a035c22b0053021c20e817b07e5004e008807b000e18fc01a810d00263fe40168029008300d408684f7002201ec0a680070c7e00640f7830b00fe0a5c76681db075e10747554029884e06642ae819a8027004403d81d1000e006400882f7053a01ec0a6863f00261c6c3be8041005a00a450583af0b1e3f9c0d980d5248a0732020c77d0eae1c6c740804d218609ac133807f094a01042e3404d838606940ed924503d5004e01a8019053a0434026802d09ee0c2c009404d800e00d431f810d04ce15140268270807f03340fc401383921a040e74011800e18fc01a810d0022004c17e90e905f6088c117822b00320a3c152802d09ee00fc03e87410e7a1c2c3bf807508f613bc035818080eb04e43a18429037a085408a8a39042501ae06981ef0616109c22581da807f021c58284f1030a06c41f988b7251229fa009c007007e004c2748b048027001c01f8075006a04344d8802d09ee18fc20384b3062e004403584230bb6177c2f182ff204e088c11580e100fa39c403b87450026050c38f816f148a069414580f51c6d01ae003803f00ea00d408689b1005a13dc31f84b3062e0044035801f014e01e437780190446040c03e80b30e821cf4385877f0102174c21386230365020600980d9089606aa03ac4e7045101ae003863f006a00fc4d884b3062e0434198802d053a2a7417f82710482088c32a8545038d00fe003803f00d62d8c01a807500f248f48138a9d0a9501e6072815680eb021c582817f09e2061474b80e5116d01ae00880070c7e00d4086806b010e2c1427881850362400c1f983ef01a60d5c4e78a7f075e3b940539021044600b47f487410e16079c12b406b80ea001c035819d006a) (ReplayFast.packedGroup 6 0xe3c4800100d2029a000c49100221244002800100c203ec03e8265065e0a7403c82db00a22b9c8528ac109720132000c00100f6000c00c8491002e03ac00683f70d7210841fd896701f60fe40df801f005220442ca836c805300140308a371172018c76b8ed500a233b4805868a803f37546ed845b1b21005e24880190006000403d8029002e2fe465d80570352039c59a83711baa021c0dd8f191171005e0148019000601ec00f80e717da06a400b401f8006006425d80290922000403d800500c2007c03b800d012e2e9418181a913260a7410881b91ba900a624880190006000403d88a3114e033c07384bb003f2cd41b88e5116ee06340ff80ac80331244000807b000a018400c84fd15ce18a4676856f013a03ec00ec32f00f9006603d85bb01160494428896f00b601bc688400380022ef408a8a6100f6037408a80030352006400bc017143900660758595001a1ae41fd8ddc8007124406e807b1112033c0758595166a0dc400683fb07f2394c7268e5d02b212dc06c8d108003006424884410006221c450889301ce12ec0578001016a39441fe878907ee395c72582c500190006248800500c22ddc201819101b207ec0198d0921ea0002001c00317d2067c0d48017021d000e2488019000625c408a8bd700b6039c25d80b516ee100c06c8d08800712440028061003a2ddc0c881fb0e9a0cbc00182f305120b3a00ec4910032007400f80c11349007e07380850976010406c89b707fa01fa00ec1b91bb606a44db805b016900666458be3113a06a44e1801780b606e40378cde800b01ec01580050072019c089801d0d562cb40038065040a052c59080be800b001400b80650296059423b80c6800b005c044804300ca00ac04780190a7a0fec08c800d112e001200cc02b011241a400b808f008601941fb80190231005e00b80b30661005e01581190056022410580490166010c032801d002e007c06480cb151609fc2f284fb112e030c04180288113045c015406580ca00aa00cc3fd0196225c2018019013d021e0dc80468103449c003807b029101c61b68d7480af067c21080e1001900fe0038039014900ae040809300f600fc03a808914f203d406f808700561084006805700e215fa043c28d03d215cc04c8df302562f72015ca11010e00ac0a54099851a07a42b987531be5022603a808114f201d404080df00f6035c6784081812600fc03a8089015202040038039013201ec058828b00de06e405c83bb015502e68908ed9143502c621080b9001902060548089012601ec01f8075010212440588421019e003402d809701d6310c59c80ff025d02c601f807501260224054808100f601bc058814a81570a340f48025015606a402d8dc7231e33a2058cb5f00ea00fc049808901520204248912900f60124145806f0372430c86f88250049020603d804301622d7c06a84210516034c86180f51db202041fb80d1015609ec0728cfc81ab02c4021807b001a03ac07780f901aa03a414680ab1be60c2c0f040f9a242018c5928f1e81df01ec05c40b180f602c205cc30b017103a63838eab22260d1414140d591ba07a2058c28b01a6286a054c09300f62874075800d07ee1d7c02483fb01610226044894f00f602645974089815203540038043022a022407480ff00b604ba044c09300f601d450e8089225202f44b840a9812602a407780af00f62874075800d051600e408a80b3021e0fe425d866d0b8238d2077c09900f603bc07ac64b011d03be05b8be481d301ec04c88588153110403d80750152287406bc11b012902a608d809300f600fc03a806f0372179c8018ed301660cc404a8161017a28b44b884fb0135024e03a80a900f61084006809304160002054c07b0166035c198820b0516287401f8165040205a403180a92179035e06b820b0295039671881591c5d035e037803f01a704fc0a280d28127024c06b808901d604b462340d7943a313c0fb8b388127025c03880931439034e75381868177010c037402583d2009405d8df2819f010c2108527001900fe03d902b013200fa045c08b033d033607591b2817f03cc0dd80bf100235d201dc1bb014a0334037803b01ad033607980d3100215742fd40c39c8a03f4683402980523412055c32502d902a60c7892b12e609dc50e408b823a16543cb408981521084006407380f601cc00a4085896a198a01fc03f117a24d2041caa500be0c62008c1050021008e011801080fb065c0084079a4d60042036d21d0021019e240801080c3180400840498bfa0042021c48b002100fe18588b0807b18640084039890a0042006c011001a00fc01e8038807f0044021800100723c1c686803f1c9e100c20286350662270410c810e807f00e4783803e808700e40068ed9002200f678380228073004431d8577007208746fd4039802200342428127002200e431d9121143a0034246803d00ba26e201ec0110c7628743728011019a18d40874039807219646fd8039007a343410d82851c6500f6008800d091a04fc75381451bb2061c04440399bf60034030823d007a38cc0218d650072343409a813f028a368c6c18dd903160cdc8a04039843600e2021cea71a1a086c03d8a1d0022003424684850c6a00da01ecdb9002100e6008800d0916018406783d10cad004e01c85d4801b003472480ed00de)) (q (ReplayFast.packedGroup 5 0x1ec14581b900f6001400c800d0842006c10182cb003a177c27d8503002a430c009823a803b001403081531241006e0028061009e150c2378920803301ec00280610816149c00c84fb01f214ea00cc2bd0029005e000800b0006003c00881b9000a018416c82a100f6005c1c785e713aa389404a8a1d01da17041458cfc802f001403082d90c1e01ec6e48017072a38a404d8a1305161094012401789220ff41fb80cf1d563a8400ac28b004900461fd800f00160004008800500c20b5416b804f16fe2482008c001000614d4053400f8016000403d8005001e108435c832f0022080c14580130bbe00541fb806c802b0fec0074013800a01e4921850316ba0eec00a40118002003c197800b000a450c008875e801f002c00280030002029c0078eb5002200b485a401188de2b3a007c00b000a000c05380010bbe003c231834d0a6a080c24883fd1faa114427081b9170a0cba007c0050c521194262400b800a002601180038006034c03740038002002c2b580bd0006000403d81b703fe0fe40058009001e0efc021813502a23b447538a1d1e0e017c00c83251bed003e03d81b7001e02ec0a8400f80be3b446e9400980f600fc41e8b6b1bb5000e000800b00f6000c021800902a2003c008891b01b62bda008c00900f602dc50e400f800201ec0018043001205440a2813f001635d45b5805f1da235fa004c0cd0019000e006807b00060022005cf072241002605d84908007033401f400180f6002400080390016000c68480a701e2007c210806b1a0e337c1b683e9030e006c0c14003800200e47c18007002601ec0008039000e03cc001805d007d002e000846308de00141328079002d0026010801d00a6000401c800708b2001403d86b905160fec014826500fa0044197808d044e0a7485282071092002c7698009001e01cc35d402980a60014030846503f6052a004c05900b6014c00282b1011a089c56d90a50122098c00480471bfa081a00ec01d07ee00860a3800c803b000401c801d00aa02ba00ec0fd0002116400282b1004211ac6cf801d003e3754051810702423bb2010c02100f600040029031005200ac03b80f7001900ae002803913aa36044f98375201202bc238811e80430004728801d004200a60768e448043007c6ea8039000e09e41bc83e91b0200bc6b0401f80721ae200ec053014d006600282b11b3a35fc6af87511ba5005e00e8004800300140008023000200140308135002e0a7483682da802f0004753813f231e053a008c00500c2004403e856f065d00460028ed70989000e0dd823700e1000603d84910002000c05d80a707320a2c010820701c5) (ReplayFast.packedGroup 3 0xf40598075000a0024001800500c200042ef846512410006000800d001606ec002807b00c2025405f8a1d1002001c0198dc7006e0112000c001011e000427d8003000a0b34165801c801b00c4005810880070004002800305aa450c197400380020014101800b0006000403d800f0142003400880c5015d00460dd85e7113205e40138046801b1084067800d012a03da007c00500f600ec24884fb2242449c04d81550101002e007800b000a000c000807b0022005c009801505161ae400d82cb003a177c28284fb0a62025450e8acf006a001c08887770096284c21288c901a10056002801b0596007429880a68027))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29577 : (runProg 6 (evenMask 217) (s29577,get4 s29577 0) p29577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h84 h90 h96 h100 h103 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u94 := (R u30 Z1500 30)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s29577 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4733 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,Z5215,Z943,Z943⟩,⟨(R u103 (R u71 Z2019 71) 103),(R Z5662 u100 100),(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R u121 Z3048 121),(R Z7568 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z290,Z4867,Z290,Z290⟩,⟨Z1206,(R Z5339 u90 90),Z1206,Z1206⟩,⟨(R u108 Z2274 108),Z5826,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3417⟩,⟨⟨Z512,(R Z4989 u96 96),Z512,Z512⟩,⟨(R Z1499 u125 125),(R Z5410 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2542 121),Z6833,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3692⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5129 u84 84) u100 100),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1764 u100 100),Z5564,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2758,(R Z7130 u28 28),Z2758,Z2758⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4763 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u52 Z989 52),(R Z5246 u96 96),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R (R Z2082 u72 72) u100 100),(R Z5691 u100 100),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7631,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4893,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),(R (R Z5355 u90 90) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5850,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3472⟩,⟨⟨Z551,(R Z5059 u84 84),Z551,Z551⟩,⟨Z1564,(R Z5432 u96 96),Z1564,Z1564⟩,⟨Z2613,Z6884,Z2613,Z2613⟩,Z3750⟩,⟨⟨Z770,(R Z5153 u84 84),Z770,Z770⟩,⟨(R u52 Z1824 52),(R Z5602 u96 96),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2848 u39 39),(R Z7251 u28 28),(R Z2848 u39 39),(R Z2848 u39 39)⟩,Z4327⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4797 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,Z5289,Z1079,Z1079⟩,⟨Z2136,Z5715,Z2136,Z2136⟩,⟨(R u128 (R Z3315 u96 96) 128),(R Z7738 u28 28),(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4920 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,(R Z5376 u90 90),Z1375,Z1375⟩,⟨(R Z2423 u39 39),Z5871,(R Z2423 u39 39),(R Z2423 u39 39)⟩,Z3560⟩,⟨⟨(R u108 Z588 108),(R (R Z5082 u84 84) u90 90),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u1 Z1672 1),Z5479,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2664 u116 116),Z6911,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3805⟩,⟨⟨(R u1 Z817 1),(R Z5177 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1902,(R Z5620 u96 96),Z1902,Z1902⟩,⟨(R u52 Z2885 52),Z7372,(R u52 Z2885 52),(R u52 Z2885 52)⟩,(R Z4459 u96 96)⟩⟩,⟨⟨⟨Z164,(R Z4839 u100 100),Z164,Z164⟩,⟨(R u7 Z1143 7),(R Z5318 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2216 108),Z5790,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3355,Z7803,Z3355,Z3355⟩⟩,⟨⟨Z467,(R Z4949 u90 90),Z467,Z467⟩,⟨Z1430,(R Z5393 u90 90),Z1430,Z1430⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6785,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3645⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5111 u84 84),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1729,(R Z5514 u96 96),Z1729,Z1729⟩,⟨(R u52 Z2681 52),(R Z6994 u28 28),(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3840⟩,⟨⟨Z882,(R (R Z5196 u90 90) u100 100),Z882,Z882⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5637 u96 96),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),Z7463,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4599⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4745,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z967 u67 67) u84 84),Z5233,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u103 Z2024 103),(R Z5672 u100 100),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u121 Z3058 121),Z7582,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4873,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R Z5343 u90 90) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R u108 Z2281 108),Z5837,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3427⟩,⟨⟨Z519,Z5016,Z519,Z519⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5414 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u121 Z2550 121),(R Z6841 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3708⟩,⟨⟨(R u7 Z707 7),(R (R Z5133 u84 84) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1787 u39 39),(R (R Z5587 u96 96) u100 100),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7158,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4189 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4771 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1049,(R Z5256 u100 100),Z1049,Z1049⟩,⟨(R u57 Z2095 57),(R Z5696 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z3244 128),(R Z7651 u28 28),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4904 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u30 Z1293 30),(R (R Z5359 u90 90) u100 100),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5855,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3501⟩,⟨⟨Z575,(R Z5067 u84 84),Z575,Z575⟩,⟨Z1592,(R Z5437 u96 96),Z1592,Z1592⟩,⟨Z2625,Z6888,Z2625,Z2625⟩,Z3758⟩,⟨⟨Z777,(R Z5163 u84 84),Z777,Z777⟩,⟨Z1831,(R Z5608 u96 96),Z1831,Z1831⟩,⟨Z2852,Z7262,Z2852,Z2852⟩,(R Z4371 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4812,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,Z5293,Z1105,Z1105⟩,⟨(R (R Z2160 u44 44) u58 58),Z5736,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3321,(R Z7743 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z427 65),(R Z4937 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,(R Z5380 u90 90),Z1379,Z1379⟩,⟨(R u103 Z2432 103),Z6725,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3575⟩,⟨⟨(R u108 Z592 108),(R (R Z5086 u84 84) u90 90),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u65 Z1695 65),Z5493,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2669 52),Z6925,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3818⟩,⟨⟨(R u65 Z845 65),(R Z5181 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z1909 103),(R Z5625 u96 96),(R u103 Z1909 103),(R u103 Z1909 103)⟩,⟨(R u128 Z2912 128),Z7412,(R u128 Z2912 128),(R u128 Z2912 128)⟩,(R Z4487 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R Z4846 u100 100),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R u7 Z1149 7),(R Z5323 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2221 108),Z5799,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3373,Z7831,Z3373,Z3373⟩⟩,⟨⟨Z479,(R Z4966 u96 96),Z479,Z479⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5397 u90 90),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u128 Z2490 128),(R Z6796 u28 28),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3661⟩,⟨⟨Z653,(R (R Z5117 u84 84) u96 96),Z653,Z653⟩,⟨Z1736,(R Z5519 u96 96),Z1736,Z1736⟩,⟨(R u52 Z2685 52),Z7016,(R u52 Z2685 52),(R u52 Z2685 52)⟩,Z3860⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5200 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1963,(R Z5642 u96 96),Z1963,Z1963⟩,⟨(R u57 Z3019 57),Z7480,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4623⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4750,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z973,(R Z5238 u96 96),Z973,Z973⟩,⟨Z2044,(R Z5679 u100 100),Z2044,Z2044⟩,⟨Z3071,(R Z7588 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z304 7),Z4882,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1239 57),(R (R Z5347 u90 90) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R Z2290 u100 100) 108),Z5842,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,Z3443⟩,⟨⟨Z535,Z5036,Z535,Z535⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5419 u100 100),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2570,(R Z6847 u28 28),Z2570,Z2570⟩,Z3716⟩,⟨⟨(R u7 Z716 7),(R (R Z5137 u84 84) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u103 Z1802 103),(R (R Z5591 u96 96) u100 100),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2826,(R Z7192 u28 28),Z2826,Z2826⟩,(R (R Z4263 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4785 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1067,Z5267,Z1067,Z1067⟩,⟨(R u121 Z2117 121),(R Z5700 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3257,(R Z7690 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4908 u84 84) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,(R Z5363 u90 90),Z1341,Z1341⟩,⟨(R Z2347 u125 125),Z5860,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3519⟩,⟨⟨(R u108 Z579 108),(R Z5072 u84 84),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z5441 u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2655,Z6892,Z2655,Z2655⟩,Z3763⟩,⟨⟨Z797,(R Z5167 u84 84),Z797,Z797⟩,⟨Z1879,(R Z5612 u96 96),Z1879,Z1879⟩,⟨(R u103 Z2859 103),Z7338,(R u103 Z2859 103),(R u103 Z2859 103)⟩,Z4407⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4831 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5304,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u108 Z2166 108),Z5750,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3328,(R Z7751 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z436,(R Z4941 u90 90),Z436,Z436⟩,⟨Z1386,(R Z5385 u90 90),Z1386,Z1386⟩,⟨(R u103 Z2444 103),Z6751,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3613⟩,⟨⟨Z621,(R (R Z5090 u84 84) u100 100),Z621,Z621⟩,⟨(R u65 Z1703 65),Z5502,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2673 52),(R Z6936 u28 28),(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3825⟩,⟨⟨(R u65 Z853 65),(R Z5186 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,(R Z5629 u96 96),Z1924,Z1924⟩,⟨(R u57 Z2939 57),(R Z7444 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4527⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4850,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1193,(R (R Z5327 u90 90) u96 96),Z1193,Z1193⟩,⟨(R u108 Z2225 108),Z5814,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3382⟩,⟨⟨Z488,(R Z4981 u96 96),Z488,Z488⟩,⟨Z1484,(R Z5401 u90 90),Z1484,Z1484⟩,⟨(R u128 Z2500 128),Z6809,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3670⟩,⟨⟨Z663,(R (R Z5121 u84 84) u96 96),Z663,Z663⟩,⟨Z1755,(R Z5527 u100 100),Z1755,Z1755⟩,⟨Z2719,(R Z7043 u28 28),Z2719,Z2719⟩,Z3866⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5204 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5646 u96 96),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z3029 57),(R Z7502 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4756 u84 84) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 Z980 52),(R Z5242 u96 96),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R Z2054 u39 39),(R Z5685 u100 100),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u128 (R u108 Z3116 108) 128),(R Z7592 u28 28),(R u128 (R u108 Z3116 108) 128),(R u128 (R u108 Z3116 108) 128)⟩⟩,⟨⟨(R u7 Z314 7),Z4887,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1251 57),(R (R Z5351 u90 90) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2295,Z5846,Z2295,Z2295⟩,Z3449⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5041,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1554,Z5424,Z1554,Z1554⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6860,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3735⟩,⟨⟨(R u7 Z723 7),(R Z5145 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5595 u96 96) u100 100),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2836,(R Z7238 u28 28),Z2836,Z2836⟩,(R Z4299 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4793 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1074 u69 69),Z5284,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u121 Z2125 121),(R Z5704 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 (R u126 Z3293 126) 128),(R Z7733 u28 28),(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4914 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1369,(R Z5371 u90 90),Z1369,Z1369⟩,⟨Z2405,Z5866,Z2405,Z2405⟩,Z3546⟩,⟨⟨Z583,(R (R Z5078 u84 84) u90 90),Z583,Z583⟩,⟨(R (R Z1631 u28 28) u64 64),Z5461,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2660 u116 116),Z6896,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3782⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u96 96),(R Z5173 u84 84),(R (R (R Z809 u72 72) u79 79) u96 96),(R (R (R Z809 u72 72) u79 79) u96 96)⟩,⟨(R Z1897 u39 39),(R Z5616 u96 96),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u103 Z2868 103),(R Z7359 u28 28),(R u103 Z2868 103),(R u103 Z2868 103)⟩,(R Z4443 u96 96)⟩⟩,⟨⟨⟨Z160,(R Z4835 u96 96),Z160,Z160⟩,⟨(R u7 Z1135 7),(R Z5313 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2189,Z5777,Z2189,Z2189⟩,⟨Z3341,(R Z7760 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z456,(R Z4945 u90 90),Z456,Z456⟩,⟨Z1390,(R Z5389 u90 90),Z1390,Z1390⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6771,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3633⟩,⟨⟨Z632,(R Z5101 u84 84),Z632,Z632⟩,⟨Z1720,(R Z5510 u96 96),Z1720,Z1720⟩,⟨(R u52 Z2677 52),(R Z6972 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3830⟩,⟨⟨Z864,(R Z5192 u84 84),Z864,Z864⟩,⟨Z1937,(R Z5633 u96 96),Z1937,Z1937⟩,⟨(R u121 Z2955 121),(R Z7448 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4555⟩⟩,⟨⟨⟨Z247,Z4857,Z247,Z247⟩,⟨Z1198,(R Z5334 u90 90),Z1198,Z1198⟩,⟨Z2241,Z5818,Z2241,Z2241⟩,Z3388⟩,⟨⟨(R Z492 u90 90),(R Z4985 u96 96),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5406 u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2518 57),Z6817,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3677⟩,⟨⟨Z680,(R (R Z5125 u84 84) u96 96),Z680,Z680⟩,⟨(R Z1759 u100 100),Z5539,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7097 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3881⟩,⟨⟨Z938,(R Z5209 u96 96),Z938,Z938⟩,⟨(R u103 (R u71 Z2012 71) 103),(R Z5651 u96 96),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R u57 Z3033 57),(R Z7524 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4735 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,Z5218,Z958,Z958⟩,⟨(R u103 (R u71 Z2021 71) 103),(R Z5667 u100 100),(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R u121 Z3055 121),(R Z7578 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z291,Z4868,Z291,Z291⟩,⟨Z1207,(R (R (R Z5340 u90 90) u96 96) u100 100),Z1207,Z1207⟩,⟨(R u108 Z2275 108),Z5827,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3422⟩,⟨⟨Z514,(R Z4990 u96 96),Z514,Z514⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5411 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u121 Z2544 121),Z6836,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3694⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5130 u84 84) u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1765,Z5576,Z1765,Z1765⟩,⟨Z2761,(R Z7132 u28 28),Z2761,Z2761⟩,Z3973⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4764 u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1023,(R Z5250 u100 100),Z1023,Z1023⟩,⟨Z2083,(R Z5692 u100 100),Z2083,Z2083⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7633 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4895,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),(R (R Z5356 u90 90) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5851,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3475⟩,⟨⟨Z557,(R (R Z5060 u84 84) u96 96),Z557,Z557⟩,⟨Z1566,(R Z5433 u96 96),Z1566,Z1566⟩,⟨(R u52 Z2619 52),Z6885,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3754⟩,⟨⟨Z771,(R Z5155 u84 84),Z771,Z771⟩,⟨Z1825,(R Z5603 u96 96),Z1825,Z1825⟩,⟨(R Z2849 u39 39),(R Z7252 u28 28),(R Z2849 u39 39),(R Z2849 u39 39)⟩,Z4343⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4798 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,Z5290,Z1082,Z1082⟩,⟨Z2145,Z5722,Z2145,Z2145⟩,⟨Z3317,(R Z7740 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z421 65),(R Z4921 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1376,(R Z5377 u90 90),Z1376,Z1376⟩,⟨(R Z2425 u39 39),Z5872,(R Z2425 u39 39),(R Z2425 u39 39)⟩,Z3564⟩,⟨⟨Z589,(R (R Z5083 u84 84) u90 90),Z589,Z589⟩,⟨(R u65 Z1689 65),Z5480,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,Z6920,Z2665,Z2665⟩,Z3806⟩,⟨⟨(R u1 Z823 1),(R Z5178 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1903,(R Z5621 u96 96),Z1903,Z1903⟩,⟨Z2888,Z7383,Z2888,Z2888⟩,(R Z4463 u96 96)⟩⟩,⟨⟨⟨Z165,(R Z4841 u100 100),Z165,Z165⟩,⟨(R u7 Z1145 7),(R Z5319 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2217 108),Z5793,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3357,Z7809,Z3357,Z3357⟩⟩,⟨⟨Z470,(R Z4950 u90 90),Z470,Z470⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5394 u90 90),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u108 Z2485 108),Z6786,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3647⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5113 u84 84),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1732,(R Z5515 u96 96),Z1732,Z1732⟩,⟨(R u52 Z2682 52),(R Z6995 u28 28),(R u52 Z2682 52),(R u52 Z2682 52)⟩,Z3854⟩,⟨⟨Z897,(R Z5197 u90 90),Z897,Z897⟩,⟨Z1951,(R Z5638 u96 96),Z1951,Z1951⟩,⟨(R u121 Z2963 121),Z7469,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4607⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4746,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5235 u96 96) u100 100),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2030,(R Z5673 u100 100),Z2030,Z2030⟩,⟨(R u121 Z3059 121),Z7583,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4875,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R Z5344 u90 90) u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R u108 Z2284 108),Z5838,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3428⟩,⟨⟨Z522,Z5018,Z522,Z522⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5415 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u121 Z2551 121),(R Z6842 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3710⟩,⟨⟨(R u7 Z710 7),(R (R Z5134 u84 84) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1788 u39 39),(R (R Z5588 u96 96) u100 100),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7160,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4778,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1054,Z5260,Z1054,Z1054⟩,⟨(R u57 Z2099 57),(R Z5697 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u128 Z3246 128),Z7675,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4905 u84 84) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u30 Z1294 30),(R (R Z5360 u90 90) u100 100),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5856,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3503⟩,⟨⟨(R u108 Z576 108),(R Z5068 u84 84),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z5438 u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2632,Z6889,Z2632,Z2632⟩,Z3759⟩,⟨⟨Z779,(R Z5164 u84 84),Z779,Z779⟩,⟨(R u52 Z1834 52),(R Z5609 u96 96),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u103 Z2854 103),Z7284,(R u103 Z2854 103),(R u103 Z2854 103)⟩,Z4379⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4825,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,Z5295,Z1108,Z1108⟩,⟨(R (R Z2161 u46 46) u58 58),Z5737,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3322,(R Z7745 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z428 65),(R Z4938 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,(R Z5381 u90 90),Z1381,Z1381⟩,⟨(R u103 Z2438 103),Z6735,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3579⟩,⟨⟨Z593,(R (R Z5087 u84 84) u90 90),Z593,Z593⟩,⟨(R u65 Z1698 65),Z5495,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2670 52),Z6926,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3822⟩,⟨⟨(R u65 Z847 65),(R Z5182 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u103 Z1911 103),(R Z5626 u96 96),(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨(R u128 Z2913 128),(R Z7413 u28 28),(R u128 Z2913 128),(R u128 Z2913 128)⟩,(R Z4499 u100 100)⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R Z4847 u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,⟨Z1182,(R Z5324 u90 90),Z1182,Z1182⟩,⟨(R u108 Z2222 108),Z5800,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3375,Z7834,Z3375,Z3375⟩⟩,⟨⟨Z481,Z4977,Z481,Z481⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5398 u90 90),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u128 (R u108 Z2497 108) 128),Z6805,(R u128 (R u108 Z2497 108) 128),(R u128 (R u108 Z2497 108) 128)⟩,Z3663⟩,⟨⟨Z654,(R (R Z5118 u84 84) u96 96),Z654,Z654⟩,⟨Z1743,(R Z5520 u96 96),Z1743,Z1743⟩,⟨(R u52 Z2686 52),Z7022,(R u52 Z2686 52),(R u52 Z2686 52)⟩,Z3861⟩,⟨⟨(R Z913 u84 84),(R Z5201 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5643 u96 96),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z3020 57),Z7482,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4627⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4751 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u52 Z974 52),(R Z5239 u96 96),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2047,(R Z5680 u100 100),Z2047,Z2047⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7589 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4883,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1242 57),(R (R Z5348 u90 90) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z5843,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,Z3445⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5037,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5420,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u52 Z2576 52),Z6856,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3719⟩,⟨⟨(R u7 Z719 7),(R Z5138 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u103 Z1803 103),(R (R Z5592 u96 96) u100 100),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2827,(R Z7205 u28 28),Z2827,Z2827⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4786 u90 90) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5269,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u121 Z2119 121),(R Z5701 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3263 u125 125),(R Z7692 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4909 u84 84) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R Z5366 u90 90),Z1358,Z1358⟩,⟨Z2401,Z5861,Z2401,Z2401⟩,Z3524⟩,⟨⟨Z580,(R (R Z5074 u84 84) u90 90),Z580,Z580⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z5446 u100 100),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2657,Z6893,Z2657,Z2657⟩,Z3775⟩,⟨⟨(R (R (R Z805 u72 72) u79 79) u96 96),(R Z5170 u84 84),(R (R (R Z805 u72 72) u79 79) u96 96),(R (R (R Z805 u72 72) u79 79) u96 96)⟩,⟨(R Z1893 u39 39),(R Z5613 u96 96),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2862,Z7348,Z2862,Z2862⟩,Z4411⟩⟩,⟨⟨⟨Z141,(R Z4832 u96 96),Z141,Z141⟩,⟨(R (R Z1127 u94 94) u118 118),Z5305,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2171,Z5751,Z2171,Z2171⟩,⟨Z3333,(R Z7753 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z440,(R Z4942 u90 90),Z440,Z440⟩,⟨Z1387,(R Z5386 u90 90),Z1387,Z1387⟩,⟨(R Z2450 u79 79),Z6753,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3615⟩,⟨⟨Z623,(R Z5094 u84 84),Z623,Z623⟩,⟨(R u65 Z1704 65),Z5503,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2674 52),Z6940,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3826⟩,⟨⟨(R u65 Z854 65),(R Z5188 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1925,(R Z5630 u96 96),Z1925,Z1925⟩,⟨(R u57 Z2940 57),(R Z7445 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4539⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4852,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1194,(R (R Z5328 u90 90) u100 100),Z1194,Z1194⟩,⟨Z2226,Z5815,Z2226,Z2226⟩,Z3384⟩,⟨⟨(R Z489 u90 90),(R Z4982 u96 96),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1485,(R Z5402 u90 90),Z1485,Z1485⟩,⟨Z2507,Z6812,Z2507,Z2507⟩,Z3671⟩,⟨⟨(R u30 Z664 30),(R (R Z5122 u84 84) u96 96),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1756,(R Z5528 u100 100),Z1756,Z1756⟩,⟨Z2732,(R Z7058 u28 28),Z2732,Z2732⟩,Z3868⟩,⟨⟨Z919,(R Z5205 u90 90),Z919,Z919⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5648 u96 96),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z3030 57),(R Z7512 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4659⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4758 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,(R Z5243 u96 96),Z982,Z982⟩,⟨(R Z2055 u39 39),(R Z5686 u100 100),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z3211,(R Z7594 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z4888,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1256,(R (R Z5352 u90 90) u100 100),Z1256,Z1256⟩,⟨Z2306,Z5847,Z2306,Z2306⟩,Z3469⟩,⟨⟨Z546,Z5044,Z546,Z546⟩,⟨Z1557,Z5425,Z1557,Z1557⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6864,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3737⟩,⟨⟨(R u7 Z725 7),(R Z5146 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1819,(R (R Z5596 u96 96) u100 100),Z1819,Z1819⟩,⟨Z2838,(R Z7248 u28 28),Z2838,Z2838⟩,(R Z4303 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4794 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5285,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u121 Z2126 121),(R Z5705 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z7734 u28 28),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4915 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1372,(R Z5372 u90 90),Z1372,Z1372⟩,⟨Z2407,Z5867,Z2407,Z2407⟩,Z3547⟩,⟨⟨Z584,(R (R Z5079 u84 84) u90 90),Z584,Z584⟩,⟨Z1659,Z5462,Z1659,Z1659⟩,⟨(R Z2661 u116 116),Z6898,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3799⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5174 u84 84),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u103 Z1898 103),(R Z5617 u96 96),(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨(R Z2873 u87 87),(R Z7361 u28 28),(R Z2873 u87 87),(R Z2873 u87 87)⟩,(R Z4447 u96 96)⟩⟩,⟨⟨⟨Z161,(R Z4836 u96 96),Z161,Z161⟩,⟨(R u7 Z1137 7),(R (R Z5314 u90 90) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2207,Z5784,Z2207,Z2207⟩,⟨Z3351,(R Z7762 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z459,(R Z4946 u90 90),Z459,Z459⟩,⟨Z1391,(R Z5390 u90 90),Z1391,Z1391⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6774,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3635⟩,⟨⟨Z635,(R (R Z5102 u84 84) u96 96),Z635,Z635⟩,⟨Z1723,(R Z5511 u96 96),Z1723,Z1723⟩,⟨(R u52 Z2678 52),Z6976,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3833⟩,⟨⟨Z875,(R Z5193 u90 90),Z875,Z875⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5634 u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),(R Z7450 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4579⟩⟩,⟨⟨⟨Z268,Z4862,Z268,Z268⟩,⟨Z1200,(R Z5336 u90 90),Z1200,Z1200⟩,⟨(R u108 Z2269 108),Z5820,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3390⟩,⟨⟨Z493,(R Z4986 u96 96),Z493,Z493⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5407 u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2535 121),(R Z6819 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3689⟩,⟨⟨Z683,(R (R Z5126 u84 84) u96 96),Z683,Z683⟩,⟨(R Z1760 u100 100),Z5540,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7118 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3882⟩,⟨⟨Z940,(R Z5210 u100 100),Z940,Z940⟩,⟨(R u103 (R u71 Z2013 71) 103),(R Z5652 u96 96),(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R u57 Z3034 57),(R Z7526 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4738 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5221,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u103 (R u71 Z2022 71) 103),(R Z5669 u100 100),(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u121 Z3056 121),Z7579,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z292,Z4869,Z292,Z292⟩,⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R Z5341 u90 90) u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R u108 Z2278 108),Z5829,(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3424⟩,⟨⟨Z515,(R Z4997 u100 100),Z515,Z515⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5412 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u121 Z2547 121),(R Z6839 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3696⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5131 u84 84) u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1773,Z5579,Z1773,Z1773⟩,⟨Z2764,(R Z7134 u28 28),Z2764,Z2764⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨Z35,(R Z4765 u84 84),Z35,Z35⟩,⟨Z1044,(R Z5251 u100 100),Z1044,Z1044⟩,⟨(R u57 Z2086 57),(R Z5693 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7643 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4899,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),(R (R Z5357 u90 90) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5852,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3498⟩,⟨⟨Z573,(R (R Z5061 u84 84) u100 100),Z573,Z573⟩,⟨Z1574,(R Z5434 u96 96),Z1574,Z1574⟩,⟨(R u52 Z2620 52),Z6886,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3756⟩,⟨⟨Z773,(R Z5159 u84 84),Z773,Z773⟩,⟨(R u52 Z1828 52),(R Z5605 u96 96),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2850 u39 39),(R Z7254 u28 28),(R Z2850 u39 39),(R Z2850 u39 39)⟩,Z4355⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4799,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,Z5291,Z1088,Z1088⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5723,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3318,(R Z7741 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z422 65),(R Z4924 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1377,(R Z5378 u90 90),Z1377,Z1377⟩,⟨(R Z2426 u39 39),Z6713,(R Z2426 u39 39),(R Z2426 u39 39)⟩,Z3566⟩,⟨⟨(R u108 Z590 108),(R (R Z5084 u84 84) u90 90),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u65 Z1692 65),Z5486,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2667 52),(R Z6922 u28 28),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3808⟩,⟨⟨(R u65 Z840 65),(R Z5179 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1905,(R Z5622 u96 96),Z1905,Z1905⟩,⟨(R u52 Z2897 52),Z7391,(R u52 Z2897 52),(R u52 Z2897 52)⟩,(R Z4467 u96 96)⟩⟩,⟨⟨⟨Z166,(R Z4842 u100 100),Z166,Z166⟩,⟨(R u7 Z1146 7),(R Z5320 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2219 108),Z5794,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3359,Z7818,Z3359,Z3359⟩⟩,⟨⟨Z473,(R Z4951 u90 90),Z473,Z473⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5395 u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u128 (R u108 Z2486 108) 128),Z6788,(R u128 (R u108 Z2486 108) 128),(R u128 (R u108 Z2486 108) 128)⟩,Z3649⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5114 u84 84),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1734,(R Z5516 u96 96),Z1734,Z1734⟩,⟨(R u52 Z2683 52),(R Z6996 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3858⟩,⟨⟨Z909,(R Z5198 u90 90),Z909,Z909⟩,⟨Z1954,(R Z5640 u96 96),Z1954,Z1954⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7471,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4748,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5236 u96 96),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2041,(R Z5674 u100 100),Z2041,Z2041⟩,⟨(R u121 Z3060 121),Z7585,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4876,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R Z5345 u90 90) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨(R u108 Z2287 108),Z5840,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3430⟩,⟨⟨Z523,Z5020,Z523,Z523⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5416 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2556,(R Z6843 u28 28),Z2556,Z2556⟩,Z3712⟩,⟨⟨(R u7 Z713 7),(R (R Z5135 u84 84) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1790 u39 39),(R (R Z5589 u96 96) u100 100),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7179,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4203 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4781,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1056,Z5261,Z1056,Z1056⟩,⟨(R u121 Z2112 121),(R Z5698 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u128 Z3247 128),(R Z7688 u28 28),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4906 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u30 Z1305 30),(R (R Z5361 u90 90) u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5858,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3505⟩,⟨⟨Z577,(R Z5070 u84 84),Z577,Z577⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5439 u96 96),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2651,Z6890,Z2651,Z2651⟩,Z3760⟩,⟨⟨Z780,(R Z5165 u84 84),Z780,Z780⟩,⟨(R u52 Z1837 52),(R Z5610 u96 96),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2856,(R Z7297 u28 28),Z2856,Z2856⟩,Z4391⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4826 u96 96) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,Z5296,Z1114,Z1114⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5741,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3323,(R Z7747 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4939 u90 90) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,(R Z5382 u90 90),Z1384,Z1384⟩,⟨Z2439,Z6737,Z2439,Z2439⟩,Z3609⟩,⟨⟨Z599,(R Z5088 u84 84),Z599,Z599⟩,⟨(R u65 Z1700 65),Z5498,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2671 52),Z6927,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3823⟩,⟨⟨(R u65 Z849 65),(R Z5184 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1914,(R Z5627 u96 96),Z1914,Z1914⟩,⟨(R u128 Z2924 128),Z7418,(R u128 Z2924 128),(R u128 Z2924 128)⟩,(R Z4511 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),(R Z4848 u100 100),(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨Z1187,(R Z5325 u90 90),Z1187,Z1187⟩,⟨(R u108 Z2223 108),Z5804,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3376⟩,⟨⟨Z484,(R (R Z4979 u96 96) u100 100),Z484,Z484⟩,⟨Z1447,(R Z5399 u90 90),Z1447,Z1447⟩,⟨(R u108 Z2498 108),Z6806,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3665⟩,⟨⟨Z657,(R (R Z5119 u84 84) u96 96),Z657,Z657⟩,⟨Z1744,(R Z5521 u100 100),Z1744,Z1744⟩,⟨(R u52 Z2689 52),Z7024,(R u52 Z2689 52),(R u52 Z2689 52)⟩,Z3863⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5202 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1973 u118 118),(R Z5644 u96 96),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3021 57),(R Z7491 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4752 u84 84) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z976,(R Z5240 u96 96),Z976,Z976⟩,⟨(R Z2052 u39 39),(R Z5682 u100 100),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u128 (R u108 Z3103 108) 128),(R Z7590 u28 28),(R u128 (R u108 Z3103 108) 128),(R u128 (R u108 Z3103 108) 128)⟩⟩,⟨⟨(R u7 Z309 7),Z4884,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1248 57),(R (R Z5349 u90 90) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5844,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,Z3446⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z5039,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5421,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6857,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3722⟩,⟨⟨(R u7 Z720 7),(R Z5141 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1805,(R (R Z5593 u96 96) u100 100),Z1805,Z1805⟩,⟨Z2830,Z7216,Z2830,Z2830⟩,(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4787 u90 90) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5275,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u121 Z2121 121),(R Z5702 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 (R u126 Z3291 126) 128),(R Z7694 u28 28),(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4911 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1364 u28 28),(R Z5367 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2402,Z5862,Z2402,Z2402⟩,Z3525⟩,⟨⟨(R u108 Z581 108),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1614,(R Z5448 u100 100),Z1614,Z1614⟩,⟨Z2658,Z6894,Z2658,Z2658⟩,Z3778⟩,⟨⟨(R (R Z806 u72 72) u79 79),(R Z5171 u84 84),(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨(R Z1894 u39 39),(R Z5614 u96 96),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u103 Z2863 103),(R Z7354 u28 28),(R u103 Z2863 103),(R u103 Z2863 103)⟩,(R Z4427 u96 96)⟩⟩,⟨⟨⟨Z155,(R Z4833 u96 96),Z155,Z155⟩,⟨(R (R Z1128 u94 94) u118 118),Z5308,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u108 Z2177 108),Z5752,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3337,(R Z7754 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z452,(R Z4943 u90 90),Z452,Z452⟩,⟨Z1388,(R Z5387 u90 90),Z1388,Z1388⟩,⟨Z2454,(R Z6754 u28 28),Z2454,Z2454⟩,Z3619⟩,⟨⟨Z625,(R Z5095 u84 84),Z625,Z625⟩,⟨Z1706,Z5508,Z1706,Z1706⟩,⟨(R u52 Z2675 52),(R Z6961 u28 28),(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3827⟩,⟨⟨(R u65 Z856 65),(R Z5189 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,(R Z5631 u96 96),Z1928,Z1928⟩,⟨(R u57 Z2945 57),(R Z7446 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4543⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4853,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1195,(R Z5332 u90 90),Z1195,Z1195⟩,⟨Z2230,Z5816,Z2230,Z2230⟩,Z3385⟩,⟨⟨(R Z490 u90 90),(R Z4983 u96 96),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1487,(R Z5404 u90 90),Z1487,Z1487⟩,⟨(R u57 Z2509 57),Z6813,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3672⟩,⟨⟨(R u30 Z669 30),(R (R Z5123 u84 84) u96 96),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1757,(R Z5529 u100 100),Z1757,Z1757⟩,⟨Z2735,(R Z7072 u28 28),Z2735,Z2735⟩,Z3875⟩,⟨⟨Z921,(R Z5206 u90 90),Z921,Z921⟩,⟨(R u103 (R u71 Z2007 71) 103),(R Z5649 u96 96),(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R u57 Z3031 57),(R Z7522 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4761 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 Z983 52),(R Z5244 u96 96),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u103 Z2058 103),(R Z5687 u100 100),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z3231,(R Z7596 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z335 7),Z4889,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1274 121),(R (R Z5353 u90 90) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2310,Z5848,Z2310,Z2310⟩,Z3470⟩,⟨⟨Z547,Z5048,Z547,Z547⟩,⟨Z1558,Z5429,Z1558,Z1558⟩,⟨(R (R Z2611 u118 118) u122 122),Z6869,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3738⟩,⟨⟨Z758,(R Z5151 u84 84),Z758,Z758⟩,⟨(R u52 Z1821 52),(R (R Z5597 u96 96) u100 100),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2846 u39 39),(R Z7249 u28 28),(R Z2846 u39 39),(R Z2846 u39 39)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4795 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,Z5286,Z1076,Z1076⟩,⟨(R u121 Z2128 121),(R Z5706 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 (R u126 Z3302 126) 128),(R Z7735 u28 28),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4916 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1373,(R Z5374 u90 90),Z1373,Z1373⟩,⟨Z2411,Z5868,Z2411,Z2411⟩,Z3550⟩,⟨⟨(R u108 Z585 108),(R (R Z5080 u84 84) u90 90),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u1 Z1663 1),Z5471,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2662 u116 116),Z6900,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3801⟩,⟨⟨Z811,(R Z5175 u84 84),Z811,Z811⟩,⟨(R u103 Z1899 103),(R Z5618 u96 96),(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨Z2878,Z7365,Z2878,Z2878⟩,(R Z4451 u96 96)⟩⟩,⟨⟨⟨Z162,(R Z4837 u96 96),Z162,Z162⟩,⟨(R u7 Z1139 7),(R (R Z5315 u90 90) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2210 u44 44),Z5786,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3352,(R Z7767 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z461,(R Z4947 u90 90),Z461,Z461⟩,⟨Z1392,(R Z5391 u90 90),Z1392,Z1392⟩,⟨(R (R Z2478 u46 46) u64 64),Z6780,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3642⟩,⟨⟨Z644,(R Z5106 u84 84),Z644,Z644⟩,⟨Z1724,(R Z5512 u96 96),Z1724,Z1724⟩,⟨(R u52 Z2679 52),(R Z6992 u28 28),(R u52 Z2679 52),(R u52 Z2679 52)⟩,Z3835⟩,⟨⟨Z877,(R Z5194 u90 90),Z877,Z877⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5635 u96 96),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),(R Z7452 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4587⟩⟩,⟨⟨⟨Z269,Z4863,Z269,Z269⟩,⟨Z1201,(R Z5337 u90 90),Z1201,Z1201⟩,⟨(R u108 Z2271 108),Z5821,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3413⟩,⟨⟨Z500,(R Z4987 u96 96),Z500,Z500⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5408 u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2538 121),(R Z6829 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3690⟩,⟨⟨Z689,(R (R Z5127 u84 84) u100 100),Z689,Z689⟩,⟨(R Z1761 u100 100),Z5550,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7128 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3883⟩,⟨⟨Z941,Z5212,Z941,Z941⟩,⟨(R u103 (R u71 Z2016 71) 103),(R Z5657 u100 100),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R u121 Z3046 121),(R Z7528 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4711⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4743,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5222 u96 96),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u103 (R u71 Z2023 71) 103),(R Z5670 u100 100),(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u121 Z3057 121),Z7581,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z293,Z4870,Z293,Z293⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R Z5342 u90 90) u96 96),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨(R u108 Z2280 108),Z5836,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3425⟩,⟨⟨Z518,(R Z5000 u100 100),Z518,Z518⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5413 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u121 Z2548 121),(R Z6840 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3707⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5132 u84 84) u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1779,Z5586,Z1779,Z1779⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7136 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4071 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4768 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,(R Z5253 u100 100),Z1046,Z1046⟩,⟨(R u57 Z2089 57),(R Z5695 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 Z3242 128),(R Z7649 u28 28),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4902,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1282 u90 90),(R (R Z5358 u90 90) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2339,Z5854,Z2339,Z2339⟩,Z3500⟩,⟨⟨Z574,(R Z5066 u84 84),Z574,Z574⟩,⟨Z1579,(R Z5435 u96 96),Z1579,Z1579⟩,⟨(R u52 Z2623 52),Z6887,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3757⟩,⟨⟨Z774,(R Z5160 u84 84),Z774,Z774⟩,⟨(R u52 Z1830 52),(R Z5606 u96 96),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2851 u39 39),(R Z7256 u28 28),(R Z2851 u39 39),(R Z2851 u39 39)⟩,Z4359⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4800 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1103,Z5292,Z1103,Z1103⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5733,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3319,(R Z7742 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z424 65),Z4931,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,(R Z5379 u90 90),Z1378,Z1378⟩,⟨(R u103 Z2429 103),(R Z6721 u28 28),(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3572⟩,⟨⟨(R u108 Z591 108),(R (R Z5085 u84 84) u90 90),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u65 Z1694 65),Z5491,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2668 52),Z6924,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3809⟩,⟨⟨(R u65 Z843 65),(R Z5180 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1908 103),(R Z5623 u96 96),(R u103 Z1908 103),(R u103 Z1908 103)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7401 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4471 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),(R Z4843 u100 100),(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨(R u7 Z1148 7),(R Z5321 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2220 108),Z5796,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3372,Z7826,Z3372,Z3372⟩⟩,⟨⟨Z477,(R Z4953 u96 96),Z477,Z477⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5396 u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u108 Z2487 108),Z6790,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3651⟩,⟨⟨Z652,(R (R (R Z5115 u84 84) u96 96) u100 100),Z652,Z652⟩,⟨Z1735,(R Z5518 u96 96),Z1735,Z1735⟩,⟨(R u52 Z2684 52),Z7003,(R u52 Z2684 52),(R u52 Z2684 52)⟩,Z3859⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5199 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1957,(R Z5641 u96 96),Z1957,Z1957⟩,⟨Z3018,Z7473,Z3018,Z3018⟩,Z4619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4749,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z971,(R Z5237 u96 96),Z971,Z971⟩,⟨Z2042,(R Z5677 u100 100),Z2042,Z2042⟩,⟨Z3069,Z7587,Z3069,Z3069⟩⟩,⟨⟨(R u7 Z302 7),Z4881,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1235,(R (R Z5346 u90 90) u96 96),Z1235,Z1235⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5841,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3441⟩,⟨⟨Z529,Z5033,Z529,Z529⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5417 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2560,(R Z6845 u28 28),Z2560,Z2560⟩,Z3713⟩,⟨⟨(R u7 Z714 7),(R (R Z5136 u84 84) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1791 u39 39),(R (R Z5590 u96 96) u100 100),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2825,Z7185,Z2825,Z2825⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4783,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1058,Z5266,Z1058,Z1058⟩,⟨(R u121 Z2115 121),(R Z5699 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3254,(R Z7689 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z387,(R Z4907 u84 84),Z387,Z387⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5362 u90 90) u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5859,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3506⟩,⟨⟨Z578,(R Z5071 u84 84),Z578,Z578⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z5440 u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2652,(R Z6891 u28 28),Z2652,Z2652⟩,Z3762⟩,⟨⟨Z783,(R Z5166 u84 84),Z783,Z783⟩,⟨Z1871,(R Z5611 u96 96),Z1871,Z1871⟩,⟨(R u103 Z2857 103),(R Z7322 u28 28),(R u103 Z2857 103),(R u103 Z2857 103)⟩,Z4399⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4829 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5300,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u108 Z2164 108),Z5744,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3326,(R Z7749 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4940 u90 90) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1385,(R Z5383 u90 90),Z1385,Z1385⟩,⟨(R u103 Z2441 103),(R Z6738 u28 28),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3610⟩,⟨⟨Z620,(R (R Z5089 u84 84) u96 96),Z620,Z620⟩,⟨(R u65 Z1701 65),Z5500,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2672 52),Z6929,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3824⟩,⟨⟨(R u65 Z851 65),(R Z5185 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1922 u69 69),(R Z5628 u96 96),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z7434 u28 28),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩,Z4523⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100),Z4849,(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100)⟩,⟨Z1191,(R Z5326 u90 90),Z1191,Z1191⟩,⟨(R u108 Z2224 108),Z5806,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3380⟩,⟨⟨(R Z487 u90 90),(R Z4980 u96 96),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1461,(R Z5400 u90 90),Z1461,Z1461⟩,⟨(R u128 (R u108 Z2499 108) 128),(R Z6808 u28 28),(R u128 (R u108 Z2499 108) 128),(R u128 (R u108 Z2499 108) 128)⟩,Z3666⟩,⟨⟨(R u30 Z658 30),(R (R Z5120 u84 84) u96 96),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1746,(R Z5523 u100 100),Z1746,Z1746⟩,⟨(R u52 Z2691 52),Z7026,(R u52 Z2691 52),(R u52 Z2691 52)⟩,Z3864⟩,⟨⟨(R Z915 u90 90),(R Z5203 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5645 u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z3022 57),Z7500,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4755 u84 84) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 Z977 52),(R Z5241 u96 96),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R Z2053 u39 39),(R Z5684 u100 100),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u108 Z3107 108),(R Z7591 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u7 Z312 7),Z4886,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u57 Z1250 57),(R (R Z5350 u90 90) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z5845,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,Z3447⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z5040,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1553,Z5423,Z1553,Z1553⟩,⟨Z2596,Z6858,Z2596,Z2596⟩,Z3733⟩,⟨⟨(R u7 Z722 7),(R Z5142 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u103 Z1808 103),(R (R Z5594 u96 96) u100 100),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2832,(R Z7217 u28 28),Z2832,Z2832⟩,(R Z4297 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4790 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5277,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u121 Z2123 121),(R Z5703 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 (R u126 Z3292 126) 128),(R Z7696 u28 28),(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4912 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1365 u28 28),(R Z5370 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2404,Z5864,Z2404,Z2404⟩,Z3545⟩,⟨⟨(R u108 Z582 108),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u30 Z1620 30),Z5457,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2659,Z6895,Z2659,Z2659⟩,Z3780⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R Z5172 u84 84),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨(R Z1895 u39 39),(R Z5615 u96 96),(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R u103 Z2865 103),(R Z7357 u28 28),(R u103 Z2865 103),(R u103 Z2865 103)⟩,(R Z4439 u96 96)⟩⟩,⟨⟨⟨Z156,(R Z4834 u96 96),Z156,Z156⟩,⟨(R u7 Z1132 7),Z5311,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5759,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3339,(R Z7756 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z453,(R Z4944 u90 90),Z453,Z453⟩,⟨Z1389,(R Z5388 u90 90),Z1389,Z1389⟩,⟨Z2463,(R Z6769 u28 28),Z2463,Z2463⟩,Z3620⟩,⟨⟨Z631,(R Z5097 u84 84),Z631,Z631⟩,⟨Z1712,(R (R Z5509 u96 96) u100 100),Z1712,Z1712⟩,⟨(R u52 Z2676 52),Z6965,(R u52 Z2676 52),(R u52 Z2676 52)⟩,Z3828⟩,⟨⟨Z859,(R Z5190 u84 84),Z859,Z859⟩,⟨Z1931,(R Z5632 u96 96),Z1931,Z1931⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7447 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4551⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4856,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1197,(R Z5333 u90 90),Z1197,Z1197⟩,⟨Z2233,Z5817,Z2233,Z2233⟩,Z3386⟩,⟨⟨(R Z491 u90 90),(R Z4984 u96 96),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1490,(R Z5405 u90 90),Z1490,Z1490⟩,⟨(R u57 Z2512 57),Z6815,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3675⟩,⟨⟨Z679,(R (R Z5124 u84 84) u96 96),Z679,Z679⟩,⟨Z1758,(R Z5530 u100 100),Z1758,Z1758⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7085 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3880⟩,⟨⟨Z926,(R Z5207 u90 90),Z926,Z926⟩,⟨(R u103 (R u71 Z2010 71) 103),(R Z5650 u96 96),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R u57 Z3032 57),(R Z7523 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4762 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u52 Z986 52),(R Z5245 u96 96),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u103 Z2059 103),(R Z5688 u100 100),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7615,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4891,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R (R Z5354 u90 90) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5849,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3471⟩,⟨⟨Z548,(R (R Z5057 u84 84) u90 90),Z548,Z548⟩,⟨Z1560,(R (R Z5431 u96 96) u100 100),Z1560,Z1560⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6875,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3739⟩,⟨⟨Z765,(R Z5152 u84 84),Z765,Z765⟩,⟨Z1822,(R Z5601 u96 96),Z1822,Z1822⟩,⟨Z2847,(R Z7250 u28 28),Z2847,Z2847⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4796 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,Z5287,Z1077,Z1077⟩,⟨Z2131,(R Z5707 u100 100),Z2131,Z2131⟩,⟨(R u128 (R u126 Z3304 126) 128),(R Z7736 u28 28),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4919 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1374,(R Z5375 u90 90),Z1374,Z1374⟩,⟨Z2413,Z5869,Z2413,Z2413⟩,Z3551⟩,⟨⟨(R u108 Z587 108),(R (R Z5081 u84 84) u90 90),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u1 Z1666 1),Z5472,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2663 u116 116),Z6901,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3803⟩,⟨⟨(R u1 Z814 1),(R Z5176 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z1900 103),(R Z5619 u96 96),(R u103 Z1900 103),(R u103 Z1900 103)⟩,⟨(R u52 Z2884 52),Z7367,(R u52 Z2884 52),(R u52 Z2884 52)⟩,(R Z4455 u96 96)⟩⟩,⟨⟨⟨Z163,(R Z4838 u100 100),Z163,Z163⟩,⟨(R u7 Z1141 7),(R Z5317 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2212 u44 44),Z5788,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3353,Z7798,Z3353,Z3353⟩⟩,⟨⟨Z462,(R Z4948 u90 90),Z462,Z462⟩,⟨Z1393,(R Z5392 u90 90),Z1393,Z1393⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6783 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3644⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5109 u84 84),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1726,(R Z5513 u96 96),Z1726,Z1726⟩,⟨(R u52 Z2680 52),(R Z6993 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3837⟩,⟨⟨Z879,(R (R Z5195 u90 90) u96 96),Z879,Z879⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5636 u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z7461,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4595⟩⟩,⟨⟨⟨Z270,Z4865,Z270,Z270⟩,⟨Z1205,(R Z5338 u90 90),Z1205,Z1205⟩,⟨(R u108 Z2272 108),Z5822,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3415⟩,⟨⟨Z503,(R Z4988 u96 96),Z503,Z503⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5409 u90 90),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2541 121),Z6832,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3691⟩,⟨⟨(R Z699 u94 94),(R (R Z5128 u84 84) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1762 u100 100),Z5558,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2745 u61 61),(R Z7129 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3884⟩,⟨⟨Z942,Z5214,Z942,Z942⟩,⟨(R u103 (R u71 Z2018 71) 103),(R Z5661 u100 100),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R u121 Z3047 121),(R Z7530 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4727⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29577 ok29577)
