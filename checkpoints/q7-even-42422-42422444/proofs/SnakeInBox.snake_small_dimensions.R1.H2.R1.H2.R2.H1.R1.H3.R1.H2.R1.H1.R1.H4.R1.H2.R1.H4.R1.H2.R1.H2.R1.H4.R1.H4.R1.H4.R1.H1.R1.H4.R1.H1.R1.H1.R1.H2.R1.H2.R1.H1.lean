import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s38385 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244337) (lf 828737104132898824) (lf 155653)) (node (lf 99517413499043) (lf 1035947770391609434) (lf 8781650069469870669862) (lf 99517413499043)) (node (lf 125908377182341) (lf 116560715481146) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442787) (lf 1103489670241091596) (lf 15772442787) (lf 15772442787))) (node (node (lf 614411) (lf 3506533) (lf 6789149493632830849036) (lf 614411)) (node (lf 1417261) (lf 126454307012636) (lf 130849266532440) (lf 1417261)) (node (lf 8634058123378647646346) (lf 126458199326806) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9224444023324234498250) (lf 137999044771866) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 5704491029) (lf 900814488306286603) (lf 891794095985967124) (lf 5704491029)) (node (lf 12550840499) (lf 9150539918246993887276) (lf 12550840499) (lf 12550840499)) (node (lf 14698602707) (lf 954875279644983372) (lf 14698602707) (lf 14698602707)) (node (lf 2023651) (lf 1130525563669954602) (lf 2023651) (lf 2023651))) (node (node (lf 1279038238836817932) (lf 13690830859) (lf 738678305724858400) (lf 1279038238836817932)) (node (lf 103916399583387) (lf 954862085505450036) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909840411) (lf 8634112179761805312100) (lf 52232909840411) (lf 52232909840411)) (node (lf 1040505) (lf 138004682096744) (lf 1040505) (lf 1040505)))) (node (node (node (lf 1597575) (lf 3506491) (lf 909801898499457032) (lf 1597575)) (node (lf 10846928735012479320070) (lf 1053967666459263076) (lf 999895880608448560) (lf 10846928735012479320070)) (node (lf 118211393167559) (lf 9150539925943575281722) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892455) (lf 1130494775867523092) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835717) (lf 3539307) (lf 882782498684698636) (lf 112711552835717)) (node (lf 103915460010125) (lf 981870489130188828) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480269) (lf 15033417824) (lf 15906480269) (lf 15906480269)) (node (lf 1957999) (lf 1130525562998865952) (lf 1957999) (lf 1957999))) (node (node (lf 5838921751) (lf 1116987273641295883) (lf 87967909806102) (lf 5838921751)) (node (lf 1387139475112755220) (lf 9150611975841031946284) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1098999269653364932) (lf 8265105231896812109908) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121147495) (lf 1130507972423172152) (lf 8121147495) (lf 8121147495))) (node (node (lf 8117414157133615939732) (lf 16107233392) (lf 7305793446681575456800) (lf 8117414157133615939732)) (node (lf 851282596235411612) (lf 9150639001836842729524) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 14832853205) (lf 1117021358905032810) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 666607517547266056) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3195211) (lf 7305577262904345001996) (lf 2483200005)) (node (lf 11208532105) (lf 128652189614186) (lf 891817185730150462) (lf 11208532105)) (node (lf 57730333745221) (lf 112163608428616) (lf 57730333745221) (lf 57730333745221)) (node (lf 135805189808295) (lf 1103512760522489876) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433735) (lf 3539321) (lf 855765297221779476) (lf 1433735)) (node (lf 4228243495) (lf 100067101294636) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 8486421118188385828936) (lf 14966972615) (lf 14966972615)) (node (lf 132507192090799) (lf 134701180977188) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5972860937) (lf 1116991672695062580) (lf 855785088431357974) (lf 5972860937)) (node (lf 34638307581975) (lf 7822257255745224917044) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215052822) (lf 9150666041026793046100) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2039929) (lf 138001460822078) (lf 2039929) (lf 2039929))) (node (node (lf 53328528777233) (lf 954875276826345483) (lf 855774095059959844) (lf 53328528777233)) (node (lf 5033730115) (lf 123157516910646) (lf 5033730115) (lf 5033730115)) (node (lf 105784551419033653416149022) (lf 1130504670667014152) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277079) (lf 6493974564656153624584) (lf 3277079) (lf 3277079)))) (node (node (node (lf 188423) (lf 3490135) (lf 7453178237092054122508) (lf 188423)) (node (lf 90068884478223274941366282) (lf 810733703289798684) (lf 107759119564868) (lf 90068884478223274941366282)) (node (lf 58829979639883) (lf 126457528238156) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642313) (lf 16845045782) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11879456905) (lf 900805696709787676) (lf 8191093040436098662420) (lf 11879456905)) (node (lf 1369121227842879504) (lf 128654404042796) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16175079569) (lf 9150593976835685220424) (lf 16175079569) (lf 16175079569)) (node (lf 16175194289) (lf 1130525563401519142) (lf 16175194289) (lf 16175194289))) (node (node (lf 102814874558611) (lf 12483387450) (lf 6789149501329412243482) (lf 102814874558611)) (node (lf 8120639541) (lf 8265042163909842763828) (lf 8120639541) (lf 8120639541)) (node (lf 6510288983) (lf 8486511200076538052698) (lf 6510288983) (lf 6510288983)) (node (lf 2056413) (lf 138001997692998) (lf 2056413) (lf 2056413))) (node (node (lf 11476983971) (lf 1053958868151468043) (lf 8191183122324250886182) (lf 11476983971)) (node (lf 55531042054213) (lf 8486484158687564480566) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321377) (lf 1130484879725854732) (lf 15101321377) (lf 15101321377)) (node (lf 3227943) (lf 7305658325498614562824) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286739) (lf 3424565) (lf 855758701897170952) (lf 286739)) (node (lf 11611185285) (lf 1080983766665396314) (lf 828755796904312874) (lf 11611185285)) (node (lf 8412670170696942895236) (lf 125356808634426) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731139018789) (lf 134699570364428) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1663115) (lf 3424615) (lf 765688908372852748) (lf 1663115)) (node (lf 26941055082509) (lf 10470015004) (lf 26941055082509) (lf 26941055082509)) (node (lf 182524098199620) (lf 14362329174) (lf 182524098199620) (lf 182524098199620)) (node (lf 9224444022773874507946) (lf 1130493677161185312) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 117108525670547) (lf 963864887317676076) (lf 81370840498196) (lf 117108525670547)) (node (lf 12282388643) (lf 8486466138791496826924) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 981896877409255500) (lf 14698569875) (lf 14698569875)) (node (lf 2056403) (lf 1130504673351368752) (lf 2056403) (lf 2056403))) (node (node (lf 86322065875085) (lf 14630871130) (lf 6494019613846566944800) (lf 86322065875085)) (node (lf 102816351084699) (lf 8265123228703135580212) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558295504352788506) (lf 9150639028225121796196) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 991329) (lf 6272523563778688778248) (lf 991329) (lf 991329)))) (node (node (node (lf 1335443) (lf 3277119) (lf 999873891047030792) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1117018061242564708) (lf 855785090176237624) (lf 88859811120685952352403462)) (node (lf 7896134315035445444742) (lf 8634058113476532584506) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 61029942616103) (lf 1130504671472320532) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7527046280383705464964) (lf 3482023) (lf 8191246158425383026700) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 1026906485403975708) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989323) (lf 136354743648356) (lf 6375989323) (lf 6375989323)) (node (lf 69826572574823) (lf 1130494776941264932) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3825393685) (lf 12080701492) (lf 765703198936973334) (lf 3825393685)) (node (lf 103916265447573) (lf 9150620983040286703660) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269653250196) (lf 981901275455766612) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8523800663) (lf 134702523154488) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214846491) (lf 16643981323) (lf 8191246169420499304480) (lf 2214846491)) (node (lf 69823216705567) (lf 1116991672091082804) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305037) (lf 1103463281693196296) (lf 15101305037) (lf 15101305037)) (node (lf 3293449) (lf 828737101985136648) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 8781316788803793485836) (lf 10000343173)) (node (lf 12416589989) (lf 131949851967499) (lf 909831584239665214) (lf 12416589989)) (node (lf 12101532535098123534404) (lf 123158724870216) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1108012517094375590) (lf 137999715434518) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1187857) (lf 3359103) (lf 7305604288900155785236) (lf 1187857)) (node (lf 11879702695) (lf 7896044227642150830124) (lf 11879702695) (lf 11879702695)) (node (lf 16174932173) (lf 8412670170690432434248) (lf 16174932173) (lf 16174932173)) (node (lf 1080995317913796814) (lf 1130534359360454692) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 5973155873) (lf 837769590141796359) (lf 104459510726678) (lf 5973155873)) (node (lf 105015777091751) (lf 116560312827956) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568553951430) (lf 8486484176279750525014) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8120901689) (lf 1103492972534120516) (lf 8120901689) (lf 8120901689))) (node (node (lf 123156108116112) (lf 1026932871938015243) (lf 891802892078989348) (lf 123156108116112)) (node (lf 14161584323) (lf 131953610063926) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195727) (lf 1103490769484300296) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244315) (lf 7305631303900850290696) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1368199) (lf 3473755) (lf 8781343810401557757964) (lf 1368199)) (node (lf 129204361732267) (lf 7527109337371195686940) (lf 909835983359918150) (lf 129204361732267)) (node (lf 99740291233317385788735498) (lf 117661971955796) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282196226605860028488) (lf 16845176854) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1450129) (lf 1026906486276390940) (lf 765693306419363860) (lf 1450129)) (node (lf 132503030849709) (lf 7527172396562072010796) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080987069697294480) (lf 8855464086054305038408) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 974931) (lf 1130534359494672422) (lf 974931) (lf 974931))) (node (node (lf 837755303000948874) (lf 981886982408585274) (lf 7453250302382673575962) (lf 837755303000948874)) (node (lf 16711622837) (lf 7822338320538517733428) (lf 16711622837) (lf 16711622837)) (node (lf 53332287332425) (lf 8855473103149164445786) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007229) (lf 138002265997386) (lf 2007229) (lf 2007229))) (node (node (lf 15235113123) (lf 116557561708628) (lf 8191210143922015158310) (lf 15235113123)) (node (lf 125907571876035) (lf 8412724203990356328502) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913040483) (lf 1130491476795719692) (lf 6913040483) (lf 6913040483)) (node (lf 3162411) (lf 8781397851398063046664) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 882780299661443080) (lf 1106053)) (node (lf 15369281669) (lf 1026943867054456843) (lf 855777394668585002) (lf 15369281669)) (node (lf 47834058006599) (lf 136351925076026) (lf 47834058006599) (lf 47834058006599)) (node (lf 1603338648727093284) (lf 1130534357749841932) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 80999653353768227677749252) (lf 3228009) (lf 7453277316283856453644) (lf 80999653353768227677749252)) (node (lf 103915728511147) (lf 8043735265026314502172) (lf 103915728511147) (lf 103915728511147)) (node (lf 13758980293) (lf 131956025983066) (lf 13758980293) (lf 13758980293)) (node (lf 15906726061) (lf 1130504672277626912) (lf 15906726061) (lf 15906726061))) (node (node (lf 117110136348821) (lf 981879286095626284) (lf 999883785980035094) (lf 117110136348821)) (node (lf 6863008549520194945170) (lf 8412697176895033917484) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1531272257522516036) (lf 1008918475173527628) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1728691) (lf 1130514568956166192) (lf 1728691) (lf 1728691))) (node (node (lf 88521223348365) (lf 15301640203) (lf 8191120068630932701216) (lf 88521223348365)) (node (lf 9224218816401005428890) (lf 8634085131775761973300) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245001371) (lf 1117018060370149476) (lf 122610245001371) (lf 122610245001371)) (node (lf 3219847) (lf 630578720528236552) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 3162439) (lf 5903624713299868942348) (lf 1089541)) (node (lf 12282355879) (lf 1080990363735162982) (lf 891813888269008952) (lf 12282355879)) (node (lf 8486466157489704943750) (lf 1008908579568877626) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798886) (lf 1103490770289606676) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 385035) (lf 3506547) (lf 909804097522712588) (lf 385035)) (node (lf 1433647) (lf 9150666010240467468316) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 136354877866086) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324303) (lf 1130500274499485732) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5972959255) (lf 954862082686615563) (lf 999890383049900054) (lf 5972959255)) (node (lf 9002857885867424759956) (lf 1053936879261270060) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775721031) (lf 8486529211176512684116) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986667575) (lf 1130534360702631992) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228112411) (lf 1032203) (lf 87967910264864) (lf 4228112411)) (node (lf 105015911309487) (lf 8633913996089433210934) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832738461) (lf 1130491476527284232) (lf 14832738461) (lf 14832738461)) (node (lf 3244301) (lf 74772696449032) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3391829) (lf 765688905285681164) (lf 11074117765)) (node (lf 101166882275492) (lf 6862963500321660567580) (lf 1071961172301512766) (lf 101166882275492)) (node (lf 13490512009) (lf 131954818023496) (lf 13490512009) (lf 13490512009)) (node (lf 66527500755045) (lf 138000520839190) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2214731785) (lf 774704907143184412) (lf 6272613642368306118676) (lf 2214731785)) (node (lf 12819226795) (lf 109962706092076) (lf 12819226795) (lf 12819226795)) (node (lf 15101173961) (lf 8043744296414825070664) (lf 15101173961) (lf 15101173961)) (node (lf 1080995317645164718) (lf 1130504672680280102) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1269787) (lf 12214951990) (lf 1071965570347876374) (lf 1269787)) (node (lf 1107989974287311026) (lf 125356405981236) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 135254830145734) (lf 9150593984532266614870) (lf 135254830145734) (lf 135254830145734)) (node (lf 136905708437688) (lf 134703328591940) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1335331) (lf 1080976068271767563) (lf 7305676356389798494246) (lf 1335331)) (node (lf 15235342531) (lf 8855337975369133785142) (lf 15235342531) (lf 15235342531)) (node (lf 123160269373654) (lf 134699301928968) (lf 123160269373654) (lf 123160269373654)) (node (lf 3522845) (lf 6125057697579801018376) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740205138888510980100) (lf 3318163) (lf 7453205258689818394636) (lf 9740205138888510980100)) (node (lf 102816082649251) (lf 837755301054070812) (lf 1071965570348023878) (lf 102816082649251)) (node (lf 129206375243971) (lf 126458065109076) (lf 129206375243971) (lf 129206375243971)) (node (lf 1630363545429098538) (lf 1130494776270176282) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10403094675) (lf 810742494416699403) (lf 828743702276407316) (lf 10403094675)) (node (lf 132503030833297) (lf 8265060173910305767468) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107603027) (lf 9150620998433449492552) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 1130507971483648042) (lf 679987) (lf 679987))) (node (node (lf 981886983751221386) (lf 1053944576446644282) (lf 855768598575562778) (lf 981886983751221386)) (node (lf 32439015923739) (lf 9150503893848021368884) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973385289) (lf 1080983765792981082) (lf 5973385289) (lf 5973385289)) (node (lf 1126034063100707004) (lf 134705073340504) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 55528894275619) (lf 1026938371845161046) (lf 891803991590617126) (lf 55528894275619)) (node (lf 117111747322053) (lf 8855473083357955145782) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504023779) (lf 1130494775330652172) (lf 15504023779) (lf 15504023779)) (node (lf 3309867) (lf 7453250292487068925960) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 8191246156226359771144) (lf 1597573)) (node (lf 125906229436549) (lf 1117015862219309152) (lf 93465468403754) (lf 125906229436549)) (node (lf 98531217785703672605851654) (lf 900822188511789114) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099008066820260004) (lf 1130491477332590612) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 95117487743109) (lf 3391851) (lf 7231979437793722482700) (lf 95117487743109)) (node (lf 103915460059277) (lf 8265105201110486532124) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832738501) (lf 126458870415456) (lf 14832738501) (lf 14832738501)) (node (lf 15906676941) (lf 1130512368859136032) (lf 15906676941) (lf 15906676941))) (node (node (lf 954862087519248530) (lf 1053936877918584843) (lf 855771894291628054) (lf 954862087519248530)) (node (lf 31339638464533) (lf 8412724198492798189612) (lf 31339638464533) (lf 31339638464533)) (node (lf 1531272257522401300) (lf 1026932873683042380) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007253) (lf 134701986414640) (lf 2007253) (lf 2007253))) (node (node (lf 121506840682637) (lf 15704342535) (lf 7010591498306157215776) (lf 121506840682637)) (node (lf 12685107357) (lf 9150611980239078457396) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029609626) (lf 1080990362862747750) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3318163) (lf 6789068426640514777096) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 6493920523659648335884) (lf 4630585349)) (node (lf 127005875364007) (lf 126453166358630) (lf 101162049798200) (lf 127005875364007)) (node (lf 40136939708425) (lf 1035930177333149754) (lf 40136939708425) (lf 40136939708425)) (node (lf 127008828350631) (lf 1103503964429336596) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433745) (lf 3424633) (lf 693635708220522516) (lf 1433745)) (node (lf 7449485359) (lf 98967589650476) (lf 7449485359) (lf 7449485359)) (node (lf 1958095) (lf 15704506474) (lf 1958095) (lf 1958095)) (node (lf 110620845065368920025317422) (lf 1103490771363348516) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214764553) (lf 1026919677798285323) (lf 93464394285078) (lf 2214764553)) (node (lf 1499191) (lf 100067638165556) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 8855473099850629562452) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 1130514569895690302) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375858207) (lf 1008916276754251848) (lf 765702102512386084) (lf 6375858207)) (node (lf 12819284142) (lf 112162400469046) (lf 12819284142) (lf 12819284142)) (node (lf 69825498701911) (lf 1103475376321282056) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244303) (lf 7305604282303086018568) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221798021) (lf 3539285) (lf 6125012663782550487052) (lf 13221798021)) (node (lf 101166882259080) (lf 7822230220953321111580) (lf 891820484265033796) (lf 101166882259080)) (node (lf 58829174317131) (lf 117661435084876) (lf 58829174317131) (lf 58829174317131)) (node (lf 66527500755017) (lf 134703328296982) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10805715085) (lf 819740903416971292) (lf 8781370836397368541204) (lf 10805715085)) (node (lf 16040583343) (lf 119858310889516) (lf 16040583343) (lf 16040583343)) (node (lf 16174915729) (lf 8265123239698251857992) (lf 16174915729) (lf 16174915729)) (node (lf 7584210993) (lf 1130512369261789222) (lf 7584210993) (lf 7584210993))) (node (node (lf 85231410240267290920763402) (lf 1053942377691824182) (lf 122052770775062) (lf 85231410240267290920763402)) (node (lf 1515577) (lf 136351522422836) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 9150639020528540401750) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056427) (lf 134703462678598) (lf 2056427) (lf 2056427))) (node (node (lf 11208532131) (lf 112159515197516) (lf 7231952430489609371686) (lf 11208532131)) (node (lf 1613893) (lf 8043744286519220420662) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 137997836943368) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 738665111585325064) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1138699) (lf 3375461) (lf 7305649320498383061004) (lf 1138699)) (node (lf 8633859947400709554314) (lf 117658213859356) (lf 111057654448202) (lf 8633859947400709554314)) (node (lf 129207314768067) (lf 14228111444) (lf 129207314768067) (lf 129207314768067)) (node (lf 130307900137643) (lf 1130507970409906202) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 945853788618653843) (lf 11543085063) (lf 7305793440084505690132) (lf 945853788618653843)) (node (lf 3691421747) (lf 918828890439909420) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 7896161338824648720460) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 1130512369530224682) (lf 2007267) (lf 2007267))) (node (node (lf 15944730714125) (lf 102263642112058) (lf 84669375381530) (lf 15944730714125)) (node (lf 105016045559979) (lf 8412670159695316156468) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120967257) (lf 9150612004428334268512) (lf 8120967257) (lf 8120967257)) (node (lf 8523735103) (lf 134705073422430) (lf 8523735103) (lf 8523735103))) (node (node (lf 10773348923200854310916) (lf 1080981567642140758) (lf 999890383050309670) (lf 10773348923200854310916)) (node (lf 125907571875973) (lf 1080963974583681078) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772475619) (lf 1130500272888872972) (lf 15772475619) (lf 15772475619)) (node (lf 3506477) (lf 792708307113869320) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 286725) (lf 3260721) (lf 828737105206640648) (lf 286725)) (node (lf 125905692565667) (lf 1053962166686400523) (lf 7010555475006696325162) (lf 125905692565667)) (node (lf 8412670172896167502018) (lf 117660227125306) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8634112179769926238370) (lf 1103490769752735756) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1155211) (lf 3539301) (lf 7453232280287582666764) (lf 1155211)) (node (lf 26941055131685) (lf 128653330300956) (lf 1071978764487688286) (lf 26941055131685)) (node (lf 8634058124478159274122) (lf 128657222615126) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224444023324234498218) (lf 1130525562596212762) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 5704687637) (lf 918828887084204043) (lf 891794097059708948) (lf 5704687637)) (node (lf 12148170915) (lf 954857687458938924) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 8265105227498765598796) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 134701583761450) (lf 2023635) (lf 2023635))) (node (node (lf 88521223397525) (lf 14227767307) (lf 6272640670563140157472) (lf 88521223397525)) (node (lf 105015911276715) (lf 8043744285419708792884) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558297154224275530) (lf 8855473108646722584676) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1040497) (lf 5460866824533992112136) (lf 1040497) (lf 1040497)))) (node (node (node (lf 1204363) (lf 3522875) (lf 999873890375893000) (lf 1204363)) (node (lf 10847144907794593103878) (lf 1080989262411497483) (lf 96764003287088) (lf 10847144907794593103878)) (node (lf 127008023060679) (lf 963872583295090746) (lf 127008023060679) (lf 127008023060679)) (node (lf 61029942616163) (lf 1130496974890811412) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 112711552966797) (lf 3162479) (lf 8191237151226128269324) (lf 112711552966797)) (node (lf 130303739076749) (lf 8486511165991677591580) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 126459138850916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856929895) (lf 134700912672800) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 84023517546408279781031942) (lf 1116987274916986924) (lf 747687700647411734) (lf 84023517546408279781031942)) (node (lf 103915996995749) (lf 1026915281496997932) (lf 103915996995749) (lf 103915996995749)) (node (lf 1098999269653364884) (lf 8412679184486756958292) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147479) (lf 1103489673193881656) (lf 8121147479) (lf 8121147479))) (node (node (lf 8117414157133615939724) (lf 16107044875) (lf 882793493800976416) (lf 8117414157133615939724)) (node (lf 1564735) (lf 1053941277307781172) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 1117024657439916144) (lf 14832853197) (lf 14832853197)) (node (lf 3178761) (lf 666607518621007880) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 666609716570521612) (lf 4630683653)) (node (lf 12416589991) (lf 1117024658043895920) (lf 8191246185913173721150) (lf 12416589991)) (node (lf 48933166948361) (lf 116561655005256) (lf 48933166948361) (lf 48933166948361)) (node (lf 1108016365720846534) (lf 1130534358286712852) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1695879) (lf 3187075) (lf 81369766215700) (lf 1695879)) (node (lf 7449468967) (lf 8264961094718503436332) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 9150503904843137646664) (lf 16040714439) (lf 16040714439)) (node (lf 132507192058063) (lf 1130525563267301412) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5973155861) (lf 1116991672963498036) (lf 101160975794198) (lf 5973155861)) (node (lf 93696104730989123407855654) (lf 8264979113515059462196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038389123694614) (lf 1080980467258097748) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147481) (lf 1130534361105285182) (lf 8121147481) (lf 8121147481))) (node (node (lf 10625756950164884652048) (lf 963882479503720524) (lf 7305793448880598712356) (lf 10625756950164884652048)) (node (lf 5033746499) (lf 125356540198966) (lf 5033746499) (lf 5033746499)) (node (lf 105785658228184424664121374) (lf 1130507969201946632) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293463) (lf 6789122469836043321352) (lf 3293463) (lf 3293463)))) (node (node (node (lf 319495) (lf 3359067) (lf 693631314334793740) (lf 319495)) (node (lf 90068884532266470469812234) (lf 100066027552796) (lf 1071964470836396100) (lf 90068884532266470469812234)) (node (lf 58829979607107) (lf 128656551526476) (lf 58829979607107) (lf 58829979607107)) (node (lf 13282160193960349040712) (lf 134705073340438) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1187977) (lf 954848891969896476) (lf 6789149498030877360148) (lf 1187977)) (node (lf 11216124826914795126800) (lf 131952938975276) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1080987069697327304) (lf 1008916276150272072) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 16175177905) (lf 134701315325990) (lf 16175177905) (lf 16175177905))) (node (node (lf 120407060603027) (lf 900822184887795723) (lf 7010510430214329516058) (lf 120407060603027)) (node (lf 12416639157) (lf 8412616116499787612212) (lf 12416639157) (lf 12416639157)) (node (lf 66526426882121) (lf 9150593986731289870426) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056381) (lf 1103512763877933126) (lf 2056381) (lf 2056381))) (node (node (lf 12013854883) (lf 1080980466318344203) (lf 828753597881057318) (lf 12013854883)) (node (lf 55531042086981) (lf 8634058111277509328950) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101304993) (lf 134699569823756) (lf 15101304993) (lf 15101304993)) (node (lf 3260711) (lf 7453232278088559411208) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548883) (lf 3473717) (lf 855758702970912776) (lf 548883)) (node (lf 15369347237) (lf 1117012563684425818) (lf 7231979454286396899370) (lf 15369347237)) (node (lf 8412670172895966150788) (lf 126456320278586) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603338648727339076) (lf 1130525561656688652) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1155085) (lf 3457383) (lf 8191120057635816423436) (lf 1155085)) (node (lf 1351104630041640972) (lf 8043681221830785957916) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 182524098199564) (lf 123159932829786) (lf 182524098199564) (lf 182524098199564)) (node (lf 16175177963) (lf 1130494776672829472) (lf 16175177963) (lf 16175177963))) (node (node (lf 117110136283283) (lf 963864884028997643) (lf 1071938082557329428) (lf 117110136283283)) (node (lf 12282388627) (lf 8634040091381441675308) (lf 12282388627) (lf 12282388627)) (node (lf 48933972369429) (lf 8412724216084984234060) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056371) (lf 1130507971886301232) (lf 2056371) (lf 2056371))) (node (node (lf 103914386186389) (lf 15033491552) (lf 7305676353091263610912) (lf 103914386186389)) (node (lf 9224227824150620029098) (lf 9150566944242804670516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610379350171) (lf 1053967665586847844) (lf 122610379350171) (lf 122610379350171)) (node (lf 925793) (lf 6493884492663606050824) (lf 925793) (lf 925793)))) (node (node (node (lf 1597587) (lf 3350935) (lf 1071931485487693832) (lf 1597587)) (node (lf 11745419427) (lf 125352782102539) (lf 855785091249979448) (lf 11745419427)) (node (lf 8486430125394151096454) (lf 9150566947541339553850) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 1103486372243030036) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7527046286980976582794) (lf 3359091) (lf 891789699013197836) (lf 7527046286980976582794)) (node (lf 8707709976289488486540) (lf 8634112140179386712092) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731147) (lf 15301853284) (lf 7449731147) (lf 7449731147)) (node (lf 69826572574799) (lf 1103475378200330276) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5972877333) (lf 12080021515) (lf 828753594659684374) (lf 5972877333)) (node (lf 101716973625493) (lf 1035922480751755308) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 8412724220483030745172) (lf 1761367) (lf 1761367)) (node (lf 8523800631) (lf 1130525564609478712) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214846487) (lf 16644137080) (lf 891800694129475616) (lf 2214846487)) (node (lf 11732412989545260630046) (lf 102266795671606) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101304989) (lf 1130484879457419272) (lf 15101304989) (lf 15101304989)) (node (lf 3326217) (lf 855758700152012808) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074084997) (lf 3490125) (lf 720652908340887564) (lf 11074084997)) (node (lf 11879620745) (lf 131950724497520) (lf 909831585313407038) (lf 11879620745)) (node (lf 99135754527523827993837576) (lf 125357748158536) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1108016365720617126) (lf 137999849668630) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1140957193) (lf 3383707) (lf 693635712381304852) (lf 1140957193)) (node (lf 12819243183) (lf 8043618180232095678508) (lf 12819243183) (lf 12819243183)) (node (lf 15101190345) (lf 8855392028460266979400) (lf 15101190345) (lf 15101190345)) (node (lf 1080995317913796782) (lf 1130496976098770982) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5973155849) (lf 837769595577647158) (lf 999903577189629974) (lf 5973155849)) (node (lf 135802505339063) (lf 117659824472116) (lf 135802505339063) (lf 135802505339063)) (node (lf 122060220809414) (lf 9150566962934502342742) (lf 122060220809414) (lf 122060220809414)) (node (lf 66527500640313) (lf 1130514570298343492) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15033704604) (lf 1026932874555457612) (lf 8191246171619522560036) (lf 15033704604)) (node (lf 15235326147) (lf 136351656640566) (lf 15235326147) (lf 15235326147)) (node (lf 123710025162959) (lf 1130512367248523272) (lf 123710025162959) (lf 123710025162959)) (node (lf 3440925) (lf 720650713075810312) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1630343) (lf 3490139) (lf 6272613637970259607564) (lf 1630343)) (node (lf 102815948431523) (lf 8043618171436002656284) (lf 8781560015069509140550) (lf 102815948431523)) (node (lf 120410416455883) (lf 119860995244116) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925227) (lf 138004682096662) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 1035913685262712860) (lf 792714904183635988) (lf 1204243)) (node (lf 16174686383) (lf 7896107278036934131756) (lf 16174686383) (lf 16174686383)) (node (lf 1080987069563076752) (lf 9150611991234194735176) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 974899) (lf 1103478677137915946) (lf 974899) (lf 974899))) (node (node (lf 981870491076804746) (lf 981886982677020730) (lf 828746999737548826) (lf 981870491076804746)) (node (lf 136351858475188) (lf 8265060178308352278580) (lf 136351858475188) (lf 136351858475188)) (node (lf 66526963769429) (lf 1035947769519194202) (lf 66526963769429) (lf 66526963769429)) (node (lf 1941725) (lf 1130525565817438282) (lf 1941725) (lf 1941725))) (node (node (lf 8338730055520019054755) (lf 981902375571374166) (lf 855775195645329446) (lf 8338730055520019054755)) (node (lf 117111747289283) (lf 8486529194683838267446) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181475939) (lf 1103472078054785036) (lf 7181475939) (lf 7181475939)) (node (lf 3195179) (lf 6494019600652427411464) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 882780300735184904) (lf 1138821)) (node (lf 99517413499013) (lf 1053965465221333003) (lf 8781505956480817807402) (lf 99517413499013)) (node (lf 56630687899719) (lf 12483280954) (lf 56630687899719) (lf 56630687899719)) (node (lf 125909316706469) (lf 134700106694676) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81000833945388945089052676) (lf 3309929) (lf 792710506137124876) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 8855392004271011168284) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980237) (lf 136354072559706) (lf 13758980237) (lf 13758980237)) (node (lf 16175177957) (lf 1130507970812559392) (lf 16175177957) (lf 16175177957))) (node (node (lf 117110136283269) (lf 1026915282369413164) (lf 765699900402040854) (lf 117110136283269)) (node (lf 1482805) (lf 8486484153190006341676) (lf 1482805) (lf 1482805)) (node (lf 1531272257522515988) (lf 8486529206778466173004) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 9224480056518695862450) (lf 134701986283568) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 103914654638229) (lf 15301959780) (lf 7305703374689027883040) (lf 103914654638229)) (node (lf 9224227823600260169882) (lf 9150593965840568942644) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 120410684874907) (lf 8855491124144743727206) (lf 120410684874907) (lf 120410684874907)) (node (lf 3252619) (lf 630578721601978376) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 3211591) (lf 6051198665889813790732) (lf 872488965)) (node (lf 15503581351) (lf 1117019160754192486) (lf 909828285704781880) (lf 15503581351)) (node (lf 1646665) (lf 9150611983537613340730) (lf 1646665) (lf 1646665)) (node (lf 108203214755541699262988326) (lf 1130512368053829652) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 81605370723245044590002182) (lf 3252619) (lf 8781559983183671934988) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 1080949680932519964) (lf 3288719403) (lf 3288719403)) (node (lf 1695947) (lf 15436071014) (lf 1695947) (lf 1695947)) (node (lf 69826438291535) (lf 1130504672546062372) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3825393673) (lf 954862086377865268) (lf 1071947978161569814) (lf 3825393673)) (node (lf 9002839869819446395028) (lf 9150666019036560490540) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775720983) (lf 8855464092651374805076) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130791) (lf 1103489673596534846) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375596059) (lf 1138814) (lf 1071944679627096096) (lf 6375596059)) (node (lf 105015844192430) (lf 9150422830154240180278) (lf 105015844192430) (lf 105015844192430)) (node (lf 1826911) (lf 1103472077786349576) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 999873890375352328) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221601413) (lf 3424597) (lf 792710503452557324) (lf 13221601413)) (node (lf 96768164659336) (lf 94568469331996) (lf 999903577860980798) (lf 96768164659336)) (node (lf 13490495625) (lf 136352864600136) (lf 13490495625) (lf 13490495625)) (node (lf 57731273498697) (lf 138001057775638) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3288473609) (lf 810733703893778460) (lf 6789122476433113088020) (lf 3288473609)) (node (lf 16040452267) (lf 112161729380396) (lf 16040452267) (lf 16040452267)) (node (lf 16174915785) (lf 8265105225299742343240) (lf 16174915785) (lf 16174915785)) (node (lf 1076488969238724782) (lf 1130507971215212582) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 50029725442067) (lf 918834388870463542) (lf 122052099637270) (lf 50029725442067)) (node (lf 1107986675685277862) (lf 126455917625396) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1108007568553951430) (lf 9150611998930776129622) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905708437688) (lf 138001863475268) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 2617548835) (lf 1080976070084001868) (lf 7453250308979743342630) (lf 2617548835)) (node (lf 14161633475) (lf 900819989488533558) (lf 14161633475) (lf 14161633475)) (node (lf 123160269373646) (lf 137997836812296) (lf 123160269373646) (lf 123160269373646)) (node (lf 3178785) (lf 6272631650169745866760) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13490004101) (lf 3342687) (lf 720652912099065868) (lf 13490004101)) (node (lf 129205167055019) (lf 109961632350236) (lf 999907975907491910) (lf 129205167055019)) (node (lf 129207314784459) (lf 128657088397396) (lf 129207314784459) (lf 129207314784459)) (node (lf 1630361895557480490) (lf 1130496975293464602) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12013707411) (lf 819749699509993516) (lf 7231979442191768993812) (lf 12013707411)) (node (lf 16174686353) (lf 8412634126500250615852) (lf 16174686353) (lf 16174686353)) (node (lf 6107619411) (lf 9150639012831959007304) (lf 6107619411) (lf 6107619411)) (node (lf 1666396739890462770) (lf 1103489672254357546) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1286173) (lf 1053944576715079738) (lf 891797394520850458) (lf 1286173)) (node (lf 1414164371814629418) (lf 918833288486420532) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8120901717) (lf 1117012562812010586) (lf 8120901717) (lf 8120901717)) (node (lf 8523800671) (lf 16442523736) (lf 8523800671) (lf 8523800671))) (node (node (lf 29140078338053) (lf 1026938372113596502) (lf 8191246172719034187814) (lf 29140078338053)) (node (lf 125907840344261) (lf 1035927978309894198) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772459235) (lf 1103475376589717516) (lf 15772459235) (lf 15772459235)) (node (lf 3375405) (lf 765686709349597192) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 891787499989942280) (lf 1138823)) (node (lf 8412526040113556504708) (lf 123154363039840) (lf 855780692129726512) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 8043699252721969889338) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1099004218327990436) (lf 1103472078591655956) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 95118293082253) (lf 3441003) (lf 7453340366678639755276) (lf 95118293082253)) (node (lf 97318390243469) (lf 963856090620674076) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906480325) (lf 128657893703776) (lf 15906480325) (lf 15906480325)) (node (lf 15906676909) (lf 1130514567882424352) (lf 15906676909) (lf 15906676909))) (node (node (lf 954862087049461892) (lf 1053936880133685292) (lf 891800691847462934) (lf 954862087049461892)) (node (lf 1387139475112869924) (lf 9150593961442522431532) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 121510330785941) (lf 9150639015030982262860) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007221) (lf 138000521297968) (lf 2007221) (lf 2007221))) (node (node (lf 103914386137229) (lf 15704342539) (lf 828750298272432160) (lf 103914386137229)) (node (lf 12685058221) (lf 1026919679543509044) (lf 12685058221) (lf 12685058221)) (node (lf 9224362949183415074970) (lf 1117019159881777254) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326211) (lf 7010429355525432049672) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3457353) (lf 6789068428839538032652) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 1080992560946429963) (lf 1071957873766760504) (lf 8486322024707295297670)) (node (lf 57730333745223) (lf 1053944575842664506) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805726941383) (lf 1130525562193559572) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695889) (lf 3449251) (lf 720657306387398676) (lf 1695889)) (node (lf 3154468903) (lf 7822230229749414133804) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 136355548954736) (lf 13893198023) (lf 13893198023)) (node (lf 110621361578709332299202606) (lf 1130512369127571492) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3825475605) (lf 1035926879402246196) (lf 891809487940616214) (lf 3825475605)) (node (lf 34638441930791) (lf 8264961099116549947444) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038939215151174) (lf 9150621005030519259220) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781943) (lf 134702925807678) (lf 16577781943) (lf 16577781943))) (node (node (lf 1318945) (lf 1026930675532202056) (lf 792723700276658212) (lf 1318945)) (node (lf 105015844192430) (lf 116560447045686) (lf 105015844192430) (lf 105015844192430)) (node (lf 69825364451415) (lf 1130496974085505032) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260687) (lf 693629115311538184) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7231862348606289805445) (lf 3359063) (lf 6272586616372495335436) (lf 7231862348606289805445)) (node (lf 1400875) (lf 8043591149838238384156) (lf 8191246189211708604484) (lf 1400875)) (node (lf 50032947060803) (lf 119860458373196) (lf 50032947060803) (lf 50032947060803)) (node (lf 66528037642341) (lf 138001997414422) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11879456909) (lf 10469212167) (lf 7010501419716539875348) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 123156845821996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16175079625) (lf 8486484168583169130568) (lf 16175079625) (lf 16175079625)) (node (lf 7584161841) (lf 1130514568285077542) (lf 7584161841) (lf 7584161841))) (node (node (lf 85232590831888008332066826) (lf 1080963975456096310) (lf 6272613645666841002010) (lf 85232590831888008332066826)) (node (lf 3825655861) (lf 12080627764) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 1053959969005453398) (lf 5973401685) (lf 5973401685)) (node (lf 2056411) (lf 138001997561926) (lf 2056411) (lf 2056411))) (node (node (lf 11476967587) (lf 963886877550231636) (lf 7305739406784581795878) (lf 11476967587)) (node (lf 55530236715075) (lf 8412679167994082541622) (lf 55530236715075) (lf 55530236715075)) (node (lf 53332690018337) (lf 1103512759717183496) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227941) (lf 6272640657369000624136) (lf 3227941) (lf 3227941)))) (node (node (node (lf 106507) (lf 3391845) (lf 7453223273088327909388) (lf 106507)) (node (lf 8633913991695816810634) (lf 119857237147676) (lf 8781650089261079969866) (lf 8633913991695816810634)) (node (lf 8043708269824413548682) (lf 119861129461846) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411962027) (lf 1130511268944838682) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1220629) (lf 11543085067) (lf 882786896731209748) (lf 1220629)) (node (lf 3959857203) (lf 7896161321232462676012) (lf 3959857203) (lf 3959857203)) (node (lf 14698586323) (lf 8265096220299510841420) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 1130514568553513002) (lf 2007251) (lf 2007251))) (node (node (lf 18143888187405) (lf 102263910547514) (lf 6125057710773940551712) (lf 18143888187405)) (node (lf 105016045559963) (lf 8634031088580233429044) (lf 105016045559963) (lf 105016045559963)) (node (lf 8120901705) (lf 1026943868799320160) (lf 8120901705) (lf 8120901705)) (node (lf 8523604031) (lf 138003608305758) (lf 8523604031) (lf 8523604031))) (node (node (lf 11611185315) (lf 1117010364661170262) (lf 91266445148198) (lf 11611185315)) (node (lf 125908377247941) (lf 1116992771602710582) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007363) (lf 1130504670935449612) (lf 15504007363) (lf 15504007363)) (node (lf 3522861) (lf 792708308187611144) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 548869) (lf 3375413) (lf 7305766411889671651336) (lf 548869)) (node (lf 125906229436579) (lf 1053962168901124186) (lf 792726998811541546) (lf 125906229436579)) (node (lf 7822338331541218279556) (lf 119859250413626) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 1130512367516958732) (lf 1876069) (lf 1876069))) (node (node (lf 1269899) (lf 3359079) (lf 747674509863337996) (lf 1269899)) (node (lf 26941055131661) (lf 131951865233436) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 131955757547606) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 137999044902938) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46732801187861) (lf 954857684640038923) (lf 909808494495481876) (lf 46732801187861)) (node (lf 12148170899) (lf 8265105209906579554348) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 9150548943038434689100) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 138000118644778) (lf 2023603) (lf 2023603))) (node (node (lf 88521223397517) (lf 14362402902) (lf 6789149504627947126816) (lf 88521223397517)) (node (lf 105015911276699) (lf 8265105214304626065460) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154224275482) (lf 9150621013826612281444) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1040481) (lf 5903588682303826657288) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1335435) (lf 3211583) (lf 74773770731528) (lf 1335435)) (node (lf 10847144912192639614982) (lf 1080989264223535204) (lf 7231979461982978293816) (lf 10847144912192639614982)) (node (lf 127008023044291) (lf 8412697184591615311930) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273482279) (lf 1103478675661520916) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 6346382602072256233604) (lf 3285391) (lf 7453376395475658784780) (lf 6346382602072256233604)) (node (lf 6936768500368374268044) (lf 9150593952646429409308) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 128658162139236) (lf 1695823) (lf 1695823)) (node (lf 69826572574827) (lf 137999447556128) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2214780949) (lf 94566456066059) (lf 765702099425329174) (lf 2214780949)) (node (lf 103915996995733) (lf 8634112148975479734316) (lf 103915996995733) (lf 103915996995733)) (node (lf 1098995421161226388) (lf 9150548947436481200212) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147447) (lf 1103490772705525816) (lf 8121147447) (lf 8121147447))) (node (node (lf 8117414155484147122316) (lf 16107266160) (lf 882793494874718240) (lf 8117414155484147122316)) (node (lf 34638576148527) (lf 9150666023434607001652) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832853149) (lf 1103458883646619656) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 720650709317632008) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 8191020978444014092300) (lf 4630814725)) (node (lf 11879637129) (lf 1117024658312331376) (lf 891817186803892286) (lf 11879637129)) (node (lf 57729259970569) (lf 117661166649416) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365720846502) (lf 137999044263958) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695919) (lf 3219847) (lf 6125012668180596998164) (lf 1695919)) (node (lf 7449600047) (lf 8486322023603420708908) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 7896161336625625464904) (lf 16040845519) (lf 16040845519)) (node (lf 132507192058031) (lf 134701181108260) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3825475593) (lf 98965107228724) (lf 101162049536022) (lf 3825475593)) (node (lf 93696104730989123407855638) (lf 109963242962996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976631495) (lf 1117009264277127252) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121032793) (lf 1103490773510832196) (lf 8121032793) (lf 8121032793))) (node (node (lf 123705863938193) (lf 963882479772155980) (lf 8191237164420267802660) (lf 123705863938193)) (node (lf 13356277955) (lf 126456051843126) (lf 13356277955) (lf 13356277955)) (node (lf 105785658223678075989245982) (lf 1103489669972656136) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3408153) (lf 7010483398720960593928) (lf 3408153) (lf 3408153)))) (node (node (node (lf 581639) (lf 3391835) (lf 8191048000041778364428) (lf 581639)) (node (lf 90068884532267569981440010) (lf 8264961085922410414108) (lf 909835982286176326) (lf 90068884532267569981440010)) (node (lf 99739700883462732043010058) (lf 136353133035596) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196222757368004680) (lf 138003608223766) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 11879587985) (lf 954848892238331932) (lf 747678907909849108) (lf 11879587985)) (node (lf 1369155862660497424) (lf 136350985551916) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1008919579920498832) (lf 8486529204579442917448) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 132507124990128) (lf 137999850209318) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 120409073885339) (lf 900822189384204346) (lf 7305658335394219212826) (lf 120409073885339)) (node (lf 136901614297269) (lf 9150485879449511854132) (lf 136901614297269) (lf 136901614297269)) (node (lf 5973401673) (lf 1026940570264436826) (lf 5973401673) (lf 5973401673)) (node (lf 2007277) (lf 1130534361642156102) (lf 2007277) (lf 2007277))) (node (node (lf 15235080355) (lf 1117009264881107028) (lf 7305766428382346068006) (lf 15235080355)) (node (lf 97926681115941660810297348) (lf 9150566945342316298294) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709958095008) (lf 137998104707084) (lf 123709958095008) (lf 123709958095008)) (node (lf 3309863) (lf 747672310840082440) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548899) (lf 3506485) (lf 8781505937789120135176) (lf 548899)) (node (lf 12148056197) (lf 119855828156506) (lf 7453340383171314171946) (lf 12148056197)) (node (lf 8412670172896167501956) (lf 128655343566906) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1603338648727339044) (lf 134699570495500) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 24740152582149) (lf 3539303) (lf 765688909446594572) (lf 24740152582149)) (node (lf 1351106279510409228) (lf 9150485866255372320796) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1495237412451287052) (lf 126458467762266) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906726117) (lf 1130496975696117792) (lf 15906726117) (lf 15906726117))) (node (node (lf 99516339626117) (lf 963864887586111532) (lf 855768595756695574) (lf 99516339626117)) (node (lf 12550824099) (lf 9150548925446248644652) (lf 12550824099) (lf 12550824099)) (node (lf 46734814781461) (lf 8634085144969901506636) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 1130511270421233712) (lf 1859795) (lf 1859795))) (node (node (lf 121506572230805) (lf 15033171979) (lf 7453250305681208459296) (lf 121506572230805)) (node (lf 9224227824150620029082) (lf 981883683269722164) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733439179) (lf 9150666049822886068324) (lf 121510733439179) (lf 121510733439179)) (node (lf 3187075) (lf 7305541231908302716936) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597603) (lf 3547567) (lf 666609712141336588) (lf 1597603)) (node (lf 12282290339) (lf 125353654730852) (lf 882806687940509752) (lf 12282290339)) (node (lf 8486466154191170060422) (lf 981886981804605498) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61029808136231) (lf 1130507970007253012) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046286980775231620) (lf 3391859) (lf 909804096448970764) (lf 7527046286980775231620)) (node (lf 8707709974640019669132) (lf 1035913684658733084) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989319) (lf 128658296356966) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324327) (lf 1130496975964553252) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2214780937) (lf 918833285130780683) (lf 891803990382395414) (lf 2214780937)) (node (lf 103915996881045) (lf 8855491092258906521644) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106587207) (lf 8486511196778003169364) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798679) (lf 134702523285560) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228128799) (lf 1032199) (lf 909815091565248544) (lf 4228128799)) (node (lf 11732696719070832476190) (lf 8043618185729653817398) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 14832804045) (lf 137997836271624) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 891787497707847688) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221568645) (lf 3539277) (lf 738667307118805004) (lf 13221568645)) (node (lf 12416491657) (lf 136348502573176) (lf 999903577189843006) (lf 12416491657)) (node (lf 13490512069) (lf 126457259802696) (lf 13490512069) (lf 13490512069)) (node (lf 9076870067985174806694) (lf 138000118136854) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214731789) (lf 123154362793995) (lf 8781343814799604269076) (lf 2214731789)) (node (lf 16040468655) (lf 8633913990591875072044) (lf 16040468655) (lf 16040468655)) (node (lf 16174932169) (lf 9150539933640156676168) (lf 16174932169) (lf 16174932169)) (node (lf 8855513644349823500462) (lf 1130500274633703462) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10330573028833030750228) (lf 12214919222) (lf 108857557303318) (lf 10330573028833030750228)) (node (lf 855785096552530086) (lf 119858847760436) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 135254830145746) (lf 8412724221582542372950) (lf 135254830145746) (lf 135254830145746)) (node (lf 13872496543862660726840) (lf 134703328460868) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 123156108116112) (lf 1035940073810214988) (lf 891802893152731172) (lf 123156108116112)) (node (lf 13624729795) (lf 12214845494) (lf 13624729795) (lf 13624729795)) (node (lf 122610245099727) (lf 1103492968507588616) (lf 122610245099727) (lf 122610245099727)) (node (lf 3473693) (lf 8191075019440519381000) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122313) (lf 3539291) (lf 7231844329804901122060) (lf 1122313)) (node (lf 129204227498147) (lf 8633913981795782049820) (lf 999907975236354118) (lf 129204227498147)) (node (lf 129206509478091) (lf 123159530176596) (lf 129206509478091) (lf 129206509478091)) (node (lf 61030076604459) (lf 1130491477735243802) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1812111379) (lf 1080949679992307723) (lf 7010591491709087449108) (lf 1812111379)) (node (lf 11879686289) (lf 8412616112101741101100) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 1026930674659786824) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 1130500274902138922) (lf 811091) (lf 811091))) (node (node (lf 981886983818403978) (lf 1008908577555300363) (lf 7305766421785276301338) (lf 981886983818403978)) (node (lf 1531963) (lf 8412634130898297126964) (lf 1531963) (lf 1531963)) (node (lf 6510288981) (lf 8855491117547673960538) (lf 6510288981) (lf 6510288981)) (node (lf 1941693) (lf 138002266128458) (lf 1941693) (lf 1941693))) (node (node (lf 1351717) (lf 1008923973335646294) (lf 8781505954281794551846) (lf 1351717)) (node (lf 125907840311491) (lf 1026920779055136822) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778806339) (lf 1130493675819008012) (lf 6778806339) (lf 6778806339)) (node (lf 3244331) (lf 7010528434717234380808) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 7453376393276635529224) (lf 1204357)) (node (lf 125906229502117) (lf 1080987065200279648) (lf 882798991359115306) (lf 125906229502117)) (node (lf 56630687948871) (lf 8043681238323460374586) (lf 56630687948871) (lf 56630687948871)) (node (lf 130307497435301) (lf 137998641578004) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81000834017446539126980612) (lf 3342697) (lf 828739303156154380) (lf 81000834017446539126980612)) (node (lf 103915460059301) (lf 954848891365916700) (lf 103915460059301) (lf 103915460059301)) (node (lf 112713566560397) (lf 14630764634) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177933) (lf 1103489671583268896) (lf 16175177933) (lf 16175177933))) (node (node (lf 810733704834072708) (lf 1035922481355735084) (lf 792721498568917014) (lf 810733704834072708)) (node (lf 31339638579237) (lf 9150566939844758159404) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544182333624451366932) (lf 8634103159368411021388) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2040053) (lf 138000521166896) (lf 2040053) (lf 2040053))) (node (node (lf 121506840682645) (lf 15435874315) (lf 792721501253402656) (lf 121506840682645)) (node (lf 12685107381) (lf 1008905281033994292) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675210) (lf 9150639029324633423974) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260675) (lf 666607513118081032) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 6124985642184786214924) (lf 1409359877)) (node (lf 15503646887) (lf 126452897923174) (lf 909828286778523704) (lf 15503646887)) (node (lf 48933166964805) (lf 8634112156672061128762) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143526599) (lf 1130514567077117972) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187979) (lf 3375481) (lf 999876089399148556) (lf 1187979)) (node (lf 3288719399) (lf 1116978477951549468) (lf 3288719399) (lf 3288719399)) (node (lf 1695943) (lf 131957099724906) (lf 1695943) (lf 1695943)) (node (lf 69826438291503) (lf 1130507971080994852) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5972877321) (lf 963869285364187188) (lf 792726996127137814) (lf 5972877321)) (node (lf 9002857884217955877012) (lf 1080958477025542188) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 9150611997831264501844) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130775) (lf 1130511271360757822) (lf 16712130775) (lf 16712130775))) (node (node (lf 4228112407) (lf 963880280480464968) (lf 999887085186564128) (lf 4228112407)) (node (lf 12819316918) (lf 837769594705231926) (lf 12819316918) (lf 12819316918)) (node (lf 53332690034775) (lf 1103473177297993736) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162383) (lf 74773770190856) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 3473749) (lf 76971719704588) (lf 11074183301)) (node (lf 101166211170440) (lf 8412490002516081475612) (lf 8781650082664010203198) (lf 101166211170440)) (node (lf 110514207752328) (lf 13422805064) (lf 110514207752328) (lf 110514207752328)) (node (lf 66528037642343) (lf 134702925594646) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288604689) (lf 810733704162213916) (lf 7305631310497920057364) (lf 3288604689)) (node (lf 12819226791) (lf 116559775957036) (lf 12819226791) (lf 12819226791)) (node (lf 16175079629) (lf 9150548940839411433544) (lf 16175079629) (lf 16175079629)) (node (lf 1974385) (lf 1130511269750145062) (lf 1974385) (lf 1974385))) (node (node (lf 50031738724379) (lf 1026920779927552054) (lf 6980042774) (lf 50031738724379)) (node (lf 1107989974287311014) (lf 128654940913716) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 53332287348821) (lf 1026938371241181270) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905708437688) (lf 1130534361507938372) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 2885984291) (lf 1117004867103031372) (lf 8191120071929467584550) (lf 2885984291)) (node (lf 15235375299) (lf 8265060179407863906358) (lf 15235375299) (lf 15235375299)) (node (lf 123160269340878) (lf 1130525561388253192) (lf 123160269340878) (lf 123160269340878)) (node (lf 3244321) (lf 6493992579054663139336) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13490069641) (lf 3490145) (lf 8191075021639542636556) (lf 13490069641)) (node (lf 129205167022243) (lf 112160655638556) (lf 8781650087062056714310) (lf 129205167022243)) (node (lf 120410416439491) (lf 131955623329876) (lf 120410416439491) (lf 120410416439491)) (node (lf 13355938164155175485482) (lf 1130500273828397082) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14161191059) (lf 837764092583575559) (lf 855765298966937620) (lf 14161191059)) (node (lf 1080961229026328720) (lf 8486421102795223040044) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5839151171) (lf 9150666034429723279432) (lf 5839151171) (lf 5839151171)) (node (lf 2023669) (lf 1130511270018580522) (lf 2023669) (lf 2023669))) (node (node (lf 18143888236565) (lf 1080966172666970123) (lf 891797395594592282) (lf 18143888236565)) (node (lf 1414164371814629402) (lf 8043735278220454035508) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526963769417) (lf 8486529217773582450784) (lf 66526963769417) (lf 66526963769417)) (node (lf 8523800639) (lf 16845176920) (lf 8523800639) (lf 8523800639))) (node (node (lf 55528894341157) (lf 1035945571099918422) (lf 909818391173873702) (lf 55528894341157)) (node (lf 125908377215173) (lf 8855491097756464660534) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789635) (lf 1130496974353940492) (lf 15369789635) (lf 15369789635)) (node (lf 3440941) (lf 7305703361494888349704) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 8781541966586139164680) (lf 1204359)) (node (lf 1368103) (lf 123154631475296) (lf 891809489148756016) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 8043735281518988918842) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003074083391570215076) (lf 1130493676355878932) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112710479126669) (lf 3457387) (lf 7305793435686459179020) (lf 112710479126669)) (node (lf 103915728511117) (lf 8265123215508996046876) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758931085) (lf 131956428636256) (lf 13758931085) (lf 13758931085)) (node (lf 15906480301) (lf 134700912541728) (lf 15906480301) (lf 15906480301))) (node (node (lf 7822230220957683957892) (lf 1080958476085461003) (lf 87966836064278) (lf 7822230220957683957892)) (node (lf 1387139475112869908) (lf 1008900882987483180) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 117112149942421) (lf 1053954471447314508) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 1130534360165761072) (lf 2023543) (lf 2023543))) (node (node (lf 6936696433977169445004) (lf 15704612970) (lf 828750299346173984) (lf 6936696433977169445004)) (node (lf 12685058205) (lf 9150620987438333214772) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956382669815962) (lf 9150666053121420951658) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3449251) (lf 7231790284410349322248) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3490121) (lf 7010429357724455305228) (lf 2483134469)) (node (lf 11879637157) (lf 1080992562758418538) (lf 882809986475393086) (lf 11879637157)) (node (lf 48933166964745) (lf 1080966173606936634) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805726941351) (lf 134700107366420) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433739) (lf 3473785) (lf 738671705165316116) (lf 1433739)) (node (lf 4228243499) (lf 9150395803058917769260) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 16107159664) (lf 14966972619) (lf 14966972619)) (node (lf 132507192090855) (lf 1103492970386636836) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5972959253) (lf 1053941275965161483) (lf 96762929217558) (lf 5972959253)) (node (lf 34638441930775) (lf 8486322028001467220020) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038939215151126) (lf 9150639019429028773972) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577650871) (lf 138001460691006) (lf 16577650871) (lf 16577650871))) (node (node (lf 53328528793629) (lf 1117002667811340360) (lf 828752497295687716) (lf 53328528793629)) (node (lf 1597507) (lf 117659958689846) (lf 1597507) (lf 1597507)) (node (lf 69825364451407) (lf 1130500272620437512) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293455) (lf 693629116385280008) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1105927) (lf 3408215) (lf 7010456379322219577356) (lf 1105927)) (node (lf 58827831877675) (lf 8412526031313100505116) (lf 891820485338775620) (lf 58827831877675)) (node (lf 58829979623499) (lf 123158993305676) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454227529) (lf 138002265882646) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1187981) (lf 10469212171) (lf 7305649324896429572116) (lf 1187981)) (node (lf 1450033) (lf 125355869110316) (lf 1450033) (lf 1450033)) (node (lf 15101141137) (lf 9150566955237920948296) (lf 15101141137) (lf 15101141137)) (node (lf 16175194349) (lf 134701315194918) (lf 16175194349) (lf 16175194349))) (node (node (lf 85232590957989897477251082) (lf 12482723847) (lf 720660608680460314) (lf 85232590957989897477251082)) (node (lf 66524279136309) (lf 7527172400960118521908) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287348809) (lf 1117010363788755030) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056379) (lf 1130525565549002822) (lf 2056379) (lf 2056379))) (node (node (lf 12013838499) (lf 963886877818667092) (lf 7453313359374526644262) (lf 12013838499)) (node (lf 46734412161093) (lf 8486466144289054965814) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457315872) (lf 1130534357481406472) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162407) (lf 6789149491433807593480) (lf 3162407) (lf 3162407)))) (node (node (node (lf 221195) (lf 3424613) (lf 738667310608580620) (lf 221195)) (node (lf 8633913990596238000266) (lf 123155772080156) (lf 1071967769371410506) (lf 8633913990596238000266)) (node (lf 8634004080183119200394) (lf 123159664394326) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411765419) (lf 1130512368456482842) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3556941843) (lf 11543863340) (lf 8191237155624174780436) (lf 3556941843)) (node (lf 3959873587) (lf 8265096202707324796972) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 8486457149184428113996) (lf 14295916739) (lf 14295916739)) (node (lf 2007219) (lf 134701583630378) (lf 2007219) (lf 2007219))) (node (node (lf 1279039888305635348) (lf 13422878792) (lf 6272631663363885400096) (lf 1279039888305635348)) (node (lf 103916399648939) (lf 8855392017465150701620) (lf 103916399648939) (lf 103916399648939)) (node (lf 1794139) (lf 1035951068054077536) (lf 1794139) (lf 1794139)) (node (lf 69826438225983) (lf 1130534363252768862) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12148056227) (lf 1026940571136852058) (lf 1071947978161979430) (lf 12148056227)) (node (lf 117111747289221) (lf 109963645616186) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 1103486371706159116) (lf 15504007331) (lf 15504007331)) (node (lf 3178801) (lf 7010591485112017682440) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 286731) (lf 3391797) (lf 7453340364479616499720) (lf 286731)) (node (lf 12148121765) (lf 1080983764853276683) (lf 828755795830571050) (lf 12148121765)) (node (lf 8412634141899923931268) (lf 123157785346106) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139264581) (lf 1130514566540247052) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1400971) (lf 3408231) (lf 7453250294686092181516) (lf 1400971)) (node (lf 24741897609229) (lf 136349911810076) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 136353804124246) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224435015574619766954) (lf 1130534358689366042) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 99516339626131) (lf 954857688331354156) (lf 999880487445659668) (lf 99516339626131)) (node (lf 12550856883) (lf 8412679162496524402732) (lf 12550856883) (lf 12550856883)) (node (lf 14698569923) (lf 963882478899740748) (lf 14698569923) (lf 14698569923)) (node (lf 2056419) (lf 1130534359763107882) (lf 2056419) (lf 2056419))) (node (node (lf 103914654638235) (lf 14362435670) (lf 747685504979615776) (lf 103914654638235)) (node (lf 105015911211163) (lf 963869284760207412) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224209946) (lf 1035953267077333092) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 991345) (lf 6051162634893771505672) (lf 991345) (lf 991345)))) (node (node (node (lf 1597579) (lf 3244351) (lf 1071931485487562760) (lf 1597579)) (node (lf 10847144912193109417990) (lf 1117018060974129252) (lf 7453340390867895566392) (lf 10847144912193109417990)) (node (lf 127008023109831) (lf 8486484160886587736122) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029942616135) (lf 1130500273425743892) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7526974222789667537028) (lf 3309935) (lf 891789697939456012) (lf 7526974222789667537028)) (node (lf 8707709976289488486564) (lf 1008892086894460956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302214727) (lf 131956697071716) (lf 5302214727) (lf 5302214727)) (node (lf 62129856929871) (lf 1130534359092019232) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1543675913) (lf 94567329153068) (lf 792723697592205334) (lf 1543675913)) (node (lf 99517816152213) (lf 8855473077860397006892) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 963886876946251860) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800679) (lf 1130514569493037112) (lf 8523800679) (lf 8523800679))) (node (node (lf 8117414157133615890572) (lf 16644104312) (lf 891800693055733792) (lf 8117414157133615890572)) (node (lf 69823216705591) (lf 1080962875072053300) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305045) (lf 1130480481410842632) (lf 15101305045) (lf 15101305045)) (node (lf 3227913) (lf 792708304429301768) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9463472261) (lf 3440973) (lf 666609717644263436) (lf 9463472261)) (node (lf 12416508041) (lf 131950456062064) (lf 8781541996272953114686) (lf 12416508041)) (node (lf 57730333745161) (lf 119860189937736) (lf 57730333745161) (lf 57730333745161)) (node (lf 1071983720075411622) (lf 137999446966294) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 927837190414745734) (lf 3416479) (lf 6272586620770541846548) (lf 927837190414745734)) (node (lf 11879702699) (lf 102266124582956) (lf 11879702699) (lf 11879702699)) (node (lf 15101190349) (lf 8265096218100487585864) (lf 15101190349) (lf 15101190349)) (node (lf 131407411994799) (lf 137999715991588) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5972959241) (lf 98964502642699) (lf 891817184522125334) (lf 5972959241)) (node (lf 93696104703966975552176150) (lf 112162266251316) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804653068487) (lf 8412697199984778100822) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121032761) (lf 1130512371275055172) (lf 8121032761) (lf 8121032761))) (node (node (lf 10805805200) (lf 981896874993221643) (lf 7453376408669798318116) (lf 10805805200)) (node (lf 13624713411) (lf 128655075131446) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195735) (lf 1130511267736879112) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195163) (lf 7231844327605877866504) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122439) (lf 3440987) (lf 693631315408535564) (lf 1122439)) (node (lf 102816082665643) (lf 102265050841116) (lf 8191264204709729747014) (lf 102816082665643)) (node (lf 99740291233317385855918090) (lf 13691240524) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13282196226605860044872) (lf 16442523670) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1319057) (lf 963856091493089308) (lf 7453250299084138692628) (lf 1319057)) (node (lf 11879702701) (lf 11543756844) (lf 11879702701) (lf 11879702701)) (node (lf 1080977173958426768) (lf 8634103157169387765832) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 974947) (lf 1103512761730449446) (lf 974947) (lf 974947))) (node (node (lf 120409073868947) (lf 963872580610506763) (lf 8191102050933888303130) (lf 120409073868947)) (node (lf 16711622839) (lf 900818889976905780) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 8634112174264247173210) (lf 8120901719) (lf 8120901719)) (node (lf 2007261) (lf 134703731114058) (lf 2007261) (lf 2007261))) (node (node (lf 12013887651) (lf 1117009265149542484) (lf 855775194571587622) (lf 12013887651)) (node (lf 117111478853827) (lf 981884782781349942) (lf 117111478853827) (lf 117111478853827)) (node (lf 1859683) (lf 1130488178260787212) (lf 1859683) (lf 1859683)) (node (lf 3326247) (lf 747672311913824264) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 7305793433487435923464) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 119856096591962) (lf 855777393594843178) (lf 15369412773)) (node (lf 1630279) (lf 131953878499386) (lf 1630279) (lf 1630279)) (node (lf 1603336999258325028) (lf 137998105378828) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 42334217805837) (lf 3178857) (lf 8781415867995595816972) (lf 42334217805837)) (node (lf 97318390292645) (lf 9150503880653881835548) (lf 97318390292645) (lf 97318390292645)) (node (lf 182524098150412) (lf 128657491050586) (lf 182524098150412) (lf 182524098150412)) (node (lf 15906726093) (lf 1130500274231050272) (lf 15906726093) (lf 15906726093))) (node (node (lf 117108525670533) (lf 981879282806915083) (lf 84668301131798) (lf 117108525670533)) (node (lf 12550824083) (lf 963864886713696300) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 9150593979034708475980) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859763) (lf 1130512369932877872) (lf 1859763) (lf 1859763))) (node (node (lf 103914386186381) (lf 15301640199) (lf 765699903489130528) (lf 103914386186381)) (node (lf 9224227824150619963546) (lf 8412724202890844700724) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733373595) (lf 1080989263351119972) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195139) (lf 7453115184498247565320) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 5682263784414951669772) (lf 7158066364012550996100)) (node (lf 15503515811) (lf 1053968765970890854) (lf 891813887195267128) (lf 15503515811)) (node (lf 8486466157489772093574) (lf 9150593969139103825978) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798918) (lf 1103489670777962516) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 385041) (lf 3424627) (lf 8191264172823892541452) (lf 385041)) (node (lf 8707709976289488437388) (lf 9150638988642703196188) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731143) (lf 131956831289446) (lf 7449731143) (lf 7449731143)) (node (lf 61030076833871) (lf 1103478676735262756) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3825475607) (lf 954862086109429812) (lf 91265370996758) (lf 3825475607)) (node (lf 9002857885867424759972) (lf 9150638997438796218412) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587159) (lf 9150593983432754987092) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986798647) (lf 138001058168888) (lf 7986798647) (lf 7986798647))) (node (node (lf 2080595991) (lf 1106046) (lf 999887084515426336) (lf 2080595991)) (node (lf 96114251522628260181950494) (lf 8486340043499488362550) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832803997) (lf 1130488177992351752) (lf 14832803997) (lf 14832803997)) (node (lf 3195149) (lf 909801896485765128) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000375941) (lf 3375445) (lf 747674506507763724) (lf 10000375941)) (node (lf 12416589961) (lf 136348771008632) (lf 104460584681534) (lf 12416589961)) (node (lf 110514274869385) (lf 128656283091016) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454243941) (lf 134701985955862) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288473613) (lf 9060728843) (lf 6125039689778361270292) (lf 3288473613)) (node (lf 11745452199) (lf 837764097147093036) (lf 11745452199) (lf 11745452199)) (node (lf 16175079631) (lf 954873080621727816) (lf 16175079631) (lf 16175079631)) (node (lf 1080995317913600174) (lf 1103483074916057126) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10330573028832359645192) (lf 12214255627) (lf 108858631045142) (lf 10330573028832359645192)) (node (lf 9076653869361651925158) (lf 123157382692916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254360342726) (lf 8486511197877514797142) (lf 135254360342726) (lf 135254360342726)) (node (lf 16712122612) (lf 1130525565414785092) (lf 16712122612) (lf 16712122612))) (node (node (lf 15033704592) (lf 1053954470104891403) (lf 909817290588504100) (lf 15033704592)) (node (lf 14161600707) (lf 8265042165009354391606) (lf 14161600707) (lf 14161600707)) (node (lf 1008928926708973774) (lf 1130514566271811592) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3490077) (lf 720650714149552136) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4899086345) (lf 3277151) (lf 7305631306099873546252) (lf 4899086345)) (node (lf 129205167038635) (lf 8855274910680699322396) (lf 108858631192646) (lf 129205167038635)) (node (lf 120410282221763) (lf 125358553464916) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630363545429098570) (lf 1130493676758532122) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1812127763) (lf 1116978478823964700) (lf 828743701202665492) (lf 1812127763)) (node (lf 16174686381) (lf 9150485875051465343020) (lf 16174686381) (lf 16174686381)) (node (lf 5839167571) (lf 8855473093253559795784) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 1130504672948715562) (lf 811059) (lf 811059))) (node (node (lf 8043618171440365453450) (lf 1035930178205564986) (lf 8191210137324945391642) (lf 8043618171440365453450)) (node (lf 34638576050203) (lf 8486421107193269551156) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865737) (lf 1053962168028708954) (lf 66526426865737) (lf 66526426865737)) (node (lf 1810621) (lf 1130534361910591562) (lf 1810621) (lf 1810621))) (node (node (lf 29140078338083) (lf 1008923973604081750) (lf 7453376409769309945894) (lf 29140078338083)) (node (lf 125908377182403) (lf 8634112154473037873206) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 1103473177566429196) (lf 7181492323) (lf 7181492323)) (node (lf 3260715) (lf 7305676339897124077576) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335429) (lf 3473719) (lf 891787498916200456) (lf 1335429)) (node (lf 125905692565637) (lf 1117015861950873696) (lf 8781541985277836836906) (lf 125905692565637)) (node (lf 98530627489893313900199942) (lf 8265042167208377647162) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099008066820260036) (lf 1130488178797658132) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 81000834017453136398098442) (lf 3359083) (lf 828739304229896204) (lf 81000834017453136398098442)) (node (lf 95119232770189) (lf 8043744272225569259548) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849485) (lf 125359358771296) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177901) (lf 1130511269347491872) (lf 16175177901) (lf 16175177901))) (node (node (lf 954848892909928580) (lf 1035922481624170540) (lf 828750296124751894) (lf 954848892909928580)) (node (lf 31339638579221) (lf 981879285223211052) (lf 31339638579221) (lf 31339638579221)) (node (lf 1531270608053633044) (lf 9150611993433217990732) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007269) (lf 1130525564072607792) (lf 2007269) (lf 2007269))) (node (node (lf 103914654638221) (lf 15436177510) (lf 8191147090228696973344) (lf 103914654638221)) (node (lf 12685107373) (lf 8486529193584326639668) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675162) (lf 9150666050922397696102) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293443) (lf 5903624711100845686792) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 6272559594774731063308) (lf 2483101701)) (node (lf 127005875298467) (lf 126452293746699) (lf 999900278654959672) (lf 127005875298467)) (node (lf 57729259987013) (lf 8855473085556978401338) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526567) (lf 134700107235348) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187975) (lf 3408249) (lf 76972793987084) (lf 1187975)) (node (lf 4228259887) (lf 6715425585324827770924) (lf 4228259887) (lf 4228259887)) (node (lf 1827023) (lf 136355146301546) (lf 1827023) (lf 1827023)) (node (lf 110621361578709332567834670) (lf 1103489671851704356) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5973155863) (lf 981883680853491723) (lf 909820588183601174) (lf 5973155863)) (node (lf 9002857885867424645268) (lf 1116987274044571692) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 47834326425623) (lf 1026937271729553492) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130743) (lf 1130512370872401982) (lf 16712130743) (lf 16712130743))) (node (node (lf 6375596055) (lf 981894679258415176) (lf 747687705076613156) (lf 6375596055)) (node (lf 12819316910) (lf 109963377180726) (lf 12819316910) (lf 12819316910)) (node (lf 69825498701915) (lf 1130494775062216712) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211535) (lf 6125012661583527231496) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221666949) (lf 3490133) (lf 76972793446412) (lf 13221666949)) (node (lf 101166882275464) (lf 98966515908636) (lf 1071961172301643838) (lf 101166882275464)) (node (lf 1663051) (lf 116561923440716) (lf 1663051) (lf 1663051)) (node (lf 62129454243913) (lf 138001460477974) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9731940489) (lf 819740903148535836) (lf 720657310145576980) (lf 9731940489)) (node (lf 16040452263) (lf 117659287601196) (lf 16040452263) (lf 16040452263)) (node (lf 15101173905) (lf 963880279876485192) (lf 15101173905) (lf 15101173905)) (node (lf 62129856913457) (lf 1103490771497566246) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 50031738740763) (lf 1035927979182309430) (lf 130849266401302) (lf 50031738740763)) (node (lf 1107989974220161190) (lf 131953475846196) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 48934106603593) (lf 1035945570495938646) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712106168) (lf 1130514570432561222) (lf 16712106168) (lf 16712106168))) (node (node (lf 2886000675) (lf 112158642372619) (lf 8781415882289246978086) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 918834387998048310) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610177982670) (lf 134699302060040) (lf 122610177982670) (lf 122610177982670)) (node (lf 3277089) (lf 7305649318299359805448) (lf 3277089) (lf 3277089)))) (node (node (node (lf 900799099506311300) (lf 3514795) (lf 7010501415318493364236) (lf 900799099506311300)) (node (lf 6862972516324592599178) (lf 116558702215196) (lf 999910174259609674) (lf 6862972516324592599178)) (node (lf 129207314800843) (lf 136353669906516) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407546245347) (lf 1130504671874973722) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 14161240211) (lf 837764098019508268) (lf 855765300040679444) (lf 14161240211)) (node (lf 1466419) (lf 9150503889449974857772) (lf 1466419) (lf 1466419)) (node (lf 5839151123) (lf 1117002667207360584) (lf 5839151123) (lf 5839151123)) (node (lf 2056437) (lf 1103490771766001706) (lf 2056437) (lf 2056437))) (node (node (lf 18143888236557) (lf 1116994971498381370) (lf 999883785980543002) (lf 18143888236557)) (node (lf 1414162721943142426) (lf 8265096207105371308084) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510288969) (lf 8634103170363527299168) (lf 6510288969) (lf 6510288969)) (node (lf 8523735135) (lf 138004682096728) (lf 8523735135) (lf 8523735135))) (node (node (lf 10773132750418740527108) (lf 1035945571368353878) (lf 8781559997477323096102) (lf 10773132750418740527108)) (node (lf 117111478853765) (lf 1053942376819408950) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789603) (lf 1103478675124649996) (lf 15369789603) (lf 15369789603)) (node (lf 3457325) (lf 7453277314084833198088) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335431) (lf 3473723) (lf 909801897425715208) (lf 1335431)) (node (lf 56628540137507) (lf 1053967664244621323) (lf 8191246178216592326704) (lf 56628540137507)) (node (lf 98531217821735768159698950) (lf 8412670162993851039802) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099008066820014244) (lf 1103473178103300116) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 95118293049477) (lf 3506539) (lf 7453367388276404027404) (lf 95118293049477)) (node (lf 130304007577741) (lf 9150566931048665137180) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832738445) (lf 136354475212896) (lf 14832738445) (lf 14832738445)) (node (lf 8855504637150434525356) (lf 137999447425056) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954862087519248516) (lf 1116987274648551468) (lf 999887084514967574) (lf 954862087519248516)) (node (lf 1387137825643986964) (lf 8486529189186280128556) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 121510330671253) (lf 1117004866230616140) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523817079) (lf 1103486374658949176) (lf 8523817079) (lf 8523817079))) (node (node (lf 8117288054694580748428) (lf 16107044871) (lf 855771896036704288) (lf 8117288054694580748428)) (node (lf 12684992669) (lf 1035926878798266420) (lf 12684992669) (lf 12684992669)) (node (lf 15101305051) (lf 1080992561886003306) (lf 15101305051) (lf 15101305051)) (node (lf 3514795) (lf 7305577260705321746440) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 7231790286609372577804) (lf 4630618117)) (node (lf 12416508069) (lf 1117021359777448042) (lf 882809987549134910) (lf 12416508069)) (node (lf 57729259986953) (lf 1116994970625966138) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143297191) (lf 137998642249748) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695883) (lf 3506553) (lf 828743699054903316) (lf 1695883)) (node (lf 7449468971) (lf 810742499382820908) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 16644030584) (lf 16040714443) (lf 16040714443)) (node (lf 132507192090831) (lf 1130514568150859812) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3825377289) (lf 1080962874132037643) (lf 999895880608120854) (lf 3825377289)) (node (lf 31339772698647) (lf 102266661453876) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511405016791359471638) (lf 1053958869493825620) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1117028512710705334) (lf 1130525565012131902) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 6509830173) (lf 1117002668079775816) (lf 7231979450987862016036) (lf 6509830173)) (node (lf 4765294659) (lf 119858981978166) (lf 4765294659) (lf 4765294659)) (node (lf 69825364418591) (lf 1103483072902791176) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227927) (lf 6272613635771236352008) (lf 3227927) (lf 3227927)))) (node (node (node (lf 73735) (lf 3424599) (lf 7305604284502109274124) (lf 73735)) (node (lf 90067113590792198824411146) (lf 8855247889082935050268) (lf 999906875724726340) (lf 90067113590792198824411146)) (node (lf 58829174300739) (lf 125358016593996) (lf 58829174300739) (lf 58829174300739)) (node (lf 66527500738633) (lf 16442392598) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10805715081) (lf 10470121500) (lf 738671708655091732) (lf 10805715081)) (node (lf 62125695672337) (lf 126455380754476) (lf 62125695672337) (lf 62125695672337)) (node (lf 16174882961) (lf 981894678385999944) (lf 16174882961) (lf 16174882961)) (node (lf 132507192107185) (lf 137999850078246) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 85232590957989897410068490) (lf 12482723851) (lf 7305649328194964455450) (lf 85232590957989897410068490)) (node (lf 8120639543) (lf 7822320306140008218676) (lf 8120639543) (lf 8120639543)) (node (lf 66526963769431) (lf 8412724223781565628506) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056429) (lf 134703462809670) (lf 2056429) (lf 2056429))) (node (node (lf 15235063971) (lf 1008922874092453972) (lf 828753596807315494) (lf 15235063971)) (node (lf 55530505183301) (lf 9150548930943806783542) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321437) (lf 1103463281961631756) (lf 15101321437) (lf 15101321437)) (node (lf 3211559) (lf 7010510420318724866056) (lf 3211559) (lf 3211559)))) (node (node (node (lf 352267) (lf 3457381) (lf 8191093036038052151308) (lf 352267)) (node (lf 8633913991695749628042) (lf 125354795368476) (lf 122052770775128) (lf 8633913991695749628042)) (node (lf 8634058124478226456714) (lf 125358687682646) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 129207851638955) (lf 1130514567479771162) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3557007381) (lf 900814492534374444) (lf 882786897804951572) (lf 3557007381)) (node (lf 12282405043) (lf 8412670155297269645356) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 9150539935839179931724) (lf 14295916691) (lf 14295916691)) (node (lf 2056439) (lf 138000118513706) (lf 2056439) (lf 2056439))) (node (node (lf 1279039888305635340) (lf 13422911560) (lf 6493992592248802672672) (lf 1279039888305635340)) (node (lf 103916399648923) (lf 9150539922645040398388) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232909905947) (lf 1117015861346893920) (lf 52232909905947) (lf 52232909905947)) (node (lf 14093884494345342271550) (lf 134706147213416) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 15369281699) (lf 1035947770123173978) (lf 999890383721447462) (lf 15369281699)) (node (lf 125907840311429) (lf 112162668904506) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772442819) (lf 1130507969470382092) (lf 15772442819) (lf 15772442819)) (node (lf 3211569) (lf 7305739390291907379208) (lf 3211569) (lf 3211569)))))))
set_option maxRecDepth 524288 in
private def p38385 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dfe1e18539083d4d6e584808326ba3b3414d938526b64dfa9c2c75d0eb201f403f8e751dda4c541689381805209fa9bfd37b0586018c3ae80b30f721e4c3f0938106720eec1688eed03ae4dfa9c0c0630eba1d64110932b03a23bb4168827ea6b74e049ad9383a6a63a3a584c75d16120ed29c0c1ab1ca14dfe111937d8c523c6a59ac7070dfe1912584d35d05361c1c37f86451d9a4d144578eed03ae0b0c031833904421f843c987b91bf201ec9bd875b0e161c2437f8b35016603340658e8f1b7a4a9c78b83531ca209347588f1b050e18a478a854d0a662c229bdc75b0eb212ac2578f1125b23c3a9bcd2a71d1d2cd6728935b262a03c4713812b1e292c9e3ac8b27165a1ab459a5377a5b23d729bac0eb01de4c5473953739cfa4b6473f53718f5e4dbe46287fea6db12cc063536b8eb232f465a86ad195d4da606a9326a6cf1efc9b2c8b30f714d8e0d781b31cc94d860028418a6bf01f403f8e72a6bb0b54947535b9cea06bc72853599ce606bc726531f8106064498f53578dae3c1299bc75d0eb2078413f52d5889a101a1a4d2d505c10a6e99b829b06921d8c3af82dd26a30a9c9a7c2d1251d4d263ae934f07692c2e58587dca6730b541a9429ba6924d446ee829b1d4e4ce40e3819126ab390c0938e6aa6a7061499653518eba0ed41268241269f1c2c37f835285374a3c16a8ee926920d2414b8f0703ae018c14d8f1d01aa0acc140931906720b8496a8220a69b230c3ee534b918a1f1a9a4c349267a4d163b1875f0eba1d6415582af010e0b449a25347855e4d160ed827ea687230c418534181661f1c99fc8c50f6d4cf63ae933b85960eda99cc75d262d4cde94782cb1e394c8605993210fa50d261a49335a6321d7438586ff26670d4c997c2d5076d4cb63ae875b265302140b653198eba0ed21a4c349251f1d741db4349817202f44578f0706920b2c78e82831d920a147088051014a39ac1268ddd025a3a9c0c8928ea58f08843e088a50fc54a3e721824d024e3772585c8c30f450d263ad8ad906922b9a564c8cb115522be3ae8759010e4cb23b9c49308fd0d26994875d0eb639ac1a48f7d076e031416885d71e0e14ac3b980eb01de4c623cec089258d0d2673593290eba1d6c2dd83490b023a1c0428171265e03ac783877380c21d741da83b706720ac416a81231dd215fe3e181d704420dc63cc87e4869316ec2d9834915ba1d743ad87590e121bfc7b7808925b24cbc2a98f0715922c2c2f5866f11361e7445783711d0e05c40158483018a0eda1b8c57f06e21dcc9474899918e2262998c7e501661e643de532f8eba1d64996c2d104f54ca63ae9329076d4cae0eb8220a6531d743ad80bd26523a1c0b880f11cd6390c0958f76a65306bc73543498eba0d241da532785c24c9605993238ffa4c8646187b4a63f013c052531d8eb61d6425684a926373d9496c8f6ea62f02e41db43498ebe1c1c37f86f71eee0d2498b86170e9e3e04577843b1eca4aa411a8644a6334c5474353178ebe1d6c3ac87070dfe1bdc30b874f07e60fa45978b1512462bdc240845d1edd4c563ae875b15d702140b8434986923ba47bb875f0e121c1c37f86f71cd6185c7c0864515d64aa42a74aeb8eb62bac29985351efa3d9426085d695d72c2432c862b15d611347b243499eee0d24798874b1f014c4e38486ff085610b4260854ca6231d7416c83b690331c641f885ad0a411e863d08818a60f4c1c40d41e58e321d4a0f1c1e303ca1c4a3cfc79f117d05f60aa817c900f231c403530d8e364c32987c72d082614ea986c2ff06614c2e0ef802ea6131c5427c81110a4520464658810a60f232c402530589e2144a981c12106894c0645786f290a722ec42952ff8e2a1d4297ec86b10ee208297dc84f10c7232c43152f98e2a1d3a97bc53b08ba217c2c1879d10cd216e465885aa5eb1d741c6838f061a09e2404c8bb10114bce014802b0c054bc62d8809d038a068a977c1e905a609e2976c7310ac2048429e52eb85a209da974c2cf04f113ae38086f90e9d138e27180bb09d54b9e38b86170ed61482972c55725c713bc28852e1802a00ac20252df871a4b4c04381db05a209e296ec1db052a09da96dc32701e6045295ac3cd25694b6604484bb079a120a96bc2e325ab1f7446187fc87231d741cb8390a5a71d741c852d180d610ac39c8428a59f019c06f8076a59b0e54180832ea59702fc061802e83bf07740ef87128a971ce42a5806b097610aa964c06b097610a2963c4bd09054b161958114a58701ac3a787330e6a10c2960c4c5018d4afe380870d0a99173e25b85ce8eab1ccc3aa52bd8afa4a9c95752bb95ce0e5c60952b995ca0e5c60847578e2a1d5a95bc4b709d14ad604484bb08f515462a887030a954ace2f18770a563177c3b852af9b9e16046ea52ad8e36083c30f52ab8a9a152c39c92a8a53f02241e3929ea55312d4035844d078a10aa953c5e1254b12dc2e952a380ce12d4228842aa543019c071845300ed4a7e24884b308f5081610c8205005d4a7634e87090df616c41cf8770a53716c43b8529983c209da94bc8b710f7231c43d52958b521dc2949c23506a54a4622e8588a51f17ac379528d8996137406348c991962322945c0f702d54a2627e84ff005d495692a92430c5a47a2943c1e1059e08ea942c5b509e6160a224c4130891) (ReplayFast.packedGroup 6 0x1d649f582ef15c14fae38586ff06a24f9c37b87070ebe1d645e38cb519720e9c72b8f21067e3b4c11e87510c323d0465b865b19494fa6322864909861b3a9e5d3cb27cf1d643ae8c0c8fff09943f687eb116623143f087ff27cb36049f1c62127c30b9436a86c89b3f1e1c6cf53cba7924f2a9e7c2fb06354f2e9e78e7905024f749e58ef0a7bf3ce42558f42a7bb02143ac875d04fa4f6e0149314a7b3111401c8070a7af194465b53cf8eb24f3c9eac3a719714f3e1d1870b0dfe1d649e78351178d4f3e9e78759178e1d641b38781196d4f3e3ac8cb8a7974f3c9e493caa7a70a0c73753cb850239e46e18e5727a237fc06b93972796061471681251d254f4614382851d6a092c78553cf8eb61d749e48e79010a395c9e6c17101e2049c71653cb810a1d6c3ae80f1031205ba9e4d28f278f0b6416582b8a63f036498f53c59ce619b473f52afa55e36ba9e1c75b0eb22cc458b8b0f15f214e422e8f56a7831d6c95353bb8e0e1bfc3ac93b18c921b4a9c2c4b9018d4d9e26285d2a6b34c4415c535181ae4e5a70bc0f1262937869a88e171bc205d46f34e1782f605dc70b53519c3239b40bc8de89c3b38740928e48a6934c4416e82b8a68b4f0472281a91c8d3b1e059933f0fd51fa646187e896132c249dd8df49b271d6c3ac8efb25b23be261bc75b0eb211fc9b584850066024a5fbc0632656089c3168ef8965722cc3f04b279c9a4d647114b2581a6033c6d34b0985120a1475648af91661e9a3c9c66d1db51e463ad8759095612bc76d92d91db11e3603080b326ce048a15cd35d05361d743ad875916120ae43c687911db6392c9d8808925b2018476c84af269e3b2c03f83b506724a3c062848300564c5473881af01de02cc3dc87930f7e048c29585390bae3b823c8d35d0f224d22418c75f0e0e1bfc372864517ee3db23c8c0630f221e3414d8b0905724d743af87070dfe22bc12686e50c8a20c47b686d70c524a3c1688efb186e2caa418c24d0eb61d6496c93ad10622c943b993449037232c40d48318eb21d6c96c93ad269e364c15c88310dae4e5412e8f049063018c6cc8c370d6236ec77c8e4d1e0a04b4093843f1d1a388c418928f1bea02e49c248af8f221e34584935d05361d8c3af87070dfe1b9432288af1d8e4d3c36b8629054e3ab461b8b24915f1c1c37b875f0c32094c3b193c3115e4d3c1538b270dae1a8c782828316492c9e0448b2705060a2477c8df51e0a18b406b80471b0602a430484951de922be3b1875f276a22bc9a88b24a787019c3ad875925b23db445786d70c522c9c6c193450c12035c0238f4b089e01da9dcc1351ed122be1408283115e3bea9bac43d1ed1364e06980cf0ee6369a3c8d35d0dfe1c1c3ac875b05362c243c68d9325b219343af86e50f21364e3af87590e0e1bfc76d86e50c8a364c7b6536b8eb61d6404492d908fe124c702535781aa034c6d85335996e39a63c08cb88f1b0a6c3c6866d26ba1d7c38386ff0dca19143c8c759195a4dac3548cb88f1b39a499a93b900c60a6c255808116120ae49e188af26ae1e3474681ab01661ee43c987e1025a36ec1268f051d5a18a40e982228f1b0a6c584808109564ee499a8e6927864d5c3c688af26ea018c15c875d251e02e406283b50672071c0b9879126a6060c6fa8e2305123ab41269359824e36ea3c8c0810eb64d6473980b30f6e1ee43c887930f8e1efc0ad81230b0214ac2eb8f00a6af22bc06480d501a6033c7468dbb1bea019c0238077010602a426881ce8f1b22bc9ab81ab26b21e34746535780c60ae49ab93248f1b22bc98a80f11c464cb40b9806305721d743ac9353076a37d419c803b01221eb43d7878d0f221f743ff822705c61a8c3548b30a78739a499a93b900c60a6c255808116120ae43b1875f05024d149a782a7049a3c146dd86d701a64c940d5935926a63a329e0c1ab035e39b2734d3b905362c249ae8e69269e3932734c66d1cd14efe3f593bda6de0b8a734c75f0eb21c1c37f86e50c8a39a46c9c6d70c52364a9ddc2831bd94b3e02492ce97ef1b5c3148bf097eb1d645fb8bf50d522fba9dcc29b26ba2c243af87070dfe1b943228ee5276f1b5c9b553b59db618b47ab53b3a6e20252992d32505c54ec606793af8ee637c29d6c62d0c523d829d5c75b0eb239c473f862d25b239f2564c6f3159221e29d4c7771add4e9e06e805101494e9603f806303ae360413087df274723143f55365a6ca1f829d0c0631b0130de3ae8759186e364a96bc6a51ad52cae76d8dcf1b02034c96b4b258eb22c9459586a5164d4e7e0d481770166024c9cec7b511861eb29cdc43d1dfd4e66067828905c54e5e041804701494e563ae875918721a9461a53938ec61d840238049034920c6019879900e2088c3d1800d0f1a20c420c477389661dca9b0c4ab095e3d5a3ccc7dd0fca1e343cc87a3106e4d829c8c793271f1ee4059538d81661ed43dc878d0f261e8c41a9361a6c201c29c5c8b310694e267828eff0e963bba9c3c7e510e220da9adc1d104fd36060eb82228ee7020c3ad87590ee52c269ad80c9161239446c08dbd01a23a3c0938e27270b06440e34d81a6ba0a6c584934f26b603249a480471d9a3bb404187630ebe1c1c37f86f7049a191478d8eb10c320a9c3148d81015130de12e8c369b031d6424e84931e1a3c44304866d1b01)) (q (ReplayFast.packedGroup 6 0x3c1425680cb056e51929cfc7590eba021c13f801f273d23de0418e0705560a1447b54ab9e223bec3b1875f0eba0374a54ce070556529e142945ea94b1d6c3ac8089295211fa9cfc7630ebe1d643ae808704f609fc06381db2949055e0ab939f01820b64a538f3ea73f1d749cf83b71e7d4e7e3ac875d06de529c780801f003609fa0abc15502ae01f402f939f29560ac416682d905a6518477894591e16032c0198285273a0242a55c4b90eb61d6436794ab011211fc24184d9295b008406354aba73e16043ae946b876e3ce29cfc5810eb61d643ae836f273e007c00d80210182030c13f946aa94f1d8c3af87590eba0dbc780808705a609ec13f81db0972529aa54c4d9018d4e7e2c087630ebe1d643ae836f273e51ec04382d304f609fc0ed94a31eae12d4a53c6cf018e1b84a52c0dd055d528e3ae80870eb20b4c13f802d0eb612fc24154a18c424cc29cfc36f0b0205540ab807d00be1d6c3ac840f095a4e7c07384b9293e3beca1a808908fe032c01980c7090a024c158939ca73f12b4207858100fa017c3ad87590972527c77d8e8d286a022423f80d1006612149cf82b1056e524c367549f89721c1c37f8759010e4ff4a4ec2d32761526e3ac86cf28621b8478754999efa14e473554978ee6382aa4ac7731c21518679f8dff0b025182a1acf011bea1604a1a54938dc23bb2a48d3a91e71523e7358f4301de52361b7815ea9173a649b0817726d5522672b8e5d28ce11a2a43c77d285d51a61b787590eba51a2a42ce650b023972a41ce6b09563972a40d4171df250c4a3fcd9309563c1aa3cd42d28f14c6e3ad8759263551f63ad87591e6e3cfc96c85811e7151ee6c985811e0151e677882bf1e8551de05987b511861e8c0385475890a11faa39c16d278a3a1aa38ce071c221604234c66d08d150b615e942ca8df1ed446187a300be51b601c843900e151ae2418efaa8d319b43bc8c3aa8631d64a185467857a0dbc005800d02be118c1325465887e4e3602f938c8d574b647b546a78eb21a9c3558cb8a6c34d847b284a71edd518e3da80b2a8c31dcc79c545f86de2b1aa2ed433056e3bc2a2dd35f1ce6075c99853738eb61d6425484ad26e54c8e059932305c951663ad8759095212b479c9457a5b23cdaa2ac2ef04f5514ea2982c3058a3b4aa29cee905823d0a9bbd3771ed551063d19440a8a31d6c7788efb0efa16046b5544f80fa3b546f8803902ee024aa26c62d1b0150963169424a8971df41b783aca89319b461454478a9a10c2998d33104454ea633693a8a8471d6c3ac84ab095e508aa22c66d1de1510e35082b8a88310ac2198070915b231c45686f2a7ff02449ff87e4a7db22cc9f6543f8eb61d745df8c95074e30121d5c36f075550f64578800a8773c1ca098ec8a87301fc03d8081286f37d4a1ac7731df550ce15e82b31e1550c631f86d2a85f19b47b5542d858a3c1aa15cef1067a3bbaa14d4170ebe1b54372863f1df23c3c79b82bd01a60b92a13cf39067a3c9aa12c43908314c76258931ca6cb4d9411354239d364b6474c54219e160d04728533f801e02cc99f878e8fe31ef412f88710fe1507ea0f8e86a827076ca09541f86de3c1aa0ec2c71d9520e64158838a837020c3ac875d052609ea9ced39d01655066776836f1e15505e04393fca82b0fa410254138eb21d74043828f04f939869fb8e60a7d31c1c37f875927d1504645787b0a81f0dbc12f540d8b6a35eaa05c07f04bd4fe69fc80b2a80f1b0c38386ff280d502698a80f1034d501e25a8642a80b1d8c3af87590eba0abc1569403858e09fa9fec7590eba4ff26adc7811ab550063f893ff90e21eca9fec1e1059e09fa9fdc8710f2d05be00a8047034e05ba990d32103854fe645287baa7ef4fdc72381471b594fde09a81311b6139867308e9f025a374a9f9c6e10d9d1e7e3cf8856a7e31e0c65a4865918e219245cc8bb11714f5e3de80b2a79712dc2eb4851918e21429dec2fb06394cde17d837482db4f2c9f593c927ae4cdc72b93f31d2606ac0308f0b27e21d8c3b0875b0eb21d740b8816d0052007401580f1034e4fec77893bd27f23d0c9fb84a50956120c79c53f7856601fc06a93f6a7f312e406e80c6a77b3c2c77882b300fe03549f8875b0eb203142418f3927f20b5c76993a503ae188413086c90fd61b549de53f99e163bc4159807f01aa4fe47a153fb9cae06ac06a80610eb61d643ae93dd04fe028c06282b105a611fc7a18f3901024fe625593f7a64a1b5c7a053f3a7e24cdc72b80611e161d6c3ac875d02e205b49a98029005603c40b98dff1c5a01ec067803b01221ebc46287b727e609fc06282b105a6120c7a18f39095602cc95381b71e7d4fce3b1875f0eb20aac5705337a7e64fc43b1870b0dfe1d7c1ab835104624cdc11f82a727dd4f5e9e48e7927e64f5c9e4870b0dfe4fd61188356a7df1d6457053d7a7924fac9e593ef27e21d6499b93f5046a2b843b186f70dfe1d7c3ac82a7047e082c3a88e85194a4f5c65653f59cf24fce3ac875d27aa30329f8c7630ebe1d6404380830556246a9f7d3c91ce239e438586ff0eb21d74722835706824f545d853ed8fc208829f5d3cb27924f9c38586ff27d6090c1ab93ed27ab1d649ea8759178d4fb69f58f410eb21c1c37b82490ebe186412186ff15c2329417782e7196a193c9f48caca7d7) (q (ReplayFast.packedGroup 6 0x4cf435d4c19812e055c5fb829b057e1d643ad83af25b2022498e81b300fa017c05987b50f72230c45987ad1832308c3b9929f096611fc241848500420ef406394bb01ce18b4a278e8a98470ae479b4c1995560eba5fbc157075e025c0d9807d06de2fdc3be875d0eb230ec37f875b25b21c1c3268c390d4630f42598c1897ef2fdc065949497ef3ba40eb82bd0eb21d6c96c8089263a017c05987b50f6e230c46287a30fd6097c5558f1d1e960a141e38e11092a1202555c7590eb6022425980e9295a120a4bcc75d18721e9e3158f80812f1d7404b87a7282e4cbc77847a782ae025c14d83af01124c740d9807d0eb61d643d38979018a0ac416882c7090651f47698f0b078e18b406994af1e6925e63d383af0eb61d64044875d12f11ef63ac86a50d524e540aa8aaa85370a6c7a147a7812e1d643ad83af25b2055c98e81b300fa017c7838ecb1de20b0c3de897b27221e9a3dec1571e0e3b2c16183af01121d6c3ac80c509060f1ca5947a78fc20b0c3ae83bb06722fda04bc3af0112055c98e81b300fa017c3ad87590f4e03141588483078e025ca0b82c928f63bd477680390872034ca3b4097875e02243ad87590f4e0314241802d05621d743de82c704fa025c35dc7732979025e14081570dfe1d643ad83af25b21c1c326808909060f1c23f931d036601f402f875d0e1202cc3da88c30f463d2c3be8773012e30ec61c86a3187a135461885b50a92308a04bc07d00be02cc3da88c30f5a1d64044875b08fe12140aa8097186e37c46fc862d0d753d2e02f8f6528da3d523dec1571e0e1ef406594348f4f0ebc0ab931d036601f402f875b12f61e9ca0b947b285a02cc94f946f1de925ee04487590eba0324065943504fe007c9b647a782ae0e8ca2987590eb60ebc044931d036601f402f875d01661ed446187ad0f4e1ef44bcc27f005a209e25984828fff00cc04a47bd8efa055c98e807d03660e8ca29805f01661ed446187ad0dfe1d643ad83af25b21c1c32680890eba51ec765862d18720554a1a84b3006651d404947a7811201f43ad87590eba3c1c13d827f050200b40ed84811d9212142498037012a38421d7c5810f4e51ac2c087bd1df61e9c15881571ede4c740d9807d00be0dbc3be83af05923c4406980b30f760eb6452882907590ebe0ab85811ede1df43de8efb06de1e9c15881b31db6075c3ff805f075e4fb441347ff868252123dec157263a01f40d987a70562017c2c082c71e22034c05987b511861e8c05e93fd1ede0b4479c877d0d7618849da92a91e9600e403884431ed11aee05987bd10e2229c36c86ba8f4f055c2c08f6f263a06cc03e805f0f4e3bec15f87ff12f23ce44bd80b30f721eec45988a50fc220a49ae944a92f7034ca5849799df61d741b7877d12f625e406380e929551ffe0ab85811ede1e9c77d82bf263a06cc03e805f096a1ffc05980d31e224cf479c836f0efa4d8c25a8f570eba501c7b6862718711ffe0ab85811ede1e9c77d82bf0eba1ee445987e1296a3ce41dd83390ffe4d7476d54b58f7a21c44538f6f057e4c741b7877d096a3d5c7b793630daa1aeca52c6271ed94d8e3ac875d18761c1c37f8c3d0d46190c61c47a782ae16047b7931d036601f4a5287a726c5529606980cb1e22506c703546ba78e3ce2a25c2bf0eba3b6ca258f3907760ce43ff544b857e06cca2554418efa0eb29b1c05f0eb21d7404393fd04fe3b6c00f802d03a2076c1618ebf016600dc3da933111861884a2093b48fff017c99547a7817e055c2c08f6f263a06cc03e805f0eb21d749fe827f1db6074416180b30f7222cc3f0822106720eeca4283411e71055e03e805f0eb61d640ab87a70ffe022496c84bf2946120c7ae8f01078e3d3c01c84390ee6382c0658f6105620b3416b8f171dc20a140eb825f00e222bc3f64f61811212fc3ad875909060084a5286ce8fff1e9c0ab807d00be1d647b584b91ec20ac416682d705b20b4c78b8ee11e7e3c0406981d703624d8c7ae946b08c21ffaa35c05f01664cc43da862111864aa43d18f4f27b23dea9b1c4a7266218ac7bd4f6189721e9c7b5815700fa1d6436786e11e2e4e7c7bd8f0126c60acc06987590da6188402f8c171eba50c477081d71b024cc43f0846111661fb41324c1781a6129ca3247a780fa06cca3582b1059a0b5c16c87a728fa3c2c76994b71e811e9ea3582d305ae0b3415880c5017a16040d9815700fa1d6c3ac87a725b211fc3b9849109060ef4a5994bd296a13542698c171ea63d1c2228f609ea710fc21c8f52a96b017c3ac86c90c4252fca5a8ed8a97f017c2569391297552f606980cb1bf152ee02f88350fc2106421c8d811da952ce2c081b300fa017ca1a8d931dea032c01984ad29651e9e16982d7059a0ac4062805f1df63c4476d80d3296a1b543628f6d296e3d5c9548f4b0072111403887a7116652e640082e4a96f034c256862b28c952d60eb87590d92188411193310fc216f44598827075952ce21c9476a95f10e49c654938daa0b92a35c5810eb21d74a4984b90d9e51ac60cc75b0eb252ba60bc75d183216dc60b54b1a67a3c42a49c58102ae1d6c3ac84b90d9e1b4c3708621273e524c47b94af8112120c01094a491ef12e43ac86cf0dc24e7ca5588f7018e01a403593ba91ef3c443b1875f0eba23daa49c581036601f46c994352926) (ReplayFast.packedGroup 6 0x17c05987b9116620d43db88c50fd61f1c04b946707594cbe20780970e0e1bfc3ac932f1ede13149b1c2cd27614cbe16282bd00fa06c402f80b30f7222cc41a87b7118a1fac3e380970eb6519c25b83ad0bae0b3477ac52b265e105a1d6c05f0eb61d6425b85d70a56105c20f843d0c421b4c7bb42c58362025c03e875b0eb21d74162845701124b6425e847f0906121401683c7075a3b54a51827f04fa0b1c1408ef526363c3c7a3803926d64ecc9ca4ef58eb21d6c96c84af1eaa52547a580392822025276ac0890eb61d6425e8483078e174c23f845702a21d8c3b08d931dea10e43b992a709a237d40d18e8d02ee29ca1d6c75b097a175c29580890eb2120c1e383bd005a4b641d1805f0eba0eb49fe94a304fe514c16380b30f6a1ee446188b30f4620d47a58ed5273e3b6276ac05f082e107c21c862d1da90eb63ad84bd01121d6424183bd08ae017c6c983ad106a22cc3dc80b305623d84a1642c5812e1d6c7a19363058a12aca4192a7025a3a6a162c2c526db505c61d4bf7a82e0f0c25b83ad80be1d6c2eb852b2736105a162d363058a06c404b934f075a4db404b81b100fa2fdc9c6ce4b026a3b7a5fbc087058a017c05987b511861ff43ac875d271a03049cf93af17ee4c4e13e828105c12fde3dc88b30fc21ed446187a300be00b40e881db044608843108341262639242198bf6a75f3c5409a8e50a73f021c3dc88b30fc21ed446187fd058a017c3ac875d1e1e4e54140827d03a208841a08e5aa72b0b14170538d810e1d643ae827b05024e34260939ea71b1ed446187fd058a0b84787536d858a01f40d8805f01661ee445987e1081e4db476d93b5044e0d0472e536d80fa017c05987b9116620d43ad83c326da4e4406285d70a564e3420b5391810e1ed446187a300be1d643ae827f03b63aa401b8071271b10f476f536d8786021c02f80b30f7222cc41a875b0eb21d74316841f0a56175c062827f075f074499843ad810e01f402f80b3012e1d643ae82c728261ffc13d827f0502007c0e883ad1d760ebc7ab4ebb898237b607480c6875f1edc462878f0f6a230c3d6807d00be3aec7028037075d0eb603e805f01661edc462878f0f6a230c3d68ded006e25c476d8df107860eb24b8c05f12e137b63db88c50f1e1ed446187ad00fa017c75f8ded078600cc1d6c3ad01214d3e162807d0362017c05987b9116620d43ad8efb1d964db477c84c1269e39329b6c05f0eb60f0c316841f0a564f2a9b1c0971e861d6c9aece6b254e04b4753534f8bae03bc1a0852b0f194cbe21e8f769e9f1ee445987e11e0e021c9fe8ee90746514c02f943b03a608841a08e6a9e87131436c897b18773bfc09a8e4c98731fb4a4f8ef88fdb103c25387ec986b0adc1608ecc98471d6c26285d70a5606c403e897b1d96055c726497b85a64e7a3f6d49f1df51b66262845b8eb20b349f9415781de0d043c6409782ae025c22d87ed057e1b6479f49718c5a4cc215fc97100fa06c415f49718196525a15fcf7d057e1d643ad92d91eba12bc044805f01661ed446187ad12e23c5c3b984b31832382a4b8c7590eb64b647be8f5d095e0afc02f80b30f7222cc3f086bb1efa0afc7ae805f1dc2075c3168229068239923f6c157012e3df43ac875b08b64b647ae84af011201f478093fd1dc20b0c3168971269e3cfc0d887ec92e3025c780845b01a625ec1638f168fdb1fb43ac875b25b24e347ae47ed8eb21d6c96c8f5d08724a7c7a7445b82ae025c7be807d0e0e1bfc3ac875d1ed6116c06480d301963c5c705933d01063cfc3ff8f010cda0dbc4b887ed0592031c25a8f5d0c863dec3138c348fdb034c78b80cb1c161ffc78080af1efa3b840eb82650fda22cc3f08c230c523dea611c0af00be36024bcc62d18691ffe163941a88b7025c7b5845b1e7e055c36cd33d0571116e0ab80971efa116ca0b94691e01116e0ab80971efa12ac03e81b100be0b1405987b7118a1fac770845b1e0219b41b781d704c9116e04b81571efa12ac03e81b100be0b14059845b1e2e1b64162932288b7021c3db88c50f1e1ed446187ad012e01f402f87590eba0b1ca0d827b04fe382c14081d100660ebe3ff809108b60eb60a9800e812f055c1d7809712f20eb461180cb26ba5182611c09702ae0ebc4bc83ad05360afc044931d036601f402f875b0eb202cc3da88c30f5a30e49ae8f0b1846518260cc285183130e61d789790d770b2455543ad836601f41b78c3b05921aec61d82c9057a4c7402f80b318721eec3be83ac987730ec044806901924db261dc2bd263a017c05987bb114a20a4555944118734c7415e805f01661ed446187ad1e3a02243ad8759292a308e14284b3183351d43ff4bf7806e01c24bcc097075e055c5fb89791832032ca3082cb0d7530660ab83af012e2fdc4bc829b01121d6c3ac80c509060f1c1de82b125b24c740d9807d00be02cc3da87b9118622cc3d1883518320b2c61194bf0c5a51b476a4c1982ae0a6c02f947d1da6509479a497981121d6c3ac80c509060f1c1de82b10dfe4b64383864d04b64c740d9807d00be1d741d1836f05b625e405980cb26d652543be8c390c5a4eba4bcc6ff0e0e19343ac875d12f21df461c8c3b0d460bac61e49798f7222cc41a86ff0e0e193498e805f1dd23d947aa8979087216ec20b4bf7875e2fdc60c80cb28c2)))) (q (q (ReplayFast.packedGroup 6 0x3a435584a508b64f7c36c94568d57171435593b31e7d1aae2e280e9012e1d6c3ac81b30d56116c14d86d91e6e01ac96c8f39141a031c16393a8941b1d6c3ac8087288a281236cc29b1da61d6c38386ff0eb21d74207862d0c9a27fc5008d67184e35ac06386a5058e35a477882e904ba2c4a355c5c51da601f402f84b3096a12e479c8f3728a60a6c1e1862d01661ee44598835083210fc7a045c5812e1d6c38586ff0eb2171435586d9141a11fc96c835729064fb43c8834117ce1ac45f1447f8eb612942e9809702a21d8c3b0875926c2022423f8773253e4a9c26881a31e8e522c7ad8443151528363ad84a50ba6025c0a887590eba103c2579361011211fc555929f09a20b1c7a9941f18291aae252875b0eb2283498e8f7d095e12ac3559424941b129422d45c58b8a1d6c0368e608b8b025c3ad875d26b6116c2e28ee11dd21df40748c2d141a283c063836f283917160d8807d00be4d6c22d945301661eec452886f012e1d6c3ac875d2822103c96c94410b8a0dbc61494871859171603585c528873c0407494308b8b01ac0d880970eb61df42e28a0f0b8603a406382c7012e1d6c37f8eff25f2157c6b95441836201f402f80b30f6e231442087eb0f8e025c3ad875d1e9e4c6c074836f03ae519c232896b02ba097c242808f02e60a040558e10a823025c3ad87070dfe1d643ae864d284a510431689ff1ace309c6b5836f0efa1a9478094111ad14d6e25c945326b612d49fb535b836201f402f80b30f76229443780970e0e1bfc207864d26b63b847748edf9dbe17129adc1b100fa017c05987b911661f8406280bf012e1d6c3ac875d288618b46138d6b06de0e9c3be8f0126b608a2a21c1b100fa017c0599441812e1d6c3ae8f7d1e9e50ee1b7877b185950c604382c7018d50b6044847ea853039406354258eb61c1c37f87590eba3d747b2864d0efa35ac6168d6f141a1a8c1b78d711df250461639410a837017c05987b511861e8c0388003266150463ac875d010e09ec178c2f1018d4ea69d48ef08b8b1df42e253f7818a02fc04b875b0e0e1bfc3ac875d1eba3d94326877d185a35bc6b5836f0d463be4a2a8d70a7cf3b2c3ff8df0a77337fc3ff8ef09dbf14c476f53b18176073a04bc0972762510c99e93b0812f025c9d8931105354ece3ad806d1e7a4a9c9fb53b1812e395c09a8f3ca68b1d6c9a25379881e4eea9b1c7070dfe1d6415893b09eeb02cc3da87b9118622cc3d188351eea105a9a2d2a71d254cbe0a893449e1f1d6c2eb8e998dfe1c242a74153895e103c3ad85d70a56017c0a983bd078629bc9da9375083929be3ad875904cb02242414153895e1d6c2eb852b00be105c20f843d0c5a3b7a04bc0970eb61c2c37f87590eba0e8c0a980c901a2034c0658a510f7a0dbc537808304ca12dc538936b254e3a6c74c8e8b00d64ecc1ab8e471d4e30de1a0866d1761099604b815301a2032c537808301a629443de836f01924cbc538877304c929c603482c9018d29be3ad92a71bd10996207875b0e0e1bfc3ac875d04ca19349538e9b1d4e3a2c336897894a31d6c9bc47bd8eb64a9c74687ff1bd10b1678387ff1c21099638386ff0eb24d8a0a9c0970ec61d6c3af87590eba0b1412d836f04ca115c04492d9097a11fc2e98153186e1ef435d8f0f26d64ee49f3808b050a4c6c35882ab159d1ef6044875b0eb2025c25e848325b2174c010825b02a21d8c3b0875f0eba1ef49d98f0f26d6022c14292a705563a640d1817714a11ef63ac80890eb612f423f92d908ae05443b187610e0e1bfc3ae931b0c9a4dac04592a709aa522c0d18a6f0f7a29c261bc09704ca30dc1624ef585ae3d8261bc0890eb61d6425e8483078e174c23f836f0eba13447a98bfc82a71d6c04b8265097a175c29580890eb2120c1e383bd08fe121496c82c5057a06c403e805f01661ed43dc88c311661eb441a8ef51e8e00e40a9938d0d763c3c9b582850129054e13280890eb61d6404b84bd09060f1c96c83bd0bae14ac16282bd00fa06c402f80b30f6a230c3dc88b3106a3bd47a380390f6e23143c787ad03ae003c0a98c369deb017c7a9841684cb099477a540785ae50c2132c2c504ca0dbc9f9c46127cd39869538e60a7730b5c3ac84d50d9d4ece38386ff0eb20b343698ebb0c910996162826528d23bd69dc8e5c84cb3bd416282bd00fa06c402f80b30f6a230c3fe83a3012e1d6c9ca85d70a564fb49d9938d04ca055c72e53b38eb20b5c36786d3276650a29f6ce6b026a3dda9d9c2c905ba526a132c75b012e4e542e985d70a560b1415e807d0362017c05987b7118a1fac1b787590eba4e340eb826508ba055c735939f0d9213545ff539f80be52820abc1b100fa055a9cac4c1098a3d9277ac2c5057a01f40d8805f01661ee44598835012e1d6c77a9469265e175c2959375294a1072997c4b7012d3dd600280709deb0b141b78f751dea3dbc16b88f69deb0b1415e807d0362017c05987b9116620d43db88c50fd61f1c04b875b28ce4e5406282d71dea175a7bad32f058a0af403e81b100be02cc3dc88b30fc21ed446187fd012e1d647ba8f6f1db63c4426293e49eeb0b1415e807d0362017c05987b9116620d43db88c50fd61f1c04b875b28ce12dc2eb852b082e10fc21e8f74a65f0b141b7932f05924e5447b8f6ea72b0b1415e807d0362) (q (ReplayFast.packedGroup 6 0x4dec78e415d800a0eb40a9815d1b2612a47a18f0082bb12b43f68ed51e01054e252897a801725ec7764005875a001415c9311000b37b41d6809700fa017c3ad87590db20014a0b945d01661edc46287c70fd621040a98c15057e057414d8f3725b23ce4506866d08d2119c005800d090a056c130817305020a146ff80dd0155057699d945d0db201f43ad875d06de25ac0af815d001203b4077817304be0a04142828326d652246b842bf982a054c36c807d00be37b41d68005282e517405987b7118a21043da88c30f5a025c3ad8759057e0a6c5898f3901121dcc2598c191bfd0afe60a81530db201f402f8ded075a0014a0b945d01661ee445988350f6e231442087eb0f8e025c3ad87590eba0dbc6148c2d12d6057c0ae800b001203b40b9825f05020a141418d691ae22fdc35682bf083e14ac2eb4d719c86384476480551d5135a63ae875b012e0dbc4b58c2d00fa02ec25b84b3057e51c43be80a51c8601547644c15a6da00123c9c6d71ae1054e36c807d00be37b41d68005282e517405987b7118a1fac3e3875905ae054c3c984b90da6501c3108f3728ca3d023c9c2d700d2025c03e875b0eb21d741b7896b02be002412f828509723d8436980c711ee188406e8e0f280e305c702415385ae505c3ac84b90da6501c3108ef928ca3c12002c6d91bda025c03e805f0eb61d646b4945301661ed43db87b91186231445987fd0f8e1fac42087e102a600143c98f371da60a6c96c8f391b0211a431083c125523cd23c9c09704b64ceca2986d900fa1d6c3ac875d06de30a40af800904be0a149b58c150f263ba260ac6d900fa025c1b7875d0eb630b402f8d811e96523a002c1530db201f402f8d6928a602cc3da88c30f46001479b8b3526c500169c681530db201f402f8d6928a602cc3da88c30ffa37b41d680970eb61d7c3ac8c15010e3b7c31080051e9635bc35186e51ae13d2e35482e4800b37b403e805f01661ed446187a326363d9400292a900e23d542218f76982b054c6b480970eb63c1c6c98457269e3d6c60a4edf810e02cc3da88c30ffa1d643ae933103a24c4a0a9c6d900fa017c6b4945301661ee445987e10f6e23143f587c70f6a230c3d18ded081e054c76f836f1da6513414d4edf8dfe1c1c326809700fa1d6c3ac875d185230b44b5815f02ba309c00480ed02e61ab412f8e431e960a0414280571c223aa606e80a482a71bfc6b48707081e1934a2986d91bda025c03e805f0eb61d643ae81531da63bc414d80870c5a359c9988d6b03a21a946b6c27d05024c920a9c0971ad21b6403e805f28a602cc3dd88a510de1ee445988351ada3ba47658ea902a63b7c7704ea9818a4e426b6cd690db201f402f945301661ed446187fd1bda524c37f8707081e193404b875b0eb24fb43168d6d187535a636c83ad00fa017c9978d69286602cc3da88c30f463aa479b8ed303ae4e7c9b1d2a91e6a4f647a04ea980fa017c05987b7118a1fac3e384b91bda025c3ad875d06de25ac0af815d001205cc12f8281050a0a0c754805f01661ed446187fd0eb24e7c9f04d6989720eb46b4897b1de135a636c84b91bda0eb415b897b1ad23c142238efe8db306c40d493450db14cbe99783ad286637b404b807d00be1d6c3ae80b30f6e23143e387eb26c63b4c1b7896b02be0574004817304be0a0414282831d5337c49d38ea8a6c71ee445987e10f6a230c3fe84b900be1d649f2532f881e37b425c949f26c63bc40d8939b1ad14b5e6b886a31d7719146b54ded875a4eba002c07d00be02cc3db88c510821f1c04b8031000a0004019846502b637b4708848502e60a040564ded80fa017c9934d6da5ae359a6b4c07d00be02cc3da88c30ffa1d6476593e3283530ee3ad87591ae235b43568d688b8b3c2c5fb8f1c875b025c3ad875905ba1714034941705920eb42528c3b2902526c6f6829b01d2031c50786b1140937b698e80970eb61d7460a836f08fe25ac75d4c3b894a0b242078aab08b64d821d6c3ad265e4cf49e086d8875b1714164875d076e0eb42e282c9282e01a416e80972676526c7a38c3b1bda4d6a7a3c29b01d22aac7a380c69bdb1d6c3ae8deca6b71d6c7838ef10efa03a450780c6a67712dc25c86bb15163d3c5fb8c149e9f12d479b4bf78eb61d741b7877d18592a2e25c84b51ec91aee25a8ef8875b4cf42e282c9282e025c03e805f2676116ca3c80b30f6e1ee446288b3108220d49ad8f4f17ee0afc35d8a8b26ea0f0c58983ac9e9f01f402f85c5282e0b2499d845b28f202cc03480970eb61d747a78ded86de25ac6f6533b8b8a505c03e805f267612e4a3c80b326ca12dc79f53658f6e231442084b90b8a505c25b82bea67717141649417012e01f402f84b928f202cc3db88c510824cec9adcef105362aac5898f38a67701f402f80b3012e1d6c3ae943b1e9f025c3ad8f4f1eb71df464a4f538a9e175a7a3ca0d1e7130ee164941700d2025c3ad87590eba30549f686bb18760dbc614896b0cda3aec7ab4c158eb61d643ae8f5d1e023df496c836f28923daa5fbc7b9116620d43db88c510821f1c2e29417012e01f402f875b057e175c29586bb082e2a2c005948c857f025c03e8f7d1e020afc7b58b13878611a2545c7b9116620d4a0b8bf71df51b660d881b31e7d17163ae933b0b891aae9b280b28b8b025c3ad87590b8a) (ReplayFast.packedGroup 6 0x1aee7888eed0cda3c72241c0050eb61d7425c84830d7601a416b94071cfa02149968171018e03c451b46bb8eb61aec4b8c1b5035a002c9538e468d771aec042875b0eba05c4078897109721d6c58985d309061aec042875d02e20074078802b0eb228343648a8b09b610aa506c4b90eb62c4c2eb852b012e1aec042932d0ffe1d740b8801d01e22aac16980eb186a017c3108a0d1b0201fc0eb87e5273e21c43e18b271cba2cd61a08122964f1c2c37f8357000a05b4230943e96271aec042875b0eba05c40788971012e12e424186bb010a4cb43ff875b0eba05c400e80f115560b4c0158c35141a2a2c5938b1314a12c9e37f8709288d2c4e0eb807f273e12a473281271c752aae51b80c69517396c0938e32946f1d8c3b08a368d77001472281351d01120e25c87630ec21d6c3ae8483010a4cb40b8801d01e21aec16b80c7146f039c06e81a68d7712e4207848312f6025c3ff875b0eba02140b880f126f20b4c35d8a5092f71d6c37f87091ea6002a3ffc0d101a64e0ca5e46bb8786129c0408c350eb61d74042817101e2017c05987b70f722314459878f0fc21aec3ff89719c96049c71047ff8eb61d74042817101e203ac02f81d7001e00d470a834126551aee3ad875d010a05c40788a0c890712e404b80050eb61d6473a8e7f056e020424182d70da618847428c17035a002c9538e6c8907025c0028e7509063a043ad8005254e051c7364483800a39c404082b700163a0ca5b8e8488ff50cca2e8eec812f00140b6875b0eb21d740ae847f1cf20a6c04281710056025c33688271e71025e23f8097058e3bc223fc15d0d76120ca0b82c908fe2aaa241c6bb000a1d6c3ac875d0ffe25c404492d9090639f4015817092e31ffc0ae86bb12e211fc163875b0eba02140b880f112f6294451ac75b0eba02140b880f1000a05b43368a0c92f71d6c3ae808502e203c49aa4971800a1d643ae8e7d0f7a01ac04382c704f60bb406347ff8d761d6c3ff85d7081e3a623ffc6ff02ba1c1c207864d28a61aec002805f0eb61d6400587ff08ae0224241802b077a0f1c98a8e7b1d0e3a0c9d58439095e1df420c8a37106a22cc3dc80b301961dcc6f347ff8dfe0574383840f0c9a514c35d800502da1c2c38493610ffe11fc1ab8553058e23dc03f897b0cda4ed47b58e5d0efa25c24bdc75b0eba02140b880eb001639aca4c8ee906821e3406880cb12f51ffe37f8707081e19340028e871ce23a0c3de80e90efa18b404382c7146a031a23fc7630ec21d6c3ae847e8f7b0014a3946bb800a05b406287ff282e1ef435d8a8a8f7b0314061815d282e2aac3ad875d017e05c401487bd0e0e1bfc2078642955700140b68e8715564f123ffc005096e031405f816d0eb61d643ae87ff15162c4c0b8802904fe1aee35d866d155612d47ab4b13896a39f23ffc0c515561ffa4b8c5391aad1ffe005815d28a6031405f875b0eb21d743ff8171005203c413f8b1291ef1bfc383840f0c9a3c044b488f68fff129406280bf000a05b43ac875d1d0e39c473f93c501021ffc13f8de703a2032c4b84b13800a05b450693550cda294672e81271c69283e0938e42941b01b459349ff8cda39324bdcea726a638424b4cf070c5a3b2a47bcf071d9639343f6c77d06822fca3dec70b0dfe08ec12183508f4f0b0476545c58c563a1223fc085265a05c400e80f1018e036c07281a688b74d0c3d1415d8972116a04bc0050eb61d643ae8e791de202149c08170801706d40dc8e64800b00149ac933d000b001406980d1012e002c0ae847f14a2171478b447f82ba025c005875b0e0e1bfc3ac847f00d20b2455587a705363d1c79c84b51e9e19b47a086430c4e359a3d3c097000a11fc1648aab02ba03243ad87590eba0dbc614896b14e212dc3d38bf7285d1e9e04b80050016032423f875d0eb625ac53884b50dee1c1c37f875f047a090c30c8f810c861d446128c270ca230aa23fc15d012e0014065800b01a21d6c3ac87ed268a37fc14d8f3f0ee652421d6cee90f4e3d92162c34f287d057604b800501a6002c068875b02ba52f45288f0b1e3a3bb40418f1727fa1df476682c526fa35aa162c00501a6057400594bd01063bb49fe8b3482bb025c00280cb0016034438386ff058a1ef49dc815d00d2505c1648f0115564d6c25a933b1e0a190c313945082bb001406593e701a21ef400582c5012e03243ad87070dfe1d640ae83ad284a01aca21877d1ade283c06382eb25ad0eb63ad87070dfe103c316864d13fe35ac3be944282bb025c005875b0e0e1bfc25a864d27ee18b46b5815d0efa10fc7bd415d8eb61d646b38d6b19b61a942668c3a8017001406980970972116c785943f0972116c00280d300163c2c1b7875d012e1d6c06494bd010625a406382d712f500161d6800505724c44002c0970eb61d740ae800508b30dbc6024005800a116498e875b0eb24f7c14d8f3f25b212bc23f445982ba00142528a0d00d2501c16b8f6108b23cdc2538f3888b31d6425286cf1ec2025c3ad875d06de23dc614896b08b2031c26c8c1a941b0014036875b0fda51647308f3e92f71c2c37f835690830a1456547ed812e11a638586ff08cf0d5ca1f415d800a025c3ad870b0dfe1d640ae931d083e12bc255947f010e4ff4233847f25b20d5ca1f8f3888cf1d6c3ac9376883f1d6c9ae8f7c857f))) (q (ReplayFast.packedGroup 6 0x23425c8c35036201f43ad80630f86174c2eb85d9105225a41b781d712f211a45068e9f0eb21d74606845d17fe12742688e9717fa11047524a0f82ae391a506c06309721d643ae80d5181a11742308bff09aa5284364497b82ae36b24bcc08d00c61f0c61a84b90eb6175c2e985d9105225a41b78f1508d21d643ae8c0d08ba2ffc24e84d11e1a2ff42208f1a92e3055c72849698eb612e42e985d9186a1d643ae8eed1d1a03542348969181a11846114969836201f438586ff02aa070c3eb88a50f7602cc230835727a920a62958063036201f43b187610ebe1d643ae82ab0346209c1b781d710521f244b48de9050a033c566825f08c23b1a4b4c36f0f921d643ae80d528be303414284611297055c6f24949800a1d74a538da690530dbc3ae8e8f1bf205dc5334827836201f43ad87591dda37d47468177019e1fbe0e18a8314f61f5c23093f88fdb1eec05947c380c6023461a81b100fa1d643ae84590f821f0c1b787ed08d2160475080d5181a118405987b70f76231445287c70fd620a400483ab05060cec761824d1e551fb638586ff1e2e1f8e2c084668f87022c38586ff286a119a3e0c7630ec21d7c3ae82ab03461f041b787c30f921604a538e0a8f931d6c3ae8c048f871d6c3ae8e8f1bf23c5c0bb858114d51f063ad8df51d1a3c043dec1770b0229ea22cc0050eb61d746dd92af08b11e3e32486c88aff0a049cb931f02e638ec0768158877b1d8c3af82ab0eb61d746fc8e0b0b022b2c584824d058b1c2c37f82c4811b1d643ae808d010e0b1c13f801f0db20234043875d0eb20b1c13f801f000a0ef46d780e1018e05747438e711cf21c2c38386ff0c9a39f431683571c8a0d045f9877d096e3a0a1dec75d011a1d6404382c704fe007c36c808d04b615fc9dc94131d6a00f4769806302ba4f7c14d8f3900fa514c3ae8759010e0b1c13f81d11e6e0f0c3168e5701de06bc007878f118a1edc41980b326fe03341de457f8eba02343ac8087058e09fc00f857f0db303a425a80c68aff1d740468759010e0b1c13f801f09061c2c37f835702ba1c1c326857f1db639747b793b50fda3daa2bfc15d0dfe1c2c1ab857f0f2a50fa2bfc6ff0e0e19343ad857f1dd23b647708ee50b02189c5f0457f8e121bfc2a9875b0afe2f845ec93ad29323d922bfc5811efa4eb4413448381d20eb625b80c684534e7404a408d811a1b645078e78811b120c9af80050e161bfc1ab815d28e61f8c1d6808d1b863ce4769829b1cae19b43de80ef00c6103c3ad875917c651f426085d70a5615fc091408d8e161bfc1ab84830eb61d643ae836f011a3b6c72e8f6f00c6075c0778341176a2ec43be86ad1ed608a426085d70fca14ac43887c30245023638586ff06ae120c207836f12d203840468971068251a473547958b0252141a08ee0811b0dbc3ad87590eba25244a58bad176211842c089ff0cda118c0778ee91efa4e540eb85d70a56055c09187c10f7e229445987950fde1f24007825f02b200c4046828102e6029470843ad8fc6057438586ff06ae001438387590c9a0eb46e18f391da63cdc14d8e570c5a19b43de8bee875b1bfc0ae87070c9a1f8ca39870b06ae1d741b783ad1db639747b793b506822eba1d6c7e302ba51cc38586ff06ae0dbc1d686ff0e0e19343ac875d12f23ba43368c0c92f31d643ae83411cb639ac4ff897892e351a477443ad8dfe1c1c32687590eba2ec45d7866d075925a600287590eba36dc6d68c371bb91f8e0ae94730e161bfc1ab8483000a1d6c6dd8ef11d963934783806301de0d044b4840f12e213042eb852b02461f0445287e304963ab40e9822092e31d6c780947b0efa2f9a4b4cf070e0e1bfc77c864d12d2209e3bc8bf28fff0dbc4b047bd867e093c79047a79c960cec72946ab85d6031a2e2c581000a1d6c3ae943b1b85120e24182bd05763b4a241c7a71de1002612f800903ae057c76d85811dc1025e9f486ca800b00149e3875d076e001600280971cae39e43ad875d010a4f3220fc4a5094e501c79b43bda68a3cfa04bc0970eb61d6420f92d90906505c23f8ef50d561d643ad92d9011200143ae83bd0b8a39f21dec7590eb602243ae85c5000a017c3ad8e751c8a4d7c74380d3095e02cc3dc88b3106a12cc53783bd078e39ec21c84170a5614e42eb8e8289071d643ad841f25b2120c355c00b097a25ea241c7590eb6107c96c8089000a1d742418e7d02e203c45454483812e107c3ac875b01121d7424185c582e200ac4134483986a120c22b800500be3a1c73a8e71275612bc06984b314de0f1c73d843928361e64003822289071d643ad92d9000a017c25f94a314de00ac1e393151cf639d473e8e711ce600e421c80d300e21e8c46187dd0b8a360220fc483083e505c3de875b0eba02140b880f114a2120c20f94170f7a1d6c3ae808502e203c4002816d282e283220fc75b12e2025c24194530d561d6c3ae808502e203c4528848328a6025c3558a350ffe12a4255841e8fff4f743ad875d010a05c407887ff146e020402f8aab85024c9a51bce51024e389a51ac75b0eba02140b880f1146a4d52355c0051d0e1ef473a8e7f1ce2020425586ab141f06d472246ab81a6021c002816d00be1d643ae80b30f7222cc3f08e4506821aac11086a303a235b2506c9ff141a19b45074a0d824e388a4ffc9ff1cd5) (q (ReplayFast.packedGroup 6 0x30d473a816d0eb21d7473681ad01aa119ca398e87010e12ac05987b511861ff499382e505021a8c1d7827c88cf39e4738816d0e161bfc252846108cd129606a81ad0102129436a8122894b03540d680632645048e031875909721b3c36482d30c42516a000c08d0eb6000479c8123254e12943ad92a71e7e16043538f210e161bfc1a785811da61bdc3ad8f3d0ea63d043a58be5067e395a353c0051b86037c03386f70e0e1d7c3ac875d049a16f479a861d0d4e021c169949f04fe114400b80768d4f3ad478587630eb61d7c77882a705062c443048f408b7b013495041238002048a252cf3f0b020a6c78587070dfe1d7c37286451e821b5c61d412382463a4a234c2d30da5048e79e81311cad00063ad8123254e000216dc33b17990afe5f886ad17e90006000808d057e3dbc7b5877d1ede3c4476d87070dfe1d7c23442bf8002023425282bf05b61c1c37f875f0dca19149db8f7a85b71c1c37f875f05b5129638586ff0fc63df2234c6e50c8a3db436b86291b310b6e37286450eb61d642c0877d187635bc3518d6a857f3c7478b85810efa3c74766875b0e0e1bfc9be8eba84bf1d643ae86bb28323032091c08d000230d40d8807d000a1d6c0918dcf1db63c447b78e9b00c6035412f8087057e3dac16d84a50ba611a43eb88a50f76200c05986a705c9129625287b885b73c4474d80d500fa1d8c3b0875b0eb2381c0d185c502ee03145448a830ba61ac42ec9320857f3a6c7b781b100fa1d6c3ae931d0efa02cc64a8c130f6a055446187d30386176c7b4425f800a373c03382db1df600241b7808301ae0eb41d54123811a0004002875b0b7a048c12f82bf0f1e36c4033804701ae12dc2eb87e11d311e3e0438c35036201f4002875b01aa1e3c7748db70f2212dc2e984690fae22943dd80b300c2392a3c7c0d5010e06c403e875b00c61e3c25580b30f6a230c3e987930f7211a42e947b980c6021c3ac875d018a2aac13d479381aa12ac002875b096e175c295897a8f1f018c06a8087036200143ad8ddd096e174c2eb852b08d21f5445987bf1cd603bc59a44698bb2035c0238067038605cc05384d100ed0afe61a87630ec21d6c0d185c5018a174c2eb85d90a560afc7458ea7284637a40678a0e857f06c403e80d508d237c40bb88db057d11a60d8807d00c60afc0bb8e110956252a15fc75b0eb21fba12fc08d00020afc3c7879304be11a23c9c75b0ebe3a9c75085810efa1b943c98ea484bf035c02387b904be019c3de87e188a201da3dec7070dfe19347ae862d0ef232ca3dcc0d500c630d40d8807d1efa4c742c080b3058a50fc3dc833911661f84126822103a63b223c7c0050eb637749578f5b1ba90afe3b1876103460afc38586ff0fc63a8215fc2bf04be382c0bb877915110afe3ad8f7d0f7a3842091cc3503621d6c7668e8f057e018c12f8f170f1e12dc2eb852b104a3944a1080ef258e048a412c0870eb21d740e881d304fa0a5c75847f180c6088a3c7c75b1bf203342e280c50bae14ac4b845c5810e1d8c3af87590eba4d1c13d45bd811a000416d878f0f86019c2de808301ae0eb22dec08d00021d8c2e287610ebe1d7415581a30fe216f43c7808d186a1d6c25b85d30bae176441447f1986a3b2c7468df500c605dc41387c78f0a2a223e1c0050eb21d746ee8dbb0f2b19b41b78c0c8f1f1f0c23445c59dda51a478e4001811a1d8c3af87590eba000404382d304f609fc00f81db055e171406c93848b8b0234000875f0ec61d6404382d30eba09ec13f81db055e007c1408153186a06c403e878f0b8a00146db935700c64c9a3c7c0051b7a171606b93848b7b529c6f8457f8ec61d7c15580051b7625246de44699dc2097e2c084688003023461a81b100fa000476d8efb00c6075c1b7857f04be00146e783bd808e12e406f806700ee0ef40e7425f9df63c443b1875b0ebe1d741558e07050a033c565825f159e1fac46287b7016616f49538f6a8aff3bec1b780051b9e019c3ad800901ae011c1d584c50ba601dc1dec7070dfe1d6422884db0f1d0eae3ad875d180a304c3b08f6b0b6e179460340099df63c443b1875f0eba52a2000c08d0ec61d6c38386ff0ebe1d6425c8969254e039c0008a0d077a020c2e28067008e00244bc82c480130dbc073875b254e30d40d8858100122314412875b254e06c43ca83aa801301f43e387eb0afe00222e2c75b254e00142e28dd4877b0dbc0468c35036201f43b1875b0ebe1d643ae82ab10820ef414280cf159623d4566858108c23b8405981d70fe12106002875b0eba4abc4208da6941b0dbc073875b254e00143b1875f0eba1c246de8f1700ce1604162896b049a0a9c7588acb050e37e402380a9263e01dc95088191c4e3c3478a850f18390006073875b254e12e461a81b1000a1d8c38386ff0ebe1d646dd8eed1d963c0403380630952160416280010106011c4bcc077049a114415386490152134c3644001800a36ec3ad92a71e02039c03e8df5019e02cc3da87b70f76230c46288a50f5a1f1c4378001039217642e08eff0a663932000c0cf00fa05cc0ad824d00022c2404849698972023461a81b100fa00143ad87590eba25a46db8ecb1d9a3a2c03380e306de03544ae8c0d180a1174230858117fe02cc77087b50ba6230c2ec84d10fa6070c0ba81771c4237c4027807692d3) (ReplayFast.packedGroup 6 0x93461a80611db63afc1a081d304421f9443887b304464d4c9968e0702e601ec0678289007a0242111c0010012048c0028dcf048e3b6c1268ebf03a63ce461a8e5d00c20d0411087dd11861ff438586ff06ae3c440a8816d0eba3a6c06a8bab05c2097414093dd1df5048e3b186f70e161bfc0468247049a0d5c091932d03060cd437b86ff0e9e0daa091c123011a118c72b8ed31d263c2c7a08eb50356035498a81d3056a02040a8816d005603ac0788e2d00821294998822308be15fa252c6210c564a8c79b44638e161bfc1ab808102a205b4a1f846108c6048c61a83bd010a1d6c3ae817101d603c42528e8b1d1238641a081d3008208842bfc00f27f61f92252c75b0eba02140b880f1036a30d409184a501aa4c9c14093dd024a38741418e22894b049471343bd9c8e394472481ad01aa4c9c140828327ba3932046c0051b860234059c081265a060c0b99353000a1d6c6de8dad164a369c6d582b700c206d401d83bd01221ebc46287b7016612a49538dd4877b0014140828527ba36ea1d5d4170eb201944cc8e5b001627fa046c0051b5a36c470b81251b550026000815100124fac1228009282e023218cc02b0815057604284828013000404280050ec61bdc3ad870b0dfe1d741ab800926a64cb40b8818300520b7c0ae8e571b863b4c6ff8e2d1de2093c12593d11e420cc475a9405067e0c620aec0850eb61d740b8802905be00ac996818326a605440b687610dee1c1c37f875f0e12023412594050c32057432292a72546153429183bd094a128c1d58f6f1cba381c75f8f6b050e1df49e144a580560054229840886330c6455b42df8eb21d74a0142c585be50fa04bc2c50f4d02360028dcf1b7619b40ae8ddc80130004091815102da00140048e571b863ce47698e93035602041258eb51e82074c046825b27ba0b1c9dc82ef019a025ca29829b27be18a4998408d9de219b40ae829a8013000404287590eba0024046425f84be50fa046c0010e161bfc1ab808d049e05740708e1702de019c0a8816d0dfe1c2403b84510a9e12947938e5d025238d2252c75b13fe0eac26885d1077a19b472181291e611166078802e82df012404287630ec21d6c3ae816e877b23dc77c43aba87e27fc22e8bb906823b2c3368ee8812f1d6404b425f88ba097c1628bb885bf11745dc42c5867a0d04768425f9c96394c19d8bb8824701840318e4a811b05440b68085000a1d643ae8dcf02ba37743368dbb00130b1c9ed827e800300143b1875f0002505c0048e791cfe36bc7399473001639f4253808d1cea048c12093c11cde0a9c74182830ef62b9a091ce75001639f40328e79282e39cc15e80051b5e4d7c73681ad01aa09049e99326811b00240008005048a36ba004c001282e00143b1875b0ebe00240468dc31e723bc40918f0b04823ad4153828315b216049e08f3e82470014091408d80120004a0b87630eb61d7c046825f06de0b1412082a707564a9c16f43ab8eba3c441de8ebe85bf0dbc1d582df08b1119e1418eb288b31d7476183bd85062b1a1d5cf1705bf16043e442c584be0dbc004875b0eba301400292bc84bf0004a0b808d08fe06c4004935f000a1d8c37b870b0dfe1d7c6dd8eed1df6091c12087511dde0a9c756832f04be4c7c711831927122d6212fc75b1bea2c2406793ef15b223e4230932680130004a0b935f058a002479c8ef104be0a6c336829b282e3bc478580051b861d8c3af875904821b947a08eb5054e1b5c1418b2c84bf3c2c74980d50352505c23f875905ae002c20f8f3700ca12e436786d5264500261628001282e00143af87590eba097c6e78efb00120dbc6098c0d07560b7c7b786a50dca303a16fc047282e1d8c3af875905ae002c26286cf05be0ebe12082a684bf1d8c1628001282e1d7c3ae83af077a116412082a704be51a4764828328bd11660d8941708fe4d7c3af8eed1e0e3a3425580d50dca3c1436b899f26450ef600082c50ec60ebc0d8941708fe4d7c3af875905ae002c25c86cf0da61b541de845906de119c11a8241287e0a9c2bf93f305be12943538e8f019e37a2353c0d5019a37e22bfc75d12b90b7e071875b0dfe1c2404180a909aa0b7a252c0b30f6a230c3d684a51d1e3ac46fc8177007a0a1c04844a596124c92233c7610eb61d7c3ac875d0092011c9c9804d1bc2128c5358a6d08ba29a222cceed1d1a30e477c80d500ca4c8a1dec2d70972038ca0b80690f82020c06343afa82e00143ad87590eba36ec22c857f06de1f0c16b84c50016303460286cf1b9611745ff8dd909a612745fe84371b8d0b160008005024602360008005011a0574000824505890b7e2a785d085b7108c2a742c5a82e1f0a091c2451b8502361228dce8017130ca0340018eb60ebc95383af000239c473f8081011a39e438586ff1d06002c743877d02460d3c16d8e7682473a1c73a80051b5e1bdc383875f049a16f473786e51d0a186473d86d70c12363a005ce831ce239e438586ff0e12002c1a78e77058a0cec5e685bb0a9a2ef2005ce711cea12e47419373001600146d78c350dee1c1c3af824d0b7a39bc74286191cf6182409182df019e0ef46f342df83a6018c3ac9331264a188414184670da5048e73a84b90ec61d7c3ac86d502461b3c16f82d3054e2b72233c2d31ce50ebe0008e7100c639fc040808d1cf2))))) (q (q (q (ReplayFast.packedGroup 6 0x22260168406910b1c543b8487f85b21b4243ec5ad0ee121de0ef821a90eb130c1e2842a90e71c6c38a836a855312d404642a585521db4152487181ea2062130c2b3277e0982437c05101b20a840cb80a490d70b641dc486185b2031a3e7c7cf0de5217e1e2840690af037424e80a890970f14204484981ba0292422c69105552106048940104c120fe19c83b8907b065c0cc877085470f2c1e4871285370a8c14d483b81ce13921aac5e1039d0d361a6870506a920d61139387083108a603d82289063018c998482f856a52da3ccc0650f31152e2a5854c905b01fca0742e5856e0b920abc2c102ad20ae254937e90531c5496148278eba4b7a36cc06b0db1209615d93a480e3017c038415980fa0562110c0630441025603d809484c701fc131426180fe09820adc07d02b5057e03e815e8837019420d441980ca1062048c07b0121105e0328416883b019420e422580c60892113c063044d11960408464812701ec04941538e2a054a411c8bb2601205645d8888901f22ec42f47fb917620523fbc8bb10f91fbe46388448fd722cc44847db91661f6a3f2c8c328c51f8e46188a28fc3230c41f47dd905a208a3ecc82d101d1f5e41687fa8fa320b43e847d590ee21d23e9c87710d51f3e43b88608f9321dc42b47c390ee212a3e0c87710791efe43b87ce8f7b22a444e47bb9152222a3dcc8a910911ede454883a8f6b22a443f475191961d423d9c8cb112d1ebe46588848f4f20ac44a479b905621ca3cbc871114d1e4e43888928f232294437478f914a1f5a3aac8c5105d1d4e46287d88de722c4379475191561bca007c79b001d1d3e3cb800e8def16bc98441e58e6a079235dc08725dd1ac604392e88d4f021c97546898e2a1d52343c05525b51a1604392dc88f7022423d40ad810602b2054c0830151186638b861886671c6c19943358e360cd223ec08908f9120604484808d071d64341423b80d208ea13fc08704fd09de043827684f3021c13c427b810e09ea340c087253109f6043827c871b1d741c645238e32148a2cbc75b0b2d187e3ac86868b331d6c2cc459b8eb6166a2cac75b0b2910ae035842a80ef019c03b40a78106029a052c083014902ae04180aa8c2f1c5c30b461d8e2e187a30dc7170c35173e38b861c8a531c6429445258e321492290c7190a41149e38c85268b3b1d6434244a58eb21a22250c7590d010cc638d8330866f1c6c19b432f8e360cba1c9c75d07250e3e3ae838e87171d741c5447f810a4a2a0b5c08502d505a6042816888cf1d6c2ce442d80d610b2217c06b085d10a6035842888c7115c00442df810e0b7a230c73325f1117e38d92cc88630f34964441f80d24a1a1dec0051bb90ebe0028dd2875700146e743a9800a372a1a4c0051b810cf60028dbc858b00146d842bf800a376214dc2a10ee1097e16c9384844717fc017419f8d1e1dc20cec8a90fed05c625092b282df067c3b7819c82db0e6c34e82a682a71cd43a74123856e035417040b3a6de1faa04bc5e10b9d023603584308077174c2ea85010b35002e07384e680134cf4000c0050ec61c2c37f875f0eba00040a8800902460d440b6800b1b9e3974a138bab0076505c77d825d075e2b0201dc70b0dfe0004091835100121d740058e5d284e3c4479c8bab00c20adc0a8816d1db6023474d93531c0e033c01d8efb0b8a0b4c4188f6e811b002c0048f1102463b6c38586ff00020d4472e94271e722f343ae8bab129e06d403082b702a205b406a803b1df64f7414093690d62054c7b7403ba65609741a4400b8002054438586ff02460d440b68009010a00143ad875d010202349a9932d02e205cc0c18029003a025c72b8dc31e1637fc716806101be033c01d80b3282e3bc433682850536024416b800b083e1ec4063823b1e6e22cc2628621106a4dfc79f40b3800202349a980971bfe4cb40c18e2d0076395c03080091e16048c790875b0eba02140b8802902e6020438586ff06a21c1c3af87591da60cfc0598ef104fe0b4c14d86e50c8a3d0436b82bf17f102ce15a80cf26560a149ff4097811a0004996818326a602040a8870b0dfe048c1a8816d00121d8c3af80b3287e118422e8097282e11fc155816f00c206d4111824116122b0419e8eb31c5237ec02080cf0451088e0008009011a05440b68097282e02cc06f875b0eba02140b8801d0d760b5c9c2416f8ec61d7ca0b82ab01021d747288e151bca393401d80cf050a0eac5738ac7075208a204bc00102a21c2c37f812306a205b4004808d01664d4c3b0875f012e0b142de84a2811b020400081510e161bfc091835102da0024046816f1cae3a4c7908f0b00c206ac1118ed3282e090423f8ef11d6a19b4141829b083e4da2111c1511cae06ac030808102da1d6c3ae833f056a2efc5d5846126d20a0412e93dd1de105be00080090246023404081510e161bfc1a8816d287e11840b79417048211fc12f931508fe054438586ff06a205b407883bd04463a440948e18844706d403080d504464c9c19e846728550ef678481291c4d097e04083ab077905be000870b0dfe048c1a88009011a05bc23142238eba03549938bab04ba0494711416f82a205b412f816f010a1d8c3b086f70eb61c2c383875f0eba4cb40b8802901e2069c19880a30436127430b41238012000400281231b9e3ce47888e5d048e) (ReplayFast.packedGroup 6 0x1cb43e7930e8cff19f433f8642906f0ad441b4f6b856a20c23ccc7990fe13da6386871103d53d961838f61872e0e327aec3bf086a105a7adc1d305861fc27abc11b022a3d562d785209ea7011c06b80769e9f00640108027005a4a242924f4ba59610aa7a3c4c308553d0e05d80b90da53d0624a8f3f878e11ea79ec3992535057e2c0815e9e73140c79bc3d50e253cc62c892b485270b2414981e104f124be1cf81a3161203c457548e38f7a21a2303c8050fb21d4446086070e99234e49788d30206238a497c10101fe24ba795c4f91e4f1cf438942a98552115278ec4fd080d3c5e39b836725fd3c561f08ea18bd6182a374c6e90dd63a82788c3df0cbe182a786c76d0ed6068c0d0804f01513c2e23984a29e1317c430b4f0789123c163e188809b87186430b80591b85373e2f58dcf0cdd3c063d9866e9dff0e7c34e80a305550fa61f483f9005d0c6600a83189df7014c05648c38112021c4614ef98bd618346ddcdbb11053bd606580330451085604180870d3608541564ef1817e02f404480870e021ccc7694eef8ca6182a776c943020a23ba774c089010a16942cc4ee5817e022404287030baa119a50ec78114393b861f18edf8de63b6e3e485109db31f243794ed58d261dc2769c61f094a1a2c3684ecd8d7a1b92765c60d1d931ed44054ec784160a92761c2f901fe0c7275fc2f906393aee39c82da9d6b169c6b84eb38bd61832748c0871d223acc0bb817921a13ace7488083010e40dc0ba906a9267022404285a11d312396472810101fe24ca472c8d502062392758d0b9205a05dc85d4ead8e624c0a754c4ef0ab6144a753c25d08ba483489b834123a53a9622e86729d43144c74fc31d1d371f6442c4a0d8106008c0098085141a05ba74cc4fb0b353a5e34b82aa9d271ef440f4e918106021c042905b22b605ec8634e8f874e26ca746c7a111813a2e1fd821a9d13022404285010b353a163c089b29d0742540bb919a9cf705e48394e798e6a4bfa73bc0530151079e0f381e90e2539d638981e925a539be6e3839f014d39b604084a90fc939ae16081b9271d399606780d51f0907de0e981f69cc30e1c0b44e5d898610ba72dc2c7051e076c13b4e57809601da729c781196533be32f865b19dd33a632a86590ca233a2728ce4d197e1e0c65d4e4d8f0e1e0465e4e4b8a02309a724c5ab175b13e45d64e478bd6183a722ce27018e02149694e4390a6226a71dd043026a40b271ac06b0aa138ce8a791510c5244b2716c1d5224538a602a811a9c4f021c16880c69c470b2c1dc4e21850a0b8a70ec059005d38660ea828728150b862fd873b0e250ace05d80b90d9d02ce15982e10166502a70ac4c1085d376625d8dd89c230bfc1ce83309c1f0e1c3534b2d8e6e0d9497f448f811e123c5968180853f0a7c06d80a89c1717a43064e0589de155428947af8f5e21e26ffc5ab0bc937ee2d387709bf3169c2904df18e6e4bfa6f6c5010b2d047e07881688233047c00a81189bd31c3430b4de785a20ee26f2c5c908f9378627d85209bbb1a2c3b84dd9879a10aa6eac8092779374e37f92f89b9f182c3fb889a9b970da43ab4c2b8bee080c30c440d98561232201c403003210326e3c0dd0151370e1e384049b834be46dec7010c3136ee3ec831a9b6f168427d85229b6311cc5554daf86024b4a6d6c85110f6182c37685109b57085419a4da78e7a154a6ccc4f90a49364e3de86729b031c3430c861700b20f242024d7189f2148a6b7c2ff066535b63d987f29ad30fec2e74d67a60e4ef266dc73d06a130ee13783909873214c40e4c378be6128261ac5a308e61652616c5a5184d30ae3d9884298531cf42a64c2782ca165a612c3f525cd308e2fb802e983b043c2934c1b8bee17d40174c1989f61652178c2e905e1305e1cb8770838b07140634c1582220cd2602c10503012fde4268bf58fae0a2a5f8c20f065d2fbe137868297cf17cc30c4be584de0e2a5f1c7b910d12f8617d837697b3076c13c4bb5810201fc5d74bb1896e13840634baf8bd619ca5d6c1110a452cd62788588965b1ee43e6483780c620dc9c58371271e001c3f84b278b46166a592c053014d06d60da81af164906d60da910d036e45ba0dac1b5036206e488848f581ce23d2592c1b30362452a20cc41908b7116c0384b1381ce0eb2588c03901a611140384b0b8bf21282584c5ab034d2b3e02380a6959b0b3437084b90d992b2e34e84a2956f02ec05c887f0bf21b3a555c5010b3e171c2ca4a8b81e2060c0b448418576075c42048a98d1a22a207bc169265203dc2ca42238c02088a31dc6350c761c4a53dc6030e2529b62d7877094d70f441e7871294d30e741974a51a566072a51bcb0b0fe128d61518404941f12d42154a0d823616bc0d149ff89f214824ccc82312f7219c2c1441d883a08924bcc2ff065d25c6347861e92d317cc30b48db876e0ee41cc88da92bb1b8417a494b8dc61dc24a4c5e90c1d23e606284e491ef039427284e70dc64aca47ac5e10399236e18392d291970e7c34b82ac918f045c08f80f3065d231636886cf118717e430f48bb89f22062459c6bf018d22c6262887e91570b6496048a98be6187a20ed3870839229e2fc8648914b1a2c30f48a385f60dca44ec5ad0a45225e852862b2161225625a8428912712d4272489181720ee2445c3c50809)) (q (ReplayFast.packedGroup 6 0x455421981ab08c6176c002882b036e20dc21c843f087a3f642d99261221239bc48492b3025a46c241bc5db00d620dc4c2d14d088e453a41bc1ab08c6176c41581b7000a16cc219806b026a04b48808f59234e24249598e6f122906de2d98e35106e10cc06180b709ca1214034806700ba00740088985087e23ac884922323f64554248849d01a60ad40db9279216e39b401982530f5a024c1958173022926162d98e35106e10cc06180b709ca121427486d500d601a402e801d0022440490e914d23e2245406981b7056a124424e9265214e02042548e6d00664c943d68093051205cc96291c8906f10cc4da482b930a176e03580671d16118c0d585b31c6a10cc2ed89b50866030c05b84e500d601a4033805d1ff2405c7d88fe5095a06dc81284370c564044248849d203e3e4441580cf106d176e0d5806b00ce27d480b8dd1075e16cc2ed89090866409421b90111cde1dc24fac1ab0b66176c484843300ce429496b8e6f13ea10ec15f877093eb10cc85292d700d6019c1d4877093db10ec220900e92774a3c0004909921217922edc06b00ce24ea231c06b00ce118c2ed893b9f3e3e8c7d045db88c64abc035910288c706ac231806b0bb64a842d98e350866030c05b806b00d224242f284e90dc2192c49d843f087a47ec8aa92810a7218b44fa493b80d624ec2238f6e8bb716cc71a8433018602dc0358067221a24242f284e90dc23ecc80b8fad1f9214cc2ed89ec9f6701a4035864b0b6638d403392591f623f947d9853913e949660338531087627b42ed8fcea21b01ac0338e8b9ffe400421d9002930b01ac950446388c606aa48ac91524b2111c92e4915888611149374463886601ac23192d725be23de4758f5908863d12475c439087e10f4930446388c616cc219877111d6179488648eb88c61dc406180c1016e23dc4a5869d05e906ae21992cd130a06ac48a8439087a23ac7455151803a00441cd92da91d723ac2ef925e9d174b344c281ab122a10f47459151087e46c491bc12d22a9386615d8e18a2a317844849236a02707d41908ffb9d921842745c433087210f47458fd9a5ae3d32745c43d087e10e400284330ee239bc9304915930a06ac48a806b0bc23a2c7b7d14d025a469a787c2bb27413a2e0d58447130a24542f0893b80d624ec8d54e6f818602dc24d929909cd24ee035812d229d2456035926d088e49ca484c01d00220ca40c9811491d70084008851f095f16a420241ab930a4af42f09151130a4b3495e85e100d6019c74581ab095e10ec7d681311f9112be0d585e100ce3ed40988fce85bb406c21a9012835701ac033901725d6019c78785df016e10cc06184e71ba239bc7c880210022101c8128f0f0bbe4c04194801d00224b6c03480671fca01ac80b862b1e1e177c98085e11f96033403d8fb103560b747fd86e10c96409c124891512760b0c2578fd903de20c216ec06900ce3f9403590170c561db4066807b1f6206ac060801f05ba0ad43728909050a3fcc13b827907020e6435e8fbb02ee23aa484c6d500ba24549928f6f12114c060338dd100d6405c2198771204a4a6421b90109cdf02dc0088e6f1b8e4ba634b87709d1701ac0338e8b25d24bbe80b92eba02210dc81252e99d1642960358067214a403c220901aa5cf0ecc80250a580ce429296fc06b00ce37446e484351b894b766e8843b1b91429621a843b20253a2e4c292cd257a3c3c219849b25ae4ac419490a5003a004400f92c31d160452852d2cd130a4af424d843325ae3c3c958832909aa030405b801d002242947fd82f525b70e7c08a4ffb80d6019c7fd50a580d2019c8524f0f818601ac7874ffb9ff63fd421d8ff8a5af008400887190e2e102295ec06700d64064811843b2051118e0618067004229bc1d5c4630755242620889089efb1a647be4a1b86521dc24c2d2bd130a285e50b878114354b36966806700d6440c7cf52cda55e019c9668fa388763e8a966c0671f411e7e3cf874ca57b176495e4e8b873e3a2a964c5f10c314b1e38687010a9d4b0e00e80110236045c38d8f7ca5831f0445f52bd8f1226144d352af887e10f488452a3900e0c82881d103088e4402325c64b0e02191a950d2a1088e10f491852a1a45e10fc91c529b825a430a7b7c7391edd3dae0e98f6aa533008400886950d26101a513c399076d11961e18464923f247c4a081f5144d4a2e0fa86108833003400184188f9f17bc3e752878d26185a941c5e90c1549d634d8770a41b1f240818518a3f31cd48b751d39b76382a7d9c06b00ce409c3169016937350f41714985930a3ecc97c49b5937227b42bb89b4937315842b289b8a2df01ac8a9c4f90a9d3ece06187350ba926168b79153130a3ecc05b81cf025a46ba8b7c98522de3ecc05b81cf028e447a8b7c985026a3ece035806720463ecc29a9018930b01ac2a88984a26347e429a9130a2a345440338fcb22b73e9409b8fc2a2a3019c8a8900102623ea28a8c067029204bc7d85137825e3e52891c1251f51434e8698145025a04e485f50d3a246434c09990baa247049c09f9116a22302dc0e7510d818602dc274869509c9434686391ff23e6189c90050c7a18e49cc3149274a18f18ac3169282a173201c18e50a585ba094a7c0c3950ee13df61ce929a9ef716943b84f7785fe0d4a7b7c06b00d23db62f886488f9f) (q (ReplayFast.packedGroup 6 0x1f3440f88690c8e25d44e888ed1392251c5038481166a0f1c1e9852113c5274603e807b0302041407d89e30966273ea16847d09f60f1c29349c980fa01ec35889c9018a12fc25d827904f600b40f4848102ca165c82c906920be1c0c49c49c9a85a11f401683d3184e09f2487c693123223c448180b111f62404040807b00fe243c84586dd0916423c4e3c8430f662ed43bb8a2a9337005c00c893f84f2031423e490f91e2240c49286b111f62404242893f018a0b4c23e83cd121d24fe3588901090a09e4016847d097e12ec487c693010201fc3258995127e22843eb890e927f17bc339491991e2240c4cd80dd11f6246448084850152013c02380ab00fa020403f893f22d23fc487381850272463249fc4850152014402380170d6224fa4e0c1650b31266e478890301ba24042428925015200644c8c4b308f9251e3b6876b127b05942cb871125a5249647d89199202020403d869b0d2e1b7e5118bb50dbe227a47dc901010201ec03f8a3b12321a4c50f87f383ea0a2c3fc86df8f86122a323c07d00fe2f820d5c0b9017609e4016847c8163240c47889010ed601f4040807b00fe16cc0588a3b12321a4c50f81f505161fcc3fc88630f86161c2468a0307b20f8c6f089e0816323c4481893d016224042d98925010201fc03d908701ba01fc040807b210e01f48b48901090a02ac05481850312011c8c690e702723fc2058c93d11e2240c4d189010b66249435880b1017209e40ed82f30d26020403d81ab11f641ea0d5c0d704a502c64788901120616cc49286b1127a268c34980070162020403d89470356191c848899103b6086c13c90b1009601641698f8f213e42cc5888629146d191e03d80810d6206ac36f82c7216242cc13c8629003e07a44ca94310982191a4c8c07b010241ec34988fa93031314490c2d3018d23ee49088fa928f1ac448084850152005c0238051127f09e41638252927b23c448189010b662494242876d00fa01ec03f84bd08fa50b4016801907aa0f342c8893d1b8e416a49ec07d00f61ac413e827901720b4416980a9071a41a482f90590e0a24e6316864d132924c6040807b00fe06743dc87bd0516123433981ed07b2179c30d49258ed601f4040807b0d361a5c5118bb5113e1f0c3e9848d0b0e0f641f18a071bc2278a48cca3b0d2e2462487c07b00fe23ec4878990924307d44c8490f83ea0a2a482c1651c69240e3c189b09203240434c8980920324044e4869514461e0c515490180f601fc480890512061a543478a3b123a2ed40fa8bf51141240e482807b00fe2744481868b03ea273c1458d6d1769241634b869d13a1240648289010d3a2602482c07f00f607d414587f30f662ed44984901924a2404481868f12322ed444d889f10a61f4c48287871241242e183834e920b243c4828153121624de0818ea8921f01f4040881909da13ec2c4890e924b24dc3c189250d3a275a49bc65d00fa020403d807f03ea0a2c3fa87f310121fdc43187b30c1a18445da86ed0dde0f842c4831f01f624dc34789e11b6e280a49bc9c71b6e2702498c99b0d1e2602496c3d91bf123c64788947127d23c6345893d0d2624e45da889f0f86020403d8695125a123434b88f100fe22843eb89310c120a2a498c69312721a2c49e8bb511361fdc2f58695125a182c44f87d30ed601f404083d907c624c449b8520a14b1c0c97c49478f06251a49bc4ed09f6162449b5063872a0e2a808c70f0c913f662f9868d0c31106e1df841a8f33037405546cd897e0b4c33e86cc883310643cc4fb380aa04727d1d235247619b49044f9d87c6391a73dc55909de14fa0dbc1b71cf645727bec5a70a453dbe39687230e52366a745c1431f29361639e873b0859198632e86570cc23612737c361168933a6327865d0cb633c2672cceb19d23392736c06701ae22aa110c1d305820882567c0d7159d38d627d859693e31c4c15189db8bfa00ba4e1c3c511291ac60f086b0936b16ac1cf92e8930b00641e38f3905fe3d5a365c1d904751b2636480c50d9524d613782a68fb73e8409990c28627156c2b085671a5d02de18980b70fb610f421f91548fb7019c7d8843b1f691a162d68526895f13c4288437186e21fc21bcc3790d0906ae03d8081210502de0d58127016d06de0bd817520c502de0d5812b00ce37441d78313035603ec05b81251f9606dc80881cf038e178c2f085291c6a408c29c89db07ba040c1f089c3126a3df44f841b788660c4c03381ab01f604947e580671ba20ebc05b87db1cde407c88884af0bc24acc71a90230a72071c0c381b71f750c4e0d589b5024e0c4a3edc0210022124494f8db708090c4e035898483ef0a240e982b51cda1ec43ed8b2b03ee0884189833906d539b6144809093eb092430c49eb888a3d124dac06b00ce06ac80b806700d604ac7d649098b5e35c2257c0210022169c25748378e1a149a225c74d2582112a415c06b00d21ce43244095851202522edc01d15d60e640b5446390b21f6419041b78b3216044f541ab836e10cc010801d002206ac2d485ab0b4e101423181170bb5118e00e8011022e01ac03384631f3e110c87c4463887a10d47ce41ab836e06ac2d98e350866030c05b84e50932118c4da85db80d6019c7d09101087243ea231c1b70ec21dac21980c3016e13942d692c2836f176c41b843f087a) (ReplayFast.packedGroup 6 0x364a725c75d149216a444289c694072d643c48a029c8338a408d82af002e0b1c13f4e39805200ac13f80c504c938c60158019023538ae07d831c9c3f140c0174def82aa2cd497e8be09bab37bc37282c7096637526fec7c9110137be25f82d31ba9378e1ea83c70c2d377e6ef827f14570b1c5154ddf83d2076c30c4dd584fe00b41324d9f916e201c428831d0de2144a6c9d28525f638126b6c5f118e9353e105861c99df1cd42a44c758e66190a61ec24f055d30de38a875d0e263d8439b83b8986320241904c2f8abe15d46624c27805e0c3c5fcc5050e252f9e2788b3525f61442558c5bb1a9d291e3c08a8894771bd43b8405d8eb6168c02e8229873e08a43b88a1f8e2a3942114c2290b4628ea114c08908de11ac52380a3073e058c558827f143e0b1c1144ba799562e463c28c969563007c0ed82f1055d291e2d1816514774a742cb405d80ba0a443e7cc790f0631d2148c4d503830704636405d80ba279416785a30b2e142438687030df613b46f6846b08de1d6c12d808908ae28ec558829113a22e443ee8a1f03b6173c1ec83f3085219341408771174e1e0c6288c0f190a291c657855705f61dec3e74ba79912315465992bb05f64b942f7872d1db119d62f786ad0ce92e4612d82810ee22e443c18c0f190a329c17d87290bd619ce411889b0ce52e4665592bb191217ac17d86730c8a226c659872d10452d0e5a187850f0632725a1ccbd0f163282148c75b0b460b3c235846f0ee20a442698429293a1b9259dcc890f0a31f2558c9e3149b1354524ca49169d291e6078c51114630e49724a4387c24b9251dc94109aa285a50fc27f1427030401749419282326a503c35925fd27962d189e18b2e1bec3ad8c1692831e1465c47dd87fe0dde10b85ce80bb017414ac1510b4611ac3ad825b0112115c503837713ca284c16784d513c225044e887dd0ee20a5450b8a1f0f06303c5f0881f09221ef433985e70bd6173c6534a3786b2375250fc15108ae304c5f08491103e1ef433985e70bd6173c6554a17a7e232e23eec7150dfa1bd438b8357143e1f743c18781142e2ac40828d408fbb28dc3c38d91187e17ac3ee4a37987a2fe46a18da315660bec5f0835d020a2074404831c943f287c3c187811b39287e6cf8da0942f38e4715877d1c810dde2d1846b0eb602241cb87710e2a13541bb8a170f061e1c5264a17948e1e045214a0789aa278e5ab878316b5235e3c08787174d164e50f87830f0e2ea21bbc4d713c5017602e85a30eb6235c1bb87170ee20a542c947dd97c2364c40f4593892218721bbc08908d627944f084570b26096c0a882cf06ee326c3ee8d7b0f0235e23eec5eb0ce622843ee8be118621e0461745938eb6168c2c9846b140e1c543b8829114761ccc23486e4940f32743c18ca086ef2d0c5c78b910bd619cc45087dd06ee0bdc17e8b3b06ae1cdc50348d78b461d6c1cb877104d6059c1cb805d092611ac237808911ae1c5450b4a238ad215ac675446388c6146202ec05d03831e1463c41bd98f21e0463b405d80ba0b3c4f28a131282022423589e10b26168c237875b0502288c51b86f525a21dc414881cd149207045f381bd0f122a1a5fac7811955070639a8bf50f8e06f608290d721ca441c87a90eb220207040de8063058212b49934bf58ad215546224a498f0a2d6a51bc9e509d2284c4a085930eb628ec5248be717ea1da451b4bf58eb61dc40818e3697cf152c1c44a49938e28ee38a8771146f079c148827f14570b4c3724a2389a6288a167c1e1059e09fa511c78b0f0a32f250fcba70f022e92509c01502d1279605c827f005205a24a0c0f102390e262b4856b0aaa335202ec4930b4611ac237875b01120a041cb816707120e1c135877100ba235e4f1802f01d208a610482ae80bb1bd438a8485002201a408e8357092225044f2806b00d2019c02e88d711a608a24a2c35d016d08a671c8e2b1c5e387c7188da9037200fc16084ad019608a246bc0691bfa377c6f18def020a0d0446b4941928a1e044a049e58f122792508c781154d281e5c98a038f022e524f1c267018d27861688e61003a031a4ebc7170ee1274616986ce939315a42b58b64938f2d644e0c78116b524be2d5892e92eb018c735496d896e175249ac7231cf524560418e6c812b1a4449a403d807a0252475c8eb1229057e0d9815e9277168c78549398e323caa416c65119dd0af615e882c85cb035417249318b4a2702482c5a11209249639a8ee4923b034c73249198b4a392a487c69317cd240603e87590eb6020473f92d91cfa01fc73994171ce2528c74387070dfe24e2061c759018200843ad80c304ca24ea47dc30120c523c63468c3686f30b441bc42158736085235dc67b0d751a06167868091db28444b68a130c8e3a4c5da47f38d2e1a2c34a86df0fe602ec05580a9128e006424047f38d2e1a2c34a86df285a11f44a3801901591b7e0d5899b015102c6058868b12061a3451188f1120201ec040807f0d221fcc48e40b1920623c4480848500fa020403d807f016223ec48c88ed215e421c830890f0dbe247434f8931103e191c4ba838721361dec52446df80f60204480869b0dbd243e48c88ed00f6020434980b1215e23c448188fb12021b7424589c7216523b648c88f1120602c447d8901090a1dac03e8081124a243c48e869f1262)))) (q (q (ReplayFast.packedGroup 6 0x2d241bd8ab48ef70144056437b93c2240c114875d037a070456a84b318ae31bc2cf847d011e07d4442802d00320f4c056821b0b2e41fc1bd877b20ed2ad6245822913c22aa45a489031a0235145818d37011e07d424b84b308fa00b400c83d3015a086c677907f20f2349c298907c95531d040de448b93c2240c2458a83211608a44f089030916295c5eb8a5308ae29d45548a7f0bd607d41f184b31f3a11f443c802d00320f1c3d9821b238a1ddc3374aa994ea125c55a8aa9096607d41f1847d1f3a00b400c83d3078e220410d8cef238647143e48a9b09de14c42884bd79206291a5c7c35d1b763e7249ec2f906ba0c6a481c5a5073224f2245d08b0452122c5aa810502e6115c734890315c2023c4a08ca50b3e0f8c4264903845234345698d151a3a167c5eb458f87a63cda245d08b0915163659b87851635122e831810513c2125c11484572136301424587851a0e1dbc2cf858d0b1e0e3c96983a305ee1c143878307171e023c4818d7917d21cac503831d101620143de881120f60d0c6ba821d0c912e3e3c28d0f171e2f5474385eb0e5620143a884ef19de340a683c22920c6122c6028457213604140b98d07011e240c68cc84d07ba2e9c26d8c4a9a0f317c5ebc1f5134608a43ae8c650966221423e802d00320f4c08e821b0b2e43841bd877b21b5122e602845704522784831909b020a125c857876f0b3e16342c792d305ee1c141838bd7011e240c683831d10161ee42454d0786b236425ebcd1f1a3234445eb880d0f9238146778d06a15f301422b822920c6426c0828173134642bc0478903109a0f7467684db174d42be24b8d1f1a3207d4259847d005a00641e98cef023a086c68390dd21c214c486f4c0588ae08a44f09063213604145698c050ede167c2c792d305ee1c1485790b38f0a2b6a857cb3716460f8c503831d10161ee42444c058452418c22b909b15a604140b98c0515ba0f8c4d182290eba2b94259888508fa00641e983c7023a165c87e837b0ef643ca602c22915cd2136082848d108e213442987d10a2e301427681510b2d426e3c0909118ce023c655890383ea0f8c48150918f022b9a6c8d2ff1b21423e2ac856b1a99418e831908b9bc6264283dc5ef0d5a19ba831c22902e6125c22b89c714922d442f58b4707c62ae4047848d108e210c3fb87b30c1619bc35084b30f32136c23e840307aa42748518c750c4e1ddc5cf499b811e123233ac67513361b7c1cc816520bf046c0d24ff18b2e3e3e37d87709e5707d4047828a9a7f1e0469f4d0d9a1a1e1468e4f0b8fb20c7a743cbd70f0a2f547438af097af2be45eb8e8783ea342e17c831e971f342c3c28d1896d72dcc3c28b6a94572e6c3c28b8e93c308a4259847d005a24fe51582788ceb00a4015893e84cf01440534229872e1d7433a822904ce2784442858f071e4b4c1838e87077127860de867504ce4cd411489e094231e245084ed99d920c7a4f0c3971b26271c4f087171db20414772ca47150d3b667728c651db232a2772c78118ce32ac76cc3e31db23e7473ec88111061f643e48e7d063d3b660f682ef054d3aa611a86489d0f02e406282e908fa0aac00c80a69ce70a9c15580511ce539fe177820b054d39f637885169ce703740534c378f921462552c7231911240e7ce8f050919099e13381bd0e2a27840e0426784d619d411483970eba2a9438a888513c216342c789031282096c22b8a49174e2ebc44f87c31ce629f4230810508ae096c5d38baf11361fdc404826b1cf6099c20f8bc118ba3afc7ce835903da0bbc128426784ce0c1c61b4e7b87aa180a739c78518ce0f8c2444aa5954a1c5c4f08d92954b4cd412d86750452115c5528c6519522ebc1f1889f0f861222552c781138e319c5448cab07c604142f58baf11361fdc429860b0e8a14624f2cab50f0a2a92481c9e512060a3c30c8e6587aa26426f7cacf055d27964f2802b1321377e86690d902ee41224f2c5f10c32185c10b83c7259611f24f0c59f182d268e28481670b2d240e37284b308d123b66bc85551aa5233e39c8642892f0f3425d847c845316940b289e080bb01741cb8229072e3992114c497045119d61cb875d0b4637ba14acc95250a3222114c2ef0555017633a875b0b4608a402e82951206268a14ac2951bbe017414a892b119a135447648cd8f0a26c214ac67508d601740448267052a136406388cf0f0a233214ac29513c9305e3ae8c169ce3022494485210a460f1c084802e8b0716ec2c14e6d89660992735c1bf14fd116604485210a460f1c22c4d478b72351a720c3c70a4130762d683fd18392a2e0788114929b2a2c2f24945934e25344a2897c80bb017433ac6750b620e7c0518e6b1c722bac72081a49cd70e7c2d8875d0ee21c5472885b1073e39963ae8def8ee21c546eac4d51b252a1664a8781192519d66ea87cf1baa19d412d845713c62a143c18c95151237bc6094a85981e32446f78a849bab375433ac6751cc9350e6a187830f0235026a1cd430f0e3512732c3970eba07042d48885037919d61cb875d0cea394438a87710b522d0a3c5c78b1c971e243c38c9c8f1732ec3c58c9e8ceb0e5c12d8e4b09aa250433a8d939b2639863c487811941364e65f8785193d19d622b8153167613bc6c98ca1191616ec2c188690f7a118433a8c989b271e145448c95020a) (q (ReplayFast.packedGroup 6 0x1c7c392872117e52e0e5c18b8d0b6a2e1a5c1c5b90b6e2e0a870c0c104f143761cc8f3ca1b716dc356845d24f543661c6838f010e41fa866c085010e0e3a859c0b5039e2832857c39920fe00bc851c1611a19426e2b3857b19a541fe186830f005d41de04280830349418e39287231779417e0e781a28aa74b642a94ff186b62f2a79ec1a1034a03640e74f37858e09e276ac7171da93c561e3847c9e131c5c3ae830d0bee1c4a783c5af07321c5c3ae87710d262d0a782c73b046a17c43224e2b89da1bc471585269e031a4c4424eef8c2e3c1430e4edb86ba2f0274fc6490c8a39b626184289ccb1c5c34c8af48b0713cc2c14d8b8e6e0c1c1cc838b0d620d5a68ecd8b07c6347204ec5a5120619d434c809c9bc3201c42e4d77878e1202677c4f919dd317e34b8c1684cb1d7462f405d80ba35dc13289469a8f16dc6a342658b5a12cc13283d31c8135de02e84fb0b4235dc72089909aef01742488d4d8b42378269bd07b1931347e1fd8520814b013c06d80a49a3316ec2db8d509a2b1ac41c54a55860e295407892d29a1b4b4c1c682d104f1339e2d78e7098eb218c14a4c5f860e24e261bc5bb1a992286387838a902b20243fb831f102a183a44dc8a1113e1f443e1889a98634a5c3a64c238b4213ec2908db717af0f1c5cdc057080d2e5e2fb81ff0c312dee3498f0896f3319c0478ae696e71ce438949a39346391a44dc08f091a060440ac3d901f6149a318c89b102a18c25b7c5a109f62db602c80550a4d08a63498de280bb01741148a7f03812dae38a875d060e1cdc3894b698d26378c2404b6787720e2a5b1c30707252d7617782ae96470be47704b1995da3a82583c4ef15f30f8478a8aed9db62202526c4f109de352a515c69314991f1e3c48c9680bb08a402e8695128d01761148a7f15da1c5402e8a2b0f8e2bd63ae8f3c95e733dc3c28ce095db08a453f8d9295d301642044ae187c636b202ec05d0452250453fc4b309aa50b202ec22900ba29366f18e6c80bb28ac02e8a4d020a29fc3c284d5174e364c56d81f51a1a0c7c68f82f90e6e2f0253fca2b00ba293426a84d3174e2b9c0fa8ae907c2315202ec22900ba251a52cc27907152956183816b25a529365268a2b8452251e259942c909b1bd437c86428fe72b546378c71177607d432882f906ba474a114c84d18e608a434b8695128e213453b87f30452213422b8a2b0bd629540fa8a59011e2ad41ef8a7e95770d643ab4a7f838229d626d8c4294b31a5462b4a558d2e2b52515c69318dd1fce11486970d2a251c42686930fe6115c55d8b6916f629645c08b79011e17ac3c28b7709b6100c5af83df091a428c42187771e01278612d8bae909b08a434a869708ae251c5158a830d2a1dac5aa8a55109a2784631484d8d2a1a4c3b58d151b16023c3c2884d1aee0f7426d8ce694ab1a5c5704a2b88ae28ac52a8a7514fe07d41f18f071f3929fe11486970d2a251c3498aed14fd2bc674f851895db29d45158a5504521a4c3b58457011e346253ac2290d2e1a544a38a751456295411486950d262bb462f81f515d20f843c286951882136c62e4aed8d2a319a574c1051cfa391a55cc10314bb30dc4404a5584521a5c34a89471456295452e87810d2e11845724a5d957208a252ac695092e115c52a8a5d07c6115c55c87850bd61a5c56f8adb20f6136c44d8ad10fee3bba55cc69715cd297634a869715ea2be483d889b0f0a1fdc57884db17ae2ba252ac6950d261a5c5798b2314aa2c7c082907b1136214c3c0878516422c6426d8aed07ba4b9428b8b0709da33ba515c2290d2e1a544a38a5708ae08a434b86930d2a251c55c8a2b16a22d8c1f185eb011e123442187b30cde1a8434a8497138e399463a4a2b94ba28ac52b83e3011e123452488471086136c3fb87b316ce41ec5a94a5d94561a545b98b6f20f6226c3fb8b6b09b62f5c5ae4a2b8d2a1a4c5b68b9b172e297483d808f113e1f0c5154b638d2a2d1a55cc2290d2e2ae24a3c76b0cea251a515c48d14560f7426d8b6286f70be439787508523187430c83ff184508a6114829106f52fa617c831a93473b24190422986f608a45f48c311a6e02761cc85a3134611ac0b289030b2e1c343888827071a173c16883ff04f2027400f8e269e0b1c3c4134c3186f613546184e8784620d326ddc3070e760d4a618c0890eba0dec2d189a317d2134c38b846f08ae29246c989410ee204147438785131636ec28087351bda4bfc1bf83590e2617dc2f8802f19320ffc83d861d113607b46184dbb8f0a31246c98b3b1e2e13bc39485571782144c17c884f10b21d443ec8dba9d0f364c524810502a632846c98b3b1e2e13bc7028bcd10b21f2417c87310fb21bcc6ddc31f0bce07b430c4be986f6168c5f48d071a6f13543e3c7c714f9279650889e49a0f1d741cc81651fe1027604e905e97d30dec5f484d512812fa6114837b149a168c5cf8be91a0e34dc0fa84d5020a3754686831f05f236465e68d758f0a2f0269bc4d50eba0db42c6888521664aea686c80b0f6a391c1f08d0d0f0a134c6244d1f940e0c82686cca1101a1f2470281531675341e78b8dd4980b3a7c49b4be989aa2e9a5cfc7411ba92d9e5cf8b6717af194c78a46ab85e61aaa55ac48d1e0a183a4f0c3e3011e2132245c48d1e0a3a821bdc9e11206122c53b908b0916) (ReplayFast.packedGroup 6 0x274683c4d51ca12c662d5839902ca341c1c692d325e2172471344c7898e175a50bc75d073202742d58c2f142e362c3ae8399013a16ac61792ed09e24be439984d11632314496d8cae96331e0c62a83e10cba2c62976c75d073202742d58c2f0f9d4bae0f681f517020da419752e98176175a6c5c75d073202742d58c2f25da362c1d892e925d54bb604e83990b561d749578c2f25d73254648c78319214ba61cc90e5013a059468692f1003e031c23585c912614b961f08cc29283315c6398bbb18d24a442f58940a5b70f843298b18a5af13c42798d2492f704344bd52c5816e25f226bc4d7098e031a60ec71118394b0e2d78522a583157c691480f901e0c6a76cc1f51db2391a2a9d2850aa5238e33788e30b0d4a762128642a4ef1c3492fc4fd1d3d47e639c871313b717ec4ed46078e4a181a8e4c5fd045e1922870c5bb160943769448f9d87d6149a780c7f710120c8418d80fb0dde4b042934dfd83fa08341b190e09bc3391c22e887910c6161a68ac1fd041a00ba63ac3b905b20b54325409d813a364a5afc50305c12cd61f18f9d1bfa12ba3f0c7e10f5925ee10683348c0f0be41ae87511dbe181c45a831b0c121d324a0d2df10cd1bde43d88511d664b5c28945cd8d2a2bd214acf011c8d068617c835b1809027604e8ba702a6173468a82950342250462e8c8b08ba3c5c64586f709e631f2407cec91c8d1bde2f58a491916328463e8bc10b7625ea2e6d0dd06020e6440782951a2a326c18083990dee173240acdfd1c8d203e08892768def059459a42958f0a31d42d78b5f03423254633894115ce117437b8b5b03ea0a540f2835925850a563c28ae716b607d44a085eb16760a5443388151e2e2f3237bcc950dee203a5afcc750b5e0e643ae8b5e98eb1e1468a81c10342378464a8c6716b6250457383e308ba17ac0fa860f02a631d443c4de1834234543c2839906024b12576caed1f3934561cc875d0b622d7e6178b42966b0c041b4925e8fdb0c746f0853c834306845af479188ba2cd22e0c7ed0f221702485c3071a2a242a86ec735253925ee96f897aa1470e6401490a28b9b31b463e855b0b993a26260864a8b9b322c4f08c5c834324641cc87150a02059439a8e75061e0c1c18085cd0b4a1d7401d8e89239202e486e81a123f24b6a0d0c1cf0341205617c92df09da205296fc2f90e62208a96dc735092e153a96bc0fb03da0cd2407c3010732319c6448cb9258a117427985b502220a54198886706ca203c9768bcca59b16bc4ff52c598ce325465c8c790ada2782961c9ff1ae20f6407d89a2a53b0da497f51f98e6a16c438a839909f227fc8fc810f253a39d2960c3d90c1d30be34a888496bf30bc38884fb16bd39d63ae8e751a1919d62d281650cea1662617c5a502ca30b4617859a96bf16940b28399104e2d7c22f836516d54af60fa928b05164aee3eb8882a55f0594950c39916d5307660e929d87d641fa77cc1f51df14a662f585ef19454a5e40387c496bf0e645af8d0c966b2cd4471866ea4ef0da419851c58a2e37f475050fb8ca6382a74cc5af02ca3a62786c45d09112f9e0fa8be88f371e6c00749e188ba0f8c2578be710aa05443de89e125a53c1e2d781110a520cd402c82a3080d3c0643188789db737f4308409d813a364a69bc54d0a9e21a626085d28a23005c014925c813b250404e875d07322d0c78085a51916399462e8f07038214440a884f108ba4a4443487bd08c234dc6504511a1f606ae38292f8834306840d1804f0235027678381c10356399404e8d930f0a25045a18c9518ce28ac22e8153167617442aa85b524ed06ae78381c103561e147328941168632544d78c670a223b6c62a41ab9cca06aa662c5770ac233125b0cdc71626068a36fc5710ab6334a0d5c399060205949698d0d0b4a1c5c3ae877103563c345b581cf238a02ec2ea41ab8b4a166436f81ab20bd02761cc81650b4a3c1c04e8b6116d61c44382859b092e12f42a785d4a51f15dc6665281882649ba87dc69321f53bbe07381ce9db70e6418090e504323b6c3498eef250e4a0430c5285897a50b2940c161282949ee107861aa4c3140c389525f904e0cba870c3990602439401790e101820ee447d4219821a086419a525d8236440a92cc853095d48d6881920980a606926f3c70525fd2dae9698de707192d861cc816516c216946c98f07060e2dac686850924112d7e00b802916bd30160818c04a413005c5af4f0d87321d740d18f0d010602e405d92f511b61b7c01d51c987724bd28e2c5010e7a3c228c6c4bd08f902760b285a5013a1662777c69321f63bbc186830f07d11ee639c87b8a2d317c430d51118e761ee2886c6932591441e349861c8f73108c324451189e211742b483dd0a2212243dc8854a20706840d280d90151440600b802d080943f60268252a1f72d844138618a15f084430e4edb8bee17d48574b7f8bee07fc2e74b778ada15c46704b618e1e17dc6864b5f823643724e4c9c916ca2e4c2b48b7e93932d844e4857516bd2d865b0856f16ed39be7378c52985f12f42ea4bf39db6327a2aec085003643621c4cbf3071230bc2ae50f9a0fe0e2a5f9d0fb21f22fca870d0e1215d43ee6908d2f0ac6331a87cc5590ade334a873c4290c95439604280251a193fc61b08ff097e733842ab8d508abb34942ae8ccc970f))) (q (ReplayFast.packedGroup 6 0x17dc19a92df820e00ba96dc303060a00ba62dc30925b52c5e03480c118b5215e02988568ad32bbc58d856916012c3e58e8b170b6a2c3a96dc30b005d4a8625b84e4a51f2d8492ec6e5239f4c4400051bd89ca12e437250e598220e9c5e54d2f8b72352a5bbcb77251e34ba86ec3b7069d428e64485b519293fee5e386ad17893c4608883369e0f1cf4282830b0e253b862d79289005e04242914e718ee216ac6c94e658e7a0d4a722ccbf06c22d6a662c56d198937f602b840502360bfc1514c0198020e9c5dd4de58b5622126f0c0f301ea1c4a694c6910eb21dc25efc71f17bd34762d88aca9a1316942ca4c5b876e0d3260ec5090b2d2e8e3908d56967f2ce41d38b3e97430e7c2f9869104de1a0c5d08165071e0b6446d4ba19cca17cc348826f0d06187c25f847b078e082c2e74b718d220e7c3ac8b618b561dc2597cc830aca313a57dcb2f0ae22bea597cd270aca333a586cb2f0ae22c32597cc690aca310a586c55b18892bee2ad8cd6942f31542b18c88920b3c5c72848ff97760d745a44675804619d2429c5730ace2bea2e6c57119ed0c7e39c8644852b2c042ad8b0c83573fec18d401f803e06ac1838b6116e20c7c00f81ab013a16ac38885210a462d843a08853060e0dac186810f04360d848de81f5052a0e643ae84db0e3216ac50b429586c20fc447e88ff183906ae00f874110a60c7c38c8399035617344828b610f024cd45428ae718ce2e840fa845d239e209c14a8b2f06d60d84919429582a21c6404e85cd18ce16ac5d18c89030613cc294929107b20a525d0d28500b92e2e5e3812119052dc63a083610f024cd45e68ae718aa0be432f8ef896c3007c3a08853138d2cbe38c809d0b9a16ac3ae8eb509f21cf40878b610a412c562f58f1091ff02dc47f4af78f0e32d248fc35f1671007e429831f0e3202742d581ab0b9a007c38882f70e0a0c3418385230a4203ec08783d925f2086c1b58b23237a247c57b8e712466181c58a8b2f03ea2e8258ac45d17163b6458a460782ca166a00fc31f0e3202740d585cd0b561d7400f8eb509f2043c29086070e7a2d861518d008c0f214c18f809d003e3ad42d584f90a42054c303836b1646466c2de900106cb04b48a1401f863e1c6404e81ab0b9a24144298ba318b64cd45b88d09003e2d840a884db06c9007e04e839903060e3468683b1003e2cd2684c09d0e3217344828ba30b56181c1b58b231efa14a48de84fd00b2340626d840698b702740d5831f171e1c642e6890517463c5c3034ba3813a16ac2f284cf0bad06ae0d58e50920b02741cc84fb02ca343401689048c0f0e6424dc18316d506ae0d5849a898f166c2eb449b9e2e02741cc85ab0eba221434f831f098e126c4ff44c7813a0c7c1cc85ab0eba221434f92a10c0e05942634b8fa14a3df25c6c29525210d961b28a84920b16ac4828de50b352dc65ac81f515c92d8604e85ab0732343400b91028c0f16ac30381830bc92bde57b81f516e12d361e2842c966b133c2708e4496473fc45ac466f8bd619ba58cc2571cae094256cc6531b2d214e18f8ad910a50d966438c65197e314c2dd836495b31c6404e85cd07320c04088875d1efa1c0c26d8f0692f711746824853863e0e6404e87190b561d743b8869f06020e6408883350662428c872809d0b5625ec42980211bf926f605b89bc90a707f486e8d148c0f126c2944511916e1d3218fc31f0e824cd4288830706021bf417b831f0bd62c6472685cd10a62c8c56c84f10c0e2b045dc81f516692b6656c8bbf18b607d45c74b23969a2ce45a384f10e4a3b82429c6fd0b9a214a288c31f0e824cd45b0831f16322e34288809d073213545914b8d8e3617341cc8b8d16471d043c08b2315092e361cc8165104e0cbc1b192a096332aa418f451196321442303c5eb0c0d2d86726831e95db345419749198f0e2b8a18fc31f03562bb448c4b3187c64b92576c6fd0b9a0c044298c77138e32dc5428ae503ea20544f0c3e318c9246618f81ab1ca1214e180830f0e2202742d5839902ca30b42cd85c908fa006492e46758026046c83b431f863e054c99a89e1063e214c0a9809d12320e6433a4a178d3e1dc233ac6751509278618f894182a606f248cc5c71231214e18f81531b15205640a84ae86970d9c73c431f942e0c7c1cc81bd06962a1499a867593c231921a5d335073205945b58511069606f2288c399013a16ac0b28d0d002e0e3496982d1003e43945b0867486970e640b2838d25a60b44686801f002e209c872871b065e0d2c73a84ed073202742d58165220603ec12d851310aa1ef45d7845716c224c21b2c3df1bc10c7e1b2815102ca14446e58c8f18e60c7c64184f10b7616144338853095e0f8c631431f9a3a2cc45d184af03ea215442c87b50fb2183c3778103063d14461b28165013a0e642d5875d110a1a7c6e58aed0a2231a44f08c588a2317ac1b28151073213cc28885bb128227842c288671e2e2ee496f8b4692833c5c279894116911446279836502a202741cc8511164727846334aed98f617ac5768c6b1e2e13bc3948c5b177e2c8c5a64aed9a122c5c6948b8d07c613bc0fa8aec8a232c0c68092eb2522219c3fb8e4707be136c6674365813a0e642d588271a1a4a842888365065d285e50b8d8a96331a5404e839902ca2c6400f8d0c97bf1ca43958bde9b17) (q (ReplayFast.packedGroup 6 0x28ac1e449bd928a1c5c3498d9326c2243c0108359137a1b9426786d326363a1a4dec7170d2600443d28d9326c2243c5b489bd0ec600841ac8945162e0bcc17580a90bb64b849c14a138f0239124ded28f16c2092c1d5494582ba0082494cbf3169d1e9630e86190bea10120aecb2301833fc448f4069928a24a2008c69300420d645cb8717002208448578053009a015c30c825504b21c1c164823b1b264d849bf40218d262e5c010815d03b203045bd85f107de364c27081591dc201a403593790361056674289aa818300840ec85af02ba1a4c5cb8d930dca133c06086170e1a17d42f985270da6042405e8a128183364c0ae8693099e1b9401081d9172e0fbc0ac86d3017a0304770415980420fbc0ec8d9302ba1a4c26786e526ee2e5c2f992eb02b24caa0ecc693080242ba0aec0210b5e1a4c0ae8b7b259217c41f7840103fe08f40ec8e9f0e06148c08492cb0dc2439a0ecc6e1063d05769bb81d926ba05743d285f703fe08b418481ea8f4b1a4c9bb82eb02ba176c01085af1b2610041f781d90e2e1e94084851d25963d2c9ac89bd0326062c2f2859b0bae2bee39e854e937b00245b047a58d264ddc175815d1b261e94010497f996617bc65c47a59efa1c0c38687110c3208f412490dc8bb7187430b823d04924dd215dc70f0e020d420aec0210b5e1a4c0ae86170e1a14820aec7a5042200840ff83ef0576057408485db137a26ac01745db8f024d8a0aec2bb00420fbc3d2824b04920d2434987171b262d84179821101524ddc0ff81d926ba0bac75a8f7d1b6e13fc5b492cb0da605742ed89bd038a27ec2b289be8bb74b1459781c51f46265c32c897e82bb05bc2ed815c85771e9401083ef049609241798211015208f40ff937703b24d748a1810925963d2c9ac82ba8f4b0bac17980210d26187430c84010bee08ec1b5807704a9076601093770d2617cc30b861907de10040ff8d4b02b34b144998ee080434ddc349890f00422dec30b870f0e0205640ec87a50dca133c369931b27e91e969bb890f0d2600845bd815926a507666c986e51e86133c36982d703630dac58c41598d26008430b87010e1e18749bb82eb047a092486e86930042185c2fa8b7b02b2283c963822882b31a4c01086170e0e1c5c9bb890f16fe42bc5bd861d0bea364c5b082f30152092411e824b04fa056408d930316d2283c15d4159876a05cc7e18187245a400491c9207212a48a4877916b019600cc222807106de03b40d8815926961e92010d2e11a5e364c349937703b2222c954885725c236040108afb0bc2369c1144afb8b5605bc2f28aeb0b8e08a673b8afa804300840ec9377121e364c34984cf0dca222c36982310b7a094c0f683d9224507666c986930042133c3729377121e08a49708d810e2e16f41da836b0002095c12c81d905ae184c18886d326fb18f4389536589e2145a73bc78126ca06f2010c0211b264b849bb82f326fa39dc9c08763270734bc9bf402180220084202537f85d61a4c38b815d076e4e0c30c870f0e0228d4009937ea70708f4124834ca6f705bc042937aa247271c0de810322454e062d586930e2e1dc43838dc300114df61798e7705d6364c970937d0422101401380211a5e05749bfc4cf038905762d585e502ba05ba9bec2eb0d261c5c96486190e0e1c3c38085f7146a08ec026836b04a94dee26780c6a46708c4369490f8d2617cc6e1890e91171a4c96485f1046a4de4108888a857748e49179207212a400491991df094e10fc31580cb057610629bcc73b0c914dde38b869326014dd6387870121b94dce35e86c504fd275e1cf86930b62275a6b1c0b9039d34be02b811a9a3334646978d62a6df1c1c3b8536da85a00029b5c02f02c24362930c50307ad3dbe39e926097473dbc5d15369855a0abc174827ea6cb314c2ab8c86a6c715ec62a43c980ae062c20283c90b3537b62e38deca247271c23181bc9f87434c7e191231f310cf69a4833ca6c31d741cc8b60a663104c6ae48c18fb223043a6531387de13f429352058d7a1a0a5fcc73917f146ee9b085f50c31424e340935e921f4c4c4875089810a021c969505f8d261862684c0b520bd28ae0449330845328ac114918d0d26360468484b326b141f683e920521260a1c8dd507da0fa0a0c1449088a0fb41f414291b8a6c30e7430c861d0e1e0864202535f8c960c7c2184c1d82c630729aec2c704f53c9e2808f26a1cf0c7c873535b807616629acc22908f94d5e16382cd0d054d562f9869325921af472d8682a6a746f47a186e4a69f016430b53478d263b329a2c1db04f9352e9898d4b2655450e80090ef024e450a6acc3010661352e35f84b311e11f6e3ed813f02523ec24bdcd4b12f6356299dd40903454cc61e3802ea65f12cc23d529ba64e3e8686b929b1f414cae114847aa64f4c8c7d8813922394c8e09281271f954c86168827e94df29bc000531f87a611ea98ec4d51b8d4c6e16c86d2a46f130421551b1a36248dc8124c3f987e2cda989c5f30d2623c430f81db25d54c4617f8f26a61f4b2c27253038b4a4c0a984c50501f14c0e284816326064c1e8c6859aa6071694684859708fa058c96553018eba0e6473852fd8e76316c38952f59826097465c509b8af2426a61fcda104ba30fa978c73d17f14bb630c870f065d4bae30f86c104ed4b9630c870f0bea) (ReplayFast.packedGroup 6 0x74c1124b658dde0c6a0bdc17b0256399a592cac90c152c2624e8b24951f11347a84a238bd20dea47fc8ff18ed27263b286e48ad34fc437a86fb245a031a16dc71b0e2a1c644e487170ad207d469a8a231af105ee9f682db0e8a2d949f887170e2a1c643b28eed172610ec223844116ee133c27084d508063d146e280771ea60064507817b27d62a3c063417b9c0203ec3b48b0902f52abe38b871910952a3e17586e482f7135477693f10ece1c543b285e51d2a171c5d8817b256a0bac5478f490dca1b045574b938e2a314a5b2cb650ae615ec38b87191992196c6654b658e2e1c5438c8b651a6a350432e8ccc96cb040c38a871b0ae22d9216dd3ed0e2e1c5438d82db0caa2e4c5d28b9917392e9638b87150e3234ca5c9c2db0caa1c5438c84db18ee1c5438d856d02062e4a32ac5730e2e1c6432a84db174a1944696c5791a552e962bc8d2c9733040c5cc864f17494fd638a8d929a7303ec3b387690e321c6c83b88e49a6734d46a0864f1a750b6e37a86fb05b5195638b87191a66195432d8d309a671c5c38c8d330ca234e29f9c4b70a913bb607d87670ed21c5438c871b20ee3bb44f353f18dea1bec035854ea7df2a1c0828b58a7db1c543a28c86973b1c5438d810317394fae3628b7ea7d31b1437248e388ba238a9f3c719073e29b29f2c26b0721222600b8888a7c7013c05653e184161a6c30c4d1f8b5a347a04dc09b005d24c62398930a7bf0dac12853d98a024c7a9eacadf195a09746054aad80be01840328fac95472ab43c28aa295f713e457d53d38e321d6c2d08770a7a31dac3b782aaa60716bc98140a9808e02a29e6ca6f078e00029e3c4f918514f1675a85a72787015c29053c1874e0bf41b953bf898a1e3a86ec5f921b94ee634c861ca76f03c407a8596a76716bc293497986c625e2585c6bd16150cee19d93b2a76b021c1698b7ea7670b0411348358c560b0441a53af8e7247249b1802ea75b32cc60583a71789032e0658070a7570b4c13f53a9896a10ba93ec23504a149ae2d68528a3ef0f7c30551f58de214fa8f7c0e70bc9435686791f524d218b493e50cfa19e47bc31391f6a19f18ac314926a955f2abc22e8a9ea18b43148204943928640d2453c6cf114e1b42864d043219605dc86b50c5a1aa05dc8644943a18a05dc86748039452248c0fa89428f1f0b6436741c383861e3c401436586ca4ea4098812f20014ea61b28fa902923ec21b2c147028a0d927d3cfa7028e04b489e4fa79f4e04c47fc53a7805204529d2c027080d03de1c380f6a74340642c09014a73f169c2f2539d8afa05aa9cdc3cb080d4e5e9cb843d08763ef29cbcfbb087e45e220cc62b08314e5622689c2a72712cc78a5391802a4e4289bc2fd06e904ee09d81bb21a644dc7e140b383aa0a0c05942b38d2a1a3c15953918056101a9c6c02d00560c44151538b873e1a446f2411b8092046a9c4c0df039d12ee25d83cd0119198e3148f5b0fce1e9c3315387994206fc5445383878e463274dc68d1d354e062398b26a173040c85c537f85ae1b2a9bdd36318b639926f3c059043536f61b4820f1bce0cbc3b68dbca6ef0e5419a5375865e1db430c53638bf61094324535d822238429a9c70d0b2e166c1ea918ca65712f423d4b1b8e221c142a64afd960215b458d48538af215cc57e429590a60a52487c61725d61244487530f8bf21912981d2890a414bc635f8682a5df1dbc2914dbd9b7a4bfa976c4790b2949b6282854ea4670164515522d962612d42a4400f9072003a7aec05f28ed105e2568f5c875b038c03383ac8787129c1e1841683d309ec13b81e90941274633e89d0a32f03742598493014e006423d5193a32e464c29c9114a40f1a442f9820b0c313a6e2f986829c6b168471a4e059d363812902c5f90afd262e3c2898aa3770e641c6516b87ea4a1a8a1c70f0e020d4a891c2fb0ea143be17b8750a1cf14c48974be5872e2f925f7c57f04de22822bfc69117dd08860e9857f0441437634592049a3b028c68e46078b4a181a10cc39d04311f7634e87dc9bdb1a6c6a74d698d3235a204ac397012900f6067803c92771a3c49d4d598b3e37b260ec5a5183930ae34d8c2a930b0e546ac43d387a626120fbc0cb03ed42569b0809c9fe3015c97081169f47012403b4e778736081c1974d4b8c2e2e5c1f44d09820a4ef25f9c39b0ee12dfe073938496d31f6c8a140118e2e1a4c008839d041e4bb430c83590e0e1c3c5b08219066a04448dd85b116d24b149724b69810a020c68440119baa0042597c0830112128a591c0850112166a58bc8eb25dd28d62a792370a99233e39d92928abb49fc936843f2045026e62d92f080d3109c36188ce80431a4c1ff90ae803b0e640428087017a236c2ae40118d262e5c38b8011073e082c1778e7f0c3a186415780870e0e1c3c38085f500a6026c5b08a35261e007477040118e2e1a4c6c99361172e00440ec85db004201a477089bd9c8a1e044d549458e7608d474f40a981ae02a2034c359162e01a22edc5f507de185a008c02100222dec445815c8793357467b85571a89004638b86931b264d840108359128a2c5c4878011137a0f243728f43099e48cc58c43c98d261c5c3ad8b6126c216ac6c08b9705d60f242ed818725c228ac2cd43c98d261c5c3ad8b6126c216ac5cb82f305d602a42ed937b25c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25da00dc6db11be006c03689ab132e02f415e83b3004a08ec05f8089010e02141b482550f56081c3ff92ff0e6a3bc446185d70da643541d492550b021b3c48848df8db626ac344c3690d111eae7478950819700cc33480cb0f4e1eaa36dc01b0db626aa46cc083010e3a5a462c8c50b3923468cc812d22811ffe8b6862b22c51b6e3ff80bf017a009c009802502a63c5c468801d25f21ccc77888c304761b4c2eb86db130e26244d989970b76431a46ac4f306f51ffe05a81c70ffe01b40a093268fff004c011811511be020c04290c9026a3ac236dc0bf017a021c04287330e6a3bc436986db23e647548f4920122ce0dbc313896e8db702f405f86d30db628e450085bb13ed1b6e04480870752433c36d9133026a47f236dc0850c4e19b48b2858114091b3e4b5825d14090ea61d486290c4e47421d4d2170c56475a0b7c62b2039006e4a9801b02de0ea44d5416f803605bc36787ff27c2093c36d47ff8496093c05e80b505ea1a4c30c86db8e024bfc4d5416f91a205ba0bcc1790db63e1c1418f8a8db70a141438fd482df26ac00d816f07521b3e4cb80bd0036332c05f86d3004a08ec91688f30db50ea666580bf017a35b41d486930d9d1b6e31587fe875317c43998649259208fc97f416f93560ea40b789608753021c0428393071e1c14387876d25fe093430c416f999626744a8816f11fa09741d48693134a3a3c04386db24050ea6665899d11fa09741d4824d1b810ea64ce80bf017a021c97f89b30e660e9c1d4899682df020c0438ec68037006c4a9816f1355234605e83b888cf1c14808416f9b961d5c00980b500ee119c01188d102de046c97c85af0e06114c290416f802602d403b8083010a05bc26d938891a3021c1278083049a0a941238467002602d403b815308661b5401181c7022a234447292f90e06114c29248d18026008c08a894311b223a446a88d111ce07d409090bc9287020c0428e91128643143158f0f0cce1e9c3f34957850640e2492d0330c1240fa461c089010a1c0c470892488cf02fc044808525f21c0c39a846711861754470c59f0b35119e97c80bd004a1ccc11d8ef10d920214043870507720e4c38180b50112020c00984670eae093c1268369054a01dc47084d112ae43544ac895b08ba27f43278a0892b728843278a3c92af02f4012823b0112021c500896f12ae27345178ea7122d238600980b500ee0224381808508ce3bc439986c90106008c47093891032046c0b788e5132e256c516864f1495256e4d28083010a05bc32786a91bbe23a2470c6c911c1254e78b89aa91c323844a989599396193c4e949538112254c5258a15147a436c50449538c9e1e0c51648e194621e0c51c43a98da61ab4909401b803623844a9801b12b2194c3278f170752293a4accf171451254e78b8a328037238400d88f30ffe18ac4cb47ff817a009411d80bf010e02147ed8fb712a61b4c4aa870f07723f7c1c987fe92a702f4012823b1fd2189c97c8a3291e71c0438280bd004a08ec043808507720e4c479895512a625624aac0bf017a02240438ed292a728bc52089730c560e9c7ef48f3817a009411d80bf010e19ac36988f312a62554315895714720e9c4b749559fb619b47f449539fda19b480648f3817a009411d8089200e3ebc7f190cf0682255a470c4611355230e05f81530bad0ea652289bf09b61e1450c4391810e02141cb838e857b021c04283951b5d05e67c48fd305123faa00dc179057a02f41c8876d00360edc00d8085010e4b4c1838c74803702147dc80871fde006c0138013200a43641b78976872305e415e88c3147e021c7f78089202a19b480e8a29017e02f41d488c509aa136c4ea9373137e0f7c80742bd8e664bfc399836906ce238431080851f72021c7f780bd002600947f0864903ae3c3c38787df274623cc7eb821b05020e4415e92e691e7021c7f781d7010a3ee40418f8d017a0a1c70c82bd06da4b9a470c3671f5a021c7f78083048608fc7fa82a51fae0a0c479812102a624320bcc0b5004e004c4cb9375257605e44708fad12a63f240e784d51a01254e098901691c34aec470836712aa3eb4090815313e5238695d864f06ce256c7d6812102a627e20bcc0831f1a022480a8013010e0094807848712a605e43048fd706d2092410d93d1159505e60bc88e108aa26ea470c6530cae28920bcc08901063e3480a900f090e254c34a84d3165e1dbc2d185b102f2110458b4179810a3ee40418f8d137626dc470860902aa05e47eb89651f3e1a1c844495386ce054c4a989c502423eb29baca290ca6193c4df8a4509b60ea29b9c02700262754205845d1266282a1d4ca4f14520ea405f8089004e004c0428a1926e600ec2e985a31266275420589e707c6403a9b9c0851f72022480c93a10b72282c4fd850108cd4aee97f80bf017a009477887370da608ec916d01d0c523f82148c69905213d26380870526e93bb6016802b06213aa634c86169a8308d4177869704a63d4c15286e501c64dcc00b8076910b1a5c44248378b5a0fec41b8d689a6717cc015826f061e15fc4548391097e059c23d4ccb810e022445443778d3610041bb4cc984de0e5c04a8ba5855a036c0534b9d8736081c1534b9987c63a82146c28d2576183a43fc4bf10fd2e4e37c86f508463aa25bbc781191129c65388644844b) (ReplayFast.packedGroup 6 0x7de8368f8520e2116c8374091812208920eac26303ee0752131d06b182a41420fbc22504c604b48c181f72311098e7df81311fe507567e991b9028e45f2048c09103aa21041428fa722fd07567e8812d22f5024614381d501225004131422596ea02443d887ad16561fa411288411c5a098a112d125044a44a260ac12d02623e4257ec2371ed22bf41a94c0985b22fcc51383b702ca4d9c43584c50bae0e1c0428c090bf2187c26b873d263e3cc42a74c0985b22fcc51383b702ca4d9c262808517621e3a513ca2703452fce2d285ab26cd236e16c84c51156389c04288da94ef03fc0818a76973b287430192f3002e04520d5c2fb035524ee2f987970d320cec49d8051052e21221f9c3f327712df632891d296eb022c4e69125051244d25b4ca6b08512d7600b8029022d2c7605c81c6852300a4016910105221022589c10d020e276a57ec32b1c51118e082846295b30e9c62a40b381aa0dbc059445b8872116a565c05500a2069222dc45b07852b1e07a8e1e8ce319c47498372952711a498d838a95230364536c04f014d298607f835b029a4a5c75f4a5f94d610b252dc7891a21293e30f82ad097e3d02332cd191afd19863328661149e197c32c8d82949f19846c686050cc22b62525c69104de0e5c1564a458d2a4a52510c10d1441290634b820916b928f627c84fd128919fe3458b0b21ba4ad433f4a398eb23772519cd4b172e306c1f490ae94631af490248b38d8222ca517c3e30c1528b61fe86849453108c11a864a8bf717ec94e4a258736081c4bc4a218426190250ec02b0032045250aca150202040c52f4a15952603fc5be49ef93de2a4407f8b7493df04040818a5a86270c4c4f785730af234824f7c3131aa20c4c2b68d2492bb35242dc8d6092af03c40b546d796d21b5c4ab90bf02823ea24abc13502563e62492c71724e918c683d85ef0c6120fe34b869d09cd20e634588f12736128241ac0e9256d0d961b289ee906313e468f482d87360c140838daa90571c6c5f947f187e249aa3f3c7010e0630923f1c39d18291f7e12e93c08fb70bbc37247a78d2209bc30f479788e625c23a9c21302260cd23a5c3990eba1c6453646d78fb604dc0a58e8a84430d0411046b7859a2572332cce5105a33a467a46638d921b4425f861e8c830c049bb4639878a10a22c5d2c7105510762c5816a867717cc2e741f981d20cea07cc70d01f1000e816800303f1057e0af84a92681106e31c86410e250cfe31b937c86770b349c24003800640c4098904285871b84274400d868218ac21f8539106a003420e422783ce09fa0fcce3b1f05074e2d38526815f130c0464003a05a000c12387972075000e8218003206a411c00d80df00ce16f481f8441097202bc82083bf03a640dc71382d3207a2c4c822902d095a0d0441a41d3a06a411c05790410c5616f481f844101be3c3c3f38839083614c41aa9044815f114481690350006074c81b81d7208e16f406f8e5700ee40cc492801900623d1c3108f0f0fbe04dc3a9903b03f2093c4ab40038b7a411c81a90490c520b0c81f833f20861104113824b049a40e481d874b0cce223c9a687e306761fc4057903d000619ac35b433fa07e411c81a86290dae40e4127824b207640cc4928f5b0fce1e9c82184410e961992113d033124a198a0e9c4c301be019c0438920815f02bc11387f103a640cc126903b067e40b23cbc13720851ae603380e1018d12c60d682b70fc90de61518e1c85c712449c940078d2a1b92001c6d70c52006c15a81d1000e000c0eb903705a209e413f8281070e0b8c8178801115e01c47c186b9208a12c40d983788d730b441d646b78dae18a415a86b70f2e075c81b82d10d7220fc11347978dae18a415a87f1165652e235cc7e70f4e1e043334379856a018c41893d71ed64c940e881d70f2e40cc14090370d720de470786a70cd60e0c68641238246070e0d681c294130bcc0718258940b0cbc9868055022d28065a3836118c927f62b98d2c93f31a5c1778b9c93ef2f0c1d38c0893e72b0456383a715cd27be4f78fcb233604cc88e49efa2b604d40a5911693bf439465f49dd97820e9c60349d3826a05040a390ba8b1b16343c08789163927364e682870506414a4e6d04d050a449a4e5d3ef18ed214e4298afc938b316c66d49bf89b6364a4ddc059081526de02b811c93670ea41564997932e18a43158f62932f3b9c3138ed69313014c55749878d7a4c3a4bec103020229824b9c5d300da031a4b7c2430dc925ae0718fa292c307d457340b7a5f2258477880b70e022ec44b2c68b26ae1b0437249618e6a25b209dd0d31f8604ec7cb81291f49256e62a8785189125666e18402816f25f455d80b692a713543ff495189f22dca4a1c111073a16bc83b46db8026009410d83a90db524460448087114923f647e85590ad627ba47ec9dd0abe277a479cccb11d302fc05e86d28a2713bc2ac851291971a6446548e789e2040428948e584ba02240418087010a023c843905b08ba05544b941b7836e432246fc20f221923661fa8de91bf1232e2d683fb165d230e1fa89fe8fff1e2450e47ab8106021c46543a9802600941d446db873e236200dce8500351b3e3c389a48767020c043884487530bbc10d406d8eb602fc044808526b5006e00d80bf004e20a44d5401b92a61b6c15e801b1b96)) (q (ReplayFast.packedGroup 6 0x1e560f382a48f1b20741f092588ddb316c0178601127118d600993a48b834a7c2504587897e11ea2c2c20b05de441c3728c2b1fb212ae584884087833e6c09a90c0854304c47ca42998532185a110c1531ca106ee4be8a9501fe2e020bec023022905260158019023903e638780f880c305f41508763073605240a98ddf0f1e01844d589a709560572030c17d0e9201820bec763072e05241e082a10c6a1dbc1cf8da302a63ad407d8ddf0f1e1db4140831d100a206c110817d150e324c4d585c082fb0c7440687bf100a206c4318781151232540be815503762f842f2825b0b664a7c2c385850c3e1bb465c866d11c6394431dc4d518cd18d617b82f905f624e45d545c1997e269c0aa933721ca12ae49c829d18b50a8615084ab0291151e91b92c6854305240a98e5102b21c048b784f9054112ae6ef92a9258d0f061cd8153138d0a862a692c70b9618d452b429d878a2bea0a4c1491b5d0a6660d82170c3905260308da3073e0e6c1cb82810b660524635857302a6324a0a4c9411b860a640a4857302a64ae20a4c4f102aa1614433886d10121f440a9878113962d640a4817c853313c44be8c1316b615cc0aa8cbf0b0a39e451b886681db02f462d80ec84434ae40dbc781182506be5e687811795019e0338a66835301f42c084a90b8105d60fd8209005d019e0338a88824b4b844db40ed8e7a4ce44e24067874e298a030cda3073e0e6c033878f1d6a377c08a80f100c2443c2de80b31f7604b48ae4061873e0a041cd8da31b96019c75a915100c202ce9538ab680c33ad43c7811501e6008c6ef84f90ede1da43b185e5253e16f458480b30a8e4aa46f085f116e6121426b82b101da44748d68fcb20e601840d7863b1de903b60bb80dd982a4152059cddf161213e46c191530e7a05741b58e8280cf0e5c6d1839f26520e6c08c8dcb0a56019c1da9317076e0b2c19c81c705620b640db919701662d04092815513dd02ce86b90cb218643ac885910500fa06a407780d509561e32033cdaf0b96372c1cb8da3073e4ca41cd81190eda4a9c0db8083232e0a64150829d1612037403380c701660b5c2ce80ed219643d488591050f2a43a2076c12502ea467c8c7836f168102ce05980ed024b4574092910e81db01f40ba80ed223a467c8d691812346461c03083c100820882059d0d7219643d486f90e9016643aa033c11900ce234c7d04b4181fe04045a04ddf89f237e231dc7690ec6129c25591a7236618ec9544ddd886601c26e5c39f1b87054c7724daf873e1dbc6d5d1ef038e17926d1cd9d0b8e2aac0a985010a9a154439c8dd91b43136c728494d929a3ad26cec1531b252d664e593bd16b1295e3b68d9c8a9714042a5436194ae0d845434d9d85e21b926cbc76f0eda173c11293528a97152c2ca4d8d848e0d5a6c1c7350a9d152e280854a93ef27dc655494d9ab2171c4a64d7f8e0a1bf43858711044d35b60b4859a97f72f7c3988bfa9ac313cc2dd92f69a9734646b949518e3225426a4c9432165007e302801e88cb129c2324a5f8df2297a161c0e9058517ee39c85fa8ea70e6c3a946b781d21ada696c5ad1f3934863ac938a9a231ce49b149d1897e274220bc531082d0076013801c97471d045d14c198b423062548c191152125a6346896896171a2c585478f89f24f1212fc7590dfe1c1c364864909861d6c96c878f0001030e07380c304be006c99e93491e352c2606e8b089a03169c2944cf5a5c237f21e9c73d07a533a61ce92e499cb0e649b54cdf8d164baa66cc69726d133463b1933a998f04ac991401d80260072662c71b262131d63ad8f2697471c7c5d1491f86c2247a612c69b1cfd0f3e1e283cf0a4d305e6688cdf0b723362490c4a10c3e130c4904893889a224a604c05526152fce228896a892b015401781151c52086c1f79302883b014c1e38495080d0636078818d08391e762c8879c8cfb0b4c33e8bd894bf1c04387870714bd2dd6087810913b52dce1e292d496cb1a5c9f34885873e22125afc2fd1d592cae2118afd8e7213e42a44af58d3a305a55bc4f9255637e2445c88b16f5298638c8dfa944f100c931406b81aa01aa50dd1ef09cd27361968118875b0eb420f838a8d4b1a946cb86ad1b391a9635286a91b291a8e6cd8da30d463682468c8d11ff90b0e25c82c291b71ce42a7486b98f204145444841855e0a941cb93aa904b15cc69347e98c3e12843d8c2d30da11b7e66286df198e159469047ad8b5a14822c5cb75139a41422a2c2e31555146e2f88b7289bb04841a3445b824229821d6c2d504750db638a87030e12146c50d92fe867717a451742b389f235c42908057080e0f142a742638d1e2bd2112c68d067507de17e88ac83ab07d443d880703872d9430640c98f2e1c349c0409184462292035c1c305c900c65f982d9076e0e645138165098a175c01893f1012201ac2c54091898a22c451c931a80630b645f98a27076e05949b3808500622ec4458403191b621ac26282d917e6289c1db81650bae1cf43ae830718121d9404887130a8a00c2048c6dd156d00c65f982d9144e021443583b70eba05940b083870732069c26285d726ce236c60483070eca2d7c159932b01921cf4295836d02e613e41d680e909ba13846fe93bf0cd62bf4017803100aa08d4310833906a63c5c0ea809103ee305482789cd1049) (q (ReplayFast.packedGroup 6 0x2526c3c3e71dc1357e2cf877099db1e0467686591b0d2d065a08d5e897b38d425e904283d307a42ce504389f616846b680f10b35410636184270c850eae38c87130ec2148a19ec3ab067940fe26684df018d34ae9608d2aa07b1db4372503b809e0aba81cc3b1018d40de03082ac88b340c422c4fef82263fba81ac5af0e1a2dd4291503389c2031a818d3c30a4540be3b586e4a05b1e3c2038ddea03b016487e5015a02240363c0900ca0233934807c4db1cc120962b38824a01b315432f8caa9fdb13ec7f65007a79229ba376c7590dd93fbe085802e846f08dc9bc4fed8e321d6c5b788769fd7042461b4fe3846a44427efc22d03fa09525f7c39717dd3f6e3b585209faf140c7c34fd59fa2314a33fc7390cfd3a36746874c9fa711e42504cd3982e16dc2dd8cd29fa31e0462a4a95952a15427e1c2e3183120ae2d4882a95b32edc56c8bfc9f774524804812d233d3b4e0f3827c9d8f0be45be458b96ca1c642d783991d8d116e0df856108b505e62c5813502f1084e27c8f8684030e6c2938ed309fe13f41098201005d3ee617382ed018d3ede9c883789f5f02e40e64fa98176071a3f6c73106b61fb27d0caeb03493e7e812813322a93c760888a2e9b5f16bc08887e31b5e3df402c8f1c9f3b4e342034f9b9f4e465249dc39f12753e6633092389f2b095455382509f130954128804d154f038403b4a3d8e1a28f2469c70d0e22234a06dcb5d066902ae06d80aa9317262c5534c37931630da4c0c98b13012e564c58b948a13262c284409b9316026a6bdc98b1af51bb64c586ec9813262c6044175931605d214cc98b053103b64c580ec9243262c4904b7593162dd224ac98b09291aae4c586aa8123262c048429193160a42563c98b158d276e4c589da9f0f262c8fc4b1393162c4a7c2c98b26f522ce4c588b286f3262c1bc4f83931648ca0fcc98b03f121864c588609edf262c97e4c1b9316306a613c98b184d3dae4c593029ec7262c9d74f5b93164ed27a0c98b21f12dfe4c58b7e9467262c5194ce593163392674c98b19d128ae4c58a2a9dc3262c7704f3193164b6a26bc98b09ad2cd64c58b3498b7262c62d4d1593163452793c98b20fd11664c5845899cf262c67349f1931627c21f4c98b07d13c6e4c594309e1f262ca1442f193160bc20e2c98b03892ec64c58bb09157262c45544839316120a102c98b0409031e4c580c69dbf262c946402f931600ba721c98b251137ee38d8dfa987316ac1cc89b51472007a61ace430a2d20ae34e882a95e713bc39685e91dbd2b860f68d6e8a232b84288497395e61e2462448e782aa239c61c913692771a7405182ac84e711746e7419f8e2e09cc381819e84e7262c61a84730b461a2c26a84d912e622cc139859c9163262c9c08c3508e61a2c1c3859d09b222aa450c26f11421e9a1ffc0ad1df6013c293437d86fa0e1c9c0437d8d1e11cc3cb859d0bf222c207bcc3512621c3407b419f93161a341ff8ccb0be6067c1be893a87ff0e647bd40f78b4611cc3cb80f70b310df63cb83ff04ea0df45ca4ceb999a2cc46754c2d93161424976802e94431c4c111c98b0445240e510890295db262c576419f8b46067a52bc3e31885271652b89c49207262c4818c2d04d61422784c183038d21c65488191022a21c408c4ef59316043496f4ee79f6a05148904ed7826604bc7e74ed39cfe0cd23f1c1110fc61c442914ec794720272758c6910d053a9e2b9810113dd1fb609082f90fd93a5e3fb87ca9d271c5c34687709d231c447be4e8f9f82445409a91949d1705e483e81350b153a0e2be847a9cff1c442934e3b841e3f62006c4ad001938b692b91ed0c56491a714c1111b5d389e1cf82a697572eac8a54e1f87b2353270ec39f0146386634e82ae9c1f04441ce93b30e220cc24d7c0fb0a25269e34b882a9317262c3c089ae9317269c3ab898b135d37f629c915693432eac8a4498b8f0626841ac898b09b64b126fdc3951489372e13a92d29b87015c9044973899213644b94daf8b5e14a26d1c1010a25360e92b924b0cda48426bdc7170eba3c246134aa78e32378428e8c08953b2a7454c85bb154d2e2616782a696b32e0c5ac8b889a9f4c640004d1398a21e1c6294cfd80f602048304ce18d9e26aa66ac2bd076d33061cb838a98d701fc03d8081210d30de9448526982b0e9c607409b9ede026a5f0c5350a66487a5d5cbab0a7214cc9204baba48614d492643e58d2e1b92021c50f00860f925cac75b0e2614262848507005d2e163d384bf0afd04a65c28ffd02523e6a5c2c127026643b25c0d0c1228204fc7d54845872e09bc4224981810e26025b4ccc119fa0f8468949b981a626e45884b59972a16ec5c24b41986e35ea599c5b70b6a335a43ec71910f92ca602e8c188a8f151c95f4ac996522ccc3278b20952b376439c854c89d303a42744a578a56426c2b08ce08d4b07d45be46a38d4a1a8a14cc69b053230ac1f44a3784de3a6a517c3631c2127be1f18a5d145d271684d8cd50aee35424dbc5310a66451a4bec7050e1e1912255c76d0955250647185e91591238e32985e923ed234e5b4864c918313fc08a47c18ca622043e0844889570bbc1058fd90dca0e7c3b6820b1a9e30ac255406182a601846c947d189f21f42436c8c127791f462908afb0fa24f1a01ec03d26e24e623e8c3c5246d) (ReplayFast.packedGroup 6 0x2b7c54093d5011e42323e3cad718b229e43e38c0291972b446208a7317fa1f1e047825d21191e6e4b98c7d25023262357c4630b871d042a0c36b2471087e3a08ab10f0e1d3445b880700c639443498789043e4ab42d388b7100e1d041b5854116ae35a46574541a20e4a1c0f68a5f127a48c45a28b5308262d2a10fc78b12e631f464c92870826297c93740638f121d041fa861b0f161a4c86c92ad03da24f45a740459bd2118c88e8ab10e9a232c3e38fd117ea118c88e8ab10e9a22d442d8811117a1eec45b889910f61e043c387891d663a8458a83db008a018c7358cae80c72ed42f58063190a267c3578413043e18ca031cbb50bd6018c26a8c5880c71abc209863300c6087e10f812121ea14fc2a084f709e606e43cd85c28f8f22d442d88b710f61e243a089730f8e31f464c8ea1162a048420983d918ba14fc27687ac91972ac43a688cb1a57136c72648cb916e201c43d87890e821e2c3e38c7d193217ac750812109a60f6462e88cb14220d6c5018d2b15b6023c3cc9056919716bc71488cb169d35a62f788ca8c370fd486f861b049a48e2695c4d31a551abe2f786af082a18ba465c8b7100e22d4715837a906f35a4465907f106d39ae26a8c608ee71a5c10382ef07360abc38c85a714c2317c1da87730001325e7358c969dd31c447984ec38be241825fdc3631fbd240e77489028e471c8c5fd494d8b3e2532148c025052108164a1820486b70d6c76148a1872e22821aac0e706a933463b08cd09d5317d47544cfd80fa33f2696c4fd1a590b7e3b1875f055e0b7c156490f8d26243a7bac0651ee9293e5278682984f1cf47c24a058eba309a1e9c02b07a50ace39a82b28c631ab431844b185fe281220cc43f08310a4600b829081ab0354258412381aa048a664c691199115a60738568a19b435c6584f41a19a3d0248cd0b918e517b63c38ca703aa24621edc3db0bda182a892c7812029447631d91178e820dac48f8463247144561cb8b66918f015c46350ef8ae615ec62146f78bd61bda64dc78919351bde27790ef0ded444634b8a60a21f045c0788b6aa21749148058439247d12f615782ad05ce09fa08fd04308fa047c25e463b8c761d04107910d1ca118ee882863aa1d71c4427f84fd1a2a0cca86ad0eb1bf13c467888fd08c7718ec7268e6109b613547e884631e231d043c081bd17ea37a4633856f0e4a0d7c2884d278e3613e475a878f02163e1a31dce611c9a349c31d4c3186be30c231dd06308c61d0426d8fd10af61e045fa93351bd217ac1af874d116e21ec8fb863a9a4f1ce427c90d50a9e109426a902c99af0e747884cd5817a33522accd2719ae1564667510585fe1cec1b192929a4f158c2b78d26a1fb10948674f3186063fbc5168f30a1f30e9c5af50f5824247d475650ed89fa2bb2875c3f707ce3fbc7218f7c975b16bc5d6416382c635621f4c70f06060c141f4927a9ed33da472150e587ea37b286fc2a909fa37e286dc01b0e0647247214f6984d63da27fed141026a3ff2231c74108c639422c5c75d0b1543661fa910687cb0bbc1f2508f8f3a2daa7b1c6512759351e2118f629683351c5a04def936a364a520c39f013e2902695c2ef0d2e0e6c4fc841f040e37ba5c4cb8904a52da68478d2a95631c845b4495d92ba16dc55850d7978a0d745a950d58e72108c8a950d3979a32245af8c12a1974bd45734ef5a19608340fe8ef49ed308bc7b450cf8a06153a865c39d14d20cdc0868f309deb0e7477a8f310661298e1af8a62a18f0ee41c5c301072a117c5ec838a81b70c0c06d4463a01e118a820c4db0f8d37a63c08bcc97bb0e6c34b89f9040e0bbc20f87478e8e0aba5b4c7230e4a2f723a2c08f0e891a6634c8de88b0b1a5c2c2426784ce0a9a584cb09055d1f8e1ee8b6888c73f4423186591ca5036606c82aa840b16bc08893130fc6148c27f8204a01b410c6db446388c63f4243ec69d10f9118e2318e4ca00b0fbc1818fee9a0710ec80242138e32084a3a3cf5304a5118e23190c71cc21a4c5bd888b221a1d1c86586c30d8a340a3a3cb7b08021a4c2ed910d003617c439c84f91d6a41044c58d7b076a4f323a2c1010005118e7268741037a403446f87450e824034008910d03da2dec1ec8747138e118c77250cb8dca08f49ca864a979f1e145e750c9817208cc58c50c78cbe2fd2862c6c3084e192a861c3ef1dc1430601582a89bdf37bc1294c2589563092754c3ed1d5142fe6f081169edb17c47b683c51d3d42f62828a34a177390c29050b39bf2186c27e84ff1fb542be10789789117222c7264fdb842207fc017461b8c3618743868fdaa0ff17d42fb8fee9117398426d888aa09f0e745b0501596f2291a445d0151cc2222c26786930bb6076400d8b971c86413c38b801b0be2401c7b7488b9cc24054445904ea0fb0bcc459488b8e762dec2f8823511160fb483e8e9e867b0cf4000507d8be208e439e90411a07006c819456b8ad615646815077a16a45dc0bb91ae84731cec36282390c8928d639e8a34a0db463402e426784ce0aaa835c73d09f20eaa6f4c3fb1bd2347a827c781209d41862fa8546a0a3136426480c6a09f32cc32c8c54839b02ec0e64ced8cbe33b2826c2ef136a1a5c1cf87590eb629fc94750498eba30e2823c5670ae6348a6fdc75d1bf53c1e9798f06a08b1aac129409585de)))) (q (q (ReplayFast.packedGroup 6 0x2e963c08c52939f2e94153447588ea273c69a4ce397ea32a266fc0451951327e7728ae51803023c6324bf189b632b22a5c5c70a952c6e3c18ca69507300463c42c984b20b2412a4919a47a24649074a6388ea43ec7238d9492332a0c23a8919139f0f741f08d1688eb0f7c1f08cfe826f34b42d08a631ada11d44e74133826604dc7fe4aed8d12364a50dc1bf193d02ce0598bc70eae368249dce4321a9231e38689551c8522564fb8f6313bd02ce05980e318811b5e3ab8e5081671d5c0598301130a117c106910f0166117c0fe83011cee2f1c38d85a71ca228e486382eb028b095c86483ac816702cc05a81c706c902ce36b80b3076a290c44a8dbd041e0cbc46391070e221c148b48225028a0114364854f13be1a8c1149250912b02cc5218ab10eae3f540598a43076a0d947d488f514de24ec44a82dc92771c6c58d92bf0aa22bb45fc8a0e82971d6c6af40b3978e02cc748833081672f1c2d3871b0216044c66f852112762fc42038c23078e0d947d480b30bae052c3ab897b808a0ed47ea89df0266159409b897b244d04ce8a49009026648a20a5ca39143502ce61180b2826f04dc0a58faa97e340145f84cdf8e2243b249dc3eb1275308e6119042978f1d5c6c948d1817208ea0a2cbc7085904be4688cdf028a04bc7d54cdfa23204cc7e24cd3a75a194c4fb41e988563d1c6ec80c503d132b686e85f916161af48494c8f8d16337c25048399456337c41c4a638056168423c8d6c943305ac5b549fb94c62a1a4f3d40d1ac923f647e89e7143215544fd4c8384ee198a639c955013531863ac86c90572092c15f49718bfe2b7c96586d088e311c44b84c5d85fa0974356867094b731943c08a5a8cf319e49694a6794ce400c8ce812d228925764ae8d6b0b6a355a627c95d1af9199668c86651a9616d46ae4c419cae01dc0248336983f29ac2a74c179fae3bd2606cddf054640b25fec02b21792f466ef83c520592f1e91b8b1a915311c445442d585aa0eea58bc5e501d2252c577c4b709cd2a365778a8c912703a44494aef998633343a28aee93db160481048eb8dca1364264886085bb2c5c47589ed05b92f0679f87e8976b00ac2044b8b9836417a5bcc9571a19129621884a4969f4bc423d49c58e7e0a8a4d7c9af17a524f64e2909b12792cce2d684a2960f2c1c8ef813522552c1e0a58133225d05be0b78fe10c4e3fa2252ce5d0949198e331868295ff0b4c13b4adf8d06167404482229563015c204463f8c7e39720b7c62902dd2a0e69e83dd1a35299e76b8ee694af3e7c91c4a438056006408b49b3896a13a2113c0a70172089a4d7c78317a1269e6698c171666338a16ec8eb05b9267625b85e4927b15dc2b28d5092773ba4576493587f6138a48ccc1f04ba2bfa481c25d1601232e1f08edb1485231e4638336917b0fd4859485b9836316c49c45458a8a377a41bc5d70d863a22289c4fb0a260f1c2cd482d85c2276c7b747478d2e1d1a3ffce1d12760b1c113474785de08d43a345798af215cc63647c7810e020c15647b79cc2135472646f78d2e021c04186f68f3f136c00846f793660aaa375c3df14ad1abe62f861b876a00022f7c06127a5170e3ad8f7a8abf33ec2af8cf88a83158c583451389f64c1c71a444b9c9a403c7e840459cc201142bd8d2b1fa10fa64da8e5086bf104c225433586361bac3a64219837e2b6a102c10f0212306a056c75b0b3e269a022cde91cd2393410c9117008a083c88383d90c7608140568463066a1e0452384d516f23bec85b43358e4a1d040de8a1102020d7c3cf8518815b18ec102820f03b220dc05684630f02405485b4205840a2f7210cc7411ca201143499117041e417c383870f043e1ffc10c40459c9a2fd402284630e4a0d7c2888e6109aa07de3c08c66808b2aa41af804517ea118c392874d116e21ec0fb42159bbe364a0fbcea107b2377c7304045842a2f1c10a8d5b0a2607dc231863b156208541af874d116a216c45b8851008a34fc107863b171632b44ce89351b46104c5418c4f073a0fa44d7833483ef144c31d8ab1042a0d7c02285411a7e118c1af874d116e21446568c83194a17a46d184ef150607dc00f8c0c8a83144c103863b1562085402284630e9a22d442d88b710a22ac46398b8b195a320c65285e91b4613bc54181f70a7a30342d98641120603ec9828c8e8a2708540228bc716aa247c231872505f21d3448c88b685930b2411d42159bd20d7c3c08c8908c6418c3a688b710a2085402287410b8639440de84ef25c60f643cd8fd115f22fd210acde906be118c3a082150c76150210ac7811912118c831874d116a22dc4288787008a1d0410a81bd09de144c07d86af195e17bc6d181f7181e186c32086f7041e329a357c8b710a24b8c1ec86af0f371a4c95646afa53222d445b88511b4613bc0fb861b0dee410230dc39d072a299a10ac4630e820dac10a44498d26086610c8ce8843f1c6c827421582424512102c58500c708544168298808b1d0499a804506be37a2022c7870f12447455884630e821d3445e87b7008a018c5e28bbd17822f2434985db0c3610b45db844908260f6491892ad06d5018e0228463223a2ac43a688bd0f6e22dc40387890e82018c7288693172e176c216821f07b20fec3578205041e2f7477d905f0e0e1e6c530839504fa232c3e3844918c2) (q (ReplayFast.packedGroup 6 0x1146968a8c879b089c00f8301072a0af43ae83ad01b608ac53086e304a508ae20f822a875b0eb41989044867f0294113831f003e0e543ae83690d160fcc6fd8a610dca100c12486411486283c16e8fd4863f09344b5864084d733cc3568cf082db286c543401f814a1d7411383690e3605b46f7816d044e09ac38d90950dba089c0b6826b013a136c113830104d60e5432c864b02da02742d580a506d2237c022831f06561e6c68883cf0452007c654431f813a37ec32584970b560c041ca82bd0c822c4c24d831f0c8a1c0c2f28607106d0cbe2de825282db05b4113832389b60fca0b6c26b044e0c0415e875d0e360c8c197820705de1a5c0b688410c823d4c02782530c7a0cfc31b8f69217d0cbe1ca8301044e0c8c3628b6704d61d745ec827901b60fcc36e8a608647089c1f2826b044e0c041ca82bd0eba1c6c32c864b07e637ec1978a611a4e1a4c191839b8b4e37e4818885e865f0c0413583950cb2192c0528369065e0f34114832b049a1ac458e929a865f0c041ca871b0e7209ac1138659063e1c3473a83f307362aac0528369008a37ec4ab8a190c82005498e824d151a0cbc2b881bc87e702941b48d92879b0c041ca864101b6290c19884288737192c135839506024d7c1e68431211e4afa135c227014a0da44df82270bf21af4585868b014a25bc9af4227814a0da47284063841e0fcc38d839b0d36018c6f693e118560fe43868701097a089c4e7416d84d6081c3208301072a445496980b905ce05b4152818914d91e6e3208301072a0af468a816116d508ae1158b66831b06345b546d1808a32dc5e58ae50fbe3042358cbd916cd1a2660c8a188cef19dc0a381311f5519de7e281352231196611986b116cd19361f38fee8aa7376443a84a083b337649d48a0f15560762252ca5f0949152e7dc82528663031468d8a58865f4afc47a929a86471c3438188d3096a193213ec59f0a9507a62918d710e0649da0ecc02b1431050e3299282825337640f480b3805a313a052c7570dae375436b832f028602942de80b30806440410782c881671d5c0a180b30eda1b5c05281d90c6a16f444482c90e361d8c9c8832306f204a46c98eb50e7d076610781d904f9050e3ab86d7137e1b5c3cd8757066204a405286d701660e546c984d51faa154c1da86770cb248948798143247919de1da924f21ee050c915465988ea33a432c87e28aa7334c54189f707c20c92198c12901661dbc29441298dae04a4197c757137d04a63ab896b01661db436b80a5065a04a402b827d1b26135444482c8864b4eb44ef89f725062e1c2bd8c311bd109f65cb8a0900ee0b22094c6d7178e136c059832d0dae04a40248a0900ed04a6059832d073a04a45ae80a5059104a6059832d0dae02940898bc709b60cc46ef8fd5141201dc164802d085a0b72052c6d7014a136c57640a581661a2436b876d0252364c052827d06490c9e026807684fb083c13e4325a59209f626a8402814b02cc1ca839d07361b5c3448cad0252364c02289df076a1e6c7ea80a509aa09f2182c4e11cad09f602289df076a11d48799225037a04044fd40a58f360e6c1ca8cad0d120e741968a091f462d7413e8259014a135423a8d3115c904a60598689072a0e6c36b8cad008a277c1da8325060a16f4094432595da02cc344839507361b5c656804513be0ed43b78ddf1faa0c94193832f004e02d400d8d191cda395c8854325865a044c504807702650c16059839b0dae0e5465680450d120e743b1871b064a0cb402b810b0a3a28247c4830500ee08bc68c802f1456084c1f5904312f51466197852703fa0834463436d822642ea19bcc510f063152198c76d06da37e2197ce7f06650c9e8758526860b0cfc7ca4303986609745904145918e149a086c407272228ac2ff86d0820f088c33b808715bd02ce38d80b3178e16ac36b8a39020e317c86384db0602117c17580b903fa31040a24107978e1b5c26a8bc70dae136c5e380b30b561c6c36b8a39021a083c1038107268a1d5c1da804513be36bc1814107978e1b5c26d8bc70dae13545e38e79021a083c7ea80b30b561c6c36b8a39008a277c7248207268a08340f683b5080611d49058903060a0cc407d8107064e11d466f8a6311021f242b88518864f3cd438d923f0036305a182c20d040e16ac3888705060a0c9c6958aeb220504360598bc70dae16ac38d8a39008a0ed4197870b148a3b5438292ff13be043466b89b50e223b4c26d830388063f541148918821b02cc5e385ab0dae0cbc3858ed519ae1c1497f871b147201144ef8a450e220ed4695855319be06f426d832f0e221c1497f83030e1e0cdc0868cd7008a100c7ea8b3111a2343491f842500363bd2094c129170134c690591bf050e4262468c2c91f2a23446204d2d88060b72695c5ab16462aac2e38ef5079a1522283c1650b4a141c23c859a9a3703141dc4d198036022404383b5147e277c6c14d179a7a34ec3568d44984317a431787af0c19240e69e89031841320e314862723c925c604483cd1de91b463f480c5190519ee05c80bb0da119de36482230cf619dc05e89709a1b383c1eb84751dea006c91f4c4f8bfe323a17ac2cd05e9300e6018c88972b006401680890b1e2e543ac942c98072ef41d38c0292bb25746274cfb8e6a364a67ccc9f214133a632c865f1a61) (ReplayFast.packedGroup 6 0x92c22a86b7097612820a2c32503fa083409f801f015a393434587592022102c0a2832d14c2398209fc0ad003e02bc0eb888b0e8204fc4c29011045225ac52b41d785fe399209fce4d064a07f410683cf015e19ac00f888b0daa02b43a0813f04c2075c1148257163202a405c827683af07f433586d509b6103c18980a905fa075a130c24b083e092c22a8261055104fe726832503fa08341e780af003e222c05687411c224c343bd813f075a095c0718b18875b19ac36a84db207a0c4c360827784ee075a09fc24b075a08a48849025027e48e21d6ce5b04961a2c35b90c115bd02be1928e4d0d161d6400f888b015a0904057935d079a0e5453083ac84d71a2c2d0826b185a1afc2ea43cd864a02bc00f80ad11160f347264145a61a1dbc0a243cd848208340fe849708921dbc1968145080e4e441e644498d161d645308448892f136c224d35d075b072c53340af864a090400f820d03fa3934345875911160bfc05687410e3602bc15e8395130a1124639822301e24b4c35d83ac8893107c26d831314ad02be192801f041a07f4726868b0eb20bfc38d80af18e6404409492c681db1c6c17f875918e617fc07643f385fe03b425840af9c9a0c940fe820d079e090411e801f111602b43a08449261a40f4057845507e51126207841f8452295a207c2a908aa313c4b88a428817101c9c88a2b189d0fce16e8fd0815f02bc130c4bb189d075e8fd90b72432488c06781d7050a09821e7c31908160f367c18c4e875b08f437243258f6e0c921c5c96b06510dce228854e86d31a2c997859c867f1a2c3ac8cc5191e1a0c35f93d8866308c41db8cda864b007c0568d6f064a044c17f89790ede39343a08331005a08b41a987030a4226fc2034331803e02b46b783250216044c12e822312f239343b7845f118e00bc7208c8e864b007c17f80ad14d2117c6b78e4d0d162d7418f83250092095411883290d060edc15d4325803e02b46b782ff14d2045c011845f16ba0c7c726868b064a1a0c380933305750ca635b8258864b2824459431f8d020bf6353834c82030404488426b95be021c1118fd3005d097666a82bb12a908ae977930c844f042c089871b005e0a8c1b642078ae631e2076c01519b603b41db41d99d0e0e2a080c70d1645036e3c38c0e819305542c440ad86c6007a031c7410cbe036a00fc0c9015a083c113905f0e0e3f6446f801f00c62f72064c0a506d2007c11380ad041e3f6482f85e711be01144ef8ae5196232dc5e58cbf18ba3042056c0c9015a007c11383f3014a0da44ef80450eb227dc3b984db10563f5432f8f108193029400f80ad06d2277c4fb822707e601145f888950f02032463384db1faa0f7c19240c9844e13541f940ad87e6007c11380a506d207646548bcb18220bf406489f9015a1dcc26d825b192631dc7ea83730ae21e32064c3f3044e04043ac868b043e0322080c0a506d207646548ae51796007c60882fd197e1cac4d583f3076a089c1ac871b196e1b442f5825d103a207c33887fb10461ef435086ad16be0d0c2768baf1962321c10e845712fa192c39c800109aa349c2118ed318ca100c375920a819307640528369150e32a400f8c111796089c1f983590eb21a2c5f88cb10bd2081c54280c9103a20843fd87bf16be321c4a68d591b6231dc0a88c9f02020602064cc11197e2f2c65493c1226e096c0a88d590192321c6328b5f102621ec47180da840f0bf465f872b06b2055489b881d0ff6208c5af84f1190e06f453083291d6907661f9801f044e02941b48359008a1d64345821f0f0232ac6098bcd15120764056877309b6325463c90ef11cd07665e687251512304c0228bf1196619440ec881d226e05440aa8a851ab2322486985671d1907663288bcd0e4a22e43fb87fb0e9a4a0c869857307b206366ef81bc81b7136c7ea40a793ba328200fc0a506d2007c05382270e361d746f740a7803e081c3208395044e1a5c17782af009e0fcc6fd84e1014d007e18082bd044e036c00f820f0891007e06d801f06021d7405283690e36063404e81d9022238a472489c50f35076611380db031a027418084db255e063402280a506d2089c06d809d1bf61c6c3ae801f19be30e41ca8301080608a418f81d90c821e6c0f681fd104e140c60f833102a21c0438e942d24c2103c1158cb10bd230843298ccd19ba330c3c88cf28457011468b85cd0ae209aa0ecc22701b602746fd85ab003e0c041ca82bd0eba029438d832b09362c5c1d6822b04a5063606d80a5072a1d7411383690e361a2c73840db803e076406d8e3b0319036e18083951526031419884bf098a1ac4014868901b506360528369044e1a2c1ca875d031a0c8e5308d92831b089c19180a506d2076418082270d42007c3ae871b07e637ec201818d0c8207b4126877b079a2a3465482dd081e283c535871d1962194c610418d844e0e5438d83f314721a2c0a58dfb014a0da40ec801f060203ec521818d1e8e0cfc1e78ca9037a2a146588b31260a21543da928307f3194c62943cf844e0fcc00f8dfb079b3f446768f10867f154411441d9814a0da411389bf003e0c041ca82bd044e029418f81d9041e1a4c7ec8b97075907660528227063e007c1ca8301057a1d741b4871b067e0fcc6fd83cd065607f410682490ef640bc0ec83cf1d6a30dc39f8fb6879f))) (q (ReplayFast.packedGroup 6 0x2b407680f99e2e0292076c36d015a029478b80ad01da029417f833103ad03b605780ad014a289407c822901da100c1a9810727c633e2083c0f9015a029451280af01da0d4c20182291ade1dec67c40ed81f203b43ad80ad014a0bfc10790af06661db47f885cf0e02117a07cc0ed01f2308c089810b01da02b4052820f1c7642bc08f83ef092d03e60768933015a0c9405240ed815a029478b80ad014a051439e8129046203e40578a2508de03b476f8d9281f302b405280f9021a05145218107065a0fca083c0ad014a28940a2873d021a03e4094868114862d740768e51067e0da41948451258d03e608680af015a02940a2873d144a0bfc38d930d1ade1d8c0fe820f0ef603e42378ca91e0e0eb41bc8f3908160aea07cc0ad014a35bc10681fd261a1d8c3b680ed028a0bfc38d8c73137e041c99480f882533ddc05240ed828a02b473c80af03ca0434201835301da02b40528a2502524f8c5218481057503b60868129015a02940a28b5d043a0834076421d815a0294512810d025239445218b5d063e0e2c1b44129815a051473c80ad014a28946b7877b028a4c343b6810d03ca100c0578e5107ae075c0948a8d04820b720f2c0ad014a051439e810d041e0bfc19990af0ec6117a086c0ad014a051405784f9021a3c5c4d581e51bbe4a9461441e5814a13e4115864d08a62fea086c145015a079408680ad014a051451282ff015e1c6c237821d05fa394210ec4f9215e126c3b18cc4821b02b405281450e7a0bfc38d87591c76043460689390216044c2ff86011e964b2c2e98cef1b25051605680a5165a09740a280ad014a2894057821d06a2083c113440b93c206f2113c0fb044d0d46057821d028a02b40528a2504ba03ec1a88227844e0db64df8e50844f32a411381bd06da293461a4351815a029417f8350843b02bc0a280ad014a2894237825d022608740fe840b1276364a205c0af028a08741078ca9015a029451281ed044e0fe620f88790f660db66589335150a319422e907b187e2eba10ece51137e02bc05680a5144a0514237825d043a25e43b783f9045a0db21fcc25d022602b47ca4227995231941ef8c52843b02b405289790ec602bc0a28a2508de097408581131ca22e2c444876f05fe089c38e83d91f2a0874654840b07f232c2205cee519624cd45428c6508ba122c0478631166d097605680a5165a051405680a5144a35bc10780af1ca209744df83d78ef6100c1a98d9314fe0aea1a9c47519d50aee99a8a8518ca117464f909e84bb02b40528145015e28942378324828b02b40528f171ca226fc05680a51e2e02b40528a251c7609740a28e5107ae1a2c09480af014a28940fe840305fe290c65f82bb04820b745d242bb8d160d4c1a687010d4e102a0a2c0ad014a2cb4056825d07ae02bc4d58145014a25e43b68a2516ba290c18f840b05764c5c459836888172d3c6474145815a02944bc876f028a1e2a1ebc0ad014a28946b780af04ba1dec78b83d6864702b436b425d815a029417f871b0646102c085811304ba088c25f8737137e02b4052871b05fe102c089810b04ba088c25f87371ca1102e05680a51ade07f41068f17118e3df46c94323815a02943ac82ff0e360434085811304ba088c205868b1e2e12fc258832d064512fe3ac83530e2608b446344b1815a02944bc876f144a38ec205810d0226042c12e82230e0612c441c852089632224290440b89c6169c0a2410d815a02945128e3b261a35bc3b6876f03fa083428c840b0219126e10785f50bee3fbc6b744978eda365c2e7808518350c0e1818d8888df28fc4778977124627544728a0a88bf42bc3b6871b19ea4ab2224c503183d107e3078e470bd23652207c26d139d0f5e5728a8718ca1d1463b43cf9a6a15b46bc43b191120a8c30140af815e289400f4363958e1532057c0af041e007c1b182ff08be0d467a4933306a105166d592e915dd037606e9072815f02b472680af0c76029409fc73b046a261a057ce4d015a007c0578145057a0e5409f873d12160ec4828813f003e02b40a2898508be0e5417f80af104e39341eb815101f607b444583ce87af0e5439e890b07620bfc59a809c827f02bc00f82ff028a0e54056845f03fa261441380f1057a08340178e4d0e3604fc34a8dfb212a2de42d1846f0a1225b42ca413f815a007c0a280af05fe0e5422f8985104e054407d81ed111604fc9ae83cf8e823b945fa8781266a40547598e9703010f361d88b34869f4c5c1a743ad8e364c346b787631e0e34520a2ce4d173e0512192d0eb04550bf66c9873d129a377c26d8d77181a09de9e4800084af1e0450b4145815e007c056814526ba222c72687411b262fd43c09335202a136c865897f18ce2b9c62a91f707be220c24587d708ae045c145904315c10516057801f04ae28bc07d814504d71e04103414591160512130cc751cf62aaa12bc01f015e222c3a08ee517ea1e040de897f1d4e319a0a2c74117ea1e040de897f13de319a09fc0af003e222c3a090111fa22fd43c081bd266a150464441178e821e04542933508ba319a076c0ed022d032627980c8815f1edc192820d03fa39343458759003e02b405781d7027e4d744638145057a0e544c28a610216072c1358a5504ae25ac1b2425783fa3fbc2ff864d04c2095c290902f0cfa11441eb42618d16) (q (ReplayFast.packedGroup 6 0x136c030832517fa0e6437683d3016515ae2c9835d1b2615ac2d845cd89b639ba2c9cd9306ba164c2d8cc87003e32c472885b10b83135450045b1803e136c73788e307be15943e0459386b2364c7288235069a0edc16584db2191162644e84070a4915e618588ce8ad70d6411a8dba8acf32c4643856b0ace2e922b6c4ef0aae2be22b5ccf71aba366c2b3c6531195157e1838be480a3014442445158f9214522aac4311386128a2a0c5ff0a8d14660f389ce815f02bc6cd45138ad6157a1aec01f06590cc638f8aa484ab1d641ae41d39f1209547ca804903a5027e04f83308a0f0f841ef8c5680e7004c0138409165d016e04f820900e60fdc087805a8a07361c7b544bf903223043f8417583f608247f5817489631a3c2d8875907323e3c24f44af8dfe28ea24fc4730c0d11de23b8ce4893736dc0b285071d32043c7938678892f491431691ea86bf0d7c726448b84de2d9a1afc74106be364a23bc2751e810d7e26a835e81ef11cc3d388a10e1a03da237c26f240a1b1c5b343778b722a5a1afc01f06bd08ae1f0822a86bf247c3c089c1000a01140f687411bd2364c72882f916fa32cc23884db16161af42fc823d26bd0af64448de6800b03240028bf484d701841d04241848212f2002c781000a03063a0801f1c89018e1f18516800b07dc00f8063000a222c3a0878104d61c644e08e511b26291c2d38c5f15ce4054060901325164af407d888104b61f0c7be8db713361c345428457114a117499a40c18e820f7c1b68fd0800b018c06089c106ee222c3a08781182632e417d8ef915ce39446c9869709b60af47e88d4106d200141ef8cb319122e8c50b835e86ef222c3c08c13151231e465c8b991d9234221aec5f91edd03063ac806301821a4413582bd8f021d047288d9314c2136c0308d411fa2285c6448cb307be1f04471426b80c6222c3c0874118f239446c982bd01b7136c2b78fd081831e041d080c101b61d045ad82fb08de39445f88d9281b71d643c480db180e1a2c53040c180c6222c3c08b5b15ce31e40dd83e32025018e73080631c9902565a5835d1779018e3a0801f0182018c1358045012a1e041bb84db0bf22c2c35e935f08e21e641219015212d0dde3c08045012a007c1bb446f99661a9457343778e8237a44e38cb306ee2b9a135c78118ce011413582ef09b63f4423784718d163b32237c01f13822e1c60982fb1966238c4a0888309da1f649de80fb1efa21aa135c0450d161d6400f83a114c211bc609896104d511be00f89c088bf023c22e90b0883f148c8188521272204520cfcccb033d102e2d0851287f31a4c46c43f38a561c8a1ebc5ff08e10f363f392f8875b1d6c3ac92d900110e7600f93de8717007c43b419f8eb2067a0d4c1b303510df6027887081ef22c41be80f687071e040dd437783ea3b1a135c1ab09b609aa194c7a7170a11ea17ac383166909ae1f183df199d09761f1861081c3443493e82351e0a095407082f4819303248868e4c81931d046c987411ca2032408fc7410f3d045e2e48477183103267268e6104d6007c2d380c90d2616141d083288193007c064826b220e047c2d3871718be0fbc7ec906d0f321d2408b91252159047e7ec8933023d095e2c283a08483013c12040c98e8239443a08d93019209ac86c825d06d2095a08fc401073a2e2a064c7411b261e041bb826b1fb2118c1c5910717461d3445b88650e82047c08b8a85148e32240648c12823f0fbc08f8db687171e048838c671fb209ac2d3871718be118c1bb8ba30e9a22dc3f783d90716045c892848c87173f6413584010b4e24cc1c58b8a873b16841c5c1670a250dde13590d904ba1d046c983698b4e1f421a7cbc109721702135c01f08c60d3c135832d8e82284a135c26b06590d3e00f874114260da400f84630af20d3a1b4c01f0e82284c00f846309b643bc15ec741138e06f415e8a4686a33b0c82f434f8e82280c50882bd03790816386820527650cfe20083ef10b50cce8068db71a9a0f1c08f43318b5e00540878fa0865b1e043a087870b26350c15e8ab286531c5c9b78618864713e41918d70864b3ad427c8323943a28d218fc37721850c0e0a8923485fb12e423442e98d261c5c5b0870720bd0af608286e91b3e1d3215dc0e1055d0aae34d82ae85470e5c1378a4e84c333240298a4a84bb3f640224241939e29b405c827e845715bc25742278eb2288210fc2a3041d07ae0f58712843b0094013860283d707ac721420f83be29ea106cacb220507f61ec8b2483cb023c0ecc45d1569075e34b80b905d20b44133849f055505163e99290814b0294687411391da34d2052c5551a09007e00f9105014903e602984bc814b007c78b80a481db375472840a59ca2375405240afa66233da056c85d0a7d029605680f9015a029405783011cee03b41ce8113013a07641e68e50822703b4057875d1ca21a2c10f8d92815f02b40528df1015d0436120834f00ed02be6c9871b015e043405680a5144a0bfc076839d215e3c7451780fb12f207b40fe93451b420d4c089814504c2364a0a2c3f9195104a605a80768227100c1148353242a240c1818a5d083d0436056810d02160292086c0ed073a02b438d85ab1472041c05240ed815a0294076810b9e2e364a076c0ed015a0af4052832309c2133c06390391d0d041e6f88e5081db) (ReplayFast.packedGroup 6 0x10cc22884db0eae478c8ed83bf082e20cc3aa801f0232438c50a80430cb6272a04bd1df12d61b42007d1df0da205cc35d9185007e17848f085e323be16f48ec896b0092060c22884d1003e45848f191db0366006c20b800f1066046c718934b01d64edc99786c702b500fe2de86bb230a3b3c768812b21c625ac0248451003e478c8ed801b02e203d4007811b007e0d5460e403fa54a477c2a887570625003e35d9185030645848ec83bf00ca477c0a09081007e01ec28192cd1a9a074404b91e12256105c077800e81eb046408a80f50a4105c63b5876f032a2942095c12b23bd05060a086bb230a12fc0c28191032e066479e41418d76461425f819121c6065c0cc81851d9e3b440b892b323be08340a08fdd008e0a7c12844bf8d863d4c0238acf003e477c25f81190da3438c095c12b22551b1e2c091dc8d872c1c7ee46bba3be04c489546b19c7e38f43b844b189620272353c70727c103de5d080f684cf4d5c13342018b5e044410046a594724db43b84125824a0042344c6a3247519f607088fe855b0ab44d0409581c2025464340938fc2024a33cc433275119de34b8e268aff13ac82f447f803e271a237c017274d09563a0888b06d500c648a803081ef17cc3ee8717072e03dc137857f0f4e22a47a08f2710fe30ec237847f04a90a8e2d782b284c313cc2dd8998844b1a6c2f98ba104de0894151879704c117162e28efe8ce314c429c91548cd72c6c6c74129802604a2331c93d22d60c4a10bc217040600ba326ca65011e2b0a052c0a519fd19068f3900924824934927882f2435116622c86930c82422a22cc693211625a425985f31fb23cfc4ac84fb0c9a38d42d0845885430a8490e4659a3e214cc896445983fe1162326c5f30c82022432680b71b2519364b28bb08c8317cc0448965207d18f60328081094e4e3a31dc1a7034603c408d46378ede1dac61e43f1950206fc64c43b788c608e631b80450e7608e207cc05901f108e62d782390a4218dc1f8804484733a1431b804504720edc1f8d00f14790ede30287190c6e01141db823526f20fc42d7903087e30f142038f6f089e0afa1dbce85206908e63028637008a08e44a99034847308d438c82390c764de432283f107fa0fac2618945147a099431e8f6f076e4f3231ec01f016a135436d80770586094a31dc7ad09a628f231bc5f90d7a2c2c86e900f26be078431b8cad1482339a31bc68b0e321d04980463198023b922e6c5cd168235522eec78521461772303c131026a3f3a0aec0e102b90b7650782dc8bef038486645258a4a10dc2228fc88b9f09243ab449f83b6007c10d448b87321d6c347849f12621bec95843d7872e17cc51b826f0fba0f5c7a08f2705b2122a2acc1f5129113a603082af129613a220cc06110f90f262ac83c88537034c15a8418841b0a6c10645cd9682279a2e0d22105432f8489f8531227504f694d89d30542331c09e8fa48543274c1508f968b6319dc7dd42ad936e2eaa134c269055915ae8748ff3024e44e2292d1a1087e3f1a1e0c3b50782159460144f1a76220ea1e0c3c1028204ac7d5447d802a2ed21c1d0a50a490dde05c88f886c3390c2924273961a4a6a12cca73037e3122070c01f04e6007c07042058f020964659412587ea081430b409b98b600bc04d932d02490cb61c189ca85d316dc1bb41d3943a3d3a06cc0d904cd0386070890505de0ba40e9820b0b0a387406441d385d2074c5fa42e9920a038408585b1041612ac174858484b33f4480a8c89082642aa070c32d01c104961859308820f0fd46fc40e186b216c409281070ad60382083c10b020e136c2d88107024a042c78b801106d2135412c41258b620d640838693024a13c42bc8a32824b041c08584db0b62041c2e0810b1e2e1354643869308fa00440de879915ca314c6328ee51962272c092425994022b941ac83610232272c12c45c18b62042c1ac88bd1be2041c278869308fa321c45e84d51cde32c42098ae51cde1594500801106c21e6404790a6820f0d6408345b183a63c5c6544259811e000c9a880ab0ef60962092c413011e0f740018125213900863498b9700423aa4017456b842215aa2c9c5f30cc515ae11a8c2689e31cec2788b7a8acf17cc48744f1846a3db223eca5f169a185a1e9cab925050d363888309061640c429185030229074e00f81d304e709cc4de4325862a140a18bc5af021e370c9d94315821e0fdc9d941d383a609ce39b8a0683a709cc1ae801f03a631dc6c98e451ca20c5465b832519621ab41a68c930b9a13c472287270bd6194c1f091c5164a0c5c4e3434d9556136c22b8e6f0ca60f846e7432586ba007c18a8cb71b26074c63b82731ca208d468890c5064a324c2e6801f06b20f844e38571102a07b40fa825105de2b92192caab09aa11f218acd9306ba074c728813f09b6007c6588c771cde194c1f089c7250622042b8920c84e7007c1ae8c8704e632c439685e91ca2074c63b84ef1b26271c49b884f0ea20c5426d856684e739446c98359046a0d3413986c30d8a0edc270903884e71cec8a1864483a7364c1ae83590ad60c9465b8545192639440e984db003e39141ae8cb10d5a377c1ec8e6f0ca609cc2e041d38f1e3ad427c873d0e3208d42bc8d47218a34440e9900718110c966c9856b0f1e3ad42d38719003e1d64728813f1472))))) (q (q (q (ReplayFast.packedGroup 6 0x159433c914c84d300247284267854a0b3c129425796ee158c22542518b6a2a8211bcdb7153d08c632d8cb08433086452942058186464c142918b232214e488942018be63ac42c9867b04cd07fe5aa84631d6507464a18200836b007c1b540518a4a01420d8c69104d1027e1cf809e835317e42a0413789f604da07ac0e701e904362fe82368097012c086419f93fa0f3a09bc02b026d059e62581671e2e344c0048f1712e5059e4d78bd3189600245e7415f841615fa0a4c28f05fa1b920a0c5f319961e9c7c183d71a6500865188020824b1a4c092411f81c224a2080c4f9064903266eb8f5f08723d42055cabd02062c02028d1ab234a10e47e7400d8b522bd2004c4db001a1a4c26a811f015623842cf85950b922c8c555815f0e2e052c3ad800900a20324016802b003217d42ed8d6d0f4a185c1ca837f1f660de435586e517621b1439f8757049a09ca064c00d0b3e1a4c26a811f015616542e488e11646057c38b814b003e12ac35586e517620b5c0a08b97033e407401740ab8d26378c0644051801a167c34984d5023e2c8c0af80ab0e2e052c028801f172e12ac78b8101127e1e6427084cf03fe059c06386ab0462067c80e802f0bb6052457289cb0c62000a0cfc61d0c2e17d47ed416b9e2e00420afc7170d2600340a5805109aa002426d84cf00224d6408f88e1031637043ab824d0279055e924921b201249048f384a70535047e27d8d808157047c05540c989aa01444c840ab8156014426a80c90e2e1a4c006814b0b3e185c38685f526a62c8c6f6801f1fb605060b383a08157161400f87170d2600340a583a109aa0324309814100a2118c3a08717001a0024022830718ea02ac12684db045246c2055c00d0e2e1a4c0a584d5019206640a089cd08c61d040554141801a13ec6fc800d07f201442a284d501922dbc27d893308c61c5c349814b0b3e1d6c20583ef028217240ab842918be0dfc0b3804507fe20b41024157801a13540288332828300340288fc2818741d483785392095003600680091bfe050400f81190186002409e4141801a00249cf40ab815643c2080c01f04ad03be9a786188187136c18285bd220d02ae00f832c801b136c9e58693172e007c26a80510e2e054c2e580110b0a24fc00686e509c2177c05580c711561b1435280c317fa05ac0ff826a8187054c349800d0dca13842e580ab018e0b5c00f81b0815713540a9801100a2003434986e5003e004c011802711d22dec20281151d69003602884d502a600442c285cb250a1aac0558e850036248c4778a3f13aa117c50540098d261354028908b001a1a4c38b92b30202030c00486e4801b03bc105814109b6003400f83a0801b0034008414189c21a4c38b9361038d033e2999272801b1a4c26a8051211603bc2f192f9095e21bc23084cf09d61d5c0a984db0bc21c5c4fa86e508d231ac39b937f2636093430b93950e82181436a85d91b564d840c98187036a00341568641019e3112006c1b5275a300c56c83c10ad6104c006836f22e503be3498dc101dd00ee3ae803a82031c5c349814b09aa133c2f186a481df136c00884e1038d014626a805119961a4c37284e11165033e0678447087a4912067cd03201501b603690ab087a3e4a036c43b088e3e32006ccfd0c8201b40679055001a42d2067c0cf0202408a067caad0282033c2568539225e3ec414d913c819f48748a6926522e60adc06780ef02bd05066228141243a49940ab917282834e5c21f8fe5203e3fe4160814082af0adc0a0c0cf035104062ae80ca801b3e44853800d210901b68bc922324f242dc8fd915524de49fc06784a70ce2055a028c459199641f44784021a6aa4d1a003c1d10d2a001c028802080bb1c5c28d40518b461d6c25881650732122c02e4021800e1d6c2d186950076074401084730202067c24f818516de014202ec7710dfa209a010c05d00da001c0e8875b0b461a5401d8021030a1e7423581db028107fe81c8b6283b7076c49f406d80ba074401080070eb6168c34a803b030a135426480511fda33ec2ea405d800e07443ad85a30d2a00ec010818500ba2ca4028c69509a62ba402884a280431a540e8800703fe24fc2d182110042142426a806c80433aa400382110b461a545918f270042059c593839308d61aac47541f98102129c06a4007800e04040fc420d8dfa0dfc3b841018d2a168c23981010b3a1b0482841f989aa168c03681f905d641420fcc1d10d2a001c10685a303f2135403686e520a20b5c1299351065e128a106c165041a42520fcc0070eb6168c34a803b08d601742c8814183f2017404486950e0a0e4c355825102821b92128c69520a21aac9f4420d8ed21bf496941f9a5f2375201dc71b1f01001e0e8800708e61a5449f8271010e4142003c5a30d2a001c3ad87710702135426485a30b321d6c01d40078df6168c2ca84c909b23c6c4c0800683a3168c1cb875b185e37520d9c64d17a9066655d815d803e05720cbcf530c75065601280870026022410d86910c3d06160168019043505c603082aa82b702e41668a708283131498d412b870e4c8207ac5e12541035617280d50ff903ae1cf8d28812f07e425040438afa4a7a01fc01f0229003e36185bd0d76461401f85e3001e010c2948049003e03d2021c00f0d76461401f85e123c2477c2de91d9012e) (ReplayFast.packedGroup 6 0x3e201fc10d007e013c0d4834b014204dc39e80e109f21c6402581750492090410f875f01b23344330841d24b905d6025803f009e06a41a580a1026e1cf407084f90e3205d410f875f01b2092433086e505c6473a0bac04b021a16bc02780a10e7a018427c87191bbe4ecc6a48d63276206440ba8249034a163c1ea85c51729069668e883a8097043402781a909f216bc5b687190e7a028402581df026e00fc10f8939043a3daa086c03f009e06a41a580a1026e1cf427c8719021a083c10f801f03a5043639e80e106d2072c025824d058a0364445816c80971d74070804b06910366797824d057d00fe027820901b2018443e803f0e3203641a5806103621dc201fc4f901421c6406c82e10352101c2d7810d058200fa086c4f901421c6406c82e10352101c6cc40d995f61d8427c8425084e148406c801b02520afa06cc01f09f2013c3b08b6d0352101c537875b01b2174c27c804f0ec22db438380a10e7a0eac0fd836281b313e4027876116da3ad426b810b05960b4477f404f8352028409b873d09f21c64086804f004a020c10e82df0e25013e02781a5259a0f9c27c831501b20424017822d09f2013c0d292cd039a369c210844f0a9507360e682e70905073627c804f034a04dc1a588bb01b24b341f38315021200bc38c873d270609dc0f386771ca1043602781a5259a0f9c27c831501b204240e6810d005d07360278423034a2eb40d4873d00c202f405f86f7145208d445341a5809e036427c81a50a4240c415141a5809e03640d480a1026e03e63b085a70b4224e407c801f173903e69528b2a81b322ec0d480a1026e1cf403084f90e3235c40d28d9920d64b0c3b5876107ee0aac3e3821301b101463838fe2809f013c1a580610e8e3942027c06100a221f402784f900a228b40d4834b026e01843ae81cd03c5014603080a1009e3ad40d4834b026e1cf427c871904ca1a5c07c93b30a4e00143b089731272036400c83d114a20a5c0b6805081f3099434b804f03520d2c050813700c2222414e875d03c603e40e6429d8e7a1c641d8893884cb013c75a84e283c7018427c875f0ec20afc293804d052d013e027834b0361013e0d480a1026e1cf403084f90e321f1c0f180170032013c15784bd05be09943018afb0836109c1ab82ed2071078e0d480a1026e1cf427c8719053a24e417e82bb03c6180c20d854e85770bf4050829d1272018414b82bb035204dc57d82ff0c061d1c6ef89b304a50bfe050829d12720bf42fe854685fb028414e873d0e32112214ec2bb09f20a7215dc0610f8e06a4050873d09f2153c61483c5098248dc20382bb0eb60eb453782a705a2135c2e942bb89f21c6449c882d16ea0172151c01f02150a763b08520839b073433042419bbe0d2c6c941a981421a9c49c90e51d85042e02e811481b3180c10780170a3102861a580d90352042c087830905fe018450680a11ed5073634b82ef052e2e220d4c10b05fe0c2c1848307026e018408a8687009e3364728410b9b32028605083090616042c041829d005d042e05080d906160c1c17f813702163ad42a2892f022902861848307026e028206cc309060e04dc06c80a18352018427c869d014228b402a84bc8353018427c90310ed616bc07c8d990d0e090206cc30b06120bfc38580610e3221f40d4802f01b23ad46ef85a7069a287419f82b307d1036618481a90e16018443e80d90d2e1a6c0e58101054639420d8c6971ca103660d4870b00c221f4183813727ce3ebc0e68d7f1e1e03620d4c1a9126602fc27c85d3185106a638580610e32169c3b886971e2e338209bc1b103520c2c348801f026e1d649f38114836304dc34887590e32015c02a804f0f1e06c445d85ad166611b427441b1826e06a402a86910e1e013c15d8061055e0064009932f012d04de348806127a606c40d481370e1e13e45168eb50d224ad46cc83f70aa62c2c0a9878a836304dc10481370362014c6cc42c38d06161c30f41b1826e1a4403081b1055e004c27c84831b4d0aee34885ee832b1a443ac93e6826f1a443ac93e703520c2418580610d2204dc3e3802f032a1c3c51584a1034a3ad434882c316110a5e7a982bb00ed06560d4830900c21a4409b87c706c104de0d4870f003e065409b41a587ce36620cacccb032904de0d4830906c206a4184830b005e3ad4183870f05fa069409b93c70d2228ac9b384a0834b1a4403084f90b5e4ecc0d28a2b052e187a191ceb51b250c1618d8a4885fb06a418583070d221d649f38168844f018438c8d2883530bf427c8d990eb224e42f9801f0e7a018438c81a905560fdc0a982270dee338217ec73d003e0c1417e82ef0696394217ec06109f21c641d98227021e0bf2182c10900ba0b0217ec69107661d6450e8c0920760452160cddf09f21cf49368c291a9a21a204dc05d0056005401180290e2e184c04d405d8e7a49b422682c10e7a49b45fe8015155e007c08c802300561414014836309820c2c803805d071610649c842c1803e046428f85bd003e0464191873d24da15e4011801500520d8c260823506ce094c3558e50853746c4303829a85571cf4226926c821b108c08642a597be0fcc6ae42518a562a742dc8250853f13044144147a236051c7d6429b9f6a051c890428f880610240298e1884e712e43d8427193760aa2135c1210826)) (q (ReplayFast.packedGroup 6 0x118497c8701250e4aa40af88570dca23cc6e082110eae09340a98b97003e1d0400486050daa1254078802b02d63b8471a89a701f105ae0af8717080a159c131811882c34be438089650d261b9423088f3207d055e0ab924e8293005461282ef04160b3c1ce4015a7c216143878015072e42242fa8c2b1482339200ac3970e1e42240cd8d1b0b0a052400a829902d505260cd80090b0a162c3ae89d70be203141cb870f21121a6c60d816125a6052481f87a4833717c41cb870f15261a6c3ed41918f0632ca0c7cc83092d062e1cc847682ab1f3c086c1c1037a1c540aa800918de0434638801f09b613548268b491886100c283811914ee194c87f4155833200246378ad5003e2d240fa815518ee04346388f1717762f9c40587b521f629d20aac01f18de043463886510e822b545a4867d03aa1fcc45b803e821b11840de40f98396311412c8fcd236a032c06140db916e03562f688d680bb15d4636403f8f021e24650888b01c2063c726878100ba081c0048cab1116038401f8eb51bbe2b9c07d83d92026007c5ad405d9c9a002444580e10f0232ac74280db036e1d343908cb301aa253427c803f076e3ad43c78ddf021a2b9c523932900ba03e40aa89db16b63a0466240d5911603843c0874d0e82035463c40f983ea03e206dc88b01c21e043a08e511b26036c38c85a718be062c0c7c33104ae1d320c5cae70e320024655875d1116038439e84f91d6a1e3c6ef80fb07160f648098b5b1bf6044400240db911603843c087411ca2364c63c818b01b61d320c5c0e10f0231e43a0874301ab007c4e381030dd101e603c80d4831301e47ba418780f24cfa0c0c0791eb905f603c897482eb01e43f2417180f21d3a0b3cfa71d1d04de60a8cbc8267346c2ea412b992a1e14645411f85f23b62086c10d1e2e35ca08ac7531c8504363a08a8481ef03dc14382891dd503de75582851d5d036636a862108c6199a058cfe7203618b481540a99c0a0c82051c70d1149027e8238d5280ff169c20f407d84d20cac23780d900aa04647218613049a01fc37f875b00fa0ebc69b866280ff0cac08c851f0c2611bc1348055022a03c438c80d9143a378403f878b07ea0fec126893d0c0a390c0da81cb0672361414d84591116166c0b386650ba2157203fc3f50e722ff40da407d847e1d6437f8707057e097c23186450d460ef203dc26f01ee080203cc0790f0226c203cc01f125601e44d4807b0f9620241ad8f17129d01ee00f892b00f601e407f807d030101e646e89a900f201fa040c4931b8d01fe466898c80f301e41cf8d2100fe007c08f407f810201ec03f875d0eb6240404f8df50266381a04fc90127b61d6c3ae80a3287204ac13f8001018a50b203cc08100f601fc03c890127ba50da03cc01f016204dc0868461132a16ac040807b00fe37941cc84db099601e42f280a90316063c09e845102a64be42eb87010b221fa484382cf013d02a61cc846102e2066c054813c82e3265403e807b00fe416c67e86810d9a4164834862920cd01e6265807909b6379438a807d00f601fc2f0883d030e0714832905b19fa0b444e8905d20d21df44d8413789a20436495811f073204dc0a983990332260c086817112ce15944b14171821a11841cc896312ce01f403d89952752104c853818f22e5043608680fb171d04de4958199020604344af41339c724c5208fc0b11bc904366b38646813f020403d8897210500be38684ff09f613f40168329013e00ba080c741003e1e2408f40f9911603843a683350dce3b2a079c35b1d92238a06cc01302f9035e0438089017a02fc462404b8e320184025801d1bbe3ad43c780d70d3620c41f7800901b21d642f980f901e62fe413e834e81f3332c34d8217081e00ba06cc5a701ae018401f88311bbe15146bb8d4f1249035e0508ddf092200fc05080611a9e21f2050c3230096085428f8bd71b26394401f80610e321abc8884085878a2e6a027c785270d007600e8eb51b39007603085af0e3234a400e8061009616bc04284f9062e02840a9803f036a01141da89df0265007627c8f55021201840428317007e018400e804f078a153c3828b6a81434b3c03b80d7034502162d789090312060c0428cd10141021607c890902220624084810f010a012c01f84f90e320364080810d0e72276c0ae8137154e0d244a8817106223bb40ee81e70ffe40dc34d902d0f1504de01f890902020574042810f021204344ed80d9008a04dc0ba875d13be3c820bac0851212043c08489db0e7204440c4803f09f21c644a88171062207743ca4171810a043c39c90fd1e4d04de70b83b5070a2542086d2cd01f224240c1818900961c64668810d255201842a8883501d212dc41f92b0821b242408080d901f2062401f808500960434761817104060c7a086c6c90cc205740228688820300fc0da40f99212042434b931527cd03662d782268143018443e804b124a0aca025c153009601846ce91111ca1014607d80ff258608da016c02d0d2218040284059810e0b0a028c26d0585013e0178f2727c9012e45d803f0eba1d643ad876113fe35dc30d403f89f21cf409b80a10352013c01f88bb009601641f380d90e0e1d6c1d584810002014400f81fb0216040436d801b18c1036601f8137014206a4027804b0e7a13e438c8ebb043d012e4ff8d99259a) (q (ReplayFast.packedGroup 6 0x8c01380c5011239b400c8aa6811302240098027018a1c5c37c86f50e2a192437086608113004c0138097018a01fc011863f048a4b72009c013012e09146eb4013804e025c0628023002639746eb8f5f049e3cb4062807f00461c5438d80890129004e01382cd012e004c37c86f50c92375c26186b8804f032404b80c500fe1c64013823d048a090c05a8dd71b7e02fc07082910591009e06480c500464ea40648027018a01fc38b8715029219844cb82ef1962197c58f41498292093c06487150e363d7c7bf8ee31e5a18b42fb41498292025c2318dd68293032404b80c500461c5465893a90291032637c86f50c8a213405ac7650df2008c06284310942025c3b387170e2a1c64122823d1bb6375c6d98463016a155420183531b8902d62318097004603142188dcd0e2e1c544c482931b8a36e4304866d1b11025e04b80b5002612d47dc40b5812e031401187650ece02d42aa808b02dd02d638b8719018a100c0b54097818a01fc04b8f5f087a3dca04bc0c500fe111c21f8f58804f031403f80230e2e1be437a87190e360a04013818504962ba411e8e9f085a0322013c2810046009c04b80b5272a05bc6e280c500fe06966eb819b888237420b7c0c5004602d49ca816b80fe056e0ad815f888e110c7a8415b9e9a04762228f72816b025c062807f016a215c064c0c9017f02fc4f58dc8817f10dc21f8dc4816b3834701843f1b49025e1228097016902060238080816b1bd437c8649018a1c5c38a811d018a01fc7068f5f10ae02d204bc245018a008c37c86f527521adc3224089882617da013c281004e025c0ad80c500fe02fc0448f4508823d620adc0971ebe02fe16380130db1025e062807f012e022405acf51086a3dca04bc0c500fe10ec21b8f4d01130b1c00980c50e2e1be438c876508060a44248809704f1009e04580c500fe008c3b387170df21bd438a87190eca02242018555004e02d421f80bf048a192408ec66108c605ac65840bf9b720a1c6d940898116031403f80230ece1d9405f811d0aaa0224013411d818a1c5c38a871906a6118c05acec5050e3c0a044c4351dfa0a1c76040279d720a1c77b4013818a1c5c38c871b004a021c00980270106102405a821b0112047405f8e00823b031438c87170eca1d9c039807f0e2a0d4c3c089e907ba276205fceb7050e3bca044c0b50e32031438b8765010e1be4044861f003601fc0118913123624342b68906816b02fc06287190e2e1d943b38073016a0bbc273411396d2044a063c71b04a903169fa84db143d02f638a8e610cc9008e0b786f90046287c17582f300d2057c063402382de1be437a8023017a03140ad4023833605bc3b387690e321d9438d8235218a1aac0098023003634e433a811d0d61066e0b787670df21bd43b487190e36066c0728235038e19d406384270c91066e0b7823517261d9c38b87190eca066c4ce85e501d2139c0398482833705bc3b387170df21bd438c876509c601cc36c864882df1c5472887170df21c6c177816f010e020c00d891107523b147818e0d050e23a448d8927122e1ab47bf416f8dea1bec17586ab0db24fca0b5c2ef0d6e265a0b0c4db27e9057e37c8911008a0bbc38b87150e36006c1d488031d89055e02b884a829336d46e4862d1bb5043626d807e81af277c1da81b51e3e3c844da407f80fe11847ea407f989a3f5403f804f066d01fe00f8c4b168a31543c18c5100fe17a47ea8f1702a62edc0cc8c4517d206844058805021a1ed446a860f1c3e311a03fcc550f0631445a2895b01ae312c2f48fd50e2a07d45688f1702a641345db8c4514e60d6c0d08805021a0dec276807e81af256c62a878309aa314203dc0d7072e01ea0a0c431124217e452f412d98560524112814112d103e61868dca80bb15bc02e40dd830a09c2052c5130149033693c927f0b0245e2065cae9051d013e027800902a625b2058c16f0161030e2988dfc81530ab4640806d831e38b2027c04f0d26173c6e0404f8d261b9425c815f00121b546e0846102a64be43ab824d0e061c0494388572552013c0ed931b1e861b4c17181cf056201b405491bd1a3e1b7a054c7410c0a10cc2d8829b0cd2223c3f59343100202a406182e520a604b47c540c3818641bc1e19070815319a43f58801019602a47df8fc1123a3882054c801035a0b940668ff70c7a3fd2036c69308c24be4380928725521d5c6e0824d0dca013c55680091e86073c17184b92636057c42b823f0e82181436a80dd02ae46c4036843301963fe47e5901f03f2405a036c1531e2e1a4c3728461009e00247a181cf0eae370411f84b92636093497c8701250e0b8c9548157003e0d6438188f3042207b45cb91bd09320fb468f859500da339456c8a83014e300c2ae8b83264e02a2036c1190279013e349846125f21c0494392a902be215c3ab83590dca23cc6e08211049a07b40a98f17172e007c004896502c203e40cd80fb092a03c4015816b0d323b8471a8b7f053606945ac8321101a1f5403680dd0352013c2ee41a992ba2a740d4826b036506a662c808f160901b62b2857700da3164582808f153106962ae843b088e40620cdd2f90e02259434984610eae1b944798dc1049a066a0d1c251153a0ba454d40f9a5f21c044b286930dca118447987571b82093407c819b96fe04f207cc1610d26) (ReplayFast.packedGroup 6 0x126c9e9403586ba01fc5fa81550ade00cc32f87b70a2207da019c71f0e4a2f32018c07f17ea197c006803102aa15bc11587c9117e1e040608bcd0e4a1d32018cbf51cc201fc32f835f008a1d0401a8111021e04240da815d0f6e00c42bd805f20c61d3445b887b100e00cc47191f70dde01c402e851d010a011a038c0030e820574831874d116a2044730835f047241246408bc5275a3ab202fc0031bbe2f4481690cf111228ac2ff87391f324124647404797ea1d040ae81b500fe197c7cc88db20c6011a02ec35f0e8205740888e610cbe377c831857b008f036c3a6403180062fd41af80311cc100d600f800300fe2fd4730835f008a2dc432f8e611d6a418c3a0815d0af61d3445b880710f61edc1af803311c6035411c8e5280672ee45a38be715a500c65b88044804f000c5b6838a8047195c03f401387be0432007c3e100fd0036006807f0256325426d8c90801b2a142308c8d02a63c5c63d826b177d001e006800381ba001c007824d0046003c00380270006091c0094003800605ec2958715017e3942013c03308a2001a001c0330046003c0038003048e1144009cedd1ee61be437a87151eb219240134003800e004c3b387690e2a1c643b2871b00620abc00181190c7600d414a8f5b012900d601980070ece1da438d871900ea003c123811b0052046433a80490dea1bf41b188ab06ae21ca001c76500261da401882af0066008c00780070ece1c5c37c87150e321ac40018853052a091c26d87b9159100c638a80230066003c00380130e2e1be43b487190eca091c02e84b9006a017c0188e1b0c1234d40cf855b09b6027c3dc86c904e61fa415380808063001c023808300661d9c37a87150e321c6c08c837d023600a401883630bca0c4a02fc0330ece1da43b2871b0d620df475181311ccd01762de8006806b00cc38d8e2f06fa3a540988e588007004c70d8e250512000a019c05d0046003c00380130ece1da438a87190e3609347a98197139600cc123832f00690176011800f000e004c3b487150e321d9438d80df049a4b3c03b81291ea601341578035015602541698b7e806b1d940098769055e1d9c38b87150d62386c7128e2f000618241448b208047003c00380130ece1da438c87650e36008c1268781018e01749678f53055e383478c8ec50d620a2401a405d8f02017438c80070dea1bec2288f730a92209202ec78100261da43b2800f000e008c12680df13020a9c38c871b00ba095405a857316050176007871b04aa3dca01acb0302062afa011c7190e36008c01a8781006206ea01ec2b5007900d6007871b04aa00d401987670ed21d943584035804600c600780070dea1bf40188d8d10e5008e0118e6080671c6438d811880471d9c2f2400f8332003c0118f29000e1bd438a87190df60dcc189400f800e1be437a8715004611447968f291e4a00cc00786490c561954658403380463cb400d82d71dbd008e003807f1e5a00cc791804d00463c9421d8f2880673cb403f84411e51001e50f8161000e017c0198a1f09aa00d2003c00700fe0174019405f8dea001c38c871507121bec03f80330a9e01762238088806701fc01981a51b8900ce0038a1f0e2e1bd438a87190df6100c26a83890192153c0ab8da8800f374438b8719000e00cc7a683c51562397c0938e368067047403f400780fe1c5c38c8007006500d603f87170e3200ce20188f6800f01fc47b8f590e2e1c6423e8485006a287c00987670df63c4c26a8491093a034c7b38e0900664a942be80071ada11940b98092806b287c3b387170dea1c6437d80c5006a01fc02f805d0a9223dc201849109aa165405e405d806a01fc0628a1f0e2e1c6402e84d50806056a02ec03500fe03140ad8071006a031450f86d500261d9c38b87690e321d94201849d078a4e54242807315622ba406580a500ba382471b803d02720ac42b48e9c814b3b040648e1a80e300d403f80c500263c4c2238f1880bf3dc401a807f018a111c7bc4035943e1bec37a80a50a9202fc06c80a5143e134c21980c500be004c38b87190e363dc47898f3b1eb2034c15b81b9095a05d43d18455063201c40c480350a7234bc70940dd8026272450f40d98df61bd405285490e32287c26d84cd09be004c38a876501b23dcc47e88610dc9036607b8a1e814b287c00987650dca036416c80a501ba2a3a052c6f50df6153426984db0e2e1c5438c80f71ee63de40528e6681ef004c3b286e505b2037600d903e81b31bd437d854d089a287c26984db018a1c5c38a871901ee036472a8f33014a3cea06cc44d018a036472c81351e99036606280d91ee604d473340d9943e031407b86f50df6153426984db00261c5c38a871901b2393c78980a58a66044c05283e31cc2349206cc0c50072287c07b81b90dea1bec2a684d309b610cc36a87670e2e1c6438d80d3056e2c444dc81810f520a04254879301b2037425d8ebd0b2a18242e640f79cc604d47b840c98e2a1c641c4852b02f5031650f86f50df637442a680bf8e2a1c6418984db045102d60098f191d8a0a0c78140978c9e08c204ac01301ee37dc6f582831be5017603f871900ba0b6a044c4b50ece1da43b2807f02be18e4011852b00ae05ec35840278c5632c2011c7170e3211344254013818a008c04b809500fe004c0448027098618e40cd8dc4812b)))) (q (q (ReplayFast.packedGroup 6 0x104c03f411d8cba01fa08dc57d0ba504662be8480801b165c00641178b360032085c4730019041623c800c81ef172400640f382ca003206bc5a50019033e2d0800c8197167c00640c38eb60032059c72904c102ae02b810a80cf013c09240498126364a015c02b049e1d5a01eca2d0a4e1dac8de402b8b7a14ac78b801f009e4be43ab83831a9a1c0c382824d048e2fcc4b580491eae1eb42908df91eaa1e642668029005603c423d876f205e17440e5803d07460e3457f8067014e27cc0df8204807b072c29585d1007a02cc055895d07e241dc29a911e816714ac2e8800d054202cc06180cb019e471c8e5858122bd033e0e582890c12325c83740c38396174410c80f3235100f629585d10daa068c2e08aa30156499c8e591f324b642a4243803c815702ac315867122b214d493f40b3a48a49bc8a78133019d02ae898853921cd024605580b3012238ca059c6270ce102ae0618e330a6649c2048c6590a6618a4937408b98160cec5ff408987be01fa02cc00319c5012e17d82f900b10016154800480073944001808900964cd472388810f86022c0068dd51e1a021a045c04b1b2613546c98aab08ae022400193351c8e22043e18489010d012e0448d9306da012c55585010b8e2a52044cd9306da01fc1ec83e10319012e0018d9306da01fc04481bd00961354045404b9b26220c3eb84d51b26012c03d87590d1629843c78ddf06da1814043929f205a4e4431a80b301220e54039825b138e3cac7724089801a1a2c0018d9306da01fc00f89c701120414772815d09aa01cc04588830fb24f3c05a408ba1f619fc08040899cfa4d94030c60f10b21bbc78540039b260db403f860501161d64728868b022a01ec030804b000602ac04481bd1dca003407b847f022a01ec082936505de11c442a81010f6a050a045ce51266a07b46c9836d00fe045403d869700c202ac00682ef054e0abc12d808b01ae1354043411583ea11fa003c0071b25035e2f5845d1d4a0f7c206400785de1a5c039839700be075c00382f51ce5000600080d682270004152405180020142086c00102d904060008cb0815f000405740f7800211d2075c00113bd02f600092d6816b000460840a5800232ea043c00118c901ee0008ae480b7000465f405980022eca02ac00117510116329807e800339847268009000100fe8b892530b02492a018c4fb001900be0418e50805b1a44096807a800b0b7403f400197ea03dc00080e10202044c022400181ee1d043db80a500021c3438884fd09f600c4445803f116e21ec403802f000a07b4308860d07b21bbc02c8691005a0b0c04381151c86015418d8d0114050166018888b007e22dc43d87b7005e00140f6860d0dde201c00f831b03fd00be018803f116e21ec44580a500021edc07b802f00b63acc30883d903a201640ff405b81ee016c05e86970d9d016e0f680eb006200fc45b889910f6029400084fb001a1c4438687090e06043407b85eb162a3a9403f825b00b6390c11680b481d7000405280f7017a1a5c3db802f15ed02f607b80010e124f9c0524059a54603ec6808c9a805f13ec27e870d005d00c6052800109f613f438687b701ee01141af802f8d220164017402d9a9a00b2000c001023603dc3db80eb000a0e7c05286050062011473083150d220464016826d022e3ee41534001814a1edc07580050b5e03dc1cf888b007e22dc43d80bd023a1a5c1778b6527a6251c00091cf057104760528af71c9624b4750411b81ee1edc07580050e821eac67041198c0a140c01840eb83da03ac07b80a5032a07b4052835f111600fc45b887b0c220f646fc835f111600fc45b887b0c1a1bbc403801f060903ae00f8463008a00fc45b887b100e03aa052c0f7014a0114730811380060d7a052ce4d0e8206f4445803f116e21ec05281ed04ba04363db81f6814b00fc45b8851201e01fc052810d0019029607b87b7000a0e7c052410d84562aa2084c595001903f671a800c81ef3934848801f01fa03dc070888b03aa270207bc60501ed03f630288b7007e03de807803081e7003458785b721c103ae0e181fe81bf0e8c0c589f681bb16ac02f8e5081b7155c03f40a58d2e029206cc0071b25035628a880c81a707d419040cba3860a2484e40c58b62059c7458123234e446c09a8fc8813f066464480c5190a027c3c284d518f9027e59d8c590196031464280d318fe032406a8ad701b2320478b809f09b62ef453c80f300fd036623080c881ab032423080d318fe032464085e91e2e2ef45f3880b100a1ed41bd855909da0f641f18df902a9034e064804f018a3212065c01f169503265bb8c86818f1a5c6e993e6818b1e0c644400380062dc2060c0031f3902fe00180ea817b000c69440b5800607aa055c0030295029600185c2813f000c826409580064122049c003136902260018a44810b000c7c34083800628e2040c003140901d6001938c80e7000c9b0407180062d8202fc00318bd017600189f0808f000c3b84035806a429440c40418e62137201ac4d11b2500ce2d1800c80632fd4730807f0cbe0d7c0228741006200cc01a81b502ba1edc023801f0af61e043a6805d135a2f346338c1316b622dc45a8c8905f20f7c43681ab10f62044756812107b64a0c02080fd03e20e941a3837102e1017600e878f02c6017a023c9330732) (q (ReplayFast.packedGroup 6 0x169c3c540858a3e4a1a03ac4f9044201d408388c322d6033c95f92c70842046a03ac15300b101ce75a878a808f3c5c023805584d2364a023c34b00b100be4079334803b040422b8b0b266900666c9801d0b560e640398097005e006200ec01f00e6025c671805502ba394404281f518ce01a41cc8095003a000c26d83c8803b16ac04193350026268c40780fb003a1bc46808303171900662d580690732011c079807501361a7c04e87110602003408b918d003238c4881409d81e60e641c692d305a22cd2023c087008e338c00180c8808f4cd422e8ce300d216ac04283990eba160c43387f7008e1a7c08a80131c8d026e01880fd022e37e407b8f14812f01a43478d8a810b01a403d40758eba0e6406b804680d303746c940678012338a028c0db001e2bca026d02913da3ef2025c77f0cda0a2a024c01b08c2008a013c1b50269007601880508037394400e8027009a015c00d80bb099e072409e401b8046009c024939501d208cc00d90331b25012600f80270802338c1fe8019003a008c1ec878f0092028405384f9019e40c2024c4b7096a2bf2013c049137e007c0118dd500961ce403380270e0e17c40604027937e01246ea804b00ce008c39c801f00d2009c20380c11a220b549e640278096008c03489bf009237540338739003600241f7910d06ee20ec27283bb01c64f344c5802680cf008c39c84f90036019c1f785f11af5019e3ae84f90046006c9c88889080e2dcc4ed8a2b010a17ec03486c50dba40cc033811b15f9019e3ae80cf041a045a025cd930012008c4df8dd511124e445158b0b266a133c2d3939521b600741ec804b1efa03ec0338169098d019e0048ce300be01ec0438ee500ba025c247404b804626fc6ea8d93001222249c88a2b16164cd467185a7272a436c00e83d900a6012c02f805d8bd601ec08a808703ca3b92025c023272a436c4df8dd51b26002444493911456014c6718b0b266a17ac00f804907b2044c4e3804b0192021c2798f0d0f861bca029c0cf0211012600e89bf003e008c51e804900a60fec1f5805d0156162202ec023137e007451e804900a6006c11a93950c961b148284053846a1cec00d8053272a3db43258467272212e436293bb00b9014e11a801b1a22101c886809b1fb5012611a8a3d07fa100480e80e90736224a00ec9bf004616bc00e801907fa043c5208053009208d405c901d272a1e3c449405385c604cc65680f3073248d2024c01d1482014c026810f07fa16bc4df802300362c2c024939501d208cc03a8399013a019c0d340e98c961b8480e40758046006c11980748093043c3c784f1004f06d409d401d8036008c00e8233046a08bc01386ff0e0a3b841e38b0b009209e403a839916cd01d607583b500ea16f40da812e80eb364c033c4cf0389009e011801d046a08cc00d8067137e007c03a802720a2101a013c0270bf501d6011801d045e08d400f801b272a3b8401383cb0c85009e35e86dd05c61d2c6a78074803b26fc011801d0e061c3427c925e803b006c03385af137e02e425a83c5272a4b445b9801d092216f419e8027208902e62d789bf0046192c25c86c50dba4eec02380230b5e006c81a81e926f2064c2de81b506c9029e7418b0b266a17ac50189e50b1a296c04781f503b1025e0a881168047025c0118d92812f008c1ec80e9012e42943ab8127025604b43c2835925f21bfc64c801f1492029c53e8b65258602e456d40a785f217a419c80ff06b603144028adb1022235475680cf00be029a096c023194204ac09380970eae0d6497c86ff214a03a41ec8cb3003e2d6c22d8a8916ca4b0c05c8ae68257054c04f4127812e013c0118ba681e30fd449a40e99e2e008c6c840b981f6031204bc023168501ae07d8031019e148a011d2a90046114c1fa806b012e02e4074801f16a103a632780d3803e2d4a05cc4db003e2d5a04bc4db012e054c074866b171e03ec3ab83591946034c0a9878310220be45c7875706b2355405c8625008103a6074864f032103a65c780fb0eae0d64657809f0bd202e4069c8051d7d02e609082f91022235402080b90c56051c8a6409799c6025c05240c581a63b242ac406b8046136c1fa890509b62f140358b1b17d901ae3278bc880474aa40a18b8f12d6054c97c87370dfe429400f85a70036008c00484d5083e4e444448885092a002403580c5024a03a459e8beb158a02540fa83b5275a4702074c04517850316640804517b501ae035809e8047050c0a98b8f25f21cdc4b592a9004632045e2806b824a04848a6812d1f61008e0a1875702a6007c5c792f90e6e03ec27585a700460114062806b017232f404f8b57179213cc09285bb0fd903161fd866a80d72674022802312d6139c33d8ca700d604ac313812d204d01ae9f0806a81731784073806d9e1203f2035c85712d6007c2ec92a9133a139c05c80e90cf62244035861504a608ec0f0846f02e60312035c023003637045cb823f092a02c403680f1024e45cc8d390a71f3605dc035414384d204e6080804519c504d60cc85bd026a050c800812d027248ba0a1c1990b7a04d4093812b1ffe04e69ca83650bc22ada09ac1990b7a400c91c8135228904ce2598e8280ff104403f4131887a01fa037c06f00fd04b621f807e825710ec03f41298ae201fa093c44700fd04962b2807e8247) (ReplayFast.packedGroup 6 0xc6a012c199068500660cc8344801706641a340018002039c1aa806c8003001c1f380350266001c1f3804700ae0f6400080e700920d540178f09005a00c400f81c7033203ec0018027032602fc77080f9076a00fc9d680df005203144f9400180120044000824301ca3c240138355005e2b34382802d004a388c00f8f61072646ec2378f368003001c01a8a910016011c008802701ce01241aa8f09019a00bc0168019099a136c0e58d630b16016c08880010da600fc4f9805504f605e200cc035005e00b4382835501ce011c0088eef1e12071c00480270d922a440c980710d3e2dac133823f0049002e37f802e800f4b3c00c83fb07de001c3ac80c302320cf2003c057003e013400c804f07f6002c0c983ef259e147400380f50086017a003c0031d26001a005cfa9001501360c18a8a80330184967851d01ce124402483551e12013400c4061a59e007c28e800317ae107c0c1811701ea017e024804d819a0134098926924e616048ba405d885e02ec0a0405b9122073a02cc4311c2a042202ac1850d960234012c3b5004900a659f8b5a804b02a49d68c030122434200bc029004a005c11182750d05014e3c18bc88003031c000404f809e0002025c3830001011e1e68000807702dc0004033a14a0002018cef1000100be97c8000805b1cdc000402b8e6a000200ac001019e00c429083e70022118414f84bb0029009e230800080433c5c000401d98d2006e0a98000803300cc08b40058ac2156c63640038b4e2d0c2d785a70396000c28f85bd0279000e000801f00064be439985af0022074c002802b013d000e00085af25f21c0c00185a70396004e2de800d80920a6a001c001002214847aa87ad003e00240e9800325f21ccc0028acf0c6d00263ab80008007000412692f90e660012000c0551ca2007c0ae800d19c60024008809f00b603b4043800100060db40448ee5016a271c17d80ff063a202c40287b5102243e40d7801b004100066c98da1001200346c980ed010e016c008809f00020494728839f001216bc39480930106030c6b09334801b364c009801901da021c671815d003e271c6d080890019004e00f8ce301da021c6c9807b1dca023c4e381f51ca2004c013825b1e561fd43fc87f70f861564723801d0919009e0768ce3010e364c03d89c700123b940478e5100261e640fa80010022009c07081af005a4cd486e84db094a41e415e909c805b03b4671800900ba01ac08f40278012338c728801303ea03b4013933500ba01ac4d140278012004c0fa90dd020217a40628ab501f6115c0518f7c8043040409c9282801b02d417d807b03ea0c6c40587b50ab2008408040019b2611fc01682fb001a009c00c815d001216bc67180111ca2032405f8b6500024cd406185eb1a0e021c009845d0166136c00d80ae805b003400c80b4804f003400c80b500f60db423f8ce303ea057400680190012004404f8123020200840448e511baa021a010c2fb0356203c08e9335195a0292006c15d001a394434b80090022056404f8d9305de136c267812302021b9436290328037350409f81ed005d0036728807b1dca03b40438ce3001a004c6c9400d804200b4047805b0daa03b40328ce3001200446c980c9022a009c3ba877909b6006c03f800d08ae2c2c99a85eb00f20a32016c08f01da338c00480111b26032408a80270b4e00c400d8457022e05440bf87cb0f9a1fdc0ce860f1c8e0a2c2f3933504b62292010c02100b5009e6718d9300260454047805d266a00b40808b0b21ba115c12d8bf71335008672880ed19c60024008807b1b2603247728115010e004c010805d266a00b40808b0b08ae160c5f1899a8043023c3948d930026008400d8457004e4cd45858101005b136c09140279c8e21e444188c90fae012a00dc0091b26004c4cd8847003611fa010c0090062023c6c980130b4e16cc3bb80fd002a054422b889b13362ad4337884710861bbc99a801b10360dd434589c7007602d200dc0cf00623c02006cce3020204e400640158062014a006c123184100267288015003e055402d89c7004202d400d80c91b2613bc394800919c6003442788631036448c2f485eb02024cd435e8b0b09b6437422b822904b6160c451810b0ef2289a006cd930036032400692e2804305540018027013e13bc03d801f138e00546c9800919c600640fa832d1cfa018428b4015837a364c0048ce309b6003a006c4db01b5001e08b918d0019000e72880031b26032c02f4003808e054401093351ca2001c00a8ce3072e1d7401688fb04b6036404385eb1d4a364c001889f222202f40a2402d808e054400a8ce300424cd47288069005a0cb406c801b017a06f4043806325f64a42016ce51072e1d7401640479ca2001c1cb838f04b60e3417b8f65002a338c01093350bd61d746c9800301b2444408980bd010e117433940219ca2001c0348bef0d7e0e4445982f100422112016d1111b2500861378cc1061e0e5c1c788a101324e740828f26802b39440348007002a00842af802c804f394400dc00300ce364a008c15300b2054c0138073004e366401380751d6a011c0a98011036a006a013c07502a613e40428097004e0044004852100fa006e0cc81cb021a006c8ce4027812a054c03a8047004e03c204bc22100ea0d4204ac9ff010b01d4761808502a6))) (q (ReplayFast.packedGroup 5 0x54010801f00323fec59c8bc90d16013c1f286e517862b040188035008a07d48db862d2399005600a801980161aa40108bc9002f136c6ba401580161aa431086a100423fec5e4868b00b9002e00f800b0d522d5c00a84db1491005600586a916ae1ab45aa868b06721884350803b0dca0174175803500be4342005c00b0c5a18a400b85e905f21c9c31080190efa0d0400a88ad10ba150c02b401580c213b4008809f002a13cc0678059229d0066005862d0c520be439386210046204c00c801b013e00a427684f309de14bc0aa80cf002a0092014c017001618a431680230e4e0be400d809f10ba17a4511880500b603ec59283d90eee14ec287804b02a9008e00586290052005c35486a10e4e0be42f488ad09da201c02d80fb004605547be878515b60f9464e4023900e0be439385e9115a016c286850b1b59002e00b82f90046002c0aa805100ad002e00b8023008a17a417c87270c42004404f81230c66221c44688ad0f4213b4279800b019e14bc012c05924dd008e01480170bd20be435686a90e4e1a84011802507460e9c024801b09a60054511887900ca0554017870300c50196310833b0116318c5f78ad280c7000c0fe8520802b027c27984ef02aa0054031926f0a5e453a012c727004a204c40b88ad0f7618cc00d809f00c714dc296915480c3055427780568047005c2f482f90e4e18840308155000600bc38180230a41018600d809f09de22b4409804080930e8c65a8ae317de04da014c01705f21c9c02481f5101620143da88111c1618a43bc8024802f0ce435686a90c421a8400b8ca7194a1a2c37282eb006a00a4314862d00c600ec02e927300bf1df41dc818e80bb12d46ec842b07a21282014c0170d421aa465386ad194a1a2c372803505d6264c014805d0efa120c8ff405d86720ee48f54029802e1a8403086a9194e1ab4652868b0dca00d4004899300be1acc35a8623005207cc0f780630076015c17c87270c4214ac020805d102602c486888ad00de16fc27a84f7030d018e65384db172100a617c8029100a204402080578036027a00bc6a90d5a013c65a86a10d1a3a6c12d8057100a206c9e08c0f002e20442f988f1134a0be46f180ef00c6027c015808080c718842958121008212ec314862d229d015e02b81ed1fb1018635686a90d42018465383e515b901860278cb5240e2b8a02fc99f009e263a000c001000600cc2914001804e4aa4229800080830664020405b83323afa02bc19917d101560cc8af0809b0664756404983322f9a023c1992171010e0cc8c04807f06640a64009849e002201ac243001100c61248008805b06640a740298332) (q (ReplayFast.packedGroup 4 0xc005802700422f140d080568007002c00382f90012000c0028051001d00160028001003900160048003000e002c081812905f20032001c01b013e0004001801109b60012008c01b000e002c0078015013d002600080070022002c009801b0012027c637801582061cbc17c84ef0242011c3e2881310ba00b401f804d008214f429f80d1082a05f44578ddd006e00e406a8d0a8027000400880130252049400d8d22802700040088c6f0016001c02b872f05f213bc0908123008e02b2003c02100222f0c003800f80020552003c00f0006001c26d8128800f0004017802b000e1b7a007c00f000f001c0018021002d003e005800f008a0f4a006c00f00a9002e00a801300422ce45ad872b00222d4400d809f001a17a4022800b0246182c3d7862e802b292426d800280270004524801116a205541f18b4709aa000a008c04f0005003601380d2801300040aa855b013d000e001801f13c5000e01080090006014a004c003000f00845e6400385f200040aa804300ad000600080030066004c6fc40038012001c001803312d6038c2de868509c900260038003006602ec03b83271f4628b4004803d09c5001e00a80038002000c019800d0a41000601380330022000c290852300022d3400340158006114c01985208017002c35486210d42) (ReplayFast.packedGroup 0 0xf800102aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38385 : (runProg 6 (evenMask 217) (s38385,get4 s38385 0) p38385).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h32 h64 h75 h79 h84 h96 h104 h108 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38385 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,(R Z6844 u108 108),(R u1 Z5 1)⟩,⟨Z895,Z4632,Z7631,Z895⟩,⟨Z1758,(R (R Z5511 u32 32) u96 96),Z1758,Z1758⟩,⟨(R u121 Z2551 121),Z6070,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3782,Z6961,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R (R Z4986 u32 32) u96 96),(R (R Z7851 u108 108) u116 116),Z1076⟩,⟨Z1922,(R (R Z5620 u32 32) u96 96),Z1922,Z1922⟩,⟨Z2766,(R Z6280 u108 108),Z2766,Z2766⟩⟩,⟨⟨(R u12 Z453 12),Z4207,(R Z7154 u108 108),(R u12 Z453 12)⟩,⟨(R u121 Z1268 121),Z5275,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2121 121),(R Z5716 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2955 121),Z6484,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4427 u32 32) u96 96),(R Z7407 u108 108),(R (R Z677 u30 30) u46 46)⟩,⟨Z1481,(R Z5381 u127 127),Z1481,Z1481⟩,⟨Z2310,Z5853,Z2310,Z2310⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6712 u116 116),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,(R Z6872 u116 116),(R u65 Z27 65)⟩,⟨(R Z938 u20 20),Z4680,(R Z7727 u108 108),(R Z938 u20 20)⟩,⟨Z1796,Z5549,Z1796,Z1796⟩,⟨Z2613,Z6120,Z2613,Z2613⟩⟩,⟨⟨Z292,Z3809,(R Z7012 u108 108),Z292⟩,⟨Z1119,(R Z5035 u127 127),Z1119,Z1119⟩,⟨(R u104 Z1966 104),(R (R (R Z5637 u32 32) u96 96) u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2825,Z6340,Z2825,Z2825⟩⟩,⟨⟨(R u12 Z503 12),Z4247,(R (R Z7200 u75 75) u116 116),(R u12 Z503 12)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5301,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2183 u108 108),Z5754,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u57 Z3020 57),Z6536,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z701,(R (R Z4458 u32 32) u96 96),Z7461,Z701⟩,⟨(R Z1547 u96 96),Z5413,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u126 Z2380 126),(R Z5871 u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3339,(R Z6744 u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3663,Z6894,(R u1 Z43 1)⟩,⟨(R u84 Z999 84),(R Z4720 u127 127),(R Z7778 u108 108),(R u84 Z999 84)⟩,⟨Z1832,(R (R Z5587 u32 32) u96 96),Z1832,Z1832⟩,⟨Z2659,Z6166,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z328 71),Z3864,(R Z7044 u75 75),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R (R Z5209 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z5658,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2855,(R Z6386 u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u12 Z561 12),Z4306,(R Z7248 u75 75),(R u12 Z561 12)⟩,⟨Z1358,Z5330,Z1358,Z1358⟩,⟨Z2214,Z5786,Z2214,Z2214⟩,⟨Z3071,(R Z6596 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z773,Z4515,(R Z7535 u108 108),Z773⟩,⟨(R u1 Z1666 1),(R (R Z5436 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2423,Z5992,Z2423,Z2423⟩,⟨Z3427,Z6782,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3722,Z6926,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R Z4951 u127 127),(R (R Z7813 u108 108) u116 116),Z1046⟩,⟨Z1885,(R (R Z5603 u32 32) u96 96),Z1885,Z1885⟩,⟨Z2683,(R (R Z6220 u75 75) u108 108),Z2683,Z2683⟩⟩,⟨⟨(R u71 Z366 71),Z4076,Z7092,(R u71 Z366 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5243 u32 32) u96 96),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u104 Z2076 104),Z5691,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 Z2914 104),Z6440,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z631,(R (R Z4372 u32 32) u96 96),Z7322,Z631⟩,⟨(R u12 Z1410 12),Z5356,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u12 Z2249 12),Z5818,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u126 Z3198 126),(R Z6648 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z849 65),Z4575,Z7594,(R u65 Z849 65)⟩,⟨Z1726,Z5483,Z1726,Z1726⟩,⟨(R u104 Z2489 104),Z6032,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3501,Z6811,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R Z6852 u108 108),(R u1 Z15 1)⟩,⟨(R u84 Z902 84),Z4640,(R Z7650 u116 116),(R u84 Z902 84)⟩,⟨Z1762,(R (R Z5515 u32 32) u96 96),Z1762,Z1762⟩,⟨Z2576,(R Z6086 u108 108),Z2576,Z2576⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3787,(R Z6978 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R (R (R Z4990 u32 32) u96 96) u127 127),Z1088,Z1088⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z5624 u32 32) u96 96) u127 127),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2771,Z6296,Z2771,Z2771⟩⟩,⟨⟨Z473,Z4218,(R (R Z7168 u108 108) u116 116),Z473⟩,⟨(R u121 Z1276 121),Z5280,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),(R Z5731 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2959 121),Z6496,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z683,(R (R Z4440 u32 32) u96 96),Z7423,Z683⟩,⟨Z1490,Z5390,Z1490,Z1490⟩,⟨(R (R Z2320 u46 46) u61 61),Z5858,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6719,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3610,(R Z6881 u116 116),(R u65 Z31 65)⟩,⟨Z943,Z4688,(R Z7737 u108 108),Z943⟩,⟨Z1813,Z5562,Z1813,Z1813⟩,⟨Z2620,Z6132,Z2620,Z2620⟩⟩,⟨⟨Z296,Z3830,Z7019,Z296⟩,⟨Z1125,(R Z5046 u127 127),Z1125,Z1125⟩,⟨(R u7 Z1992 7),(R (R Z5641 u32 32) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2830,Z6352,Z2830,Z2830⟩⟩,⟨⟨(R u12 Z549 12),(R (R Z4262 u32 32) u96 96),(R Z7215 u75 75),(R u12 Z549 12)⟩,⟨Z1326,Z5305,Z1326,Z1326⟩,⟨(R Z2188 u108 108),(R Z5767 u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u57 Z3030 57),(R Z6554 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4463 u32 32) u96 96),Z7471,(R u7 Z707 7)⟩,⟨Z1569,(R Z5417 u127 127),Z1569,Z1569⟩,⟨(R u126 Z2388 126),Z5958,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3357,(R Z6754 u75 75),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,Z6900,(R u65 Z63 65)⟩,⟨(R u84 Z1007 84),(R Z4727 u127 127),(R Z7783 u108 108),(R u84 Z1007 84)⟩,⟨(R Z1839 u40 40),(R (R Z5591 u32 32) u96 96),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2663 u116 116),(R Z6180 u75 75),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z334,Z3880,Z7061,Z334⟩,⟨(R u71 Z1161 71),Z5226,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2059 104),Z5666,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R Z2872 u127 127),Z6400,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u12 Z565 12),Z4313,(R (R Z7261 u75 75) u108 108),(R u12 Z565 12)⟩,⟨Z1372,(R (R Z5342 u32 32) u96 96),Z1372,Z1372⟩,⟨(R Z2236 u108 108),Z5791,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u64 Z3090 64),Z6606,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4531,(R Z7548 u108 108),(R (R Z806 u76 76) u79 79)⟩,⟨(R u65 Z1694 65),(R (R Z5440 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2429,Z6002,Z2429,Z2429⟩,⟨Z3445,Z6786,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3738,Z6931,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1053,Z4968,(R Z7821 u116 116),Z1053⟩,⟨Z1897,(R (R Z5608 u32 32) u96 96),Z1897,Z1897⟩,⟨(R Z2692 u20 20),(R (R Z6228 u75 75) u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4100,(R Z7114 u108 108),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1212,Z5247,Z1212,Z1212⟩,⟨(R u104 Z2081 104),Z5695,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u57 Z2940 57),Z6448,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z646 u79 79),Z4390,Z7337,(R Z646 u79 79)⟩,⟨(R u84 Z1435 84),Z5363,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2253,Z5829,Z2253,Z2253⟩,⟨(R u126 Z3206 126),(R Z6660 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z856 65),(R Z4588 u127 127),Z7602,(R u65 Z856 65)⟩,⟨Z1741,Z5488,Z1741,Z1741⟩,⟨(R u57 Z2509 57),Z6044,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3517,Z6817,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R Z6859 u108 108),(R u65 Z19 65)⟩,⟨(R u84 Z906 84),Z4651,(R Z7658 u116 116),(R u84 Z906 84)⟩,⟨Z1770,(R (R Z5519 u32 32) u96 96),Z1770,Z1770⟩,⟨(R (R Z2586 u54 54) u58 58),Z6100,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z268,Z3795,Z6986,Z268⟩,⟨Z1104,Z5013,Z1104,Z1104⟩,⟨(R u104 Z1951 104),(R (R Z5629 u32 32) u96 96),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z2807 126),Z6312,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z485,Z4224,(R Z7185 u75 75),Z485⟩,⟨Z1282,Z5286,Z1282,Z1282⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5737 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),Z6512,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z689,(R (R Z4447 u32 32) u96 96),Z7431,Z689⟩,⟨Z1498,Z5399,Z1498,Z1498⟩,⟨Z2336,(R Z5862 u127 127),Z2336,Z2336⟩,⟨Z3320,(R Z6727 u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z35,Z3642,Z6886,Z35⟩,⟨(R u84 Z948 84),Z4700,(R Z7752 u116 116),(R u84 Z948 84)⟩,⟨Z1817,(R Z5571 u127 127),Z1817,Z1817⟩,⟨Z2635,Z6142,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z309 7),Z3840,(R Z7025 u116 116),(R u7 Z309 7)⟩,⟨Z1129,Z5054,Z1129,Z1129⟩,⟨(R u7 Z1997 7),(R (R Z5645 u32 32) u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2839,Z6360,Z2839,Z2839⟩⟩,⟨⟨(R u12 Z553 12),Z4275,(R Z7224 u75 75),(R u12 Z553 12)⟩,⟨Z1337,(R Z5309 u127 127),Z1337,Z1337⟩,⟨Z2194,Z5774,Z2194,Z2194⟩,⟨(R u57 Z3034 57),Z6568,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4467 u32 32) u96 96) u127 127),(R (R Z7484 u108 108) u116 116),(R u7 Z719 7)⟩,⟨Z1590,Z5427,Z1590,Z1590⟩,⟨(R u126 Z2394 126),Z5972,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3375,(R (R Z6760 u75 75) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,(R Z6905 u75 75),(R u65 Z67 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4923,(R Z7793 u108 108),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z1851 104),(R (R Z5595 u32 32) u96 96),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2668,(R Z6192 u75 75),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z339 7),Z4056,Z7070,(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),(R (R Z5235 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z2067 104),Z5672,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R Z2876 u127 127),Z6412,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z599,(R (R Z4320 u32 32) u96 96),(R Z7277 u75 75),Z599⟩,⟨(R Z1390 u75 75),(R (R Z5346 u32 32) u96 96),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R (R Z2240 u75 75) u108 108),Z5800,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6622 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z811,Z4543,Z7571,Z811⟩,⟨(R u65 Z1701 65),Z5451,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6014 u108 108),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3458,Z6793,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3756,Z6940,(R Z164 u20 20)⟩,⟨Z1060,(R Z4978 u127 127),(R Z7829 u108 108),Z1060⟩,⟨Z1903,(R (R Z5612 u32 32) u96 96),Z1903,Z1903⟩,⟨(R (R Z2741 u54 54) u61 61),Z6244,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),Z4191,(R Z7135 u116 116),(R u65 Z418 65)⟩,⟨Z1224,Z5261,Z1224,Z1224⟩,⟨(R u57 Z2089 57),Z5700,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),Z6460,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4406,(R Z7368 u116 116),(R Z651 u79 79)⟩,⟨Z1464,Z5371,Z1464,Z1464⟩,⟨(R u12 Z2257 12),(R Z5836 u127 127),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6690 u108 108),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z873,Z4598,(R Z7614 u108 108),Z873⟩,⟨Z1749,Z5500,Z1749,Z1749⟩,⟨(R u121 Z2535 121),Z6052,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3524,Z6823,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,Z6866,(R u65 Z23 65)⟩,⟨Z910,Z4668,(R (R Z7683 u108 108) u116 116),Z910⟩,⟨Z1788,(R Z5531 u127 127),Z1788,Z1788⟩,⟨(R Z2608 u116 116),Z6112,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z285,Z3803,Z7001,Z285⟩,⟨Z1110,Z5022,Z1110,Z1110⟩,⟨(R u104 Z1961 104),(R (R Z5633 u32 32) u96 96),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 Z2815 126),Z6324,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z489 u76 76),Z4239,(R Z7193 u75 75),(R Z489 u76 76)⟩,⟨Z1302,Z5292,Z1302,Z1302⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5742 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6526 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z693,(R (R Z4453 u32 32) u96 96),Z7444,Z693⟩,⟨(R u126 Z1536 126),Z5406,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2345,(R Z5867 u127 127),Z2345,Z2345⟩,⟨Z3326,Z6738,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,Z6890,(R u1 Z39 1)⟩,⟨Z961,(R Z4708 u127 127),(R (R Z7764 u108 108) u116 116),Z961⟩,⟨Z1822,(R Z5580 u127 127),Z1822,Z1822⟩,⟨Z2655,Z6158,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z321 71),Z3860,(R Z7037 u75 75),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R (R Z5195 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R (R Z5649 u32 32) u96 96) u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2848,Z6374,Z2848,Z2848⟩⟩,⟨⟨(R u12 Z557 12),Z4291,(R (R Z7234 u75 75) u108 108),(R u12 Z557 12)⟩,⟨Z1341,(R (R Z5314 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2207,Z5780,Z2207,Z2207⟩,⟨(R u121 Z3058 121),Z6580,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4486,(R Z7508 u108 108),(R u7 Z725 7)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R Z5432 u32 32) u96 96),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2407,Z5982,Z2407,Z2407⟩,⟨Z3385,Z6772,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,Z6919,(R u65 Z71 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4942,(R Z7799 u108 108),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1874,(R (R Z5599 u32 32) u96 96),Z1874,Z1874⟩,⟨Z2674,(R Z6202 u75 75),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z362 71),Z4064,Z7081,(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),(R (R Z5239 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 Z2072 104),Z5680,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u64 Z2887 64),Z6424,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z620,Z4356,(R (R Z7290 u75 75) u116 116),Z620⟩,⟨Z1394,(R (R Z5350 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2245,Z5812,Z2245,Z2245⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6638 u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4552 u127 127),Z7589,(R u65 Z840 65)⟩,⟨Z1712,Z5473,Z1712,Z1712⟩,⟨Z2454,(R Z6024 u116 116),Z2454,Z2454⟩,⟨Z3489,(R Z6802 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z194,Z3775,Z6952,Z194⟩,⟨Z1072,(R (R Z4982 u32 32) u96 96),(R (R Z7838 u108 108) u116 116),Z1072⟩,⟨Z1914,(R (R (R Z5616 u32 32) u96 96) u127 127),Z1914,Z1914⟩,⟨Z2755,Z6260,Z2755,Z2755⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4201 u32 32) u96 96),Z7145,(R Z436 u75 75)⟩,⟨(R u57 Z1239 57),(R Z5267 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2112 121),Z5708,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2951 121),Z6468,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z657,(R Z4418 u127 127),(R (R Z7393 u108 108) u116 116),Z657⟩,⟨Z1475,Z5376,Z1475,Z1475⟩,⟨(R u12 Z2261 12),Z5841,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u64 Z3220 64),(R Z6702 u116 116),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z887 u20 20),Z4612,(R Z7627 u108 108),(R Z887 u20 20)⟩,⟨Z1754,(R Z5507 u127 127),Z1754,Z1754⟩,⟨(R u121 Z2544 121),Z6060,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3533,(R Z6835 u108 108),Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3548,(R Z6846 u116 116),(R u1 Z6 1)⟩,⟨Z897,Z4635,Z7634,Z897⟩,⟨Z1759,(R (R Z5512 u32 32) u96 96),Z1759,Z1759⟩,⟨Z2556,Z6074,Z2556,Z2556⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3783,Z6965,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R (R Z4987 u32 32) u96 96),(R Z7852 u116 116),Z1077⟩,⟨Z1923,(R (R Z5621 u32 32) u96 96),Z1923,Z1923⟩,⟨Z2767,Z6284,Z2767,Z2767⟩⟩,⟨⟨(R u12 Z456 12),Z4211,(R Z7156 u116 116),(R u12 Z456 12)⟩,⟨(R u121 Z1270 121),(R Z5276 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),Z5718,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2956 121),(R Z6486 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z679,(R (R Z4431 u32 32) u96 96),Z7411,Z679⟩,⟨Z1484,Z5382,Z1484,Z1484⟩,⟨(R (R Z2316 u46 46) u61 61),Z5854,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6713,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,(R Z6878 u108 108),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),Z4683,(R (R Z7728 u108 108) u116 116),(R Z940 u20 20)⟩,⟨Z1799,(R Z5558 u127 127),Z1799,Z1799⟩,⟨Z2614,Z6124,Z2614,Z2614⟩⟩,⟨⟨Z293,Z3818,Z7013,Z293⟩,⟨Z1121,Z5037,Z1121,Z1121⟩,⟨Z1975,(R (R Z5638 u32 32) u96 96),Z1975,Z1975⟩,⟨Z2826,(R Z6342 u116 116),Z2826,Z2826⟩⟩,⟨⟨Z519,Z4248,(R Z7202 u75 75),Z519⟩,⟨Z1319,(R Z5302 u127 127),Z1319,Z1319⟩,⟨(R Z2185 u108 108),Z5755,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u57 Z3021 57),Z6538,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z702,(R (R Z4459 u32 32) u96 96),(R Z7464 u108 108),Z702⟩,⟨Z1553,(R Z5414 u127 127),Z1553,Z1553⟩,⟨(R u126 Z2382 126),(R Z5872 u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3351,(R Z6746 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R Z6897 u108 108),(R u1 Z44 1)⟩,⟨(R u84 Z1001 84),Z4722,Z7779,(R u84 Z1001 84)⟩,⟨Z1833,(R (R Z5588 u32 32) u96 96),Z1833,Z1833⟩,⟨(R Z2660 u116 116),Z6168,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3866,(R (R Z7049 u75 75) u108 108),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),Z5215,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z5661,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2857,Z6392,Z2857,Z2857⟩⟩,⟨⟨(R u12 Z562 12),Z4308,(R (R Z7253 u75 75) u108 108),(R u12 Z562 12)⟩,⟨Z1363,Z5333,Z1363,Z1363⟩,⟨Z2215,(R Z5787 u127 127),Z2215,Z2215⟩,⟨(R u64 Z3077 64),Z6600,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R Z782 u32 32),Z4518,Z7539,(R Z782 u32 32)⟩,⟨(R u1 Z1672 1),(R (R Z5437 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2425,Z5996,Z2425,Z2425⟩,⟨Z3428,Z6783,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3733,(R Z6928 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1048,(R (R Z4953 u32 32) u96 96),(R Z7814 u108 108),Z1048⟩,⟨Z1888,(R (R Z5604 u32 32) u96 96),Z1888,Z1888⟩,⟨(R Z2689 u20 20),(R Z6222 u75 75),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4082,Z7097,(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1205 u20 20),(R (R Z5244 u32 32) u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u104 Z2077 104),(R Z5692 u127 127),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u104 Z2920 104),(R Z6442 u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z632,Z4375,Z7323,Z632⟩,⟨(R u84 Z1422 84),Z5357,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2250,Z5821,Z2250,Z2250⟩,⟨(R u126 Z3199 126),Z6650,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z851 65),Z4579,(R Z7595 u116 116),(R u65 Z851 65)⟩,⟨Z1729,Z5484,Z1729,Z1729⟩,⟨(R u104 Z2495 104),(R Z6034 u75 75),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3503,Z6812,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3568,(R Z6854 u116 116),(R u1 Z16 1)⟩,⟨(R u84 Z903 84),Z4644,Z7652,(R u84 Z903 84)⟩,⟨Z1763,(R (R Z5516 u32 32) u96 96),Z1763,Z1763⟩,⟨(R (R Z2581 u54 54) u58 58),Z6092,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z247,Z3789,Z6979,Z247⟩,⟨(R (R Z1101 u30 30) u54 54),Z4994,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z5625 u32 32) u96 96),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2800 126),Z6300,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z476,Z4219,(R Z7169 u108 108),Z476⟩,⟨(R u121 Z1277 121),Z5281,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2140,Z5732,Z2140,Z2140⟩,⟨(R u121 Z2960 121),Z6500,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z684,(R (R Z4442 u32 32) u96 96),Z7427,Z684⟩,⟨Z1495,Z5395,Z1495,Z1495⟩,⟨Z2325,(R Z5859 u127 127),Z2325,Z2325⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6720,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R Z6883 u116 116),(R u65 Z32 65)⟩,⟨(R u84 Z944 84),(R Z4691 u127 127),(R Z7739 u116 116),(R u84 Z944 84)⟩,⟨Z1814,Z5564,Z1814,Z1814⟩,⟨Z2623,Z6134,Z2623,Z2623⟩⟩,⟨⟨Z297,Z3833,(R Z7020 u116 116),Z297⟩,⟨Z1126,Z5047,Z1126,Z1126⟩,⟨(R u7 Z1993 7),(R (R (R Z5642 u32 32) u96 96) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2833,Z6354,Z2833,Z2833⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4263 u32 32) u96 96),(R Z7217 u75 75),(R u12 Z550 12)⟩,⟨Z1328,(R Z5306 u127 127),Z1328,Z1328⟩,⟨Z2189,Z5768,Z2189,Z2189⟩,⟨(R u57 Z3031 57),Z6560,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4464 u32 32) u96 96),(R Z7472 u116 116),(R u7 Z710 7)⟩,⟨(R Z1574 u32 32),(R (R Z5418 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 Z2390 126),Z5960,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3359,(R Z6755 u75 75),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,(R Z6902 u75 75),(R u65 Z64 65)⟩,⟨(R u84 Z1008 84),(R Z4728 u127 127),(R Z7785 u116 116),(R u84 Z1008 84)⟩,⟨Z1842,(R (R Z5592 u32 32) u96 96),Z1842,Z1842⟩,⟨(R Z2664 u116 116),(R Z6184 u75 75),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3881,(R Z7064 u108 108),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),Z5227,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z2061 104),Z5669,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z2873 u127 127),Z6404,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u12 Z566 12),Z4316,(R Z7262 u75 75),(R u12 Z566 12)⟩,⟨Z1374,(R (R Z5343 u32 32) u96 96),Z1374,Z1374⟩,⟨(R (R Z2237 u75 75) u108 108),Z5794,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z3091,Z6608,Z3091,Z3091⟩⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),Z4532,Z7549,(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨(R u65 Z1695 65),(R (R Z5441 u32 32) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2432,Z6004,Z2432,Z2432⟩,⟨Z3454,(R Z6789 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3739,Z6934,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,Z4971,Z7822,Z1054⟩,⟨Z1899,(R (R Z5609 u32 32) u96 96),Z1899,Z1899⟩,⟨Z2719,(R Z6232 u75 75),Z2719,Z2719⟩⟩,⟨⟨Z387,Z4102,(R Z7124 u108 108),Z387⟩,⟨(R u84 Z1215 84),Z5249,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u104 Z2082 104),Z5696,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u57 Z2941 57),Z6450,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z647 u79 79),Z4392,(R Z7358 u108 108),(R Z647 u79 79)⟩,⟨(R (R Z1443 u76 76) u96 96),Z5366,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2254,(R Z5831 u127 127),Z2254,Z2254⟩,⟨(R u126 Z3207 126),Z6664,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z859,Z4590,(R Z7603 u116 116),Z859⟩,⟨Z1743,Z5494,Z1743,Z1743⟩,⟨(R u57 Z2512 57),Z6046,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3519,Z6818,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,(R Z6861 u116 116),(R u65 Z20 65)⟩,⟨Z907,Z4659,Z7659,Z907⟩,⟨Z1773,(R (R (R Z5520 u32 32) u96 96) u127 127),Z1773,Z1773⟩,⟨Z2596,(R Z6102 u75 75),Z2596,Z2596⟩⟩,⟨⟨Z269,Z3799,(R Z6988 u108 108),Z269⟩,⟨Z1105,Z5018,Z1105,Z1105⟩,⟨(R u104 Z1954 104),(R (R Z5630 u32 32) u96 96),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 Z2809 126),Z6316,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z486,Z4232,(R Z7190 u75 75),Z486⟩,⟨Z1288,Z5287,Z1288,Z1288⟩,⟨(R (R Z2159 u46 46) u58 58),Z5738,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2964 121),(R Z6518 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z690,(R (R Z4448 u32 32) u96 96),Z7437,Z690⟩,⟨Z1499,Z5401,Z1499,Z1499⟩,⟨Z2339,Z5863,Z2339,Z2339⟩,⟨Z3322,(R Z6729 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,Z6887,(R u1 Z36 1)⟩,⟨(R u84 Z950 84),Z4704,(R Z7755 u108 108),(R u84 Z950 84)⟩,⟨Z1818,Z5575,Z1818,Z1818⟩,⟨Z2637,Z6144,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z317 7),Z3854,Z7026,(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z5055 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2842,Z6364,Z2842,Z2842⟩⟩,⟨⟨(R u12 Z554 12),Z4276,(R Z7226 u75 75),(R u12 Z554 12)⟩,⟨Z1338,Z5310,Z1338,Z1338⟩,⟨Z2196,Z5776,Z2196,Z2196⟩,⟨(R u121 Z3046 121),Z6570,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4468 u32 32) u96 96) u127 127),(R Z7485 u108 108),(R u7 Z720 7)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5429,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2401,Z5974,Z2401,Z2401⟩,⟨Z3378,(R Z6761 u75 75),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R Z6906 u75 75),(R u65 Z68 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4924 u32 32) u96 96),(R Z7794 u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 Z1857 104),(R (R Z5596 u32 32) u96 96),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2669,(R Z6196 u75 75),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z340 7),Z4058,Z7072,(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),(R (R Z5236 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 Z2068 104),Z5673,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R Z2877 u127 127),Z6416,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z606,Z4328,(R (R Z7287 u75 75) u108 108),Z606⟩,⟨(R Z1391 u75 75),(R (R Z5347 u32 32) u96 96),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R Z2241 u75 75),Z5805,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z6624 u116 116),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4544,Z7572,(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R Z5453 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6016 u108 108),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3469,Z6794,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3757,(R Z6942 u108 108),(R u84 Z183 84)⟩,⟨Z1064,(R (R Z4979 u32 32) u96 96),(R Z7830 u116 116),Z1064⟩,⟨Z1905,(R (R Z5613 u32 32) u96 96),Z1905,Z1905⟩,⟨(R (R Z2744 u54 54) u61 61),Z6248,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z4196,Z7137,(R u65 Z421 65)⟩,⟨(R u84 Z1227 84),Z5262,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2095 57),Z5703,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6462,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z652,Z4408,(R Z7379 u108 108),Z652⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5372 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u12 Z2258 12),(R Z5837 u127 127),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u64 Z3217 64),(R (R Z6694 u108 108) u116 116),(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨Z881,Z4600,Z7615,Z881⟩,⟨Z1750,(R Z5502 u127 127),Z1750,Z1750⟩,⟨(R u121 Z2538 121),Z6054,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3527,(R Z6825 u108 108),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R Z6867 u116 116),(R u65 Z24 65)⟩,⟨Z915,(R Z4670 u127 127),(R Z7701 u108 108),Z915⟩,⟨Z1789,Z5534,Z1789,Z1789⟩,⟨(R Z2610 u116 116),Z6114,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z287,Z3805,Z7003,Z287⟩,⟨Z1114,(R Z5028 u127 127),Z1114,Z1114⟩,⟨(R u104 Z1962 104),(R (R Z5634 u32 32) u96 96),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 Z2816 126),Z6328,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z490 u76 76),Z4240,(R Z7195 u75 75),(R Z490 u76 76)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5296,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2169,Z5748,Z2169,Z2169⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6528 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z695,(R (R Z4455 u32 32) u96 96),(R Z7449 u108 108),Z695⟩,⟨(R u126 Z1544 126),(R Z5407 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2346,(R Z5868 u127 127),Z2346,Z2346⟩,⟨Z3327,Z6739,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3656,Z6891,(R u1 Z40 1)⟩,⟨Z969,Z4711,(R Z7768 u116 116),Z969⟩,⟨Z1826,(R Z5583 u127 127),Z1826,Z1826⟩,⟨Z2656,Z6160,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z322 71),Z3861,(R Z7038 u75 75),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),Z5198,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),(R (R Z5650 u32 32) u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2850,Z6376,Z2850,Z2850⟩⟩,⟨⟨(R u12 Z558 12),Z4294,(R Z7241 u75 75),(R u12 Z558 12)⟩,⟨Z1346,Z5320,Z1346,Z1346⟩,⟨Z2210,Z5781,Z2210,Z2210⟩,⟨(R u121 Z3059 121),(R Z6586 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z758,Z4492,(R Z7518 u108 108),Z758⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R Z5433 u32 32) u96 96),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2413,Z5984,Z2413,Z2413⟩,⟨Z3386,(R Z6775 u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z87,Z3716,Z6920,Z87⟩,⟨Z1023,Z4944,Z7800,Z1023⟩,⟨Z1876,(R (R Z5600 u32 32) u96 96),Z1876,Z1876⟩,⟨Z2677,(R Z6208 u75 75),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4069 u32 32) u96 96),Z7086,(R u71 Z363 71)⟩,⟨Z1177,(R (R Z5240 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u104 Z2073 104),Z5682,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u64 Z2896 64),Z6428,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z621,Z4360,Z7295,Z621⟩,⟨(R u12 Z1397 12),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u12 Z2246 12),(R Z5813 u127 127),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6640 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z843 65),Z4554,Z7590,(R u65 Z843 65)⟩,⟨Z1715,Z5475,Z1715,Z1715⟩,⟨Z2461,Z6026,Z2461,Z2461⟩,⟨Z3491,Z6806,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3776,Z6953,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1073,(R (R Z4983 u32 32) u96 96),Z7841,Z1073⟩,⟨Z1919,(R (R Z5617 u32 32) u96 96),Z1919,Z1919⟩,⟨Z2758,Z6264,Z2758,Z2758⟩⟩,⟨⟨Z440,(R (R Z4203 u32 32) u96 96),(R Z7148 u108 108),Z440⟩,⟨(R u57 Z1242 57),Z5268,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2115 121),Z5710,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2952 121),Z6472,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z663,(R Z4420 u127 127),Z7398,Z663⟩,⟨Z1476,Z5378,Z1476,Z1476⟩,⟨(R u12 Z2262 12),(R Z5842 u127 127),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u64 Z3221 64),(R Z6704 u116 116),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u84 Z891 84),Z4616,(R (R Z7628 u108 108) u116 116),(R u84 Z891 84)⟩,⟨Z1755,(R Z5508 u127 127),Z1755,Z1755⟩,⟨(R u121 Z2547 121),Z6064,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3534,(R Z6837 u116 116),Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3563,Z6849,(R u1 Z7 1)⟩,⟨Z899,Z4636,(R Z7639 u108 108),Z899⟩,⟨Z1760,(R (R Z5513 u32 32) u96 96),Z1760,Z1760⟩,⟨Z2560,Z6076,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3784,(R Z6967 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R (R Z4988 u32 32) u96 96),Z1079,Z1079⟩,⟨Z1924,(R (R Z5622 u32 32) u96 96),Z1924,Z1924⟩,⟨Z2769,(R Z6288 u116 116),Z2769,Z2769⟩⟩,⟨⟨Z459,Z4215,(R Z7159 u108 108),Z459⟩,⟨(R u121 Z1271 121),Z5278,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),Z5723,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2957 121),(R Z6488 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z680,(R (R Z4434 u32 32) u96 96),Z7413,Z680⟩,⟨Z1485,Z5383,Z1485,Z1485⟩,⟨(R (R Z2318 u46 46) u61 61),Z5855,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6716,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3608,(R (R Z6879 u108 108) u116 116),(R u65 Z29 65)⟩,⟨(R Z941 u20 20),Z4684,Z7733,(R Z941 u20 20)⟩,⟨Z1805,Z5560,Z1805,Z1805⟩,⟨Z2617,Z6126,Z2617,Z2617⟩⟩,⟨⟨Z294,Z3823,Z7016,Z294⟩,⟨Z1123,Z5040,Z1123,Z1123⟩,⟨Z1977,(R (R Z5639 u32 32) u96 96),Z1977,Z1977⟩,⟨Z2827,(R Z6344 u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u12 Z547 12),(R Z4251 u127 127),(R Z7203 u75 75),(R u12 Z547 12)⟩,⟨Z1320,Z5303,Z1320,Z1320⟩,⟨(R Z2186 u108 108),Z5759,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u57 Z3022 57),Z6542,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z703,(R (R Z4460 u32 32) u96 96),(R Z7466 u116 116),Z703⟩,⟨Z1564,Z5415,Z1564,Z1564⟩,⟨(R u126 Z2384 126),Z5954,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3352,(R Z6749 u75 75),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,Z6898,(R u1 Z45 1)⟩,⟨(R u84 Z1002 84),Z4724,(R Z7780 u116 116),(R u84 Z1002 84)⟩,⟨Z1834,(R (R Z5589 u32 32) u96 96),Z1834,Z1834⟩,⟨(R Z2661 u116 116),(R Z6172 u75 75),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3868,Z7055,(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),Z5217,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z5663,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2858,(R Z6394 u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u12 Z563 12),(R Z4310 u127 127),(R (R Z7255 u75 75) u116 116),(R u12 Z563 12)⟩,⟨Z1364,(R (R Z5340 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2226,(R Z5788 u127 127),Z2226,Z2226⟩,⟨(R u64 Z3088 64),Z6602,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z799,Z4520,Z7543,Z799⟩,⟨(R u65 Z1689 65),(R (R Z5438 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2427,Z5998,Z2427,Z2427⟩,⟨Z3433,Z6784,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3735,Z6929,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,Z4959,(R Z7819 u108 108),Z1049⟩,⟨Z1893,(R (R Z5606 u32 32) u96 96),Z1893,Z1893⟩,⟨(R Z2690 u20 20),(R Z6224 u75 75),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u71 Z368 71),Z4084,(R Z7103 u108 108),(R u71 Z368 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5245 u32 32) u96 96),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u104 Z2078 104),Z5693,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6444 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z635,Z4376,Z7325,Z635⟩,⟨Z1424,Z5361,Z1424,Z1424⟩,⟨(R u12 Z2251 12),(R Z5827 u127 127),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u126 Z3204 126),Z6652,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z853 65),Z4582,Z7598,(R u65 Z853 65)⟩,⟨Z1736,Z5486,Z1736,Z1736⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6036 u75 75),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3505,(R Z6814 u108 108),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3569,Z6855,(R u1 Z17 1)⟩,⟨(R u84 Z904 84),(R Z4646 u127 127),Z7654,(R u84 Z904 84)⟩,⟨Z1764,(R (R Z5517 u32 32) u96 96),Z1764,Z1764⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6094 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z259,Z3792,(R Z6980 u116 116),Z259⟩,⟨(R (R Z1102 u30 30) u54 54),Z5000,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5627 u32 32) u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2803 126),Z6304,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z483,Z4220,(R Z7179 u75 75),Z483⟩,⟨(R u121 Z1279 121),Z5283,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2145,Z5734,Z2145,Z2145⟩,⟨(R u121 Z2961 121),Z6504,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z685,(R (R Z4443 u32 32) u96 96),Z7428,Z685⟩,⟨Z1496,(R Z5396 u127 127),Z1496,Z1496⟩,⟨Z2326,Z5860,Z2326,Z2326⟩,⟨Z3318,Z6724,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,(R Z6884 u75 75),(R u65 Z33 65)⟩,⟨(R u84 Z945 84),(R Z4692 u127 127),(R Z7744 u108 108),(R u84 Z945 84)⟩,⟨Z1815,(R Z5565 u127 127),Z1815,Z1815⟩,⟨Z2632,Z6136,Z2632,Z2632⟩⟩,⟨⟨Z298,Z3835,(R Z7023 u108 108),Z298⟩,⟨Z1127,(R Z5050 u127 127),Z1127,Z1127⟩,⟨(R u7 Z1995 7),(R (R Z5643 u32 32) u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2836,Z6356,Z2836,Z2836⟩⟩,⟨⟨(R u12 Z551 12),Z4271,(R Z7220 u75 75),(R u12 Z551 12)⟩,⟨Z1331,Z5307,Z1331,Z1331⟩,⟨Z2191,Z5769,Z2191,Z2191⟩,⟨(R u57 Z3032 57),(R Z6562 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4465 u32 32) u96 96) u127 127),(R Z7475 u108 108),(R u7 Z713 7)⟩,⟨(R Z1577 u32 32),Z5423,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u126 Z2391 126),(R Z5964 u75 75),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3372,(R Z6757 u75 75),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3679,(R Z6903 u75 75),(R u65 Z65 65)⟩,⟨(R u84 Z1010 84),(R Z4730 u127 127),(R Z7791 u108 108),(R u84 Z1010 84)⟩,⟨(R u104 Z1845 104),(R (R Z5593 u32 32) u96 96),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2665,(R Z6188 u75 75),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z336 7),Z3947,Z7067,(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),Z5231,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z2062 104),Z5670,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2874,Z6408,Z2874,Z2874⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4318 u32 32) u96 96),(R (R Z7274 u75 75) u108 108),(R u12 Z569 12)⟩,⟨(R Z1388 u75 75),(R (R Z5344 u32 32) u96 96),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R (R Z2238 u75 75) u108 108),Z5796,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨(R Z3095 u58 58),(R Z6614 u108 108),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z4536,(R Z7550 u116 116),(R (R Z808 u79 79) u96 96)⟩,⟨(R u65 Z1698 65),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2438,Z6006,Z2438,Z2438⟩,⟨Z3455,Z6790,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z141,Z3741,Z6938,Z141⟩,⟨Z1056,Z4975,(R Z7827 u108 108),Z1056⟩,⟨Z1900,(R (R Z5610 u32 32) u96 96),Z1900,Z1900⟩,⟨Z2735,Z6236,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z392 1),Z4111,Z7128,(R u1 Z392 1)⟩,⟨(R u84 Z1220 84),Z5252,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2083,(R Z5697 u127 127),Z2083,Z2083⟩,⟨(R u57 Z2945 57),Z6452,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z649 u79 79),Z4395,Z7363,(R Z649 u79 79)⟩,⟨Z1447,Z5367,Z1447,Z1447⟩,⟨(R u12 Z2255 12),Z5832,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u126 Z3208 126),(R Z6668 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z864,Z4594,Z7604,Z864⟩,⟨Z1744,(R Z5498 u127 127),Z1744,Z1744⟩,⟨(R u57 Z2515 57),Z6048,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3521,Z6820,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,Z6863,(R u65 Z21 65)⟩,⟨Z908,Z4664,(R Z7663 u108 108),Z908⟩,⟨Z1782,Z5524,Z1782,Z1782⟩,⟨Z2605,(R Z6104 u75 75),Z2605,Z2605⟩⟩,⟨⟨Z270,Z3800,(R Z6997 u108 108),Z270⟩,⟨Z1107,(R Z5020 u127 127),Z1107,Z1107⟩,⟨Z1957,(R (R (R Z5631 u32 32) u96 96) u127 127),Z1957,Z1957⟩,⟨(R u126 Z2812 126),Z6318,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z487 u76 76),Z4234,(R Z7191 u75 75),(R Z487 u76 76)⟩,⟨Z1290,Z5290,Z1290,Z1290⟩,⟨(R Z2160 u58 58),Z5739,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6520 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z691,(R (R Z4451 u32 32) u96 96),(R Z7440 u108 108),Z691⟩,⟨(R u126 Z1533 126),(R Z5402 u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2342,Z5864,Z2342,Z2342⟩,⟨Z3323,(R Z6731 u75 75),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,Z6888,(R u1 Z37 1)⟩,⟨(R u84 Z952 84),(R Z4706 u127 127),(R Z7757 u116 116),(R u84 Z952 84)⟩,⟨Z1820,Z5577,Z1820,Z1820⟩,⟨Z2651,Z6148,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z318 71),Z3858,(R Z7031 u108 108),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z5056 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5647 u32 32) u96 96),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2843,Z6368,Z2843,Z2843⟩⟩,⟨⟨(R u12 Z555 12),Z4278,(R Z7227 u75 75),(R u12 Z555 12)⟩,⟨Z1339,(R Z5311 u127 127),Z1339,Z1339⟩,⟨Z2198,Z5777,Z2198,Z2198⟩,⟨(R u121 Z3047 121),Z6572,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4478,(R Z7486 u116 116),(R u7 Z722 7)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z5430 u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2402,Z5978,Z2402,Z2402⟩,⟨Z3382,(R (R Z6762 u75 75) u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,(R (R Z6913 u75 75) u108 108),(R u65 Z69 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4931,Z7795,(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R (R Z5597 u32 32) u96 96) u127 127),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2671,(R Z6198 u75 75),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z342 7),Z4060,Z7075,(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R (R Z5237 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z2070 104),Z5678,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2878,Z6420,Z2878,Z2878⟩⟩,⟨⟨Z609,Z4348,(R (R (R Z7288 u75 75) u108 108) u116 116),Z609⟩,⟨(R Z1392 u75 75),(R (R Z5348 u32 32) u96 96),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2243,(R Z5806 u127 127),Z2243,Z2243⟩,⟨(R (R Z3121 u108 108) u116 116),Z6628,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z817 1),Z4548,Z7575,(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),Z5457,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6020,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3471,Z6795,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3762,Z6943,(R u84 Z186 84)⟩,⟨Z1067,(R (R Z4980 u32 32) u96 96),Z7831,Z1067⟩,⟨Z1908,(R (R Z5614 u32 32) u96 96),Z1908,Z1908⟩,⟨(R Z2745 u61 61),Z6252,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z4197,(R Z7141 u108 108),(R u65 Z422 65)⟩,⟨(R Z1232 u96 96),Z5263,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u57 Z2097 57),Z5705,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2949 121),Z6464,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z653,Z4411,(R Z7381 u116 116),Z653⟩,⟨(R (R Z1470 u30 30) u61 61),Z5374,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2259,Z5838,Z2259,Z2259⟩,⟨(R u64 Z3218 64),(R (R Z6696 u108 108) u116 116),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z882,Z4602,(R Z7621 u116 116),Z882⟩,⟨Z1752,Z5503,Z1752,Z1752⟩,⟨(R u121 Z2541 121),Z6056,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3530,Z6832,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,Z6868,(R u65 Z25 65)⟩,⟨Z917,(R Z4672 u127 127),(R Z7714 u108 108),Z917⟩,⟨Z1790,Z5543,Z1790,Z1790⟩,⟨Z2611,Z6116,Z2611,Z2611⟩⟩,⟨⟨Z288,Z3806,Z7009,Z288⟩,⟨Z1116,Z5029,Z1116,Z1116⟩,⟨(R u104 Z1963 104),(R (R Z5635 u32 32) u96 96),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 Z2818 126),(R Z6334 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z491,Z4243,(R (R Z7198 u75 75) u108 108),Z491⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5297 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2171,(R Z5749 u127 127),Z2171,Z2171⟩,⟨Z3018,Z6532,Z3018,Z3018⟩⟩,⟨⟨Z699,(R (R Z4456 u32 32) u96 96),(R Z7451 u116 116),Z699⟩,⟨(R u126 Z1545 126),Z5410,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2347,Z5869,Z2347,Z2347⟩,⟨Z3333,Z6740,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3658,Z6892,(R u1 Z41 1)⟩,⟨(R u84 Z997 84),Z4712,(R Z7772 u108 108),(R u84 Z997 84)⟩,⟨Z1827,(R Z5585 u127 127),Z1827,Z1827⟩,⟨Z2657,(R Z6162 u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z325 71),Z3862,(R Z7039 u75 75),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),Z5206,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2852,Z6378,Z2852,Z2852⟩⟩,⟨⟨(R u12 Z559 12),Z4299,(R (R Z7244 u75 75) u108 108),(R u12 Z559 12)⟩,⟨Z1347,Z5322,Z1347,Z1347⟩,⟨Z2212,Z5784,Z2212,Z2212⟩,⟨(R u121 Z3060 121),(R Z6588 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z762,Z4506,(R Z7527 u108 108),Z762⟩,⟨Z1659,(R (R Z5434 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2415,Z5988,Z2415,Z2415⟩,⟨Z3388,(R Z6777 u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z88,Z3718,Z6923,Z88⟩,⟨Z1032,Z4946,(R Z7801 u116 116),Z1032⟩,⟨Z1879,(R (R Z5601 u32 32) u96 96),Z1879,Z1879⟩,⟨Z2678,(R Z6212 u75 75),Z2678,Z2678⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4071 u32 32) u96 96),Z7088,(R u104 (R u71 Z364 71) 104)⟩,⟨Z1182,(R (R Z5241 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u104 Z2074 104),Z5685,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u104 Z2907 104),(R Z6434 u108 108),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z623,(R (R Z4369 u32 32) u96 96),(R Z7303 u108 108),Z623⟩,⟨Z1398,Z5352,Z1398,Z1398⟩,⟨Z2247,(R Z5816 u127 127),Z2247,Z2247⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6644,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z845 65),Z4556,Z7591,(R u65 Z845 65)⟩,⟨Z1723,Z5476,Z1723,Z1723⟩,⟨(R (R Z2476 u40 40) u46 46),Z6028,(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨Z3498,Z6808,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3778,(R Z6955 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1074,(R (R Z4984 u32 32) u96 96),(R Z7842 u116 116),Z1074⟩,⟨Z1920,(R (R Z5618 u32 32) u96 96),Z1920,Z1920⟩,⟨Z2761,Z6268,Z2761,Z2761⟩⟩,⟨⟨(R u12 Z443 12),(R (R Z4204 u32 32) u96 96),Z7149,(R u12 Z443 12)⟩,⟨(R u57 Z1248 57),Z5270,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),Z5712,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2953 121),(R Z6478 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4422 u32 32) u96 96),Z7399,(R (R Z675 u30 30) u46 46)⟩,⟨Z1478,Z5379,Z1478,Z1478⟩,⟨Z2295,(R Z5846 u127 127),Z2295,Z2295⟩,⟨Z3231,Z6708,Z3231,Z3231⟩⟩,⟨⟨(R u84 Z892 84),Z4628,(R Z7629 u108 108),(R u84 Z892 84)⟩,⟨Z1756,(R (R Z5509 u32 32) u96 96),Z1756,Z1756⟩,⟨(R u121 Z2548 121),Z6066,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3545,Z6839,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3564,Z6850,(R u1 Z13 1)⟩,⟨(R u84 Z901 84),Z4639,(R Z7648 u108 108),(R u84 Z901 84)⟩,⟨Z1761,(R (R Z5514 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2563,Z6080,Z2563,Z2563⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3786,Z6976,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R (R Z4989 u32 32) u96 96),Z1082,Z1082⟩,⟨Z1931,(R (R Z5623 u32 32) u96 96),Z1931,Z1931⟩,⟨Z2770,Z6292,Z2770,Z2770⟩⟩,⟨⟨Z472,Z4216,(R Z7167 u108 108),Z472⟩,⟨(R u121 Z1274 121),Z5279,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2126 121),(R Z5724 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2958 121),Z6492,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z681,(R (R Z4436 u32 32) u96 96),(R Z7419 u108 108),Z681⟩,⟨Z1487,(R Z5389 u127 127),Z1487,Z1487⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5856 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6717,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3609,(R Z6880 u108 108),(R u65 Z30 65)⟩,⟨(R Z942 u20 20),Z4686,Z7735,(R Z942 u20 20)⟩,⟨Z1808,Z5561,Z1808,Z1808⟩,⟨Z2619,Z6128,Z2619,Z2619⟩⟩,⟨⟨Z295,Z3824,(R Z7018 u108 108),Z295⟩,⟨Z1124,(R Z5041 u127 127),Z1124,Z1124⟩,⟨(R u7 Z1990 7),(R (R Z5640 u32 32) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2828,Z6348,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z548 12),(R Z4252 u127 127),(R Z7204 u75 75),(R u12 Z548 12)⟩,⟨Z1322,Z5304,Z1322,Z1322⟩,⟨Z2187,(R Z5760 u127 127),Z2187,Z2187⟩,⟨(R u57 Z3029 57),Z6548,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z704,(R (R Z4462 u32 32) u96 96),(R Z7470 u108 108),Z704⟩,⟨Z1566,(R Z5416 u127 127),Z1566,Z1566⟩,⟨(R u126 Z2386 126),Z5956,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3353,(R Z6753 u75 75),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3674,(R Z6899 u116 116),(R u65 Z62 65)⟩,⟨(R u84 Z1004 84),(R Z4726 u127 127),Z7781,(R u84 Z1004 84)⟩,⟨Z1838,(R (R Z5590 u32 32) u96 96),Z1838,Z1838⟩,⟨(R Z2662 u116 116),(R Z6176 u75 75),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3875,Z7056,(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1158 71),(R (R Z5222 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2058 104),Z5665,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2864,(R Z6396 u116 116),Z2864,Z2864⟩⟩,⟨⟨(R u12 Z564 12),(R Z4311 u127 127),(R Z7258 u75 75),(R u12 Z564 12)⟩,⟨Z1365,(R (R Z5341 u32 32) u96 96),Z1365,Z1365⟩,⟨Z2232,Z5790,Z2232,Z2232⟩,⟨(R u64 Z3089 64),Z6604,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z4523,Z7546,(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨(R u65 Z1692 65),(R (R Z5439 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2428,Z6000,Z2428,Z2428⟩,⟨Z3443,Z6785,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3737,(R Z6930 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1051,(R (R Z4966 u32 32) u96 96),Z7820,Z1051⟩,⟨Z1895,(R (R (R Z5607 u32 32) u96 96) u127 127),Z1895,Z1895⟩,⟨(R Z2691 u20 20),(R (R Z6226 u75 75) u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4088,Z7112,(R u104 (R u71 Z369 71) 104)⟩,⟨(R u84 Z1209 84),(R (R (R Z5246 u32 32) u96 96) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u104 Z2079 104),Z5694,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u57 Z2939 57),Z6446,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z644,Z4387,Z7329,Z644⟩,⟨(R u84 Z1429 84),(R Z5362 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u12 Z2252 12),Z5828,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u126 Z3205 126),(R Z6658 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z854 65),Z4584,(R Z7601 u108 108),(R u65 Z854 65)⟩,⟨Z1740,(R Z5487 u127 127),Z1740,Z1740⟩,⟨Z2507,Z6040,Z2507,Z2507⟩,⟨Z3506,(R Z6816 u116 116),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3570,Z6856,(R u1 Z18 1)⟩,⟨(R u84 Z905 84),(R Z4648 u127 127),(R Z7656 u108 108),(R u84 Z905 84)⟩,⟨Z1765,(R (R Z5518 u32 32) u96 96),Z1765,Z1765⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6096 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z267,Z3793,Z6981,Z267⟩,⟨Z1103,Z5010,Z1103,Z1103⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5628 u32 32) u96 96),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2806 126),Z6308,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z484,Z4223,(R (R Z7184 u75 75) u108 108),Z484⟩,⟨(R u121 Z1280 121),(R Z5284 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,Z5736,Z2151,Z2151⟩,⟨(R u121 Z2962 121),Z6508,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z686,(R (R Z4445 u32 32) u96 96),(R Z7430 u108 108),Z686⟩,⟨Z1497,Z5397,Z1497,Z1497⟩,⟨Z2330,(R Z5861 u127 127),Z2330,Z2330⟩,⟨Z3319,Z6725,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,Z6885,(R u65 Z34 65)⟩,⟨(R u84 Z947 84),Z4696,(R Z7750 u108 108),(R u84 Z947 84)⟩,⟨Z1816,Z5570,Z1816,Z1816⟩,⟨Z2634,Z6138,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z305 7),Z3837,Z7024,(R u7 Z305 7)⟩,⟨Z1128,Z5052,Z1128,Z1128⟩,⟨(R u7 Z1996 7),(R (R Z5644 u32 32) u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2837,Z6358,Z2837,Z2837⟩⟩,⟨⟨(R u12 Z552 12),Z4274,(R (R Z7223 u75 75) u108 108),(R u12 Z552 12)⟩,⟨Z1336,Z5308,Z1336,Z1336⟩,⟨Z2193,Z5772,Z2193,Z2193⟩,⟨(R u57 Z3033 57),(R Z6564 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4466 u32 32) u96 96) u127 127),(R Z7483 u108 108),(R u7 Z716 7)⟩,⟨Z1579,Z5426,Z1579,Z1579⟩,⟨(R u126 Z2393 126),Z5968,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3373,(R Z6758 u75 75),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3707,(R Z6904 u75 75),(R u65 Z66 65)⟩,⟨(R u84 Z1013 84),(R Z4732 u127 127),(R (R Z7792 u108 108) u116 116),(R u84 Z1013 84)⟩,⟨Z1848,(R (R Z5594 u32 32) u96 96),Z1848,Z1848⟩,⟨Z2667,(R Z6190 u75 75),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z337 7),(R Z3971 u127 127),Z7069,(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R Z5234 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z2064 104),(R Z5671 u127 127),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2875 u127 127),Z6410,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u12 Z570 12),(R (R Z4319 u32 32) u96 96),(R (R Z7276 u75 75) u116 116),(R u12 Z570 12)⟩,⟨Z1389,(R (R Z5345 u32 32) u96 96),Z1389,Z1389⟩,⟨(R (R Z2239 u75 75) u108 108),Z5797,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z6620,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),Z4539,(R Z7553 u108 108),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨(R u65 Z1700 65),Z5447,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2449 u79 79),Z6008,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3456,(R Z6791 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3754,Z6939,(R u12 Z159 12)⟩,⟨Z1058,Z4976,(R (R Z7828 u108 108) u116 116),Z1058⟩,⟨Z1902,(R (R Z5611 u32 32) u96 96),Z1902,Z1902⟩,⟨(R (R Z2740 u54 54) u61 61),Z6240,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),Z4116,(R Z7133 u108 108),(R u1 Z398 1)⟩,⟨(R u84 Z1221 84),Z5256,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2086 57),Z5699,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2946 57),Z6456,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z650,Z4404,Z7367,Z650⟩,⟨Z1461,Z5368,Z1461,Z1461⟩,⟨Z2256,(R Z5834 u127 127),Z2256,Z2256⟩,⟨(R u126 Z3209 126),Z6672,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z869,Z4596,Z7612,Z869⟩,⟨Z1746,Z5499,Z1746,Z1746⟩,⟨(R u57 Z2518 57),Z6050,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3522,Z6822,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3577,(R Z6865 u108 108),(R u65 Z22 65)⟩,⟨Z909,Z4666,Z7672,Z909⟩,⟨Z1787,Z5525,Z1787,Z1787⟩,⟨(R Z2607 u116 116),Z6108,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z271,Z3801,(R Z6999 u116 116),Z271⟩,⟨Z1108,Z5021,Z1108,Z1108⟩,⟨Z1959,(R (R Z5632 u32 32) u96 96),Z1959,Z1959⟩,⟨(R u126 Z2813 126),Z6320,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4236,(R Z7192 u75 75),(R Z488 u76 76)⟩,⟨Z1291,(R Z5291 u127 127),Z1291,Z1291⟩,⟨(R (R Z2161 u46 46) u58 58),Z5741,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6524,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z692,(R (R Z4452 u32 32) u96 96),Z7441,Z692⟩,⟨(R u126 Z1535 126),Z5403,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2344,Z5866,Z2344,Z2344⟩,⟨Z3325,Z6733,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,Z6889,(R u1 Z38 1)⟩,⟨Z958,(R Z4707 u127 127),(R Z7763 u108 108),Z958⟩,⟨Z1821,Z5578,Z1821,Z1821⟩,⟨Z2652,(R Z6154 u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z319 71),Z3859,(R (R Z7032 u108 108) u116 116),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),Z5193,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5648 u32 32) u96 96),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2847,Z6370,Z2847,Z2847⟩⟩,⟨⟨(R u12 Z556 12),Z4283,(R Z7232 u75 75),(R u12 Z556 12)⟩,⟨Z1340,(R Z5312 u127 127),Z1340,Z1340⟩,⟨Z2204,(R Z5778 u127 127),Z2204,Z2204⟩,⟨(R u121 Z3048 121),Z6576,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4484,(R Z7499 u116 116),(R u7 Z723 7)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R Z5431 u32 32) u96 96),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2404,Z5980,Z2404,Z2404⟩,⟨Z3384,Z6766,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R (R Z6915 u75 75) u116 116),(R u65 Z70 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z4939 u32 32) u96 96),(R Z7796 u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1871,(R (R Z5598 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2672,(R Z6200 u75 75),Z2672,Z2672⟩⟩,⟨⟨(R u71 Z361 71),Z4062,(R Z7078 u108 108),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R (R Z5238 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 Z2071 104),(R Z5679 u127 127),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2885,Z6422,Z2885,Z2885⟩⟩,⟨⟨Z615,Z4352,(R (R Z7289 u75 75) u108 108),Z615⟩,⟨(R Z1393 u75 75),(R (R Z5349 u32 32) u96 96),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2244,(R Z5810 u127 127),Z2244,Z2244⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),Z6632,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4551 u127 127),Z7577,(R u1 Z823 1)⟩,⟨Z1706,(R Z5463 u127 127),Z1706,Z1706⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6022 u116 116),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3472,Z6799,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3763,Z6950,(R Z189 u76 76)⟩,⟨Z1070,(R (R Z4981 u32 32) u96 96),(R Z7837 u108 108),Z1070⟩,⟨Z1911,(R (R Z5615 u32 32) u96 96),Z1911,Z1911⟩,⟨Z2746,Z6256,Z2746,Z2746⟩⟩,⟨⟨(R u65 Z431 65),Z4200,(R Z7143 u116 116),(R u65 Z431 65)⟩,⟨Z1235,Z5266,Z1235,Z1235⟩,⟨(R u57 Z2099 57),(R Z5707 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2950 121),Z6466,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z654,Z4416,(R Z7392 u108 108),Z654⟩,⟨(R (R Z1472 u30 30) u61 61),Z5375,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u12 Z2260 12),Z5839,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u64 Z3219 64),(R Z6700 u108 108),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R Z885 u20 20),Z4604,Z7622,(R Z885 u20 20)⟩,⟨Z1753,(R Z5505 u127 127),Z1753,Z1753⟩,⟨(R u121 Z2542 121),Z6058,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3531,Z6833,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3594,(R Z6870 u108 108),(R u65 Z26 65)⟩,⟨Z932,Z4679,Z7715,Z932⟩,⟨Z1791,Z5545,Z1791,Z1791⟩,⟨(R Z2612 u116 116),Z6118,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z290,Z3808,Z7010,Z290⟩,⟨Z1118,Z5034,Z1118,Z1118⟩,⟨(R u104 Z1965 104),(R (R Z5636 u32 32) u96 96),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2821,(R Z6336 u108 108),Z2821,Z2821⟩⟩,⟨⟨(R Z492 u76 76),Z4246,(R Z7199 u75 75),(R Z492 u76 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5298,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2180,(R Z5752 u127 127),Z2180,Z2180⟩,⟨(R u57 Z3019 57),Z6534,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z700,(R (R Z4457 u32 32) u96 96),(R Z7457 u108 108),Z700⟩,⟨(R u126 Z1546 126),(R Z5411 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2377 126),(R Z5870 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3337,Z6741,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,Z6893,(R u1 Z42 1)⟩,⟨(R u84 Z998 84),Z4716,(R Z7774 u116 116),(R u84 Z998 84)⟩,⟨Z1828,(R Z5586 u127 127),Z1828,Z1828⟩,⟨Z2658,(R Z6164 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z326 71),Z3863,(R Z7043 u75 75),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R Z5207 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2854,Z6380,Z2854,Z2854⟩⟩,⟨⟨(R u12 Z560 12),Z4303,(R Z7245 u75 75),(R u12 Z560 12)⟩,⟨Z1349,(R (R Z5327 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2213,(R Z5785 u127 127),Z2213,Z2213⟩,⟨(R Z3069 u127 127),Z6592,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u12 Z771 12),Z4508,Z7531,(R u12 Z771 12)⟩,⟨(R u1 Z1663 1),(R (R Z5435 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2420,Z5990,Z2420,Z2420⟩,⟨Z3425,Z6781,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3719,Z6925,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,Z4949,(R Z7812 u108 108),Z1044⟩,⟨Z1883,(R (R Z5602 u32 32) u96 96),Z1883,Z1883⟩,⟨Z2680,(R (R Z6218 u75 75) u108 108),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4072 u32 32) u96 96),(R Z7091 u108 108),(R u71 Z365 71)⟩,⟨Z1198,(R (R Z5242 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u104 Z2075 104),(R Z5686 u127 127),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2908,(R Z6436 u108 108),Z2908,Z2908⟩⟩,⟨⟨Z625,(R (R Z4371 u32 32) u96 96),Z7313,Z625⟩,⟨(R u12 Z1404 12),Z5353,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2248,Z5817,Z2248,Z2248⟩,⟨(R u126 Z3197 126),(R Z6646 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z847 65),Z4564,(R Z7593 u108 108),(R u65 Z847 65)⟩,⟨Z1724,Z5479,Z1724,Z1724⟩,⟨(R u104 Z2482 104),Z6030,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3500,Z6809,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3780,Z6956,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1075,(R (R Z4985 u32 32) u96 96),(R (R Z7849 u108 108) u116 116),Z1075⟩,⟨Z1921,(R (R Z5619 u32 32) u96 96),Z1921,Z1921⟩,⟨Z2764,Z6272,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z452 12),Z4206,(R Z7150 u116 116),(R u12 Z452 12)⟩,⟨(R u121 Z1265 121),Z5271,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2119 121),Z5715,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2954 121),(R Z6480 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4424 u32 32) u96 96),Z7400,(R (R Z676 u30 30) u46 46)⟩,⟨Z1479,Z5380,Z1479,Z1479⟩,⟨Z2308,(R Z5852 u127 127),Z2308,Z2308⟩,⟨(R Z3237 u61 61),(R Z6710 u116 116),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u84 Z894 84),Z4630,(R Z7630 u116 116),(R u84 Z894 84)⟩,⟨Z1757,(R (R Z5510 u32 32) u96 96),Z1757,Z1757⟩,⟨(R u121 Z2550 121),Z6068,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3546,Z6841,Z3546,Z3546⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38385 ok38385)
