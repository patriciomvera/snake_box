import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s30342 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 83571943637016) (lf 127555697705054) (lf 90117)) (node (lf 10847144912192639614982) (lf 837769590141796380) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130305886871693) (lf 9150621005030519259220) (lf 130305886871693) (lf 130305886871693)) (node (lf 110621361574202983892762670) (lf 7453340364479616499720) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1155204) (lf 1026919680147488820) (lf 1155204) (lf 1155204)) (node (lf 101716973625493) (lf 837768490630152236) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237781) (lf 9372063008604333998182) (lf 121510599237781) (lf 121510599237781)) (node (lf 136905775325369) (lf 7969669061156398088212) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84022336846697872777953286) (lf 1144037459110920203) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 1117019159478976556) (lf 1564735) (lf 1564735)) (node (lf 1126020867820241098) (lf 1130511268944838682) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3162391) (lf 7453367393773962166294) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236557) (lf 8412670144302153367576) (lf 18143888236557) (lf 18143888236557)) (node (lf 12027736546106338197510) (lf 9372062982216054931510) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130307766132901) (lf 1130534361105285182) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424597) (lf 1044923081460269088) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335431) (lf 9060057116) (lf 8560226107782356140102) (lf 1335431)) (node (lf 1351817) (lf 102262098051100) (lf 1351817) (lf 1351817)) (node (lf 5302214727) (lf 9371954913417183887446) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 1071931485487611912) (lf 811091) (lf 811091))) (node (node (lf 1140957193) (lf 1008906381149601846) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 1026920777309929516) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151126) (lf 1130531058946473992) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089087) (lf 101165002637332) (lf 2089087) (lf 2089087))) (node (node (lf 13745439023113) (lf 810731499300290584) (lf 13745439023113) (lf 13745439023113)) (node (lf 1144019321196298398) (lf 837768494254080052) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 53332690001951) (lf 1130517866417356832) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277089) (lf 8781623039076013375510) (lf 3277089) (lf 3277089))) (node (node (lf 6375596055) (lf 9150566928849641881624) (lf 6375596055) (lf 6375596055)) (node (lf 14564335815) (lf 9371927876426256826426) (lf 14564335815) (lf 14564335815)) (node (lf 108203214782563847118798918) (lf 1130534362850115672) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408225) (lf 882796792738512934) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074117765) (lf 125353386082332) (lf 1071984262045827166) (lf 11074117765)) (node (lf 12483649698) (lf 1144030862041055260) (lf 12483649698) (lf 12483649698)) (node (lf 62128917192721) (lf 9371954915616207143002) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224480056518695862450) (lf 8781316788803793485836) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403111059) (lf 1144016568994218042) (lf 10403111059) (lf 10403111059)) (node (lf 12416639129) (lf 1026932871938015276) (lf 12416639129) (lf 12416639129)) (node (lf 48934106603545) (lf 137998105296908) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162371) (lf 693636812295585814) (lf 3162371) (lf 3162371))) (node (node (lf 119307280507029) (lf 963853888912719896) (lf 119307280507029) (lf 119307280507029)) (node (lf 13356277955) (lf 8412724202890844700724) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457315872) (lf 1130514568285077542) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277107) (lf 7453376403172240179226) (lf 3277107) (lf 3277107))) (node (node (lf 10805829785) (lf 1116976278525526040) (lf 10805829785) (lf 10805829785)) (node (lf 1044953874766020744) (lf 954875278705459276) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 62129454243941) (lf 8559955857719852957704) (lf 62129454243941) (lf 62129454243941)) (node (lf 3285391) (lf 7453340383171314171946) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9739988966106397196292) (lf 7516553227) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3691421747) (lf 1035953265466703900) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 1035951066711900256) (lf 14430150867) (lf 14430150867)) (node (lf 17114800375) (lf 882806691430170636) (lf 17114800375) (lf 17114800375))) (node (node (lf 99516071190661) (lf 117656804786262) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228341787) (lf 117655261069356) (lf 4228341787) (lf 4228341787)) (node (lf 136903762043033) (lf 1130494776001740822) (lf 136903762043033) (lf 136903762043033)) (node (lf 3227913) (lf 7305676347593705472022) (lf 3227913) (lf 3227913))) (node (node (lf 50031738724379) (lf 7822239225953552613400) (lf 50031738724379) (lf 50031738724379)) (node (lf 13758931139) (lf 7896161326730020814902) (lf 13758931139) (lf 13758931139)) (node (lf 7181492323) (lf 138001461477438) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 891813892027105312) (lf 3227975) (lf 3227975))) (node (node (lf 1351717) (lf 7516553244) (lf 1351717) (lf 1351717)) (node (lf 119860593524939) (lf 8412679184486756958292) (lf 119860593524939) (lf 119860593524939)) (node (lf 1630363545429098538) (lf 720650713478463496) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3449251) (lf 936856486981271620) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 819738704125280280) (lf 7453376422963449479230) (lf 155659)) (node (lf 15503646887) (lf 1008906378532012060) (lf 15503646887) (lf 15503646887)) (node (lf 121510062301325) (lf 9372062998708729348180) (lf 121510062301325) (lf 121510062301325)) (node (lf 17047609550) (lf 7453376393276635529224) (lf 17047609550) (lf 17047609550))) (node (node (lf 13691363460) (lf 98963160465419) (lf 13691363460) (lf 13691363460)) (node (lf 1098979476296204436) (lf 981883680853491756) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9002984002601856041108) (lf 1130485978969063432) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9187586568371679461560) (lf 6125039689778361270292) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 118207768879251) (lf 1117018060974129252) (lf 118207768879251) (lf 118207768879251)) (node (lf 69823216672799) (lf 136347495825452) (lf 69823216672799) (lf 69823216672799)) (node (lf 1126020317460381850) (lf 137999044821018) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293463) (lf 7674737329858134196246) (lf 3293463) (lf 3293463))) (node (node (lf 18143888187405) (lf 9150539907251877609496) (lf 18143888187405) (lf 18143888187405)) (node (lf 13893165251) (lf 954865383100809274) (lf 13893165251) (lf 13893165251)) (node (lf 9003074083391570215076) (lf 1130514570432561222) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359063) (lf 7453340379872779288612) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597603) (lf 100064618266652) (lf 7969930299621600002122) (lf 1597603)) (node (lf 1515657) (lf 112157300195356) (lf 1515657) (lf 1515657)) (node (lf 7449731143) (lf 1035945569153761366) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 6051198665889813790732) (lf 2023669) (lf 2023669))) (node (node (lf 5435957257) (lf 100064618741814) (lf 5435957257) (lf 5435957257)) (node (lf 135801968320663) (lf 1144014369366392876) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 1130485979237498892) (lf 135804250415303) (lf 135804250415303)) (node (lf 1720444884563509310) (lf 882786897133862932) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 48929945346057) (lf 1008889885857382424) (lf 48929945346057) (lf 48929945346057)) (node (lf 2105535) (lf 918833287546896436) (lf 2105535) (lf 2105535)) (node (lf 69825364451415) (lf 138001058660388) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211559) (lf 7453205266386399789082) (lf 3211559) (lf 3211559))) (node (node (lf 12819112095) (lf 1008889886931681304) (lf 12819112095) (lf 12819112095)) (node (lf 14564253833) (lf 1026922977138868282) (lf 14564253833) (lf 14564253833)) (node (lf 127008828350631) (lf 5460866824533992112136) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375461) (lf 7674755353052736733222) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221798021) (lf 9060614172) (lf 13221798021) (lf 13221798021)) (node (lf 12483649698) (lf 1035945568885194780) (lf 12483649698) (lf 12483649698)) (node (lf 14027448525) (lf 1035947768177016922) (lf 14027448525) (lf 14027448525)) (node (lf 2007221) (lf 7453160222693544607756) (lf 2007221) (lf 2007221))) (node (node (lf 7748434236364146507923) (lf 963886874261880843) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515701) (lf 1117004865827602476) (lf 1515701) (lf 1515701)) (node (lf 66526963769429) (lf 1130493676355878932) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227907) (lf 7969714098252183502870) (lf 3227907) (lf 3227907))) (node (node (lf 101715631349909) (lf 1035911484024389656) (lf 101715631349909) (lf 101715631349909)) (node (lf 13624729795) (lf 9371972909123995729972) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961617) (lf 1130531060959739942) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522871) (lf 8560199061995336056858) (lf 3522871) (lf 3522871))) (node (node (lf 1335331) (lf 9372062965723380514840) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 9150566957436944203852) (lf 58829979623499) (lf 58829979623499)) (node (lf 1621361843598311524) (lf 7305586267904576503816) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3408241) (lf 7969903260431649685546) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1188963496839159814) (lf 819754091852234763) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12282405043) (lf 1144039658134208540) (lf 12282405043) (lf 12282405043)) (node (lf 14698602707) (lf 1117015860944175200) (lf 14698602707) (lf 14698602707)) (node (lf 17114783975) (lf 1044936278015803404) (lf 17114783975) (lf 17114783975))) (node (node (lf 810731505810817156) (lf 1008926169741606923) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911276699) (lf 1026943867054456876) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711950553) (lf 1130511268676403222) (lf 16711950553) (lf 16711950553)) (node (lf 3178765) (lf 909828289865531414) (lf 3178765) (lf 3178765))) (node (node (lf 85231410240267290920763402) (lf 9150404799263056248856) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14295867589) (lf 8043744286519220420662) (lf 14295867589) (lf 14295867589)) (node (lf 15369789635) (lf 138002669437008) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 1044936279357980704) (lf 3195211) (lf 3195211))) (node (node (lf 10773348927598900822020) (lf 837768490630152220) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535388921925) (lf 9150548947436481200212) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906668748) (lf 7453232278088559411208) (lf 15906668748) (lf 15906668748)) (node (lf 3187075) (lf 108863999950918) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548883) (lf 963853892201398296) (lf 8560199081786545356862) (lf 548883)) (node (lf 11208532105) (lf 100063074762780) (lf 11208532105) (lf 11208532105)) (node (lf 8707800064226900869260) (lf 981902373625217110) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657386792662138960) (lf 909801897828368392) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 385035) (lf 1116991671687872523) (lf 385035) (lf 385035)) (node (lf 34638307581975) (lf 98963160465452) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775721031) (lf 1130496974085505032) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056379) (lf 720657310548230164) (lf 2056379) (lf 2056379))) (node (node (lf 118209782145171) (lf 1144040758250029158) (lf 118209782145171) (lf 118209782145171)) (node (lf 96114251522628260181950494) (lf 8412535051706494795828) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101305045) (lf 1130494776672829472) (lf 15101305045) (lf 15101305045)) (node (lf 3162395) (lf 7674755344256643710998) (lf 3162395) (lf 3162395))) (node (node (lf 2214846491) (lf 8412679151501408124952) (lf 2214846491) (lf 2214846491)) (node (lf 15503843527) (lf 963872581952913466) (lf 15503843527) (lf 15503843527)) (node (lf 61029942616135) (lf 1130517869235929162) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391835) (lf 891813892429758502) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409359877) (lf 112159246352412) (lf 1044946171204452426) (lf 1409359877)) (node (lf 1400875) (lf 963886874261880860) (lf 1400875) (lf 1400875)) (node (lf 16040730831) (lf 1117010363386036310) (lf 16040730831) (lf 16040730831)) (node (lf 2023635) (lf 7010429357724455305228) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 954865384644313146) (lf 1812111379) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 1026922976333217836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 972895731106496662) (lf 1130494775330652172) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1153061709118619838) (lf 7969903248337021779988) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 48930482233353) (lf 83570400133144) (lf 48930482233353) (lf 48930482233353)) (node (lf 140750240546976) (lf 8412670159695316156468) (lf 140750240546976) (lf 140750240546976)) (node (lf 105785658228184424664121374) (lf 137999715909668) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326247) (lf 7453232287984164061210) (lf 3326247) (lf 3326247))) (node (node (lf 855771900802187414) (lf 1026904285038542872) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 14564237449) (lf 9371981919621785370682) (lf 14564237449) (lf 14564237449)) (node (lf 135805189808295) (lf 7453115184498247565320) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506533) (lf 8560226090190170095654) (lf 3506533) (lf 3506533)))) (node (node (node (lf 319495) (lf 139646432673803) (lf 319495) (lf 319495)) (node (lf 1351104630041640972) (lf 119853881704476) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1728595) (lf 1144034160576118874) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 7969687071156861091852) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801155093) (lf 116557293158484) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622837) (lf 1026937269984591916) (lf 16711622837) (lf 16711622837)) (node (lf 123709622509781) (lf 1130512368053829652) (lf 123709622509781) (lf 123709622509781)) (node (lf 3318163) (lf 7305649325995941199894) (lf 3318163) (lf 3318163))) (node (node (lf 6789122479188201341064) (lf 1143997876691894296) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15235375299) (lf 7896044233139708969014) (lf 15235375299) (lf 15235375299)) (node (lf 1013430876934635680) (lf 1130511270018580522) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3309887) (lf 1044919782925385754) (lf 3309887) (lf 3309887))) (node (node (lf 2886000675) (lf 112155286667292) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 9150611993433217990732) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16712016103) (lf 675614717204676616) (lf 16712016103) (lf 16712016103)) (node (lf 3359091) (lf 8781695107665167712298) (lf 3359091) (lf 3359091)))) (node (node (node (lf 221195) (lf 954862086109429812) (lf 221195) (lf 221195)) (node (lf 12550856883) (lf 1144040757645852700) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 9150621013826612281444) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 8560226075896518934540) (lf 16577781943) (lf 16577781943))) (node (node (lf 954862087049461892) (lf 1144034161180262490) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1126004372998013082) (lf 1144037459110920236) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9150593986187843240088) (lf 137998776385558) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3293453) (lf 1044936278686892054) (lf 3293453) (lf 3293453))) (node (node (lf 120409073901723) (lf 9150422813661565763608) (lf 120409073901723) (lf 120409073901723)) (node (lf 14295801989) (lf 9371909859828724056118) (lf 14295801989) (lf 14295801989)) (node (lf 1035953273856082082) (lf 1130511271360757822) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375437) (lf 8560172043696106668064) (lf 3375437) (lf 3375437))) (node (node (lf 15369412773) (lf 981883680853491740) (lf 15369412773) (lf 15369412773)) (node (lf 1495239061920104460) (lf 8412724220483030745172) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826572574823) (lf 7969759126551875895304) (lf 69826572574823) (lf 69826572574823)) (node (lf 3383707) (lf 972888582535184458) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 1035911486239457304) (lf 909835982688829510) (lf 1204357)) (node (lf 1908903) (lf 1008908577555300380) (lf 1908903) (lf 1908903)) (node (lf 5436465227) (lf 8412724221582542372950) (lf 5436465227) (lf 5436465227)) (node (lf 202317723664464) (lf 972852292611670024) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 1302663) (lf 837769590141796363) (lf 1302663) (lf 1302663)) (node (lf 11437512780695877238806) (lf 837769590141796396) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641470487) (lf 1130514566271811592) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105581) (lf 747678908312502292) (lf 2105581) (lf 2105581))) (node (node (lf 7896026205551489900678) (lf 136348502524016) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819292319) (lf 7822257255745224917044) (lf 12819292319) (lf 12819292319)) (node (lf 53332690034775) (lf 1130511269347491872) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326235) (lf 936831192174034966) (lf 3326235) (lf 3326235))) (node (node (lf 2080595991) (lf 9150548914451132366872) (lf 2080595991) (lf 2080595991)) (node (lf 14027382981) (lf 8486484160886587736122) (lf 14027382981) (lf 14027382981)) (node (lf 61029808365607) (lf 138002668699728) (lf 61029808365607) (lf 61029808365607)) (node (lf 3211615) (lf 101166210596902) (lf 3211615) (lf 3211615)))) (node (node (node (lf 4630814725) (lf 117653515763723) (lf 1071971067906211920) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 1035944469373550620) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1071971074416656582) (lf 8486511200076538052698) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2056371) (lf 7674512144379207122956) (lf 2056371) (lf 2056371))) (node (node (lf 10134659219) (lf 1008908580172857402) (lf 10134659219) (lf 10134659219)) (node (lf 12416639157) (lf 1116994970222805036) (lf 12416639157) (lf 12416639157)) (node (lf 1108003719927611542) (lf 1130511268005314572) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2105599) (lf 8781623037976501747732) (lf 2105599) (lf 2105599))) (node (node (lf 10330573015638421438472) (lf 819738698689380376) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 5033746499) (lf 8412679166894570913844) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018385) (lf 138001058676774) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260715) (lf 7453340374375221149722) (lf 3260715) (lf 3260715))) (node (node (lf 53328528744465) (lf 1035911484293300248) (lf 53328528744465) (lf 53328528744465)) (node (lf 1044953874766020804) (lf 1116994970223247418) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 9076843046387410583718) (lf 828743704423596040) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391851) (lf 8781695105466144456742) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1368199) (lf 102258474057735) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 123152416636956) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 8486529217773582450784) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 7453223273088327909388) (lf 8523800631) (lf 8523800631))) (node (node (lf 83418980732527781374738436) (lf 1008923973335646294) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711622809) (lf 1144030862041055276) (lf 16711622809) (lf 16711622809)) (node (lf 15101272279) (lf 1130534358286712852) (lf 15101272279) (lf 15101272279)) (node (lf 3547567) (lf 7453232285785140805654) (lf 3547567) (lf 3547567))) (node (node (lf 7969822190145161560200) (lf 8412526029114077249560) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 55531042086981) (lf 837769593363054646) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 1130522265135022122) (lf 1859683) (lf 1859683)) (node (lf 3178821) (lf 7453232291282698944544) (lf 3178821) (lf 3178821))) (node (node (lf 11476967587) (lf 123151745122332) (lf 11476967587) (lf 11476967587)) (node (lf 120410282221763) (lf 1117004865827848268) (lf 120410282221763) (lf 120410282221763)) (node (lf 1908965) (lf 8559982879317617229832) (lf 1908965) (lf 1908965)) (node (lf 3252619) (lf 972881985465417790) (lf 3252619) (lf 3252619)))) (node (node (node (lf 42334217805837) (lf 981883683873701940) (lf 42334217805837) (lf 42334217805837)) (node (lf 3557187621) (lf 136347495825436) (lf 3557187621) (lf 3557187621)) (node (lf 12544182333624451366932) (lf 1144039658134306916) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1693419988264484952) (lf 5903633724897170210836) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 30238650343447) (lf 123154362925152) (lf 30238650343447) (lf 30238650343447)) (node (lf 483357) (lf 1117018059967332396) (lf 483357) (lf 483357)) (node (lf 1558297154224275530) (lf 1130494776270176282) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260687) (lf 855766398881218582) (lf 3260687) (lf 3260687))) (node (node (lf 119859250970779) (lf 918817894384107544) (lf 119859250970779) (lf 119859250970779)) (node (lf 1630279) (lf 9371981917422762115126) (lf 1630279) (lf 1630279)) (node (lf 1603338648727339076) (lf 1130517868430622782) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244369) (lf 7969903254934091546656) (lf 3244369) (lf 3244369))) (node (node (lf 56628540137507) (lf 98963160465436) (lf 56628540137507) (lf 56628540137507)) (node (lf 121510062301387) (lf 1026937270790029396) (lf 121510062301387) (lf 121510062301387)) (node (lf 69826438324303) (lf 972878683709308936) (lf 69826438324303) (lf 69826438324303)) (node (lf 83571943604235) (lf 1071971072872398928) (lf 83571943604235) (lf 83571943604235)))))) (node (node (node (node (node (lf 155653) (lf 83564762955787) (lf 130854232637534) (lf 155653)) (node (lf 10847144912193109417990) (lf 918834384642424860) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 121510062301381) (lf 1117009263874359380) (lf 121510062301381) (lf 121510062301381)) (node (lf 140203773452495) (lf 7969849198544423469064) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13691363460) (lf 1026919677798285323) (lf 13691363460) (lf 13691363460)) (node (lf 1098979476296319140) (lf 918833285130780716) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311307415701) (lf 136347495825514) (lf 119311307415701) (lf 119311307415701)) (node (lf 136904835801273) (lf 675621314274443284) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 84023517438318590189256710) (lf 1035953267681312868) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576148511) (lf 7517061164) (lf 34638576148511) (lf 34638576148511)) (node (lf 1126020867820241050) (lf 1130512368456482842) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3211543) (lf 7674728322658879438870) (lf 3211543) (lf 3211543))) (node (node (lf 2214830107) (lf 8486457120597125791768) (lf 2214830107) (lf 2214830107)) (node (lf 12027736550504384708614) (lf 8265060181606887161914) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9003074085041039229124) (lf 1130512371275055172) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3473749) (lf 7453232293481722200100) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597575) (lf 2953019403) (lf 972886377472131142) (lf 1597575)) (node (lf 1908901) (lf 1116994970222805020) (lf 1908901) (lf 1908901)) (node (lf 6375989323) (lf 1026938370301657174) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 5534689831825006821388) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 1008906378532012043) (lf 2214731789) (lf 2214731789)) (node (lf 101717107859607) (lf 100062672109612) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511405016791359471638) (lf 1130534357481406472) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 69826438225983) (lf 1044936278552674324) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 48929945346069) (lf 819738698689249304) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564857) (lf 7822338320538517733428) (lf 1564857) (lf 1564857)) (node (lf 69825498701903) (lf 137999447474208) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195173) (lf 1044917583902130198) (lf 3195173) (lf 3195173))) (node (node (lf 6375858207) (lf 9371927857734559154200) (lf 6375858207) (lf 6375858207)) (node (lf 15638077639) (lf 9371954898024021098554) (lf 15638077639) (lf 15638077639)) (node (lf 108203214782563847118798886) (lf 138004279394398) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440993) (lf 7453376409769309945894) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221601413) (lf 126452897726492) (lf 13221601413) (lf 13221601413)) (node (lf 1400994) (lf 981902372551442460) (lf 1400994) (lf 1400994)) (node (lf 12396644407632502292496) (lf 8486529214475047567450) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2040053) (lf 828744804203675660) (lf 2040053) (lf 2040053))) (node (node (lf 12013723795) (lf 1144016568389681163) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 1035940071326973996) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769431) (lf 1130534357749841932) (lf 66526963769431) (lf 66526963769431)) (node (lf 3187075) (lf 8781343815899115896854) (lf 3187075) (lf 3187075))) (node (node (lf 88520954929289) (lf 981868287690637336) (lf 88520954929289) (lf 88520954929289)) (node (lf 13624713411) (lf 1008905280094470196) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457250336) (lf 1130517866820010022) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391797) (lf 7674755346455666966554) (lf 3391797) (lf 3391797))) (node (node (lf 15100813471) (lf 1143997876692402200) (lf 15100813471) (lf 15100813471)) (node (lf 1044953874766004360) (lf 8265105227498765598796) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 66527500755045) (lf 828744803935240200) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309935) (lf 7453376411968333201450) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9739988966106397196292) (lf 136348502523948) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3959873587) (lf 125351439925276) (lf 3959873587) (lf 3959873587)) (node (lf 14698586323) (lf 1035951067114553440) (lf 14698586323) (lf 14698586323)) (node (lf 16712130791) (lf 909828289194442764) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108257235077) (lf 1117010364392734806) (lf 117108257235077) (lf 117108257235077)) (node (lf 3959775259) (lf 1117010363385823276) (lf 3959775259) (lf 3959775259)) (node (lf 15101272277) (lf 1130496975025029142) (lf 15101272277) (lf 15101272277)) (node (lf 3260681) (lf 7453250300183650320406) (lf 3260681) (lf 3260681))) (node (node (lf 50029859659795) (lf 7896026202248525037592) (lf 50029859659795) (lf 50029859659795)) (node (lf 14295802051) (lf 8265096208204882935862) (lf 14295802051) (lf 14295802051)) (node (lf 6913024067) (lf 138001998348358) (lf 6913024067) (lf 6913024067)) (node (lf 3260743) (lf 909828290536620064) (lf 3260743) (lf 3260743))) (node (node (lf 55528894341157) (lf 136347495268380) (lf 55528894341157) (lf 55528894341157)) (node (lf 119860459299010) (lf 8486466160781729382484) (lf 119860459299010) (lf 119860459299010)) (node (lf 1630363545428901930) (lf 7453223270889304653832) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3473785) (lf 909835988728627270) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 286731) (lf 837753102634795032) (lf 7674755366246876266558) (lf 286731)) (node (lf 1035927981061849222) (lf 1026920777309929500) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323533) (lf 8265123247394833252438) (lf 130306155323533) (lf 130306155323533)) (node (lf 139654017630414) (lf 891787499318853640) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 253969) (lf 98965107114036) (lf 253969) (lf 253969)) (node (lf 1499191) (lf 1008905279020367916) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 1130488177992351752) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445854496202495295672) (lf 828750302298767380) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 100615985504407) (lf 1144039658738401380) (lf 100615985504407) (lf 100615985504407)) (node (lf 11732412989545260630046) (lf 139646433361964) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101305051) (lf 1130531060154433562) (lf 15101305051) (lf 15101305051)) (node (lf 3408153) (lf 7969885235038023893014) (lf 3408153) (lf 3408153))) (node (node (lf 2214830093) (lf 9371900836136794882072) (lf 2214830093) (lf 2214830093)) (node (lf 14430036163) (lf 9150539925943575281722) (lf 14430036163) (lf 14430036163)) (node (lf 9003074085041038983332) (lf 1130517868967493702) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408215) (lf 7969903257133114802212) (lf 3408215) (lf 3408215)))) (node (node (node (lf 873787397950718084) (lf 100059182235659) (lf 936859779476357194) (lf 873787397950718084)) (node (lf 1908921) (lf 112157702848540) (lf 1908921) (lf 1908921)) (node (lf 7449862223) (lf 9150621006130030886998) (lf 7449862223) (lf 7449862223)) (node (lf 2056437) (lf 6124985642184786214924) (lf 2056437) (lf 2056437))) (node (node (lf 5436088337) (lf 1116992772206690358) (lf 5436088337) (lf 5436088337)) (node (lf 7010591510958326464662) (lf 954865381221548076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 1130488178260787212) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310388927) (lf 7453376399873705295892) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 18143619751945) (lf 1026904284635299864) (lf 18143619751945) (lf 18143619751945)) (node (lf 1515681) (lf 9371864822732938641460) (lf 1515681) (lf 1515681)) (node (lf 69825364451407) (lf 1130507971080994852) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227943) (lf 7969714100451206758426) (lf 3227943) (lf 3227943))) (node (node (lf 10671579287) (lf 9150593950447406153752) (lf 10671579287) (lf 10671579287)) (node (lf 14564335813) (lf 9150611983537613340730) (lf 14564335813) (lf 14564335813)) (node (lf 135805726941383) (lf 5534653800828964536328) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391845) (lf 7969903258232626429990) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1105927) (lf 136348502523932) (lf 1105927) (lf 1105927)) (node (lf 3020251173) (lf 117654858416156) (lf 3020251173) (lf 3020251173)) (node (lf 15101206735) (lf 1035947768579670106) (lf 15101206735) (lf 15101206735)) (node (lf 2023543) (lf 7674521151578461880332) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 1008922873824018516) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 1144026463994478636) (lf 12416622745) (lf 12416622745)) (node (lf 53332287332377) (lf 1130494775867523092) (lf 53332287332377) (lf 53332287332377)) (node (lf 3252619) (lf 720658410059857942) (lf 3252619) (lf 3252619))) (node (node (lf 119307817394325) (lf 83569997611032) (lf 119307817394325) (lf 119307817394325)) (node (lf 14161600707) (lf 1035926877858742324) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961569) (lf 1130534359494672422) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162431) (lf 8781559990880253329434) (lf 3162431) (lf 3162431))) (node (node (lf 2617548835) (lf 98959536521244) (lf 2617548835) (lf 2617548835)) (node (lf 58829979607107) (lf 1008918474234003532) (lf 58829979607107) (lf 58829979607107)) (node (lf 15638257893) (lf 7453160220494521352200) (lf 15638257893) (lf 15638257893)) (node (lf 3441009) (lf 909820589526040618) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1122437) (lf 837768495797583924) (lf 1122437) (lf 1122437)) (node (lf 12550840499) (lf 126450951569436) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 1144037459111051360) (lf 14430134467) (lf 14430134467)) (node (lf 17114783959) (lf 7453340366678639755276) (lf 17114783959) (lf 17114783959))) (node (node (lf 954846693886673028) (lf 1035947770123173978) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911211163) (lf 123152416636972) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272217) (lf 1130512368188047382) (lf 15101272217) (lf 15101272217)) (node (lf 3195149) (lf 936849887629803542) (lf 3195149) (lf 3195149))) (node (node (lf 85232590831888008332066826) (lf 7527109335172172431384) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15369609413) (lf 8265105215404137693238) (lf 15369609413) (lf 15369609413)) (node (lf 15369789603) (lf 138003206307928) (lf 15369789603) (lf 15369789603)) (node (lf 3244363) (lf 1071957877122252832) (lf 3244363) (lf 3244363))) (node (node (lf 12148056227) (lf 918833285130780700) (lf 12148056227) (lf 12148056227)) (node (lf 44535388921869) (lf 9371909876321398472788) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 7969741112153366380552) (lf 1957999) (lf 1957999)) (node (lf 3219847) (lf 1044943977549987910) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548899) (lf 1008889888475185176) (lf 972881979425620030) (lf 548899)) (node (lf 15637733541) (lf 1144014369366392860) (lf 15637733541) (lf 15637733541)) (node (lf 8707854109071898132620) (lf 981902374027870294) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 202317723713640) (lf 8560199052099731406856) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 385031) (lf 1144013270459334708) (lf 385031) (lf 385031)) (node (lf 65425170161703) (lf 98963563118636) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232775720983) (lf 138001058430984) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105595) (lf 7305658332095684329492) (lf 2105595) (lf 2105595))) (node (node (lf 6715326495144419672198) (lf 1144040757645852683) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819325111) (lf 8486322028001467220020) (lf 12819325111) (lf 12819325111)) (node (lf 15101305037) (lf 1130496975696117792) (lf 15101305037) (lf 15101305037)) (node (lf 3195163) (lf 7969903249436533407766) (lf 3195163) (lf 3195163))) (node (node (lf 2214846487) (lf 8486466127796380549144) (lf 2214846487) (lf 2214846487)) (node (lf 15503909063) (lf 9371909862027747311674) (lf 15503909063) (lf 15503909063)) (node (lf 61029942616103) (lf 1130522267282505802) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440987) (lf 909828290939273254) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483101701) (lf 116557292929052) (lf 1071967769371328586) (lf 2483101701)) (node (lf 58827026571307) (lf 981901273039798300) (lf 58827026571307) (lf 58827026571307)) (node (lf 13893198023) (lf 1144031961552912470) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 7231790286609372577804) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 954865381221548043) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 1035930175722176556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108004270019068054) (lf 1130496974353940492) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153061709118554302) (lf 909808494898135060) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10330573015638421454868) (lf 1116976278524887064) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1597507) (lf 8486457135990288580660) (lf 1597507) (lf 1597507)) (node (lf 105785658228184424395685918) (lf 1130531060825522212) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162411) (lf 7453250302382673575962) (lf 3162411) (lf 3162411))) (node (node (lf 1318945) (lf 1026904285441196056) (lf 1318945) (lf 1318945)) (node (lf 15638143185) (lf 102262098444346) (lf 15638143185) (lf 15638143185)) (node (lf 9076870068535266394310) (lf 8559919828922833928200) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457383) (lf 972868785286086694) (lf 3457383) (lf 3457383)))) (node (node (node (lf 581639) (lf 98965106622508) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 1117012562409111580) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 1117012562409291866) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 828750301761896460) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801187861) (lf 1117009264881107028) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515673) (lf 116555346772012) (lf 1515673) (lf 1515673)) (node (lf 14564384981) (lf 1130514567077117972) (lf 14564384981) (lf 14564384981)) (node (lf 3350935) (lf 828753600967917590) (lf 3350935) (lf 3350935))) (node (node (lf 7969714099905612644488) (lf 6862999526919656341528) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8338874188302428700867) (lf 8043618185729653817398) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153045214430691488) (lf 1130512369530224682) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3350935) (lf 7453223284083444187168) (lf 3350935) (lf 3350935))) (node (node (lf 3422871587) (lf 116553870049308) (lf 3422871587) (lf 3422871587)) (node (lf 99740291233317385788735498) (lf 1035940071595622476) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1908967) (lf 8559964864919107715080) (lf 1908967) (lf 1908967)) (node (lf 3391859) (lf 891817192172601406) (lf 3391859) (lf 3391859)))) (node (node (node (lf 352267) (lf 954862082686615563) (lf 352267) (lf 352267)) (node (lf 12550824099) (lf 7517061148) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 9371981942711529554020) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 8560262104693537964044) (lf 16577650871) (lf 16577650871))) (node (node (lf 954862087250813060) (lf 1026943869403299936) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1126002723126591642) (lf 1035953265466703916) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1794139) (lf 1130534358420930582) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 1071957876451164182) (lf 3162383) (lf 3162383))) (node (node (lf 120409073868947) (lf 9371783742546483036184) (lf 120409073868947) (lf 120409073868947)) (node (lf 15369543813) (lf 8265123229802647207990) (lf 15369543813) (lf 15369543813)) (node (lf 1876069) (lf 1130512370872401982) (lf 1876069) (lf 1876069)) (node (lf 3391821) (lf 7453376406470775062560) (lf 3391821) (lf 3391821))) (node (node (lf 15369281669) (lf 1008905279020367900) (lf 15369281669) (lf 15369281669)) (node (lf 1495237412451287052) (lf 1008922872280514644) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856897103) (lf 882806691161735176) (lf 62129856897103) (lf 62129856897103)) (node (lf 3408255) (lf 111063023206474) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335429) (lf 83571944325144) (lf 8560199086184591867974) (lf 1335429)) (node (lf 12416508041) (lf 1026922976333217820) (lf 12416508041) (lf 12416508041)) (node (lf 5436465223) (lf 8486511197877514797142) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 8560262102494514708488) (lf 974947) (lf 974947))) (node (node (lf 1695879) (lf 954863182198259723) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503480342) (lf 918834384642424876) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 47834326425623) (lf 1130517864806744072) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105565) (lf 7453250299084138692628) (lf 2105565) (lf 2105565))) (node (node (lf 7896026205551422750854) (lf 139647037456496) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114325175) (lf 8264979113515059462196) (lf 17114325175) (lf 17114325175)) (node (lf 69825498701915) (lf 1130512368859136032) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440925) (lf 8560226081394077073430) (lf 3440925) (lf 3440925))) (node (node (lf 4228112411) (lf 9371909843336049639448) (lf 4228112411) (lf 4228112411)) (node (lf 14564253893) (lf 981886980462428218) (lf 14564253893) (lf 14564253893)) (node (lf 56631493189671) (lf 1130531063778312272) (lf 56631493189671) (lf 56631493189671)) (node (lf 3277151) (lf 1044936279760633894) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9463472261) (lf 119852807454731) (lf 8781695128555888640080) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 116555346771996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 1008926170412744794) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 7969660049559096819724) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 1035930177937129530) (lf 10403094675) (lf 10403094675)) (node (lf 101717107974297) (lf 954875276826345516) (lf 101717107974297) (lf 101717107974297)) (node (lf 1777753) (lf 1130512367516958732) (lf 1777753) (lf 1777753)) (node (lf 17249018081) (lf 6272586621870053474326) (lf 17249018081) (lf 17249018081))) (node (node (lf 88520954929301) (lf 837753097467297816) (lf 88520954929301) (lf 88520954929301)) (node (lf 5570617411) (lf 8486466143189543338036) (lf 5570617411) (lf 5570617411)) (node (lf 53332690018337) (lf 1130507971215212582) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309867) (lf 855768597904474138) (lf 3309867) (lf 3309867))) (node (node (lf 10625473221738958618640) (lf 1035911484695953432) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 972891882010476680) (lf 1144016568390123578) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 9076870068535266164902) (lf 7453151213295266594824) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3441003) (lf 909828291207708714) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1630343) (lf 112159246352428) (lf 1630343) (lf 1630343)) (node (lf 7449468967) (lf 123152819290140) (lf 7449468967) (lf 7449468967)) (node (lf 5839151171) (lf 1026943867859796064) (lf 5839151171) (lf 5839151171)) (node (lf 7986798679) (lf 7453232280287582666764) (lf 7986798679) (lf 7986798679))) (node (node (lf 99516071190675) (lf 1008923970718318603) (lf 99516071190675) (lf 99516071190675)) (node (lf 1531963) (lf 1008923970718318636) (lf 1531963) (lf 1531963)) (node (lf 123709622509721) (lf 1130488178931875862) (lf 123709622509721) (lf 123709622509721)) (node (lf 3383707) (lf 7969741119849947774998) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 8486313005409049673752) (lf 1269787) (lf 1269787)) (node (lf 46734412128261) (lf 9150422830154240180278) (lf 46734412128261) (lf 46734412128261)) (node (lf 6913040483) (lf 138000118562858) (lf 6913040483) (lf 6913040483)) (node (lf 3195205) (lf 747685505382268960) (lf 3195205) (lf 3195205))) (node (node (lf 11476983971) (lf 125351036813340) (lf 11476983971) (lf 11476983971)) (node (lf 120410416439491) (lf 1117004865827897420) (lf 120410416439491) (lf 120410416439491)) (node (lf 2040041) (lf 828750301493461000) (lf 2040041) (lf 2040041)) (node (lf 3375481) (lf 104465953439806) (lf 3375481) (lf 3375481)))) (node (node (node (lf 80999653353768227677749252) (lf 981883680853491723) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3557072917) (lf 139646433361948) (lf 3557072917) (lf 3557072917)) (node (lf 1531270608053633044) (lf 9372063007504822370404) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 206716307161192) (lf 6124994653782087483412) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 47832447000599) (lf 1117015861950873696) (lf 47832447000599) (lf 47832447000599)) (node (lf 434221) (lf 1144039658134208556) (lf 434221) (lf 434221)) (node (lf 1558297154224275482) (lf 1130496975293464602) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293455) (lf 8560145016600784257046) (lf 3293455) (lf 3293455))) (node (node (lf 119859250946194) (lf 9150503878454858579992) (lf 119859250946194) (lf 119859250946194)) (node (lf 56630151012419) (lf 1144014369366818870) (lf 56630151012419) (lf 56630151012419)) (node (lf 1603338648727339044) (lf 1130522266477199422) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3342673) (lf 909815091967901728) (lf 3342673) (lf 3342673))) (node (node (lf 56628540203047) (lf 98963563118620) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306155323595) (lf 9150611997831264501844) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826438324271) (lf 101164197330952) (lf 69826438324271) (lf 69826438324271)) (node (lf 9059926027) (lf 118759604600920) (lf 9059926027) (lf 9059926027)))))) (node (node (node (node (node (lf 286725) (lf 83571943768088) (lf 1071984267011932264) (lf 286725)) (node (lf 88859811120685952352403462) (lf 954863182198259740) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323589) (lf 1144030862041235540) (lf 130306155323589) (lf 130306155323589)) (node (lf 17047609574) (lf 7453367386077380771848) (lf 17047609574) (lf 17047609574))) (node (node (lf 13691363460) (lf 1035926879402246196) (lf 13691363460) (lf 13691363460)) (node (lf 1098979476296319124) (lf 954862082686615596) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9003002018649834406084) (lf 1144050653250650218) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445854497302812360888) (lf 7453178241490100633620) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 84023517546408279848181766) (lf 125353386180708) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823216705591) (lf 136347495776300) (lf 69823216705591) (lf 69823216705591)) (node (lf 1126020867820175514) (lf 1130514567479771162) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3227927) (lf 882787996645490710) (lf 3227927) (lf 3227927))) (node (node (lf 15944730714125) (lf 954846691000483864) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736550504854511622) (lf 9150503897146556252218) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9003074085041039229092) (lf 138001863393348) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3490133) (lf 7453250307880231714852) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335443) (lf 98965106622492) (lf 1044943972181196870) (lf 1335443)) (node (lf 12416491657) (lf 1144016568389681180) (lf 12416491657) (lf 12416491657)) (node (lf 7449731147) (lf 9150611998930776129622) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 5682263784414951669772) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 1026920779659116598) (lf 5435957261) (lf 5435957261)) (node (lf 105015642742935) (lf 100063074762796) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748167) (lf 1103463281961631756) (lf 119311441748167) (lf 119311441748167)) (node (lf 1720444884563640414) (lf 7453340371076686266388) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 18143619768329) (lf 837753097467166744) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819308705) (lf 7896125296833490157620) (lf 12819308705) (lf 12819308705)) (node (lf 69825498701855) (lf 1130534359092019232) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227941) (lf 1071939182069006358) (lf 3227941) (lf 3227941))) (node (node (lf 10805829787) (lf 8412724187497681911832) (lf 10805829787) (lf 10805829787)) (node (lf 14027382921) (lf 8486529196882861523002) (lf 14027382921) (lf 14027382921)) (node (lf 131407143526599) (lf 138004682096734) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490145) (lf 7969885243834116915238) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074183301) (lf 126450682527755) (lf 11074183301) (lf 11074183301)) (node (lf 1523883) (lf 1008923970718318620) (lf 1523883) (lf 1523883)) (node (lf 12396716465226540220432) (lf 1026940569324912730) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007269) (lf 7231799293808627335180) (lf 2007269) (lf 2007269))) (node (node (lf 14161207443) (lf 1117004866834595916) (lf 14161207443) (lf 14161207443)) (node (lf 12416639129) (lf 112157300195372) (lf 12416639129) (lf 12416639129)) (node (lf 53332287348761) (lf 1130485979774369812) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195139) (lf 828750302432985110) (lf 3195139) (lf 3195139))) (node (node (lf 101715631349911) (lf 1008889885857513496) (lf 101715631349911) (lf 101715631349911)) (node (lf 14161584323) (lf 8486529193584326639668) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738332016672) (lf 1130522264866586662) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3359031) (lf 7969903251635556663322) (lf 3359031) (lf 3359031))) (node (node (lf 15100813465) (lf 1116976278525575192) (lf 15100813465) (lf 15100813465)) (node (lf 1663051) (lf 963882477557563468) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 7010438362724686807048) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342703) (lf 8781541985277836836906) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1188959098322862084) (lf 819754091852234759) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3691405331) (lf 125351842578460) (lf 3691405331) (lf 3691405331)) (node (lf 14295916739) (lf 9371981940512506298464) (lf 14295916739) (lf 14295916739)) (node (lf 16712130775) (lf 936849886958714892) (lf 16712130775) (lf 16712130775))) (node (node (lf 117110136316053) (lf 1144031962157006934) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638576050203) (lf 1144031961552699436) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885013) (lf 138001058545686) (lf 16711885013) (lf 16711885013)) (node (lf 3293449) (lf 882806692101259286) (lf 3293449) (lf 3293449))) (node (node (lf 50031738740763) (lf 8412535036313332006936) (lf 50031738740763) (lf 50031738740763)) (node (lf 15369543875) (lf 954863184077553718) (lf 15369543875) (lf 15369543875)) (node (lf 7181459523) (lf 134703731900490) (lf 7181459523) (lf 7181459523)) (node (lf 3293511) (lf 972878685319921696) (lf 3293511) (lf 3293511))) (node (node (lf 10773132750418740527108) (lf 139646432804892) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 119860593516738) (lf 963886875604074580) (lf 119860593516738) (lf 119860593516738)) (node (lf 1630361895557480490) (lf 828753600028393480) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3506553) (lf 936857586492899398) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548875) (lf 954846692946640920) (lf 7969903271426765963326) (lf 548875)) (node (lf 1368229) (lf 1035927976698888220) (lf 1368229) (lf 1368229)) (node (lf 8707854109071898132676) (lf 8412697199984778100822) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139654017630414) (lf 7674755336560062316552) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 385041) (lf 98963563118603) (lf 385041) (lf 385041)) (node (lf 34638307680295) (lf 1026919677798285356) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002018649834291348) (lf 1130491476527284232) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2089211) (lf 7453205263087864905748) (lf 2089211) (lf 2089211))) (node (node (lf 118208171548823) (lf 126452897808486) (lf 118208171548823) (lf 118208171548823)) (node (lf 11732696719070832476190) (lf 1144050653250650156) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 14832853205) (lf 1130534358689366042) (lf 14832853205) (lf 14832853205)) (node (lf 3490073) (lf 891795195900248086) (lf 3490073) (lf 3490073))) (node (node (lf 10477894764999764770828) (lf 8043744270026546003992) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15503777987) (lf 8043744288718243676218) (lf 15503777987) (lf 15503777987)) (node (lf 1892455) (lf 138001997611078) (lf 1892455) (lf 1892455)) (node (lf 3424599) (lf 8781695104366632828964) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1089541) (lf 102263641554972) (lf 8560226109981379395658) (lf 1089541)) (node (lf 1908873) (lf 1117004865827602460) (lf 1908873) (lf 1908873)) (node (lf 14027448523) (lf 9371981935014948159574) (lf 14027448523) (lf 14027448523)) (node (lf 2056439) (lf 6272559594774731063308) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 1144014369970962486) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 963872580610506796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415255) (lf 1130491476795719692) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153061709118619886) (lf 891794096388620308) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 48930482233365) (lf 1035911484024258584) (lf 48930482233365) (lf 48930482233365)) (node (lf 2105529) (lf 7896161325630509187124) (lf 2105529) (lf 2105529)) (node (lf 69825364418639) (lf 1130512369127571492) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260711) (lf 8560009910810986151962) (lf 3260711) (lf 3260711))) (node (node (lf 12819095707) (lf 9371954879332323426328) (lf 12819095707) (lf 12819095707)) (node (lf 15638077637) (lf 1035930175990972474) (lf 15638077637) (lf 15638077637)) (node (lf 135805726941351) (lf 5682227753418909384712) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424613) (lf 909818390502785062) (lf 3424613) (lf 3424613)))) (node (node (node (lf 73735) (lf 136347495137291) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 117655261069340) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206733) (lf 9371981937213971415130) (lf 15101206733) (lf 15101206733)) (node (lf 8523817079) (lf 6272586616372495335436) (lf 8523817079) (lf 8523817079))) (node (node (lf 29139004497941) (lf 1026937272333533268) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622837) (lf 963886874261880876) (lf 16711622837) (lf 16711622837)) (node (lf 66526426865689) (lf 1130496974890811412) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260675) (lf 8560009908611962896406) (lf 3260675) (lf 3260675))) (node (node (lf 119309428007061) (lf 83570400264216) (lf 119309428007061) (lf 119309428007061)) (node (lf 15235342531) (lf 1144013269855240244) (lf 15235342531) (lf 15235342531)) (node (lf 123709622460577) (lf 138001058709546) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244351) (lf 972862188216320026) (lf 3244351) (lf 3244351))) (node (node (lf 2885984291) (lf 100059182366748) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 8486529206778466173004) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638257893) (lf 7674521149379438624776) (lf 15638257893) (lf 15638257893)) (node (lf 3457393) (lf 8560199070791429079082) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1253513) (lf 837768490630152203) (lf 1253513) (lf 1253513)) (node (lf 12148170915) (lf 126451354222620) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 9372063005305799114848) (lf 14430134419) (lf 14430134419)) (node (lf 17114783927) (lf 8560172032700990390284) (lf 17114783927) (lf 17114783927))) (node (node (lf 954862087250813074) (lf 119855828041818) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1126004372998078634) (lf 123152819290156) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 136904298930329) (lf 1130514567211335702) (lf 136904298930329) (lf 136904298930329)) (node (lf 3244301) (lf 972878684648833046) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897477251082) (lf 8043618169236979400728) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13758931077) (lf 8486466144289054965814) (lf 13758931077) (lf 13758931077)) (node (lf 15504007363) (lf 16845832286) (lf 15504007363) (lf 15504007363)) (node (lf 3260747) (lf 7453340377673756033056) (lf 3260747) (lf 3260747))) (node (node (lf 15369281699) (lf 954862082686615580) (lf 15369281699) (lf 15369281699)) (node (lf 42336231399437) (lf 981901274516242516) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929895) (lf 747672311242735624) (lf 62129856929895) (lf 62129856929895)) (node (lf 3416479) (lf 1071965575314260038) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008889885857349643) (lf 8781695121958818873412) (lf 77978150488493595035746308)) (node (lf 1515687) (lf 954865381221548060) (lf 1515687) (lf 1515687)) (node (lf 8707854109071898083468) (lf 9150566962934502342742) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 202317723713616) (lf 8781559980984648679432) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 647215) (lf 1144013269854748683) (lf 647215) (lf 647215)) (node (lf 11437260579116744491030) (lf 1116991671687872556) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 48934106488855) (lf 1130507969201946632) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056429) (lf 7453232284685629177876) (lf 2056429) (lf 2056429))) (node (node (lf 7895918115861830975622) (lf 7517061131) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819325087) (lf 819754095744565300) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 138001058627616) (lf 14832804045) (lf 14832804045)) (node (lf 3244315) (lf 909809594409762838) (lf 3244315) (lf 3244315))) (node (node (lf 4228128799) (lf 963853890255241240) (lf 4228128799) (lf 4228128799)) (node (lf 127008023044291) (lf 8265123232001670463546) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273252903) (lf 138002266046538) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473755) (lf 936849888703545382) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630585349) (lf 116553869918219) (lf 8781695125257353756746) (lf 4630585349)) (node (lf 58827831877675) (lf 1008922871206674460) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 9372062999808240975958) (lf 16040714443) (lf 16040714443)) (node (lf 2056419) (lf 7305577262904345001996) (lf 2056419) (lf 2056419))) (node (node (lf 3422740499) (lf 963872583899070522) (lf 3422740499) (lf 3422740499)) (node (lf 9076653868811560468630) (lf 102261695397932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076770979996205891734) (lf 138001058463756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249067257) (lf 972858889681436692) (lf 17249067257) (lf 17249067257))) (node (node (lf 10330573011789929414664) (lf 1143997876691763224) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4765294659) (lf 954862084565925940) (lf 4765294659) (lf 4765294659)) (node (lf 105785658223678075989245982) (lf 1130534359360454692) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195179) (lf 909828290133966874) (lf 3195179) (lf 3195179))) (node (node (lf 53328528777241) (lf 9150611964845915668504) (lf 53328528777241) (lf 53328528777241)) (node (lf 14564335753) (lf 1116994970223198266) (lf 14564335753) (lf 14564335753)) (node (lf 9076870068535266394278) (lf 5682263782215928414216) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309929) (lf 1044926379995152422) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1122439) (lf 98959536521227) (lf 1122439) (lf 1122439)) (node (lf 4228243499) (lf 1026943867054456860) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 1144034160576168026) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 7453205258689818394636) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801122309) (lf 1144030862645379156) (lf 46732801122309) (lf 46732801122309)) (node (lf 2039993) (lf 116555749425196) (lf 2039993) (lf 2039993)) (node (lf 136903762043093) (lf 1130517865612050452) (lf 136903762043093) (lf 136903762043093)) (node (lf 3482023) (lf 7010510428015306260502) (lf 3482023) (lf 3482023))) (node (node (lf 7969822186296669536392) (lf 7822230218754297856024) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1613893) (lf 8264979114614571089974) (lf 1613893) (lf 1613893)) (node (lf 1153045214430625952) (lf 1130514568553513002) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3547567) (lf 828753601639006240) (lf 3547567) (lf 3547567))) (node (node (lf 6644097059) (lf 117653515894812) (lf 6644097059) (lf 6644097059)) (node (lf 113813212455107) (lf 1035940071998275660) (lf 113813212455107) (lf 113813212455107)) (node (lf 16712016101) (lf 5903651732698609958920) (lf 16712016101) (lf 16712016101)) (node (lf 3424627) (lf 909831590682116158) (lf 3424627) (lf 3424627)))) (node (node (node (lf 614411) (lf 963869285364187188) (lf 614411) (lf 614411)) (node (lf 12550824083) (lf 136347495776284) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522516036) (lf 125351842627684) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 9372063017957162926262) (lf 1044912086343991308) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1237015) (lf 1035951068658057312) (lf 1237015) (lf 1237015)) (node (lf 483381) (lf 125351439925292) (lf 483381) (lf 483381)) (node (lf 52232909905947) (lf 1130491477735243802) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211535) (lf 7305766419586253045782) (lf 3211535) (lf 3211535))) (node (node (lf 102265185853586) (lf 7822338305145354944536) (lf 102265185853586) (lf 102265185853586)) (node (lf 117111747289221) (lf 9371927874227233570870) (lf 117111747289221) (lf 117111747289221)) (node (lf 55531981545509) (lf 1103492972131467326) (lf 55531981545509) (lf 55531981545509)) (node (lf 3490125) (lf 891800693458386976) (lf 3490125) (lf 3490125))) (node (node (lf 1026919682161262724) (lf 1026919677798285340) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1495239061920055308) (lf 9150593983432754987092) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129856897071) (lf 891813890416492552) (lf 62129856897071) (lf 62129856897071)) (node (lf 3441023) (lf 1044946176573243466) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597573) (lf 1116976279532273688) (lf 8781560015069509140550) (lf 1597573)) (node (lf 15637880999) (lf 1035930175722176540) (lf 15637880999) (lf 15637880999)) (node (lf 6376005711) (lf 1008923971792142422) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 8781623031379431981064) (lf 974931) (lf 974931))) (node (node (lf 1695903) (lf 963870384875814966) (lf 1695903) (lf 1695903)) (node (lf 101717107957911) (lf 963870381587218476) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641372183) (lf 1130522262853320712) (lf 52232641372183) (lf 52232641372183)) (node (lf 1941725) (lf 909828289731313684) (lf 1941725) (lf 1941725))) (node (node (lf 1253401) (lf 1144050653854679160) (lf 1253401) (lf 1253401)) (node (lf 17114325151) (lf 8412553066105004310580) (lf 17114325151) (lf 17114325151)) (node (lf 53332690001999) (lf 1103492970118201376) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178785) (lf 972859989193064470) (lf 3178785) (lf 3178785))) (node (node (lf 6375596059) (lf 8265123213309972791320) (lf 6375596059) (lf 6375596059)) (node (lf 15637995717) (lf 981886980865081402) (lf 15637995717) (lf 15637995717)) (node (lf 61029808136231) (lf 1130534362313244752) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 1071957877524906022) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 123154362794012) (lf 1071975465952723032) (lf 10000343173)) (node (lf 90068884532267570048622602) (lf 116555749425180) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 62128917192781) (lf 1008926170815397978) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859763) (lf 666609716973174796) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 102263641948218) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297269) (lf 963882476215304236) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287348821) (lf 1130514566540247052) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105593) (lf 7010456384819777716246) (lf 2105593) (lf 2105593))) (node (node (lf 84122774184073) (lf 918817891967926296) (lf 84122774184073) (lf 84122774184073)) (node (lf 6644359235) (lf 963869283820683316) (lf 6644359235) (lf 6644359235)) (node (lf 53332689952801) (lf 1130511269750145062) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375405) (lf 7453367395972985421850) (lf 3375405) (lf 3375405))) (node (node (lf 87046200935750735069642768) (lf 9150620972045170425880) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1044949476048404616) (lf 7896161338824648720460) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 9076870067985174806694) (lf 7969660047360073564168) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457387) (lf 101166479032362) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1122313) (lf 117656804573228) (lf 1122313) (lf 1122313)) (node (lf 7449600047) (lf 1117015860944044060) (lf 7449600047) (lf 7449600047)) (node (lf 5839151123) (lf 9150612004428334268512) (lf 5839151123) (lf 5839151123)) (node (lf 7986798647) (lf 7453250294686092181516) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108257235091) (lf 1026938371845161046) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228341811) (lf 1026938369496236076) (lf 4228341811) (lf 4228341811)) (node (lf 16711885015) (lf 1130491477466808342) (lf 16711885015) (lf 16711885015)) (node (lf 3178761) (lf 747680007824130070) (lf 3178761) (lf 3178761))) (node (node (lf 32437539397651) (lf 810731503327019032) (lf 32437539397651) (lf 32437539397651)) (node (lf 11953868503918561476612) (lf 9371783759039157452854) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7181475939) (lf 1130531061228175402) (lf 7181475939) (lf 7181475939)) (node (lf 3162439) (lf 7453250305681208459296) (lf 3162439) (lf 3162439))) (node (node (lf 15235113123) (lf 126450682658844) (lf 15235113123) (lf 15235113123)) (node (lf 981897982156300482) (lf 9372062994310682837068) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 61030076604459) (lf 7453205256490795139080) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408249) (lf 1044939579503476798) (lf 3408249) (lf 3408249)))) (node (node (node (lf 81000833945388945089052676) (lf 1008905281637974068) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1387137825643986964) (lf 1144050653250650140) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522401300) (lf 1117019159479009382) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 206716307161176) (lf 828744804740546580) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 47832446984211) (lf 1117015860944044043) (lf 47832446984211) (lf 47832446984211)) (node (lf 434205) (lf 126450951569452) (lf 434205) (lf 434205)) (node (lf 1558295504352788506) (lf 138001058578458) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326223) (lf 8781505945485701529622) (lf 3326223) (lf 3326223))) (node (node (lf 981886983952621714) (lf 7896161310237346398232) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 56630687883331) (lf 1116992771199991862) (lf 56630687883331) (lf 56630687883331)) (node (lf 1603336999258325028) (lf 138001460740158) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375445) (lf 8560199065293870940192) (lf 3375445) (lf 3375445))) (node (node (lf 10846928735012479320070) (lf 1116991671687872540) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724082829) (lf 1035944469642133588) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438291535) (lf 1044936277747367944) (lf 69826438291535) (lf 69826438291535)) (node (lf 98965106622475) (lf 1044953873154637912) (lf 98965106622475) (lf 98965106622475)))))) (node (node (node (node (node (lf 548869) (lf 810731504870522904) (lf 7453367415764194721854) (lf 548869)) (node (lf 15503515811) (lf 963870381587218460) (lf 15503515811) (lf 15503515811)) (node (lf 114912724033677) (lf 1117009263874408532) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040902862) (lf 8560172030501967134728) (lf 16040902862) (lf 16040902862))) (node (node (lf 1671309) (lf 98965107064884) (lf 1671309) (lf 1671309)) (node (lf 1098977826827436180) (lf 963869282075574316) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002018649834406036) (lf 1144050653250650224) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445854497302812229816) (lf 7969687075554907602964) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 84023517546408279781031942) (lf 125351842578443) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823216672815) (lf 139646433312812) (lf 69823216672815) (lf 69823216672815)) (node (lf 9224362949183415074970) (lf 1130517866014703642) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277079) (lf 7453376400973216923670) (lf 3277079) (lf 3277079))) (node (node (lf 1946378253) (lf 954846691403137048) (lf 1946378253) (lf 1946378253)) (node (lf 98531217821735768159698950) (lf 9371864826031473524794) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003056068993060733092) (lf 1130534361507938372) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3539285) (lf 909828290805055524) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597587) (lf 98959536390155) (lf 1071965570348073030) (lf 1597587)) (node (lf 15637717129) (lf 1026932871938015260) (lf 15637717129) (lf 15637717129)) (node (lf 6375989319) (lf 9371972927815693402198) (lf 6375989319) (lf 6375989319)) (node (lf 1666396739890462770) (lf 5903624713299868942348) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214731785) (lf 1035927978913873974) (lf 2214731785) (lf 2214731785)) (node (lf 135802505322647) (lf 1116992771199516716) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441748119) (lf 1130484879725854732) (lf 119311441748119) (lf 119311441748119)) (node (lf 1720444884563640382) (lf 7969849205141493235732) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 48930482233367) (lf 954846689523630104) (lf 48930482233367) (lf 48930482233367)) (node (lf 1564833) (lf 8412634130898297126964) (lf 1564833) (lf 1564833)) (node (lf 52232909938767) (lf 1130496975964553252) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162407) (lf 8781695096670051434518) (lf 3162407) (lf 3162407))) (node (node (lf 10805829783) (lf 8486511163792654336024) (lf 10805829783) (lf 10805829783)) (node (lf 15638143175) (lf 1026922976736215098) (lf 15638143175) (lf 15638143175)) (node (lf 131407143526567) (lf 1130534363923857512) (lf 131407143526567) (lf 131407143526567)) (node (lf 3514795) (lf 891803991993270310) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 7113768971) (lf 13221666949) (lf 13221666949)) (node (lf 12483649698) (lf 1026938369496236060) (lf 12483649698) (lf 12483649698)) (node (lf 12396716473473078771728) (lf 9371972930014716657754) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007253) (lf 7305586270103599759372) (lf 2007253) (lf 2007253))) (node (node (lf 12013756563) (lf 963886877550231636) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 112157702848556) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882073) (lf 1130491477332590612) (lf 66526426882073) (lf 66526426882073)) (node (lf 3219847) (lf 7453205264187376533526) (lf 3219847) (lf 3219847))) (node (node (lf 119307817394327) (lf 1026904284635430936) (lf 119307817394327) (lf 119307817394327)) (node (lf 15235326147) (lf 1026919678603984948) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401054597152) (lf 137999850127398) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3408183) (lf 909811793433018394) (lf 3408183) (lf 3408183))) (node (node (lf 123156108132504) (lf 1143997876692451352) (lf 123156108132504) (lf 123156108132504)) (node (lf 50032947060803) (lf 9150548943038434689100) (lf 50032947060803) (lf 50032947060803)) (node (lf 66528037642341) (lf 7231799291609604079624) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375473) (lf 7674755355251759988778) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1188963496369373188) (lf 819754097288069172) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 92484965266054652776169490) (lf 1117018059967332380) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14295916691) (lf 1117015860944126048) (lf 14295916691) (lf 14295916691)) (node (lf 16712130743) (lf 972878683977744396) (lf 16712130743) (lf 16712130743))) (node (node (lf 117110136283269) (lf 1008926172358901850) (lf 117110136283269) (lf 117110136283269)) (node (lf 32439015923739) (lf 1117012562409111596) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564368537) (lf 1130507970141470742) (lf 14564368537) (lf 14564368537)) (node (lf 3326217) (lf 891813891356016662) (lf 3326217) (lf 3326217))) (node (node (lf 50031738707987) (lf 8486322012608304431128) (lf 50031738707987) (lf 50031738707987)) (node (lf 117111747289283) (lf 9150539923744552026166) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504023779) (lf 138002266783818) (lf 15504023779) (lf 15504023779)) (node (lf 3342663) (lf 101165807943712) (lf 3342663) (lf 3342663))) (node (node (lf 10773348923200854310916) (lf 819754091852234780) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1679437) (lf 963886876006727764) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 7305658325498614562824) (lf 15906676941) (lf 15906676941)) (node (lf 3539321) (lf 972886383511928902) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286739) (lf 954846689523597323) (lf 909831584642318398) (lf 286739)) (node (lf 12416508069) (lf 100062672109596) (lf 12416508069) (lf 12416508069)) (node (lf 8117504253868195217548) (lf 8486484176279750525014) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856913489) (lf 7969903241739952013320) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 647185) (lf 1116991672695062580) (lf 647185) (lf 647185)) (node (lf 30239992635415) (lf 1035926877187244076) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 1130494775062216712) (lf 1761367) (lf 1761367)) (node (lf 2056411) (lf 7969714097152671875092) (lf 2056411) (lf 2056411))) (node (node (lf 118209782161559) (lf 1117019160485757030) (lf 118209782161559) (lf 118209782161559)) (node (lf 11732696719070564040734) (lf 7896026217641687826484) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 14832853197) (lf 1130493677161185312) (lf 14832853197) (lf 14832853197)) (node (lf 3522841) (lf 8560181045397803286550) (lf 3522841) (lf 3522841))) (node (node (lf 1302559) (lf 8265105198911463276568) (lf 1302559) (lf 1302559)) (node (lf 14430101703) (lf 8265105217603160948794) (lf 14430101703) (lf 14430101703)) (node (lf 57731273482279) (lf 1130534361642156102) (lf 57731273482279) (lf 57731273482279)) (node (lf 3490135) (lf 7453250308979743342630) (lf 3490135) (lf 3490135)))) (node (node (node (lf 872488965) (lf 102258473926667) (lf 972888576495386698) (lf 872488965)) (node (lf 1044936279761125512) (lf 1144026463994478620) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14027448519) (lf 1117010363385987158) (lf 14027448519) (lf 14027448519)) (node (lf 2023651) (lf 828743704692031500) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 1144014369366392843) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 1008908577555300396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108004270019068102) (lf 1130493675819008012) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9445881521099734106302) (lf 7674755343157132083220) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 48929945329673) (lf 83569997479960) (lf 48929945329673) (lf 48929945329673)) (node (lf 2105505) (lf 8265096207105371308084) (lf 2105505) (lf 2105505)) (node (lf 105784551419033653416149022) (lf 1130514568150859812) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309863) (lf 7453223280784909303834) (lf 3309863) (lf 3309863))) (node (node (lf 12819095703) (lf 8486529178191163850776) (lf 12819095703) (lf 12819095703)) (node (lf 15638143173) (lf 9150620990736868098106) (lf 15638143173) (lf 15638143173)) (node (lf 131407143297191) (lf 5903588682303826657288) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457381) (lf 936839988267057190) (lf 3457381) (lf 3457381)))) (node (node (node (lf 188423) (lf 139647037456412) (lf 188423) (lf 188423)) (node (lf 3020251149) (lf 1144031961552699420) (lf 3020251149) (lf 3020251149)) (node (lf 123159329751244) (lf 119854284488794) (lf 123159329751244) (lf 123159329751244)) (node (lf 8121147495) (lf 7453178237092054122508) (lf 8121147495) (lf 8121147495))) (node (node (lf 46731190542357) (lf 1035944471588290644) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 1008922871206674476) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769369) (lf 1130507970007253012) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293443) (lf 828752501456273430) (lf 3293443) (lf 3293443))) (node (node (lf 119309428072601) (lf 1116976278525018136) (lf 119309428072601) (lf 119309428072601)) (node (lf 14161633475) (lf 7527109351664846848054) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214430691536) (lf 1130507971483648042) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3277119) (lf 8560262112390119358490) (lf 3277119) (lf 3277119))) (node (node (lf 3422855203) (lf 102258474057756) (lf 3422855203) (lf 3422855203)) (node (lf 99740291179273090748661770) (lf 1026932872743518284) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712016103) (lf 7969669054559328321544) (lf 16712016103) (lf 16712016103)) (node (lf 3482023) (lf 972870984309342250) (lf 3482023) (lf 3482023)))) (node (node (node (lf 106507) (lf 918833285130780683) (lf 106507) (lf 106507)) (node (lf 12148170899) (lf 1117019159478976540) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 1035953266137808996) (lf 14698569923) (lf 14698569923)) (node (lf 16577781975) (lf 909804096851623948) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230218758660702340) (lf 1117012563415990362) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1126004372998078618) (lf 1117015860944044076) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711884953) (lf 1130517865746268182) (lf 16711884953) (lf 16711884953)) (node (lf 3260685) (lf 101165136855062) (lf 3260685) (lf 3260685))) (node (node (lf 85232590957989897410068490) (lf 837753100688637976) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15369674949) (lf 9150548930943806783542) (lf 15369674949) (lf 15369674949)) (node (lf 15504007331) (lf 138004682702958) (lf 15504007331) (lf 15504007331)) (node (lf 3342667) (lf 7453367399271520305184) (lf 3342667) (lf 3342667))) (node (node (lf 12148056197) (lf 963869282075574300) (lf 12148056197) (lf 12148056197)) (node (lf 44535388872717) (lf 9150566961834990714964) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574827) (lf 7453250292487068925960) (lf 69826572574827) (lf 69826572574827)) (node (lf 3359103) (lf 936859785516154954) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1106053) (lf 1026904286984699928) (lf 7674755370644922777670) (lf 1106053)) (node (lf 1368201) (lf 963872580610506780) (lf 1368201) (lf 1368201)) (node (lf 1695823) (lf 9371927891819419615318) (lf 1695823) (lf 1695823)) (node (lf 1657386792662138960) (lf 8560226073697495678984) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 81605370723245044590002182) (lf 837769595309211702) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503578646) (lf 1144013269854748716) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232641470535) (lf 1130512367248523272) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056413) (lf 7969741118750436147220) (lf 2056413) (lf 2056413))) (node (node (lf 7896026202252887867526) (lf 136347495776267) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 17114325179) (lf 9371765743541136310324) (lf 17114325179) (lf 17114325179)) (node (lf 1008927827197329612) (lf 1130507970812559392) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3277083) (lf 8560199059796312801302) (lf 3277083) (lf 3277083))) (node (node (lf 6375612447) (lf 963853890657894424) (lf 6375612447) (lf 6375612447)) (node (lf 8486466157489704943750) (lf 8412697184591615311930) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61029808365639) (lf 1130534361910591562) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490139) (lf 972878685722574886) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483134469) (lf 117656804573212) (lf 1044949469739335760) (lf 2483134469)) (node (lf 58827831894059) (lf 1026937269984591900) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714439) (lf 8412724223781565628506) (lf 16040714439) (lf 16040714439)) (node (lf 2056403) (lf 7453151215494289850380) (lf 2056403) (lf 2056403))) (node (node (lf 5570224147) (lf 981886982408585274) (lf 5570224147) (lf 5570224147)) (node (lf 12416639157) (lf 102262098051116) (lf 12416639157) (lf 12416639157)) (node (lf 1108004270018969750) (lf 1130507969470382092) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17249067233) (lf 8560262109091584475156) (lf 17249067233) (lf 17249067233))) (node (node (lf 10330573015638421454856) (lf 810731499300421656) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 5033730115) (lf 9371900851529957670964) (lf 5033730115) (lf 5033730115)) (node (lf 1843297) (lf 1130496976098770982) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 1044936278955327514) (lf 3244331) (lf 3244331))) (node (node (lf 53328528777233) (lf 9371972893730832941080) (lf 53328528777233) (lf 53328528777233)) (node (lf 15638143113) (lf 1144016568390074426) (lf 15638143113) (lf 15638143113)) (node (lf 8781695141208057757862) (lf 5903624711100845686792) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359083) (lf 1071947978162028582) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1237127) (lf 100064618266668) (lf 1237127) (lf 1237127)) (node (lf 7449468971) (lf 1035951066443415580) (lf 7449468971) (lf 7449468971)) (node (lf 5704933443) (lf 9372063002007264231514) (lf 5704933443) (lf 5704933443)) (node (lf 8523800663) (lf 7969714092754625363980) (lf 8523800663) (lf 8523800663))) (node (node (lf 83417800140907063963435012) (lf 981902375571374166) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16711622809) (lf 1117009263874179116) (lf 16711622809) (lf 16711622809)) (node (lf 119311441764505) (lf 137998642167828) (lf 119311441764505) (lf 119311441764505)) (node (lf 3514795) (lf 7305658333195195957270) (lf 3514795) (lf 3514795))) (node (node (lf 7969822190145161576584) (lf 7896017195049270280216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 46734412128323) (lf 8486340043499488362550) (lf 46734412128323) (lf 46734412128323)) (node (lf 1153045214162190496) (lf 1130517867088445482) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3457347) (lf 7305658338692754096160) (lf 3457347) (lf 3457347))) (node (node (lf 11208532131) (lf 119852807585820) (lf 11208532131) (lf 11208532131)) (node (lf 120410416455883) (lf 9150621000632472748108) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712016101) (lf 7453178234893030866952) (lf 16712016101) (lf 16712016101)) (node (lf 3473779) (lf 936853188446388286) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1155085) (lf 963869282075574283) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 139646433312796) (lf 1482805) (lf 1482805)) (node (lf 1531272257522515988) (lf 1117018059967381604) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2039929) (lf 8781695091172493295628) (lf 2039929) (lf 2039929))) (node (node (lf 30238247673875) (lf 123154362876000) (lf 30238247673875) (lf 30238247673875)) (node (lf 483373) (lf 125351842578476) (lf 483373) (lf 483373)) (node (lf 52232909840411) (lf 1130493676758532122) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 7453340372176197894166) (lf 3244303) (lf 3244303))) (node (node (lf 119857371898002) (lf 918817893981454360) (lf 119857371898002) (lf 119857371898002)) (node (lf 8412670172895966150788) (lf 8486511180285328752694) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139018789) (lf 1130514569895690302) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178833) (lf 7674755349754201849888) (lf 3178833) (lf 3178833))) (node (node (lf 1368103) (lf 1035926877187244060) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 8486529211176512684116) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438324327) (lf 909828288926007304) (lf 69826438324327) (lf 69826438324327)) (node (lf 3506559) (lf 114361558089808) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204359) (lf 1143997877296545816) (lf 936857580453101638) (lf 1204359)) (node (lf 1515685) (lf 102261695397916) (lf 1515685) (lf 1515685)) (node (lf 7449747535) (lf 9150593984532266614870) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 1044909887320735752) (lf 974899) (lf 974899))) (node (node (lf 13825720454) (lf 981884783385329718) (lf 13825720454) (lf 13825720454)) (node (lf 105015777091751) (lf 1008906378532012076) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151174) (lf 137997836861448) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058959936815324) (lf 972878684514615316) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 18143619768341) (lf 83565836730392) (lf 18143619768341) (lf 18143619768341)) (node (lf 140200551866551) (lf 837768493851426868) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825498701911) (lf 1130514567882424352) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244321) (lf 8560262110191096102934) (lf 3244321) (lf 3244321))) (node (node (lf 4228112407) (lf 981868288764755992) (lf 4228112407) (lf 4228112407)) (node (lf 13356277897) (lf 9150566947541339553850) (lf 13356277897) (lf 13356277897)) (node (lf 65427854647335) (lf 138003205570648) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375457) (lf 7453340380972290916390) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000375941) (lf 123151744991243) (lf 8781695132953935151192) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 1117009263874179100) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750395921) (lf 9150593986731289870426) (lf 53331750395921) (lf 53331750395921)) (node (lf 1728691) (lf 8559955859918876213260) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 1116994971229945914) (lf 14161191059) (lf 14161191059)) (node (lf 1515703) (lf 1008918473160097836) (lf 1515703) (lf 1515703)) (node (lf 66526426882133) (lf 1130517865075179532) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105569) (lf 7453178242589612261398) (lf 2105569) (lf 2105569))) (node (node (lf 101715094462613) (lf 954846689523761176) (lf 101715094462613) (lf 101715094462613)) (node (lf 97322144410151951708749891) (lf 9371909858729212428340) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1585320401457315920) (lf 1130512369261789222) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3506477) (lf 8560172040397571784730) (lf 3506477) (lf 3506477))) (node (node (lf 10625756950164884619280) (lf 83570400772120) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1044953874094915720) (lf 8412670172889455689804) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1908841) (lf 666607517949919240) (lf 1908841) (lf 1908841)) (node (lf 3506539) (lf 1044936280029069354) (lf 3506539) (lf 3506539)))) (node (node (node (lf 13745036271621) (lf 126450682658827) (lf 13745036271621) (lf 13745036271621)) (node (lf 1466419) (lf 1144037459110920220) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 9371972933313251541088) (lf 6107586627) (lf 6107586627)) (node (lf 7986667575) (lf 8560054939110678544396) (lf 7986667575) (lf 7986667575))) (node (node (lf 117110136283283) (lf 1035945571099918422) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228341803) (lf 117654858416172) (lf 4228341803) (lf 4228341803)) (node (lf 14564384921) (lf 1130493676490096662) (lf 14564384921) (lf 14564384921)) (node (lf 3211529) (lf 8560036930209727168534) (lf 3211529) (lf 3211529))) (node (node (lf 50029725442067) (lf 9371756720948718764056) (lf 50029725442067) (lf 50029725442067)) (node (lf 11953940565911115702276) (lf 9150503894947532996662) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 6778806307) (lf 1130534359763107882) (lf 6778806307) (lf 6778806307)) (node (lf 3211591) (lf 882806692772347936) (lf 3211591) (lf 3211591))) (node (node (lf 8338730055520019054755) (lf 7113900060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113263389532354) (lf 8265105231896812109908) (lf 113263389532354) (lf 113263389532354)) (node (lf 1630363545429098570) (lf 7969714090555602108424) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3424633) (lf 909834889216999492) (lf 3424633) (lf 3424633)))) (node (node (node (lf 81000834017446539126980612) (lf 1008905279020367883) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 99517816152213) (lf 819754091852234796) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530389) (lf 1117019159479058534) (lf 119311307530389) (lf 119311307530389)) (node (lf 206716307046488) (lf 7305586274501646270484) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 47832447049751) (lf 1144037459715145824) (lf 47832447049751) (lf 47832447049751)) (node (lf 368669) (lf 126451354222636) (lf 368669) (lf 368669)) (node (lf 121510733373595) (lf 1130507970409906202) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195157) (lf 7305793441184017317910) (lf 3195157) (lf 3195157))) (node (node (lf 18143888236565) (lf 8265096191712208519192) (lf 18143888236565) (lf 18143888236565)) (node (lf 12027664488512300269574) (lf 1144014369366868022) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1603338648727093284) (lf 1130531062570352702) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3391829) (lf 8560262115688654241824) (lf 3391829) (lf 3391829))) (node (node (lf 10847144907794593103878) (lf 1144013269854748700) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886871749) (lf 1035944470044786772) (lf 130305886871749) (lf 130305886871749)) (node (lf 110621361578709332299202606) (lf 1071957875511640072) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 136348502523915) (lf 1071975470918910040) (lf 136348502523915) (lf 136348502523915)))))))
set_option maxRecDepth 524288 in
private def p30342 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4485e81fd224633ea0bcc1790c7218b43468cf7160e342c85d9185035a45341588209160618148bb8afc9a1705e467b832319f92c1e3468b0699ef417467f8cf70c5618e431a862d0d1a1a54583830515460afc58182ad041a08641048d0b0b0a2bf42e08af4a0bb33dc31c862d0d1a42ec82e8215056a462c58383051545462e82e822b1afe18d4315821f0d2a08ac2c282d516062bd42e38b04a0bb42ec67b86390c5a1a341578b0715460c146b04cf78d222ad25d9c5b50b722e9e21b860882f318e4316868d0d220bdc82e8179174e42ec8c281ad229a0ac41048bb3175a18148bb4ba782f20bdc67e832719ea1a44169822922da462c4b7417985ee18ac31c86350d2a1a440bc8cfd043e08ac67b8585174e078c5e78b1e9a67083415641799a661a443478693066206940bc4d338c5618d434a8691043e08ac2c28ba705aa0b245da8b1f1a662eca8c5ccdb024a322a8c4c6570a3e1aa28c3cd77084a36028c2c68d0d2206b41905183806a0192699c1e30b8e34ca8c0c1a5218d45fe2e19054a17706ac85d517d8d1e1a448bc517b8d1e1a440188ccf22f302ec0bd51778be2436a8bac68d22e710c430447ef8fe21fbc84f46ff8dfe1fac36f517199f61774682505ba0b6322a8b7c00500c943be218809ea1af013c6ad8d5321ae06848775151884e108c8a8516d8d1a1a440d782a1064145363468691229945ae02b81af0542044a8a4d14919b6064466e5169812e437439a47338fd21cca8b3c12500c145963478d5517aa354a8b1c68f07c20ff41f3802f00f945860e8859d0409457e04b9101217945763ec872aa2b7338c6668c9122b3048408051578e3e45563ec86e0a2a704940dd51519a822f5469f514f809e025c8818106a29b0afc190514b813a0c82614c59d093a30a21fec68f17aa0f8465d83fd1b1545260c9819919e9451e2498c10a28b1a4434686390c5a06a419282b10641450e6a0859d1b111bae3f586eaa2830a2c85e513f8d1e33e4682859d17aa340a89ed04b0f5144ee1718b9aa27301cc02881d1223e08ec39491378fd61cd2880d1010e5544d6028911ea26706440c0809700fa432637987e90dd11c9e01d80808da710b486446d18ece025c36986fc8d871c9c39786c30da21b743b290fa8d971b2c898c6f7012d44be04b86f30dee1b0c36586dd0ec243ee87d8064a25b025c1c086f722571f643b051298e5e1e743b2512780a2014c69f512583fe448e0e48248a243348c1928d6ca23f07440ff511d86720e02864c68f2191446e19c849d070d44662ce8380a22f009412451158bba0ce427b83d2a227431c683511197aa3632887c7050201435e05680b321ae33ea886c06100060402885c42d013d44268818096a1ff43fc04b51078fb21c12882c49d19c9440e38291018fb21bda87fc6f920de040287ec199033a33c287dc007070143e6038807319f543de3f48700a1eb05fc040803f1991436602790d8a1e7013c01980a7024a43c60308097217342e436e50ef893a041a876c7c10e2d43ae2c68386a19b433439350e983320402873c7e90e4d43963f58712a1c71fa43ae50e18836014c0ce80970de61bdc36186cb0eee1d84221851906fd437e38990dd8fd61bd286dc3231add1b1e059804f0d8d1f3631c862d00ae016415887cca1b302cc04b86c78de61bd437b86c30d8e1b2c38e87130e0a06f40b585190205435e0d690aa8083010404050d58172044a869c7070f821cb2868c10100c2433e38090cd8fd21b72865c7eb0dfd43261fe83e0a18f1a3c3488178a18b1b4439750c38fe61ee63f687b8a1831cbc04b86d10df542ee348868f217542fe3488244a17b07440fe50bb818205f285cc7e90de542de0bf818119b2330c85ac03f010142ce3478427084642c66c78bd51b2d1f36348868d01320c8236ac6d50f9942be32686a7209b413433c50ad83e22f3a855c6910d1e05f2854c4bb0cf91d2632383690a2a121236cc6d90e91429e17c89daa14b11dc3c2867d0daf1b5c3f246db8db61fba851c1b50a81428608782b0a13f193435447438fda1d0a84ec64921391b6e36d87db0cf942761348284a137193433e50998f0211da84bc6590d511d163f88744a12b1dfc3f687a0a12701b41e0509181f60a5a847c66509ba1af4846c64305aa1a1a3eac7d50c4d1e063f087808e1b1b5c386508b8efa1e263f8878885e31a4417782f104e6090a2b8c025004e15c2844c65f098a421e07d84a0a10b1a9430890838fde1fc43e350818cf241fe29f907d8fbe1f843d1507b8d6a1a1283cc45308e941de179907583b2090a5ebc31705dd12de1a484b697ab10cc1a483e4979f19241648282979b2f345e785c10b8e2f5a5e7cbdb0b862f525e6cbd1179e17145e642f38d220bca3a5c7e90e9541ce04e81c6a0e31d8c837c7c10e0d41b613582829d6b3ad474184951d591a2e35e868aa0d7009c1a2834701e209fc32050698a36150a833c13b20cb02e4075506389d21a2a830c6430d15417e32186610d0d41763468691176d12de21983dc896312dc31884b0a0b7326427b8c9ea0b310b41ee50578ca6133c33e50558cf615ec829c7dd0f571fb43d550518896027a827c6a7209b1f6c825c7f10fdd412632884c70cf92fce8248bf3097e3072824c4c309922f9a823c6530cf9411623284670055410e28c845909f1) (ReplayFast.packedGroup 6 0x42ec04e868d2322083c1c180fd0856182485943838d2e1a3c31686930c6e01cc03780751a2632cc6aa916517aa1b4c24e84b90aaa355c29e88da81fb464407e90fb034a06b40c7804d0706353c68980a7024a34ac04b86f7198e1f64001910e9a57464404e868d04ba18246af4cc7a1f606948c88d13024a029c6954383a1f6069485d8383232a04946634383870603f487d81ad031e0134696800322f6040412a91089a5b0e0c07e90fb031e0134347869123690e0e05083829a57013485c4cc7a2fa331a1c1c15b02f2069404e868d014e02a46908cad0da646cc68f420fa32203f487d81a5035a063c0268d7d1a46356c053807304aa083c04b86f70fb21c148db420f813a1a3c348860d1a5a365207ed0fb03ee06940d6818f013a0264026868f051634ac6a38d7d1a46464405381251ab635b40398255041e34c401981cd21e6018436e87e90eba1b043068d9517aa0f946c680290666082c00a858d01fa0e0a306c09d0d1a10842128d8d1b4a16be2d7860ca35f36948d1c5dd1b2934ae0fb868f0d2234ac8a8d151235e34da8a8c1f72386454487d81a51a2204940d68d3b2346063c026807304aa43c28e1c03122fa332a8b3c04d006a018a8a8c68f22a134ae04e868f0d1a1a4469584230856109c859860d0b5e3624696c3e5004e05ea695d0fb034a06b40268d2d0eba1fa436e8d2b0066470c8b38d16a38734ac0198d2d0eba1fa436e919121f6069402691c31a26459e0539166a38f09746af51c39a5a1d843ec86f7034a063c0398215238d46ce2ee91c29a5734b43b087d90dee06940d6818f009a472410791cd1a56343c03982552365472669687610fb21bdc8c881a5035a063c6a6820d00e634ac8e3c04d04aa34548d9c0a7012d34b614590fb013a0264026868f2366472469681d7041e082c6b3858d17aa0f946b18333070134b604e804d0d1e34bc5ea83e5238e34b28e6d1911a9a083c69351c9a1f601340d6828b236643ac8c8809d0d1e47246aa91652397471c1f250eb813a02643478d7717aa0f946b9802906661274875820aa39301cc8d990fb034a063c04e804d0d1e09548798d1f17aa0f9468d91c78666471624e837ea38312745c951b3a32243ec0ad8179034a06b40c78075236617746a78d1304ba353410790f31a4d46ce14590fb009a46cc8e0858d223647142d78d2d041e358a8e2cd35041e35ba8e0c09d01321a34105860d03ae34d28d9c075232243ec0d281ad031e027434691c10c1a01d48c8804d0b1a446c2d78d731a3646cc6a951c19b0234946af91b384aa43ca87dc1f702b605e40d281ad2176063c0268ce119ba339c6789191014e46c4671807304aa025c37986f70fd21f6436e876123660a2c8e08ced0bba43ec67951c1813a0264026868f17aa0f9467580290666082c2c68380a36742ec67891b1035a339c0fb8ce12322338c12a81a519ba029c0c7804d00e6025c37c87c10e9e1bdc3ec87610de61fa436e90fb19e61a8c18750fb813a0134346860d0b5e163487d8ceaa35b14f422341f7834a06b485d818f009a46b40fb8cdd19ce33c40538259236246cc04b86f70fb21cac34890bd03fa448c671510d8d2242f40fe91231a254346026910d0f3a1cbc0fe800f000a43420fbd1ad034a063c0268691238209648e281f71a460494886879d0e5e42f40fe91231ab5443602686e50e1244328e2d1c104b246b40d2818f009a029c8be90bf198e344c09080af217a434c08041f7a38209648d6818f013a013434681f70f821be439681fd0406002c2c680970c1a46fe21590b283ef47048d690bb035a18e431681f7056a056c0bc81a5237e47148e35101a202080a8e3c68d0d222d7485f8aa9046a344a8e2c1a5013a1a3435191c38c1234928e0d1ad035a06940c7804d0d1e1a448bd8d17014e04948dac0610dba1fa438091b4a37f1c1c8db51bd8df246ee3e0874ea373344c1238d0ea36f063c026868f0d2204948dac101015a05ea8d6d1ad217633c48d881ad19ce09640d28cdd014e063c02691b3012e1bcc3f486dd22fa3314018812b00c146ce03990bf19c546c63478423084e33b45ea8ceaa35b06940d6804d0d1e1a44148917b1a2e029c09280610dba1fa43798701235a094c6a791af849200940bd51ad835a069468b8125014e35f40c7804d0d1e45f466780af020612746b98bd51aee01d42118096a35702cc0cc807305ca0a440b4919f220e1c5286ec015012e437436251a98f3a1cea8d3d1a71a19091e0ec8246a34f0b946af516b817245aa3b3c7530ecd43268648096a34b1fac86fc6f5012d1bfe172809721be05a206bc031009a029c0bf80630dfe035a8d1c0a72302344265ac181008232d2123c691048d46560909194a2af455c0dd4bb38c6a18b43468bb2a343013405091a0999300bc0188cc90082329a8d0c07b00c61bb68aa86eca33f02cc080519d88b2146427d51918d2246428cdc04d014e064c0dd81012333441c38f51978f821ce28cac12b19b9464e39d879d0de146460ed8248a31f1cec00a86cf8f3a1b3a8c6ccf10d4633ca85cd0b900c5462e349813f02760cc2852c455099a429236bc6d70f0941f683e8540a2ef193433d514d8fe61e463f68790a0bb441c39b47df8fc21f7a685c6fb012d33de67f90bb19cd2c1e85d8cfc8f1f1e3c3d387f68eff1fb43bf4afd80a2)) (q (ReplayFast.packedGroup 6 0xf4a8c1c2e50d1a1a440b684f71b2e1a8c512517d9a3203f40a4919122761a3c34686911abe33ec658cd551962356a8b1c18f034e338c6ad849d0d4613dc29a514584aa471a68cd13f227603f40a4919121f2063c04e804d0d1e0f841fb86d307ce34646af8d5104ba44ce8a880969a3344fc89d80fd0292464487c818f009a095404b914522a2361c6808cb90d460b9401791632266069c68c516386f218b434686910c6e12e48e08ce8a2a31bcc3f486dd009a460a8a2c0fd0292464487c913f031e013412a80970de61fa436e91831b0944fe89d8429084e369289dc09d225f1a34304512587ca355288fcd7d0352348a88cc3231ad944461918ce4a21f177411f823d001e0bfc0b445af8d1a16ba1e5c25505ca0044009816f079608fa886c49d0d462e4a884c04d225d43ae5ea8d949a4f063c69380970dee1f643b0868f1aee43ac5ea828b1ae643ee24e914ea1e704948cd50e1824a467a860c6f3012d42e63698d76a16746446ad4149813a1a3430481489ad70b945ca4d278d1e108c2138d770d8f2f546b94149829206bc36386fb8df6096c12e8d3a8df7352c12c8d808d8f1bec0a481a7035e03f40c7804d0d221b1c6868d251b0236948598071012e1bcc3f486dd1a4e357c12481d91a5b35ac69a4d2781fa3434038818f009a42cc04b86f50fd61c4c04e868f05ca42dc0b4816d0022000c27b8d9717aa0f846c783e72266330c36990e11b391b1e37d8149035e03f434786c71a8e35f46848d271ab60b946968425085234f68888d949a5b349c6ad81d101fa3424038818f013a013434780970dea1bdc3f587d90e6a1d8411f85dd1b2a2f541f28d8d06664462693c0fd1a1201c40c7809d009a1a3c3488249005207641f28d311b2a00cc2128afc8d8f10ac37d80fd031e0274026868f0d8e05e485f90f919f645c404b85dd17aa0f9437b913f1a060ccc3ec876107012bf604b86e98de61fa436e80648d8f10ac37d8149034e06bc0c78099009a1a4403880970de61bdc37c87e90fb21f0436e87610e561e6c36386e915fa344468b8d1f1a2646e435184f70492083c29a8025221a0474247828b022d2bf621586fb031e013403880970dee1f643b086c70dd21be43e0879b029206bc3488afd0e021a8c69384f7048a3552380c6910e01349e0c785310a7614f485f8d5319bb35641d08d5695fb10ac37d818f009a01c404b86f70fb21d8436386e9029206bc34786350c5a1a3434883790b7a2bf469d8d4119631a8c27b8b7385c22e8257ec42b031e013403880970dee1f6439586910b3a44943aec68f0d1a353c6aa86a309ee3132374c09d009a1a3c34883c507ca00a419982491a6e44648b246c788561bec0c7804d00e2025c37c87c10e9e1bdc3ec872b0ec21bcc3f486e90292069c0d7809d0d1e1b1c5ea83e107ca0f9c199875d068610ec3698afd19622dcc65d818122c532c60388d3d196200d40c0807c96e701342ce911e95fb013457e475d813a1a3c0a481af034e10ac0c7804d00e2025c37c87c10e9e1b1c1f2833317aa1bdc3ec87610eba2bf668891191a351d760a4868f013a06bc215818f009a01c404b86f90f821d3c36383e107ce1bcc3f487770eba35e429e84428d8f063c34786910eba1b1c6bb475d8d460b9418642478d1e1a441238d168eb317745cd46fb8292069c0d780fd0d1e1a4405380a1015233d468b8d231a4a32b469090bf0da6344c123cd1f05ca177427b8b9a8293091c3488149048a338a370d0c103fd0526123809d0d1a05243048cf28293091c670825319e246c407e8cdb0d1e1a440a48ced0d8f13dc203c5dd2275052620380fd19b601c40c7809d009a1a3c5ea83e107ca33ac1f38027003a0ccc1a1859d19d200d41c0875d0ebe1d843f487eb0fb21d6436286f706ba005404b84730162029c6628cdd19ca052407544078d2207240e8824919c5091e31c862d01ea1b1c203830105220ad457e824701420c0407a80fd036234b4059829104b2013434886e105ca1bec0fe81c903960924693804119651bee0c7868f0e5e1cac3ce87d90e121d34083830f0a3e14a40e18b72848f0a4457e80b300e2096418080f501fa063c02681b11a5a091c0e581fd0e5e1cac3ce87d90df61c243a68097020e14b41874d6b80660192696c30101fa06c4695c32b1ad934a68de809695fb096407e818f013a1a346848afd0e561f643a6830f0d46182468642478dc20b941958d4d048e34a2370c68f0d221b845a944079a56101c68b832b1ac134ae07a8407228a32d61918d1492e7001c03247d38fda1f4c313471f8d22094c380c2451a9d1b8607a862d0d1a1a4431b8b5d0a3614a45aa8b5109b212ca363c09d0d1a1b1c3048d4a8d8f101c6888d4701ea451469d86390c5a0ad407e8cf90d1e1a3434886370d4642fc69b82e516ba2e840e084f712e6350407d8bd509722e4a203c4070d8e0c8c69c46c7824a029c07e818f009a0c8c67e8d6d01661b1c694820f0dba1b843f487d90e021c7c08181bf093a124c29e8d631ad60e846b446c781fa33f40388125014e063c04e804d048e32d46a681bb0d8e094c39080970f82107421184270dde458c6b3420f809a083a663c2e50615101e0d980f501fa06c21c1c407010501a60268068841f00cc03041f79abe091c69a40fd8d1e1a440fb80fd22a2351a07ed0fb034a) (ReplayFast.packedGroup 6 0x2e8a693c14901fa06c4191802d013a16bc6b14cdf829200b43069191070603f487c818f009a06bc65882e504aa025c66f86f50fd61c4c0b4800301fa05248c890f9031e34060268afc8c1b0274347912f237e363430690ea99bf05248c8802d070606bc658825501fa43e40c7804d012e1be43e0874f2276337c66bcd2302fe060466b90b51981337e658825505ca13dc65c8cc58d460c3265cc68f216132c63478d731afa2f5427b8d768707459427b8d5a805b03f40a4919121f2063c026913b227e00b46868cfb1a02095c04b415d8bba35da016c68f005a0574348838317361a345d08cb9227603f40d890db173b17bc5ce4383805a32e489f913b01fa05248c890f9031e01340d890db0706025c12b8cdf195f02cc6714383870600b46624383805a32e489f913b02be337c657402d997200b489d837902924644347862d0c6e06cc0d4911f1a9e36041c18ce7097212746bb85dd09ee30420aec15d197244fc89d80fd0292464487c818f009a349c6b8809706f21a3c316868d0c6e12e40d88cb121b535c665c802d01fa05248c890f9031e1bd43f5871302d602cc8888ce69a4f057465c913f227603f40a4919121f2063c0268167198a337c04b4ce99a9e095c6c04cdf8292464407e818f013a013434781b121b6095c6898ce31ab6127427b8d0f1aaa1c1c1f287c106661d8c1bf4cc58de61fa438e8cb901fa063c0d883231a2a454c65c809d0d1e33c427b8ced07ca45441a18ce8997300b489f913b01fa05248c890f9031e01340d78d7d1a9e360412b80970dea1fac3b48383222a35da1c1c0fd0292464487c913f031e0134016913b1b02353c12b8097013a1a3c1f29151068635c20aec02d22760de407e8149232243e4026868f0c5a18dc0b0815d070606cc0d381a9223e339c25c8d4f1b02127412b8c110bba349a1c1d13b0706436c0d7837902924644347862d0d1a18dc25c8caf1963095c6718d5b093a30442fd8c16995f0e0c0d78149064644fc07e919121f2063c02680970dee1f643828d1519ca343c24e8d6c870700b468b817f0302333c85a8cb6805b44fc89d80fd0292464487c818f009a451404b86f50dee1be43f587d90f821c4c39a87610f3634041c181a7079e00b4657816921ea003c05880b30472331410690b519be09346544caf834e05248c880fd013a013434791a705ca458c6718d5b239635521e7d0f90d1e1a3434883cf174205bc059918c879f469c1728ce31ab61a8c24e8534805b03f40a4919121f244fc0c7804d2276451404b8d010706069c01686f50fd61c4c0b083cf195e32c404e86970d1e1a540408087003a010c1f2840c996318dc316837909721a34348917d198644346544caf8c6e18b41bc84b90d1a1a4403b818522fa33648868cc4879f063c0a480fd232243e489f913b228a013404b8d01047a00b404e86970d1e1a548998caf196242d465c83cf082544ce01780fd0292464487c913f031e013489d914515f943d631b862d06f212e434686911abe338c8868d5a9a0344ec07e809d0d1e46c41f29151068634021c1c02d01fa05248c890f9227e063c026913b228a025c37c87c10f360e0c6af8d571a2643d46ad86a30a7a14c287ac02d01fa05248c890f9227e063c026913b228a025c37987e90eee02743478d571a26356c27b853d1aaa110c1f383e0999b344c0bf8ccc9b0b04840314d3587ce110a68cc1210205343e0268125020532c604e868f07c2020c65e84f7198132be0a491912276451489f80fd21f2063c023803f047a32e21e7c34307c900b60a4919122761a3c34686911a3246c40168cb11abd00b6016913b1a3246c41c1c2e501fa05248c890f9227e063c026913b228a025c37a87eb0e261bcc3f486dd041a0194001802f006605a468790f5195d08f60269132805b44ec68c91b105ca03f40a4919121f244fc0c7804d228a025c37b87d90ec21bd43f587690e6a1c4c0d3802d070636146788da51b2a0cdc05985dd02d208f41e783e700f2021c6604383809a46cc3518d871b2e33cc19b91c4805b069c89d8d1923620b9407e8149232243e489f818f009a451404b86f50fd61c4c3628383005a011c024804322fa46cc3518d9719e634d419c80b3039a00528beccf119ae3304059818502d10e0e0d3913b1a3246c417280fd0292464487c913f031e01348a280970dea1fac3b487350e260e0c0e4823f235e0b948c191b3067246d21c1c1a7227634648d882e522fa03f40a4919121f244fc0c7804d228a025c37a87eb0e26026401580ad02de0e0c8d984f7236b1a8c6cb4383a27634648d882e5031e03f40a4919121f244fc0269145012e1bd43f58713013245f401580ad02d20e0c3b487351b4a36546608339236945f689d8d19236203f40a4919121f244fc0c7804d228a025c37a87eb0ed21cd438983790c6a18dc00e833306a645f417291831b4a46dc0d38cf11b2a02cc2ee816923730bfc11e51b785ca03f40a4919121f2063c02680970dea1fac39a87131b2a348c2ee823f001e060c0b451b58bba08f403c83cea3070b941bc868f0c5a1a4431b9183034e12e48d986a319e6365c24e84f7171946ce31b862d06f212e4347868d0d222e845c984f7093a33b28d8c149232203f48cdc17922e234328c1c301031e460c1c1919b0302091c692519b997a330c27b91958bba))) (q (q (ReplayFast.packedGroup 6 0x3644054819d009a107404b86f70fb21d8437a87eb0e6a1c4c37987e90eee1b7402b802d086e36244b7823907fa05a4056801100060dfc031848f023a04524b7c04d22dd0ff634b869507fa0204043804308190ff66c8841d0d2e1a3434a8691082632f403c8b870a36110a123c4f7033a01c40b383fd048e45920b3cd91083a05720b2c16102ce25bc0b28cf1005a1a343488ca91afa0c8414590f3224135ee010824899d3008c04f416582ca1a3c21a83e50046339e016809e82cb059427b896f02ce0584016868d0d2242c46bb8321051643cc66ecd1f064a359a0b2c4f70d1e1a4417281650042008c04d8249224925be4b78ca91afa335e8b68d6c996736640388419217e356c129915e99531a4417282451ab525be02b816509ee16bc374c435225d16be6bb916d1acd059634882e502ca09141c143fd8d220924014868f086a0f920b2c2e502ca00b48778247884e13dc038802d02be057602686911aaa36448c880a902b9057e21a809e82bb09246a081d904b2052669780fd812e00cc374402d8d1a027407e802d014202a40a48cab1a0e1b4c30491b0829300b405480a1013a1a3c34882470352057c1fe85af225e05240ae8d7d1b2a3694172875882bb05242d7802d014202a404e815f07fa091c0d4868f0d1a1a446548b9b174225bc351815c92df1a342d786910d1e32a45d0809d005a02a48978247034e33cc6ce896f171a124c28f8da10a9a2e524b7c247034e027401680a902be44bc6ce896f1b1d32a60a4809d005a02a40af912f0b5e02841fe82470352069c347862d0c6e0b946738d811aee177465484b3228e35ea654c247035200b4054815f02920b946bc83a11ae5052604e8149005a02a40af912f0b5e091c0d481a723221a3c3468d4f1aa6338c6ad8d5f1aae1a8c6548c170926335a654c149005a02a40af9191048e069c6ab8d5312df18b431b83a1096516be01680a1015202740af83fd048e06a40d38149232218b434686910c6e32c41c185af05ca44bc6b8896f1b2a1a8c65484b31b26124c5c94ca982be027401680a101520ff44b78d91074236224b7c15f048e02740a4802d014202a48978d7123220e0c0d48cb105ca069c2d7869109ee17746c68ca91b3e04a40e0896e995300b405483a11b31057e12381a9034e00b405480a102924644347862d0d1a1a4431b8379097244ec0af8cdd19d20b945cd8b8d174242dc2ee86a3195232cc67850b79b4a12746794ce98c6e18b41bc84b90d1e35f46738d811af232dc24e86d302ba304266ec6370c5a0de425c868f0d1a353c6718d5b1abe12743518c1682bf44ec31b82470c5a069c1bc84b9035200b405480a1029246441e885af0c1a0b94659815f195132ce6578cb3196b33043698d9899671a34348910c995f330c3698d9c9953365c6ca86a32365057e0a49191005a0284054824707a206a430682e5034e16bc059913b011a03f487c833909ee36942ee815f041a34c2306cd7d1af232dc27b90b88b5f42c465486d319dd0f466ad8cb31aae13dc3698d54848f00b40538cb5005a029c0508cad0152348436981492322344c89d8d25048e348a0afc04d006607348c7823e805b052407e809d0d1e00b40af8d0317aa16bc8d8415f805a03f40a4919121f2063c04e804d02be0f440d381a919d2183404b86f50fd61c4c39a8769223e16bc66e816b216e32ba66ec68f223e2f5489f91152266337288accf3222a360289fcce3226702cc17c816ea23f33ac6a98d73222b02cc172816ea16f05ac0b680b305ca339a66ecce719da0f2c8ca43d1829246441e8913b013a00b467490db04ae0c8c6a643d1a2760524016860d02be03f48c890f9031e013404b83d1064606bc86d90b719ba34543478bd501fa05248c890f9031e013404b86f50fd61da437987e90dba057c672812521ea46546b350f5809a001c03150b7805a358a66ec149232235321e8c6f90f821e6c37a87eb0ed21c4c87c818f0d1e06c41e8816d02d6004466e82e51ae636045ea91951aed337637c87c10f36353c6a98d131ab6357c35185310a7a14ec66e4cd7874235621e8c18f0d1e43d485b8cd71ae6345c5ea817f030235dc6678cb70bba00fc1e8911187ce020a66bc68f0d1a1a441728cd717422e6c5ea86a3234542de85b8d24a1eb1a3c3468d4f1a2633346ad8d5f0d4614c40da918b1345349e37e809682bf00b407e8149232243e40c7809d009a1a3c0af81a7035232c467483830c1a0b9404b86f50df21fac3e087130e6a1d3c89d8d2717aa35c485890f5016605a287ac2e521b233146ca50d985ca17748dc50b199e213dc6764d719b4a13dc65c4d27842a358a674cce904aa095c6b985af1b0133a68c88d4f1aa616bc8a24cdfa28a33a266bcd1b02fe060466890b51975057e01680fd0292464487c818f009a0e0c3068cdf0362349c86d8257012e1bcc3f4871d02be335c67891531a45335e0af8149232200b41c180fd19be06c469390db04ae183487c818f0d1e13dc6b88bd51a3e335c6764d71805a03f40a4919121f2063c68d8ceb19af049486c415f99ae03f40a4919121f200b4306818f009a0e0c66f81b11a4e436c12b80970dee1f64382868f09ee057c5ea8d1f02fe060466990b51979057e27b815f02c2063c04e86970d1a1a4c3488d1b19d63624687818107fa1464294843b0aaa) (ReplayFast.packedGroup 6 0x1ddc0168d2f1b322e3c0b185910432368a5c7c2570d1e0ccc00983e3047e0f9c65885ef088922ee6d282571b1a10a4016804d0c6a18b43488d470b7a07442ce820511760e041c2828b0522001c2478cf100c6047408c48bd87a21ba685f8d5a8c1b057c1e88da5005a18d431686911b2a183405380a91a4636641938d7d217e356c2ee82e5117a027c2178d8d0dd216cc6d1859117591ba61158d6c8d97351c6d286350c5a1a446c685bd0b3a2eb2306c3d11b2a18346be83d1223118360af83d11b4a1094038804d0336097404b86f50fd61c4c39a860d2322356c2ee82e521b208fc00781688c1b057c1e88da5084a01c40cd804d04ba025c37a87eb0e6a351c85f8d5b0bba0b940e8823e87a3057c01686e907a22e44365860d02be46fc038819d07a21ba45c886cb19d2095c02680970dee1f643b086f30fd21ddc0168d2f05c632bc0168d2f0d1e2f5434b868d0d261a446c08bb7171e0134347874f0bda2ec23a7c04d0d1e1d3a657cd79064635a25d8c447088a14641f3837f06660f8a365c19d00e20b943478bd50d9602840548caf0d462ec4054802d00b2027c216868f17aa362c2c882191b352ec631a862d0d1a1a445d88bbb843216ca365c2550d951d3e0b183850666146469a83e28d971a3c5ea86cb0d46335a365c02d1a5e46fc02680970df21f043a786f70fb21d8437987e90eee1b7402c868f17aa363c6ce86cb06220a2c884858d0416075c6964b918dd200b45c88bbb0c1b029c05080a90c1a34bc1938d209777057c8df8071033a0f445c88ce904ae013404b86f70fb21cac3b086f30fd21ddc316868f0dd22f5431a85bd005a1a5c34686930d2234bc5dd8d8105c62ec45db85ed1b262e3e6b983271a3615545c74d938b3a46b469d83271a2136063478bd50d9635cc1918d6297772eec6c54d2f8d1e34ba5ddc257005a013434686911a8635e40e8859d06420a2c1024b9182be18b434786e917aa18d42de83d1033a01c4346869105ca2e443518bb1176e17b45dd4b91972202840548cae9723352c12a862d0d1e2f5431a85bd237e013404b86f30dee1fa43ec87770ec21a3c5ea8d8f237e00b45c886cb1b3a34be21681668d9701343654b918d1a1a445d88b878b2a369c1158d6e8d971a3c294851b06fe110c19983e707c50f4634786e917aa057c8df819d00e200b4316868d0d2218dc5c38ce90d9646441c18d4f06420f4414582a5064e338c25c8d1301661274879914f02c22e442fd8b928d9742fc3654ce9a1b63602365cb870d1e1ba45ea815f237e0674038804d1abe34dc6a7825b07a21b2c382802d0d1a1a44190828b21ae338c8b68d4c970f1ba40af8b8719bb46446af86a305c232c63478bd519ad0f4605080a9217e0f425c3c15f0d2225bc12286a302be18b434786e917aa18d42de868d0d220e0c69b859d05c22ec24b7c691048a357a374c15f09ee365c8df819d00e200b4026868d0d2242fc6aa82570dd22e1c6bb83210516337404b86f70df21f643e087050e561d3c658896e99bb029c66e4b879aaa1a3434882e50d46230404f46e982be13dc6cb90bf1aaa095c37491bf033a01c4026842f170e025c0538d1f064e35dc17286a319ae3312654c32b1acd2e1e0af84f71b2e42fc6aa8257033a00b4026868d0d221bdc3ec87050e562e1c6bb8321051632a46588d40970f1be43e0874f170d335e3468691176e18d43168bbb043217b42d98bb0998b365c31a862d0d1a1a442de914317611ba627b8d910152057c6cb91bf033a01c4016804d0dd205246aa8257012e1bdc37c87d90f821cac3a7896f197b016404f4cb1854a0c9c85890e11a3d2e8e6c886970d1a1a4c34885551a3e2e3e29e8ba292df095c016868d0d2235044b78d7706420a2c6544149809a1a448c882491a82076412d81488dd313dc6c880a902be365c8df819d00e200b4026868d0d2210e41bc86e91aaa095c04b86f70df21f643e0872b0e9e2e3c6588321051632a46a0829f1acd32a602690bc971f13dc5c3cd9712df0b940ce825719891ba604d815f09ee365c8df819d00e200b4026868d0d2246441248d41004a07240ec825b1a5e025c01986f30dee1fa43ec86dd0e5601840fe811d0516044c19090b1052235da0afc6e902bd1c1e8aa873682bf45d4346815f0c1116be20c804d2239058e026838082bf057c6ca8d99086e363419c896f1afa058c6ad85af19ae43f22d7c691005a1a34190815f1b2a0ce420c804d0b5e0a2c6ca8419015201c402687610ec61f643e086f70e0e025c1298d47064e0a9469190e12161058e016868d0d220c841458d99015201c402691910492351c0e481d91a6200cc03286dd0fd21b0400a8163196525be0af84371b1a0ce420c80a900e20134346819b01fa356c12a80970dee1f643b085af87020ff62c6860481fb013434891910492351c0ec825901fa34c20b2c42715f9057e34691730d1a18240b2815f09ee1a5c31686930d2218dc21b84351b1235dc2d784b9216246cc24e851b171e0c9c2aa415fa2ea00b4347815f048f10d40b3cce907c9057e0b3825502be13dc0ce816500e201348588d91016602a420e80970de61bd43f487eb0dba1ddc389873502d23644054896f07fa08e20b3c4f7033a01c43478167048e10d401183e482bf1a348b9805702ca00b4123825502be1a34304807109ee)) (q (ReplayFast.packedGroup 6 0x1a4c2aa8d352231351619183271a2934d6038804d04b6057c347868d0a7a310461d85f71a6934f61e780fd21b60c8c69c802d0d1a03f43488321051601c4026825b0b3a34d68808096879f03f41938ce1086e0c8c1e78d6299c306740c88d22879f03f419183cf1a711b1e12990bc879f03f403883cf04a60c8c85f8d4c879f00b4346869106420a2c02680970dee1f643b0872b02ce058c009820481fb057c016868f079e03f420b912f230e338436340fd879e35f41e7815f005a067407e912f19c235cc696c05b013d33866748d3b199b1a3c31a862d06f216742de88eb013d03f607e83cf1af234ec038804d085a10bc2188d771ae61bec67483390b3a44b21e7c15f079e1a3c66191bf1b4a10a421290eb1991330e20b912e879f057c016868f0d1a0f3c8978cc31a8e352c35188f1013d330e0cd8071009a0f3c89786fb012e330c02d8ce699871bec0af868f0c6a18b434685bd1992330c2ce8c49189a17bc6254cc38dea1fac39a87130336057c0388cc2879f03f40af868f0d1a1a441e786fb199a332c2178d991b3a1a8c5d082e5172133360cd8071009a025c37c87c10f36057c34786350c5a1a341bc85bd199a351c6a18d4b0d4614d462684910b2235141d98d48999b066c038804d012e1bdc3ec872b02be1a3c3468691199a16745cc8c4d05ca0c143518d5b22460812666c19b00e2013404b86f50fd61cd4389815f198707dc17281d112e708e40b643cf833603f4038804d086a10c421b8d911a86362c19c8259012e1bdc3ec87610702059e34683fc82931fac3b440fd82be01c4026868f02ce03f438f81491afa35cc0ce8bd51aee44bc37d8ce9012e1bcc37a87e90fd61b743b48973079d1c7e347841d083234f20a4c0fd02ce057c89786fb199201c40cd804d012e1a3c5ea86f50fd61da40af80710d1a1a44666814905ca2e8438f919507951c7e38f86e9865635ba0a4c68f17aa1be43e0879b0dea1fac3b4819b02be01c434681f70dd21a8c2988539198605241e6843d18a9330e8b28d59079a0e6c1f48d50997701c412c8cb9809a025c37987e90dba019400286e081fb059c0af8071009a1a3c20b80fd1afa35cc0ce8bd5086e35dc37d8ce9012e1bd43f587130ed20f3c008816f05f205aa1e7d1950e0103f620b816702be01c4026819b079e1bec04b80fd19950f2e3518d9486671bd43f587350e26066c0388cb903ee0f2c1994b738d462dca07ec68f17aa1bd43f5876902be1a34666833301fa1a8c6288391197503f60cd841702be01c407e43338dea1fac3b4841702be01c465c83cd07ce0fa41f58d870666330a07ec0fd1b2a46546ad45358d4614d2666c6f30fd21b744b94ccb82be332634786350c5a1a346c68d8f0b7a1a8c6288cbb989a17b462a43cf8336105c0388691086a10dc6c48d3f04b2025c37a87eb0e261cd43b483cf079a0f2c1228d52879f0f9c1f483eb1b0632ec199c0430109059e0af8071009a1a3c31a862d0d1a0de420d83cf225e1bec2de81671afa34ec674819d0b3a025c6268c490de61bdc2f787e90fb21ddc3b084470a3e0cca0b3c3cf225e1bec20d8071005a0134347819b012e1bdc3ec87610666059c37b87d90ec21bd43f587690c5a0de431a85bd0836057c0388cc902c6332c8a1859d232a335a665c6f70fb21d8420d815f0c5a0de431a85bd1992058c37a87eb0ed201c46d28d971a9612441e685951b420fa46d383af1b0d3326347868d06720df46ca8d97196b1a8c626471f88761a4c34b855502be1a3c3488da51a4a07dc29e8d6a86670de41bf838506660ce45d691431b2d0f3e20d837902be01c4026868f0c6a18b434683cf1afa34ec0ce871f19d21bec2de859d012e313462486f30dee17bc3f487d90eee1d84223851f07091c7e20d8071009a1a3421a8d770e3e22f61fe85ae8e3f1d843ec86f70e3e025a1e7c41b06f210ec038802d009a066c66686fb0872025c37986f50dee1fa43f587d90dba1c4c3b08d35091e0f3c45e8d2d023a04ec03180070062058c66c859d199522f604d815f005a013431c862d196a046c08a82ad023a04fc031803319910f3e038819b009a025c37c87c10f361bd43f5871302be056c34883cf216e03f4124849d039222f46704d358dee1f643b086f50fd61c4c37987e90eee1b740cd841b02be01c4016804d0d1e0dfc1c28333000e00441f1806302de05ac1f3811d05ca110c0fb8537036a16740e38d109a5b026c31c862d02320cac1564ccd8336106c038804d199a025c12a825919af42fc69b4ccd886a106c34686f50dee1fac3ec87130ec205741fe8162996b066c0388691004a02b405c824902de05ac1728ccc82bb066c0af807100220ce40b782e502b932be04b910302052ec60ad868d0d2206448a48d17054a0c825d6c68f07c92e4685f8d56971f1c4c39a8b8e87a3066c03883d084730bfc11c4973809a25ca5c7c2e504aa066c038910e917b01345c741f78dee1f6439586f30fd21b746af91911a960c0437d802d009a1a440fb81cb041e09240fe811d004200941458291022633ca306c29121a105768ba815c87a302cc148914e82bf057c1e8860d117a22ec88c8d7c971f167437048bb971e01c40cd82e511752e3e05080a9196922ee3478bd51b4a36342148257009a025c37987e90dba1bdc3ec87610e5622ec37a87eb0e6a) (ReplayFast.packedGroup 6 0x1a3c3488d03217605f467580bb19a200c46c2415f81fa00b4026868f0d22057c6828d95217605f467680ad0176127468c8cd28e030a4487d462ba2ea03f4016862b2322431c67d46d3a1c61b72368c0fd005a1a3c3488cff07fa353a315d12f0e0203f421a84370c561b44203833304b21b4a380c0a917211b4e03a841701fa013404b86f70fb21d840af8d0703ee059c85d911b19dd1b4607e802d0d1e1a4468183fd1aa518ae07e802d0d1e1a4467c83fd1a6d101e07e802d0d1e1a446828d5507fb445c0be4333833e068c67890bb1a11057e34683fd009a01d436885ae81fb057c07e80a71a89057e380802d02be03f405488bd173a1a3c31a862d080e0164697862b19d2027c6bb842f0666177410c8d7f0b661644624462b805a057c07e80a9117a2e7469787010d1e1a441728b9b0c5608f48d1462b805a057c07e80a9117a2e7420386910d1e32f4217862b0c6a18b43498695041a085410c85851b4e16cc3428b971732170c5cf44078e02057c07e80a1015222f45ce868f0d2225bc65b8ce90da6101a5c3cd3b19d21a3c31a862d0b7a35cc2ce8c4892df1a3c01680fd0d22057c38082e5116e02a445e8b9d0462027c34686910d1e2e845cd86350c5a10bc0b685bd173217dc5c38d4a8e0300b40af80fd015222f45ce86350c5a25bc3808bb100b246446ad8d2f013e10bc0b682191aba16cc2c8875c9763335c45e896f005a057c5d88ccd1a5a33225d8c15f01fa02a445e8b9d0c6a18b421785bd19961674347868d189231342f78148973b35e46ce8b91047a366245ed17511792dce872875e917b03f4054815f005a1a3c3488d7917220b9445b809f117a08546b448bd886e1a3c31a862d0d22059c5cc85b9045635a245dc2e505222d4a2fdc5d30b710a96351859d18990526347868d18aa313c2fb8c4a81fb00b407e80590292057620b809e829303f4016814903362ec419381628293057407e919100b200b43468691029217ec193832105160a946738071009a08dc11c8257012e1bdc3ec8705117610bc5ce48bb809a34848708cee8bf705240ae80fd232201640af802d013e05b60b6823704720ccc11e8758866735e42178d72847b1a3c346869105ca1a8c5d0423982da36742178d8e846f355c2178d5282db10c421b8d8a829303f40af802d0d1a1a440b6832105160a9411b912f029108de0b680fd005a1a343488321054a0a2c193815d2322057c11b8149a1b6052488c83790c5a18dc25c8238829305b407e802d0d1a1a4419082a502ba46440af8071009a33bc6718d2f04ae33b404b83cf02921bd211cc0710d1e1a34059849d1822305c2fd914e846f0de403886970d1e18b43498637086207dc2aa84b91aae33bc38f80b3093a304411b914e82db03f411e815d01fa4644038804d02da07dc66f80971afa1bd43f5876902ba0ccc0fbc4311b3105b60ae80fd2322057c038802d009a08e466f80970dea1fac3b4816d1a9e35e46748d2f079e35da0b6c071009a025c37a87eb0e6a1c4c0af81f705ca05b20fbc15f0d1e1a343488b7303ed08e603884311af208e46ab47598d1e1a446c68d5b1b4a2f5417287591b290cce07e919102be01c46d28d5b11760f3c6ca415d82ba03f411ec05919cd057607e9191005a1a34348815d06020c9c190832317620a2c152823d066622f486d4b9d99d6438468d48bd80e201346a68257012e1bdc3ec870519ca467c0928d14866710dc6b1423d82ba03f4016868d0d220c841528301064e2ec419191910666436c11e9118879f0ce48ca423d86f2057c038804d0c5a18dc11e84b904ae025c37b87d90ec24414347868d079d0cce0ae83231ada18dc0ae80fd005a1a343488321054a18b41bc84b908760c9c34986970aaa0c045d8919102be01c4026868f047a0ccc04b871f046e314461d851f18211c7e347868d0d222e845ca851f17190cce21a815d01fa00b4346869106420a9418083271762013437b87d90e0a0ccc68f8ced024a02cc24e810286671bdc3ec87610d1a22f211ec6370c5a0de425c843b0d261a5c2aa868f1a26338c29e849d181505760b1823d01fa46440ae815f0d1e1a441998d4f1ae633a45ea8407880e35da199c0fd2322057466f8071009a025c11e815f0d1e1a3434883330e3e356c1728b9b173a2e8238fc68f0d1a1a445b9423d81fa08f40cd871e847b03f48c8815d19be08f46be80fd2322057466f8071009a025c37a87eb0e261bcc3f486dd047a057c85982e502de000c032423d82ba03f411e871f842a35821e7cc11070a17dc60b423d80e2013404b86f50fd61c4c37987e90dba10ec1bc843902be1a3c3468691079e0b945d0823d02de1a8c6c380ad000602c41a1806319b20f8c08e804706d203aa1e7ccdd01f9057607e919102be01c4026843702c605746b98d5304730b9412a80970dea1fac389873502db05b40b7800f0471058e0cd819d1af90576038804d02ba025c0b183cf04aa35821e7c0fd2322058c6a6415d886a1a341fe815c82c7085407e415d8dee1f643b086f50fd61c4c2d7816302ba35da07ec02d01fa0f3c38f8cc321b646fc2128d991a5e365238fc41b0e3d0f3e1e780fd005a0c8c3e6809e879f03f41938ce1079e03f41918d3d1ac610bc6b443cf81fa0c9c67080fd079e436c1918d391a8a10ec016868d0d220c8414583270d2e)))) (q (q (q (ReplayFast.packedGroup 6 0xcc20fbc4071ab5058e2f68b7e82bf10bc04f40fd8c5a18d42de802d0d1e1a346478ca3192e416c1528c9e807742fc01d407fa19201fa01dc03b02c60ccc67f403b805a00ec07e919b03ee0b7c31c862d056a1a3434882e502be35046768d9705220f2c5ae415f85ca18e431682b50d1e1a441c1840d1736057c2ee82911a95103620683828c5710343ac823d0dd1103627b90b10522351a1c1c2e50d1e1a445a98b5909ee0b862ee8da485bf103464a416d82da18aa0fbc0fd233618e4316803b056a353c69b8ce31abe0a440fb8379046f1a3c3468d5b07061a8c5ba41f78c6a18b43488d530b7a1d3c1708b5681fb18e4316803b056a00b407e8cff191633ec02a823719f2336c148862d0d2218dc68184b91a12127416f8b5081fb00ec07e81f7053f016c11b41f78c7218b415a829f21f218ac0fb840d845235820fbc6370c5a12e489791750d220b940fb86cb216210346a08d891b2a0a4424e8b508d971a3c3488b53171a1b2c19581c512da03ec672440d8c6e18b425c86970d2a1a4485884f71a8e36341488b5916a20f2424a8b4f1b3e0ec420641f78c6e18b425c8417224e1a5c34985550d9642c40fb80b31a8236246ca86fb0e011b2e347869116a61c7c6a3829119e107de20b869109ee42c46a38d2303ee02cc14880ab16aa025c37a86f70fd61f64389870502d206d4080462b8c7218b415a802d0d1e1a446478c89192a416c45d40fd8c7218b415a802d1922353c6aa8d3719c6015414880fd046f10dc04f40fd99c61a3c31686371aa612e46ad849d09ee2da201dc03b233603f402b809e82db0b94346869102da17745db86a30d9505b631686350b7a363c6d284f7045a08da07ec03b0c5603f40b686f3071e1cd407e416d8c5600ec07e90f90e6a0de4217816d1aee36546cb82e50d462e8a0b6c6930d2e155420b829f02da35f46a38da51a46366402880ab234a2e3a0b6c68f09ee05b43ae8d1719d214f42ee8c3a8ebb1a3c34882e5047a2e5429e8d248e6b10e421d822d0e6a35dc6ca8d9705ca1a8c66247358e6a35f46d282e50bba1b2a39ac62d0c6a16f427b816d046e2e1c2ee8ce8846f1a3c34882e5047a2e646a585951b4d03f6016868f0d22325464c8ca305ca177482d8b9a8077015c04f802d0c6a18b434684370076322c1168734807703f46548d2b086e03f4315829f21f218d4316868d0c6e00ec3f5875f0e521e6411b86f3095e0edc39ac5b90c091bce0a180570c7218b408c8229055908de27b8437224e105c8ba8057005a1a5c347868d0d261a446478c95192e0b9419c8ba1046e2e54297854f091e051c8a08118846f147c1bf403b89ee10dc20b91750ed208dc3798d791ae60ce41e683e707d632dc01d8084846f1cd438984f7005a08dc64a46fb9b2202ac68f46f38e6a1c4c27b823785ca08dc4b946d1805a32340558c9a8c5700b464882291a99101e6af86350c5a354c2de874f0eb90a7e14f825504a634ea14fc8bd1a9d095e27b8d6c846f003c0e8816f1a8213dc6a340fd8d260cc4346822b00bb2ecc302402d8ec2017411b802d0d1a1a44190829f01fa33f211cd18506460ac211bc05d01fa00b431c862d0d1a1a441908323160e0ac20afcb9119e5017607e8179005a0134347869102be017467f8cf719d205f48bd80270176333c090823700e6095c2ee8d7707ca105c216862b1afa068487842378da20176016805d197a017407e802d0d1e1a4411b86f317aa0f94681802702f908de0af805d005a431c316863506f216f407e802d0d1a343467c8d090d461674488809e80bb03f40bc802d0d1e101c02e91910df608e411b85dd173a36242178d908df7026c0af91910df642ec3478691005a05f4012896f0c6a18b41bc8bba8df703f40bc802d1a0e3434697917080bb03f4203833302be05e4016868f0d221bec4898239172e42ec0be8025015a02ec12482370bba01745cecbd51a5e362a02ec05d0c5610bc6c44b979a0e10bc68149138c5a057c31a83790b7a101c07e802d0d1a18dc3798d2f1b3a341c6a18d990b3a42ec3518cef0972127461646f382be00b486380fd02f2343485f9170880f026c0af802d0d1e18d431686910de6101c5cb90bb02fa00944b7891317aa2eea489c43b072210e2203c0fd0de60ccc0af86fb0152105c016804d0d1e1a445cb90bb02fa009405680bb049201741e28bd522ca34fc6758cd100e60a4409090fe80bb105c07e8179009a017403980970dee1f6438284070bba3504676891319a5101e0268cf319b2244c6a5405d882e013402e84071a6e338c03a8291012e440c8ad4b9781fa05e434786911a0634345ea824522e11bce0af87610de52e462ee8ce292270a448ac4761805a431a3a7cd5f0b3a34da379c0fd02f23434379919119f645c468486a305be32c2379c0fd1a1a0de434786350c5a1a342de8cf90b3a342465a80fd1a1a33e42ce83790c5a18d42de825d015210ec20b804d0d1a0ccc21c8d090d46244c04b86f30dee1fa43ec87770ec21d3a4b7c6390c5a082c10a82ae917b096469b415f81fa00b40af90c719fd057e34691750c56057c304462b81fa00b4054911282bf03f41998437086a105c315825500e645d4016804d0d1e1a4404b86f30dee1fa43ec86dd0e0a22f40af8d0703ee42ec0be8cef015a02ec24e8d1919a922f607e802d009a) (ReplayFast.packedGroup 6 0x44a3eac55b20a91f462138d0a8f9f0094061828503e91f3636390d30df91f0e0c8817f0f851f1639b915500d11c1e0e6803304761c1c03147c3806201823e0c037039a01ec8c9823a868f433c0314345868e0d1432047bd8d6a417a3dbc6b70cd61ab23dac7250e6d1ece0c2879c8f5f1d4c29f47ad824a1bf23d3d0c50dca01923d2c03100c91e7605882388f37095417281d1056708fc39b915d03f90aae155863305651e661018797a2520e023c6d15500c907fe0d181fe881b0954206407f80de01fa370c0510dc11e16023906a8d87014c361423984aa08e21e7c075079d14d6215853487a309641e8477b80a645823bac4232235035e05880d68ee701bc8d042e183260b820afc05b02bd1dbe0c98d0e8ed3094c89c47618d222f5a321c64320c50196026806480cf01340334063809a018a0b4c07102d107f602881fc847701cc11d416b80e205aa0b7c07102dd0e06029838080f701bc03d437f80a60dfa1c3c053070d0e16029838484030144100420580a20812101c0510405041e02781068207013c0814105809e0412080c04f02010f3603a83cc80fb01bc03e423f80e608fa1e9c07507a51d763f087d48eb71f843c647598fc21eb23abc7ed0ee51b263ec86c88e4b1f6439247558fd24302360c7e90d811c3e3aa870e8ea71e9c3d247518f4e1e5a3a7c7a70f091d363d38774867f1f3c19f47418f9e1ef239dc7cf0f651cd63e787ae8d9b1fc4366472f8fe21eda395c7530f891c8e3a9877a8e431e743e1471f8f3a1ed2133c7c104cd1c5e3e0879a8e271f0439046c58fd61b12388c7eb0eb51c163f587228c4f1f5c31346cd8fa2189a19fc757067d099e3a08266802b1b3400a46c98d920052362c6c500291b06360801480c3029c02680608e030b940cd825506151b1e02886c68dfb02cc02790e88df7190c83d468b8c861a2a2c2c6450b090a1e32482868417016410546b38d1a1aca357c68d0d5d0bbe34882ee8d5b1a3435646b18d1a1ac2243c647090d140e34785028a0b1a3c28245078d1e141a280c68f0a01044e02b81128233015c08c411b80ae046a08bc057022d045602b81148b0719142c1458b8c8a162a2c3c6450b0d16263228588891b191c24644898c8e1222242c6470909122e323848a850b192414242898c920a22141c64905051a1632186848d13190c34446878c861a1a176c69105d91426347850880770f1401d46f9827e45aa37bc64920d91bd60168ca28de700b464f46f1805a3272374c02d19311b460168c968d9700b46444697805a32820a2c057034e05140894061a2ae0182349cdbb030a36c231ac1a700ae04ec86a414380ae069c0a181128a5714ec7e44527815a02e411c8413882606040bf8e36882739540c28e8c881b01cc172823f0e761e743788239000601ea1cbcf6302fe3a7211cc07303360b9411c8168844b3e241128fd48623066c0288291233d08f6038823c85bf1a8418641ff85be453c083852b0e1207fc18842df8a52149c694831084af016c1cb423d82de08e611f91970e2d07fe3ce875082f30964028819b198e42f40a4c72b0fb21d3204bcf9300bb0a44774403b807618e4316805d217608e202ec03b0d1a1a4402e8321013a0c8c34786350c5a052404b8c51054a08b43048c4f0b6a0b7c86d40978292025c0bc414980760c8c67e803b00ba0c8c346869106420a9404e868f0c6a18b404b822d0c1207fa04bc03b0646095a02ed0bf0d9600ec393809702f21a3c31a862d0d1a0884116805d0b6a436c11e84f718a2052416fc5f1189108f66a38d5b198234c46d18253049a164c89c40978d2e00ec19386910d261a5404b8cf51a1233ec8cd8cab22ea104c68385550a7a0fac5c18235157d025e01d832719c218b431c840d056206bc3e68075013e105c16f8d111a46344c656805104a613dc2ee90db22ea10dc11e8d211a36025c1f583390dfa0f34367c7530edd0b7e01d86cb0d1a18b4145868f0c6a0b7c116805d03ff16d486d81490bde07fa16fc32719c213dc6a382df198201448ba80a319651b2e20682a48c571fa4388440d864600ea1c1c0150d9e1cba170c0af023e040201dc02d0076085410b8c9285bf0b846ad4167804e0dda01dc03b2302059a152c02d1925059e01682df00761a4c152816680bb1a3402e416782b605e485d802d191e32646468c8904b206541488167194617741c1416780ea0144016869122ea326c3688419012e1bdc3ec872b02ce08140e481d1049232421e5c02d20b500ee01d82170795101e0d3809e879700b410a8c9286670e4c25a423d847a34840528cac847b02ac0518cbe846f45a411f41ff8bda31320b6c05103fd03f637c809680771a4401d80fd227609148cd40fd82da03f40168c990452359a0fbc051235503f631c862d047a0ad40fb80fd06f200ec34881b1048a08dc172862b079508de6af8d3719c60a4411b423d83ee03f419983a504790f2e347869116b22d4c2ee8d70847b00b4651905b193e08f41c1d0bf19210cce01d81a703ee1a4c15286930d2e1554016868f0d1a328c82d8c9f19363234351853d188107de89d803a81fb03f40b6c02d05bd03f601d80fd013a44bc6cb91430c5a18d42de868f0d1a36543518cc5189a058453840fd81fa00ec04e912f0d2205b412281f681fb00ec04e912f0d26069c07e82a58452)) (q (ReplayFast.packedGroup 6 0x5e211cc32b1bee0cac79a81cd06561c9c1938526839b01dc7988b571bd201345ba8f59014e04ac09881251f263a547d58ed90df23e7c7d681cd083a109c7d483a11f4508de1a6834b0c8107367ac8191011a003c0e682371f06010411c46ff880a1bb211bc07304aa1bfa046c07304aa0b9411b407ba26e08fa03bc07700f602346f780a70d263d72382d0cd02d91a4e1958fba86070a4418890d303f903663cb816c811b07a403dc07701b2029c03d81431e5101ee03b80d90142029c046807b06063954382870703a20b9411f8737220e457418886931c911c163828707864e39aa382c1d106560cfa181d0b500ee036418180a7064e1bae1918f62860701dc06c80a700f6074404686eb1eda3a34172803106051bae03b80d9011a01ec1958e9d00621bac7ea46ed865e1a7a375c1d105ca0c0e5ac823e81b304f403b830301b1117e20480850652359c6b2869e86070c0c1278229064e117a051c0a31cc5117e73180a31ec50c0e393824e83ef3d8c0558fee81b3117c06c807b00ee023c045808d03ee37746fb81d11c020b9411f87390e2e1cdc8ae8303017204fc36391350516044c08b809d1c221bac1158e128dd7123c2c685930b2a3854704860b09561a84707853b0a6507de1148fd503a20234172823f0e6e457404691351ec608b405581f70fc1117e06c845f00f51a4e363828b0c69117e065845e8a570cb434f445f95fa0cac6fb40d980f6036422f8b8e8a4f3f540e8833e88bf01ec0e880d904520e5e700879d1b750c0e0e88e011b960b94188905d047d03661818397060637dc34980d90e4e103473540d981b21c9c7314303865608a4149cdbb02fe377206cce011b960a443e6407780ee03641918fba837b14640de40d980ee3eec03b807b06063ccc7e0845f1cba00bc03186e30e261b7c86586eb0336014403882590dba1d54873860d1dc6087c1158f851f9a072c107816d05160a34149859501b23f0c74d813f017218d408b8f5d095606040de852b1f95117e7e0845f1e65083e0e5820f219a07f222fc25903361834771805700e2014410f8f85041e1b743aa8417013e069c7ae87c3216a3a6a209cb4f0401101e1348282860701dc6f781e984523eea03bc07b00ee07a418183231e690c0e0e882530f8a08ee171823e844b015c0d7809e83d301dc112807b03d2393c12981d10f8a08ec1268f2f043e3cd20f4cf3903d20c0c36e820f00823cba181c25303a2439c39986c7060608fa0f4c1431e523cd40f49157041e087c79741e983a20104797820f0dbe021c04087050e220f9c01f80431d0a3cf40f4822b1e9107a6019857703d2034c1af437b8cd60d5e35b86b08503018c376807c8473104c11c8e4903023b1a11cc357050208e47314281808a02e4140813f01d10d5e72c81811ea50cfe2038e6281b318ac06c422580f601dc19f8fd5067e0894129824b0e0d0cfe12981d105ca1f1411f40d981620614360816b00fa03642b1837b08be0d5c19f440d83a205e41458e630c6a101e3d98e9c844b087c7c4407780f601dc09e8225049f0c8c6fb422596d20c9c1298229044a08e60c08f62844b1f041108f8683ef0e947f741e583220664763407780ee04f609e8dd682870cac79a413d84523cd203bc07b03a2101c0a18077027a3804127840c827b094c3e0822104523e1a03bc07704a607440c084131bba3db401e82e5047e1cdc883872506223b1c293813d044203a47a98277006e09340f2414384a6074434981431c020b943d981f7047e36ec6e58737172218d20a1c2530f82089412981d105ca08e411f80ad0e6e45745cb862702851a4e03b825303a2061457e8e010d262dfe172823f172a1ce257ecafd04a60744172823f0e7246ec1958b7f1d392e5e11480970d8d2e568dd8b7e972345743134b8f9faa074411c80b11d39101e03d825303a201cc02884070e962da470082e5047e1ce489b91bb21be105c708842b1c2a0b7c3044b698e4e08a47314afd84523f52203c07b04a60744039805115fa3804172819b047e1cdc89b910721be0c4420b8dcb00ae101a57ec07b04a60744039805100aa1c9c73582e5033608fc39b9137220e437c1888417080e39223a5c19b03223db203dcf311f1e2d5c6f48afd1cb61d2c5b480a1005e018c36f86eb049e01ea5b4c181064e3d623a5cb571bd22bf472d80a11f1e3cc47cf8b691e623e3c5ab8de915fa396c050802f0e96018a5c6c4f302dd1d2e0c08f59030a3a547cf86dd0e962dfe1958701051618d404b4afd96ae37a47988b751eb22dfc57e803300823e0a5c3c3290d3d2e0e28a869e96d32da436e80630006001411c4b6985ca0954315873316d2003c11f4b7f82fe42d474a4b7586563e4a5b4c2e5033605a25acc73722aa019a5abc2291f251ed618a809e83cf073411d87b503cd2d5607580f3017a0a0a5a9c4270dc12d4605c811a8c4f0a2c363433f867e189a5a7d12907091f4636387d11fc51f0612687c0960f00bc0c08afd83220182538c6dd00c925ce8698204802b41bc00a44098812020a4b7c41d1e2925b629d8493037a466408149138b2a1da245ec49d020d22ee757841d1d651fc61a082568fa343143e847ed866a3dca3f5c41d15f91fa601980648fc33fd42ca8fe287070cd41c191348fb3165419a8380881710bc12b4085881602123ebc1af0172) (ReplayFast.packedGroup 6 0xa761f8860f0bc5093e271854e847b10d4303423b8732121211cc5eb0d5907fe13582ec83cb01d403781e482cb01d4039816483ef0c5c35841e98fbe1eea0f3c84505fe217a0f2c43d07e107360d9833082f31f7c33e41658aba17920a1c45509f904f6028876522564314898800b02d904b603a84250ea903d6096819901e904b60968ebd03423cea096c19f0336068c76040f5833a066c77c40a38672025e1c086d300c90236027849d0eea41c4083408b806a0e04042c6d300c501ee218860680ef13ac02fc5570d36154202ec0c704d605d2021c19f0522040201bc0bb034a05d2016c077005a3e3c0f48def0d263d740958131024a3eec74d8fc91dc63f2c37c8fc104b2029c799819100e2014401b8e5d005e010c7e383a102ca3f0a021c7eb1f9500de7e586f91f8209640538f33032201c402880431f8e0e847e184270eaa1b740328033006d010e01f8fcb014e107429e8d270e4644442214037843e3e12016c077039a023401b80a70152017c050805d1eee39547b18d1d005a094c0e88051008600fc04284090a55010e7948e8d025e3de402183231ed9010e058807305ca08fc39b86c90102010c1d087ed1edd01761958f350656017485a8e62806f04f401b808d039a01dc04b80f5011637dc04681cd044208b41d2807b025a028c11c412d807a117a045c08b04a6074408e82291bba04b46e586f901723804172823f0e7246ec380830d05161a84089809d1c221a8c3048e14825b08a405981271c1e08ac10f8e130706378a07ac1d1049e08a41da812c812f00dc04681f7012e08a40558e0c812f08a46ee408d839a094c0e8805100e601dc08e817902860234794812b0262049479a8e851e8a3afc05c86f91e723d1c0ca80f51e86025c1d08f41084e342c86291a90e4208fc363828b060a045c25681e51e96167430041e5867e0cb4358409781723d1c129805100e604542558f41084e342c862809681eb3cd40958e85024a3afc37c8f39032a047405c8f4704a607440288073083a14f468580fd218a46a438b823f0d8e0a2c1828117091e14ca04bc0b90c4e044a046c14302f20734129805100e601dc08e830b01ea023404b80b90df206bc08981151fe63d8c14e828b0956065c3e8409784a6074403981e5012e04c40928f131dd23c541158f17047a0b9c370409784a607440398ec71ec604a47bc822b0742079a046c077039a05e40a180f50616094c0288073023a1d2c04b81b1017207fc098808d201a3f54807823b1a16431436391350516045c25590090b2a08ac808423b884e0e84804408d823a03d41858097036202e40ff81310e96094c0e8805105ca02343cd823f05161cdc39c811722ba46ec11d84ab05be0d2c215842720390d2e80c842920650b7e16f833f813a182c2c6816c84770744129823f0e6e455414e821f0fd23e2a0ffc25303a23db4172823f1ec607fc39b40978e96094c0288073023a025c05c8113022a0a2c11d813122be1e6c806900f0956109c80440978e960744028833f011a025c09881251e263c5411ec4270479025e172825303a201440398ec7012e3dea173c595047b0e84783423b84a6074411e8f6c83ff455410f87e91ea503d607a830b04a60744028807303fe1be47f98f631fde065c20e8d0b235208ea14ecf6302623fc20ffc6eb024a0c8c77440f58616094c0e8805100e604743a581ff01ea02e414e900b1eda403c098841d0a7a403468580fd218a46a438b823f05ce1b1c89a828b0cba0a5c08b8747091e12ac297900909ea166c3e9429d83a2014408e808d0f360e5c1458131022e0a7425582b3856610742139016856740ac20d9018853b40a420e902e83ff0c2c0d881fe8527009c05e80bf04ae16942d5864083ff1d2c016825303a20144039811d03fe02e408981150516123c339879b20163db46ba900f0262107429e8fd5201a342c3aa80fd053a129c25590c523521ddc38b86412012081411f852f0ab21dec2cf859505ce13d43ae84470f96184a11ec2e5056507fe3a5825303a20144039833f05ca023414980b3024a0a4411e81ff1ef50cfe7b681251ded0c2e1a583ab0646094c0e8833f05ca08fc39b91550f4a07440288e8d02623ac41d0830a875701440e8834b06461d2c19f808d117604ac1cbcf77083a3dea1a5ce9d02563d8a19fcea502563db20a1c14300ee073402e832704a607441958b7f1fa90c2e7528eb31d56066c213808c80bb0c9c19581d11faa0cfc1958fd5023a074412982e5047e1ce48dd819b06160a2c02e81a702260064040429392de3c420bcc1cd006e05e46ee8df71bae0d2c149438384a60744028807307420eac7048e050b2a00e41c1434b84a606440e8805105ca023411f873722ba105c12981d1045605b4709858d0b26181c70a429386463802127c293049e0e5a11cce551ea63df47b9824d1225079e7be8f731ef616540ce8b5280f7094c0e887e11faa44d4172807b0e5104b674e8f63025a3fc20bcc2291e6a073411482210e4e094c7318f631f0e06043e0409781660a440ff823c806f073412981d1047200dc6eb832716fe380201bc1cd04a6088411680971e5e3d2485a8e4f006e09340f387690aee165479e839f1e81025e0e6822d0452088485a8097064e094c7358f89202200dc12681e70ed215dc2ca9007073e402204bc40d012e))) (q (q (ReplayFast.packedGroup 6 0x8c00f86370c5a1a3c3658bad215612e424e83cb11ad340e126807e99ff19bc25c4cfd8fc619fa67dc05b00ae18ec31784b883ab04940ea4cf98ca219f20eac0a703a933de43a8cf585fa20da679c1d10dc133c6129913499df214c410c2fd104133b617a88be99d70bd418b88b4907b0394140c83d05fa21f20eac1810501074e0ea81d30d9933a633c8ce78d9a1f6a672c63b0c5e12d2671c2590c19338644785bb85fa212a2dbc5bb0c5e16da66fcee5024a3d7a140c02f0501337632686a499b7143434f41e390c6223c0f18908830b06146db8da9030236d20c2ccdb1b5e06146ea4cdb831205fc6d64cd18ea6150204bc013000a025a37dc6610df5173e16a85cf0d7a336c2ed86850cc63344664805919ba3e62668c4ef1031332e2ad857881f3015c02a8cca81ef03e407b90dc996f1b74871837e8b9f176c35e8cdb0b9e10ec02d8055182e137427283bd06aa0b5466d84bb0d0a192c3318cc919a232dc66ec595200132de45388cf11be114c07d8cb6982f199c1618c1699b7173c21d805b00aa176c1e04cd98cce0af4659408b866a022a2e7c2d50b9d33563308cd499af016c02b80551c32374424a8e0a99ab1ad484645cf8b9e015c02d84b100b23fec7f48eef1f321254422866311be16542ed900099a737e40938dc2999733146658db900ae0154667c11f1b85332e02b8cc500aa376a662ccc5024a04ac73e4cc59d1604847624107840a434c0834cc3824a3d9a660c05700aa37446f0811f1b7d173e2e78cc109ba330c02b8ccf05aa331466588a71742237a668c11d00b2015c02a801f002e37b476e81211f323a6416680ee999f026c02d80590b1a182c6668fb51f4e16447db4ccd999a40942c99026999b16542ce904099871a0c1d98ff68b9f330404d8cc30b9e16341d984ef0c16206c40f85f12071173e66184ef0b9e2062661c4ef1985332e04d805b00b2198c30485ba9993016c7f44cc78f5e1aa2661ccc10976204c40f8cc3198a202435e8cc90602331a664c099038e0cc2663d0970f5f1ebc3fb4cc58cce305a661c681191133063308ba30d06322265fc0170042179c0fa480b900e0bd4405480d92ce203265bc4a1211611d265ac05b00ae01547738df5024a3d82659c05900ae09a41584cb180b60164657c5670b7132b602c805706360aaa655c4531952422c8444ca981a21c02651c6e30ec643d41bf46c38d8605b2650c1cb0f1b096c0b6477988861e343bc43dd86860f7264fc4f702dd32761a88640827704ec08a423b8d6e13442a78461047612ba64dcc9b193a24ac0688a36993b03340698980993725644fa80cf16612036400880d01a6201a4b3c967104a03444194967819e0334438496592ce170c4b24c998fba1eac2bc4c978d221a7a64ac6690d59324e327867888170efc20583c29923188c13e4c8f8aba15e2646c66d06362bf23a5c51b0e96188430e85df21861a923a5c51b0e96312a645c64d0cf1322616a8c169767159c5d94c518e9a1ec2627c673095d16962ae85a50bbd312e28d84f8989317b42b085de98830d941b9802a82cf00640b347598eb21f2a61dc663182f1af43424c0b86de0efa382c70500c92f5e3c484a09777033c5a74bb38b96160a45dc4dd11752ec65d88e4b07d239125d8c3eb07da3c0a5d1c6bd0cc22e725d0c0fb1ddd2e7e35e8b9d8bb61a125cdc7db20912e6682586a6972f17ac3594b958e9e11d25c8c06d0ba6137c1c983be971f138c2424b7f8a2213442044b758aba15ea5b4c63d050d2d662658b5788aa11da5a9c65f21212d3e22984c108ed2bf635c86b081471084051413f8d3604fc31a833092df194c4b746d98db20a5a4b7c2970fcf19f436cc6d90fcd244e28d84fa91771994343485f887a01e473244e18cca1384422c6bd0d0d1fbe0c28e568fdb01440e586c08fd7109419c859d070d189e1ef83e50a1e189a3f4c259034644c2070c2cb01c20a22299c5390a651f8632a86a68fa306a404f47cd83b209023e2c7ef0fb51f0e2ae90548f83414c33d47b3871600aa14dc057053515f62ae857c8f4b184c3cec6d50fc51e6e3ee877f08ed0216042837e8f2f38ec0948e228c3f453427d429b80b612c214ac2950c3e0a6a3cac59d07091dee05780b31c491da636286de861f013c6574049809200aa12ac6b70d59052612a81d1052208140a4830e8ebb10a42c883808ea306ac060811a84631784180823105d91d2e3a887f70f2a1d042f785df0c361a9239bc31304e20bb2399c7010a3e1df482586a4839b0c040e647258dd612f428f870106021dfc19887a103661502390c7830e6a1c1e2ad857a8e03114c25e84768dd7114c37546f98ea61fda375c4bd231211dc369c7810fe91b1e16a868a8d27039416582848cbb1444242462788d2140a079c0bb02e903b6079801901d918062f786a68bcb118c24245ab85ae1a1a2d2c5790eb21eea2cfc6d50c31155e2868463090d15463bf87ab0af2188423a452f88a61dfc23a452b88c6122a293c2cb051113f6230848889eb0dbc24644ad85a60562253c1f10511117e35f854e881b01b40ac440988c2121a1f8c6bf076b192434f43ab8bde178a1cbc06d07850e0e03880750286115484c879286971f7433e433f8f421e8c3bf87df08ee187433e432d8ad615a4015430b88c61402173c07500e6178a16fc1f10505) (ReplayFast.packedGroup 6 0x397274ac66903ed2d660688b589d1b0e4c1e04e85840e16e2735c5670b0d39761c98d629cb719c41c985b89cb341fc33e4e57887a17bc308491388aa244a72ac1f30b15394613982ec9c9f147c6554e4b8c9a194c3278b789c8b19840fb45618ac217b42f04b0f8ca619445874e158c1216ca13ac21f066109ce13982750055384618b833085e30c5c1784e0f8cd607da706c63103ef1ae40fb47e186860f7a3a5c3c90e9508c62b085f704621f82704c4e507e5381628f84c30f5e337214ec4610539380632685f10b8a42122dac6710412159c2e685b49bef0c4c13882b50d8e0b0408a4def8f4a45da6a5c5f10b8a184261dc5e71a9517462e88c3a9a2f1a4401582731a2d37a628f90a28eb71d6c3c94c9d8d6a32726f1c1130971303628d8c0c98e315846384de18a52146c60f4d879b0e2a3a6eec2ff13fd375e0ed82ec9bab090c1794dcb8a5230626ddd07d0cf936de82986789b6b0bec4e84db18ad607b42c24daf8cde19026d6c2431b4f0c5417647c18f82323a6d2cc8f172b2e543d84da388aa114c60a4d7385fa35ca6d0c2fd13b92a464fc82fb05fa277a4fcca9113f1367e17d82fd13c9367617e8d9b85fe2a5a6ccc5f70caa1a926cbc2fb13b10d2e13087d3069536561ac85509adf08246b74ae593fe0bec4f24aa995522b9407d89509b27033c4af4d91893a38f26c7ca8505fe27b26b5cd6b0f61363617e89d09b1713bc1f94d898a3e1a926c3c2ff13ed361633382c30559360e17f89f49b03076c39b4d7f8ab6193c8bf437986f21682589c64f16251e1e2348d7c8e1f03ec3c3870f026535f63378393095d0b1e1638684993b1984356434f869e32726bcc4bf099230626bbc2fb13a535d64fc82fb13bd35ce17d89da9ae309c418982ee9adf19c43634a9185fe2a426b6c42d0a9d35ae3a7847c9ad30cfc2a34d67885a0f7a6b2c35920f1358e33785b29ac30d2421983de948b12fc5224d5f9abe20be17e82f5105d357e41382f910d920d617e88349abb1a3433586409ab719e464586510ca62dc2606c51f1819356632681789aaf0afc155491b923623e428f88e084fb098413e4d5588d600aa6a9c0d12149354635c86ac99cf15843278ce698931d3c3d841e98c9e07a46244d4f88da00aa6a6c5c51925352e1b58bb29a9317c42e290ae9a8f171c3094d45886a182264ac6b91929350e3ee867e992b0c5c64a4d418caa17c4352493581a6034449a4d3f805609d42368640983714a460d4d3d8aa21f7269dc0cf21492d46264847c91132d440ab47c58f8a19f243fc88910fd16261b585889a7317342c24d378bde42ba698c5f10fc134be17e8a349a5b16546894ca385820aaa64fc7dd0cf132662e985b6992b1acc358866904792c8659082f913f525f6261897c969f0bd44924b1f85fa20ca54aca9516330bf417a8a18952b2c6c17c89f292db25b417a82fd142925b64f682f91631222617e82f5143d220e3268653162d21fe58f82f913f11de6054877890df065c4b647cf81721f3a430c5c3193121560548ca28fd301443f44149833e0522399c6570e6514ce20e8532811b0684046430384b20c0a149c43705251e563288a948e9717bc3a54775833a327a210c4290f290f3e21083ce8a6b068c29a46f380a61dd206bc12b01ad1b462888b8e85531064154413b834e04ea11dc66b04751aee2e08706894f0b2425342e1809e0b82321c6bb0c850f2e02a805b0da20f2c37944e185ae1382423c3e107be118c1a1848a828f051c83948238b3a1b0a39fc43d0a7d079639f81e48f7f0bf442347718bc61d3636b90488e7f0bec17e88228e7b176c644472f85f62182363c2710559178e0688b4e87e7176c363429d89a61212128c2d50df50796446869900ea01cc444825103ce07942f183ab0bd60a720f2c25103ce079444486990f721f2430985eb0bde0a7664a889484a3079444480750bda34b462441e591121a6403a806f00e616fc69888830bce2154437829d04a20bdc0f0886d07e6079c62485c50f7e22443a682d503ca190c43f43f38bce21bc34c807500de01cc2b3858706aa0fcc3b8872f0bc60eac2f58d2f11290a7603a806f00e61cf439f872f0e9a0a72698c5bf0b82171c0f38d31112134d62e88d318cc63222697c669062e1aba696c7b90f92184a258c4df096107a60f4867c812f025c1004d2b8c7a16e2694c6190f3a19fa5c9c26b05dd2d4608c8b5102b11b0e04b86c2949f293c17c8b92974b171c2e28ba49a4b3fd480285dd1f7d348e1ac857c952b12fc22984a28fdf0bf417f8a9482ff05fc3f78f2a9a431444243465b8cb6194432b8c8092f326cc4bc8359130d2f4e383857b0aba2f4a3b9c02f0ee5347e2bf8d1d8eb2184a0fec1cb04b207f268dc9d113b60d644e94d1988c6140a68bc641068a34562b7802a9a27193482686a485530cdc1f483cc83b7076c121411b8b6e16cc154866f0235075e0eb820a97eb130426284c717e93266327855b193219ea688cd111196130c4634d11899212fc46c4ce799ce19ea687c81300b6015c25e84b110211e362ce878c9a1b1454245455f8d82157c2bc46db88aa11d20c4c6db0d4905fe0c4817f1ca13426148889c9a0f400c7f985dd1f7934160d08bad893a040a365c0a1033e338a31bc25b04a63f12316c05b00b219bc2dc43cb8136026402d805700aa)) (q (ReplayFast.packedGroup 6 0x1f742ec87ab11f223cc35d81e10f2a1de443e479584d22f3a3bcc77905ea22e23bcc05900ae0c4c6ab45f3850203ec40982d3050203ec4098fc711f619442df8fc711f6016c02c80550cf61f743f185d90f561b5447c88f30d76351c43086190be60d5401c843b0776139c46583590ef237942ce8df4851b0a0416982bf102603ec450428180b20a342df805b1b8a23d42db85eb1f8e20f43ca84bb11f6194433e87db20961f9c04c805700aa005c3f682810cd23b9c6e188ff182a337429682590d8602840538081038e394a6e2cfc711f60a34538c5c511f10a0616482808fdb1fb4146479585a60a342df87e7107a12ec7e388fb0ca219f43ed878909ce232c3ca859511ea016402d85b70bd6114c250842700ae015400b8dc30fda19a447f8c1504b21b0c04080a11c851fb62df8fc711f632c447985c711f11da605480ab026d0a366e988f51faa1f9c2ce8fc711f620f425d86510cf21f8c36a861311f109963a2805700aa012c35587ed051a0a5c6e282650ed10a3614686cc8fdb015c02a845d092e1fb45388dd09e4f3c9c3558efb1e460a3424b87d29ba73f1c41e88fb0976194433c87e30daa1f743dc87ab0136016c02c805700aa174c2db8f0f1ba63db433486089edb3f1c47d88f900b2174c02d85b70bd632c42dc88f30ab223dc5d185790c223d9c019841b1ed93f8e12f86cc9fab016c02b8f0f04563b9a7e5c2d31dcd20f641e82d3107a0b247e388fb1026131c02a80571f9636f400b801f01d13f2e04c81c6907b3f1c47d8057107a204c2638eec907b3f1c47d848f00ae20f46888eec907b015c02a883d02a91f9e02c80571da60b4c02b80591f8e23ec3288813098e3b4c3f382c910f91f9e7e388fb0fce0afc45047698ed201923f3c2610fce0a627e3c05b00b2015c00f80170b9e3f1c7e488d91f963b5c2488edb09de139440988cb1faa0b4443e80ef01a239ea7eacfcb00b2015c7e38ed29f97176c60b8fcb11413f1e7e388a11f9b176c60b4fc79f8e3f2e2e7805b1f92236424e849301f6204c16c84ef1fcd3f2626e829a9f8f176c16a805b00ae3bc477385951a6a23d27e2c49d00053f0e29787dc9f83016c02c80570ce230fc31e82b49f7f19c46594fbd89ce232a7ddc5f11bdd339631d809b00b6015c02a84bb19ca344446c87490ca2113c3e0835507753eb61b785e49e670d5421d83bc97670dbc5d94e11891e344446984bd11f5215635c8e1087af143c1eb472d8ba63cca2f2c50d0bc904ee05c813a8477144411d40f7809e03da208c04f21fd103e208869d081d021639686e300c600140b64003824a2154837876f0022000c0424fab8726137c1e04fa989c6154a7d1c37b0f6e0c748774f9f8b0636c46204f9384de0a12551ca0f05fe2a8a7c7c31d013d3e2e74f8df902423bb27c1c09d0c1137863188633019116b62d68640987f19c42dc499d9bc2267461f4ccf84e2263a32dc65b1f0533166628ddb199e36e27c4c1ab02293e1e13582849d9306ac060811282fb06b40be4ddf868600aa6decddf1d1e36f40928e809bbf377c6e7812b1d91377e08f81211bbd0ace21182b28db3193436c909a86830d0475fc26d04de00aa60ac64d1d7d06263268188933b147c60a48f191fe23c428c88e4931f19cc850498d931a2674294898e9347268c28c899a9f0b02f405f86408cb3193432c44b5818612d27c1c64f18593dee2cd86cc9ef3005c011805500b60ddc1df4f779eee12fc2668994959b131c4c34941959a12fc2668940959b2b34263893e9eef2f9426389849ee70e2c1e04f59a0ea07fa7a9cad715c613044a7475b9ea61ea227cc65f08b20f242948f590eb613e27b7c5c30b8e2d2a7b6c3e90ef13d9e2ae85de9eb314a47ac4f639c9619e2609c45508a6304a7b0c0fb1dd93cbe26c8f2e9ebf3cd41414f5d8bde1e946454f5988b2421a7a9c4590d99375e18b837a8db7375c36d4f4b80da13ac1e1478f8cae1e3c35246598cae19645b74f49859a0cc227dc45909f53d1e2e085ed0f9130664d284c718313d1626184cf13213d0e2618be09d0b19bc3208d158ada34522b7c56f1d093d0626389ac9e7b0d9c245478f8f1e12826acc6b9062e0b4c19847c58c9a1f125d1cba30af51fd68c48d590fe93cee26184c915992f5e5eb87da9e73134c2044f3583d607bc0154f338ce208242b6838d0b713cc60f08bce9e5f0e4c1dc4d2386b235ac6914cfd80da0efa5d1c73519f91e6e3cd867e8f93184c3e487ab0f722dd41258ba28697194c1a54f2b8cf2414c5ba4f29899a12fc4c74f038f561dfc5ba8f0308ed13ee32f80fb09f53b8e6248d2289f73b8c27d4dd7989215f25cccb990f8d1b1e1388dd70d8d187e32b84590a52187c3544f15a27a2dd2789c4bd1ac93c1e17d8afe9e07032c0f082869df3032c099468989ba1a2277bc51b0a3e304a4c6c51b0a3e26325d1c55d0bc114161688ba287af0f5c2824ee981f6197c22c8519233a3b8e3ad84a08893112404f4ed9871e181a763c94701f62b72760c3590db631242bf4da586b2369275fd04f0cf916262f385889d7b1ae43594eb38eb6410a758c2d105bd3abe0f885869d5710b41f049138bde37ba0bcc51b0c9a13240bc87930fea244c84f815b06022e4a752c51f1a813a7622c8519211132262eb8c889d370dcc2c34d4b9a961e746a64e5d8ace) (q (ReplayFast.packedGroup 6 0x219c33e87db0f124224403826500b2139c7d942658cda219c334888510ea130c3fe864b00ae01540fc847506fa16742cd85950cf21f743ed87ab11ae374478e8f251e4e17641d983af1102222c78c8f050af6110401a826491af126c14786cc88eb19b423a88669197016c07d8291100e0b4c7e9447580b6015c7868cc901f60b4c40341e380c20a0407b88750986016c02b88930a3e078c7868475100e03ec66482bf10cd11d602c805b1f4e015c78687c51fd20a44160886683c70a0407b88751126147c03084c30cee016402b81e31f663b7423a8fb51916344c3f284290ea6232c08e805900ae3b7402a8ded10ea1de41d983af05823ebc7d086750152163404548cb850221d4449851f00b2015c76e80551bda201c340c1250a8111d643a849b1126147c26186770b7e11d440380fb10ce06243388591110911d643a88930a3e139c23a887083c7192c02d805903762214338886701fe126c0f185bf0b6e12562f5818883c7015c2e98f228377167469640ff8f8a0a445eb8cf881df015c1488eee80c303dc1408061111e21d42e786610a3e224a030c8d701ee078c34081bb0cda22ac077811d11c63844469864b0502016c02c8057092a3e9476b80ff00c23e42077c8e31c22234c02b801f002e207407784f101f60344740449588a6016c16988cb0e021df43c484a3052212547e9406180b6015402c8de7029a053c7498f5701a6035403048d783c61a0407b88e311ae06ec3348e11093a23c427882d311a6015c00f8017109603c40698e7c91e3243c04d805900ae3b6c2ce86071e41235e0f18681037619b44558669121e03dc47188d308a63844325828100b2235c3c584a1093e23c47d982910b3a404c355903c91e303dc0f1868111c6384414081bb0cda22ac46984530c9619a448788d70f16127c3d08cab103a09842a081b311e61df44788f7b0d72192c02c8e99029a1b3419885970d563eda478c1b3103a015c02a88f091e706cc655881d00ae015438088f181961aa246cd1671bd91aa616981508d4b0d5421d83ba83770a040f18681123a03dc3f688d311c6384402d805900ae06ec7d98f1d2046236432586a90d4a0a442ce88ab0ce2243a0ddc28103c61a0448e80f70fda238c46984531c221ffc32580550096007c00b84f1023a11d41d788d90d521a940dd88e791ae1e820ddc25d0a7e150420f80ab032a03f43aa87130dba06ec06980f11b7e459c75448d98fe6235e3bf87011197034c425447580b6015446587f30fee1dfc3a984751e6614fa465c64b00b6016402b86a90d4a0c042f585b7194619d2340c0f70502026400f80170b9e19841f9868109de03bc43e81c701f1228614088f10a3e146c46b487d903e147c40841e39c1203dc47181e3057e0b4c455881d01f620f640e82810132015c00f8017109603a40e381b5019a39e2409c05b00b2015c77e8ed50b3a3bd224ac31719d9078e07b88e30502026c02d80571232078c48e87ed1fd23bbc24a8ffb09ce207407d88ab0ce2243c30585f12005078e07b88e30c5218c41e580570cda1ae445588130e921454273881d0d3e03ec65f85e703c63b3a409c66d115619a448789190502026c02d805900ae2314227843d1fca3e5477582910b3a3f5c3558ff8901b10f448c47ed923a147c47147e787961a7a291c89d0a3e22b207bc0f70537134c14d40f781ee0a6a22bc4c91b750a36169815681ef199467084bb0cd619bc339864b051a219c44988850cfa1f743f284df0efe1c343a9801f002e03bc403828110e21ff404c8059038e2034412847716a2428c0da84570a46151c09981391d1200d405481fb03f203da316c2fd10510a3633785f3051a0bf442445f385fa210a146c66b05fa213c2e28fba85033f1c47d828111b20a3447a88f90b8a17cc3358fbb11fd17ce7e388fb05022364316846111960a3447a864f0be621f423488e71aa6204c02b8055003e005c16984df01e205522f9c5f30c6617cc31f862d8502236402d8057097117ce7e388fb11f20a3447a85c50c9e19ec3ee87ab215a2f3c47981e10d750a3614088d90ba633ec31642819f8e23ec02d805900aa194414085f311ea0a3443e85d30b6e17ac3e088a101f6204c167822f03e223cc47c85c71a8e1e763ce867a8f8319c415c8cb2851b17cc47a828d1142016c02c85d3187e0afc3f3428d85021f0414682910fd91f0602c85f311ea016c7e388fb0ba60a0407d8813107a23cc32880550cd223e42dc88f70b8e15643e08ce506aa0d2c1df84531f790a3602c85f311ea016c2e985b70bd60a047e388fb11fe30542498495051a332241ec5f311ea0a042478fc711f6016c02c80550b9a159c2db8cb1187e17ac33488a111fe1fb41488c150976302c68847ed85020a343bcc05b00b23e4424e8f988be70a047e388fb0ef2228407d8813107a29c443e82610be623cc3f68ce711ed17ce7e388fb0ca220f42f9805900aa156c82a81e1051a08ba538c83d05021de445080fb102617cc7e388fb00b6016402a82cf045e07840f88f9b1fd623cc24a859b174522e60f882cf045d20f67e38a7111f51fb622984591196239c2738fac8ef30afc3bc47e780b2015c31e862f05611de602c805705560c041408fc711f632b447f88f90b1a026c02d85f11a92182c2498495204d17ce2f988a10b7e3f1c47d86510cf6) (ReplayFast.packedGroup 6 0x147c8c48cd720463ecc78e8eb507fe096424d81bb015e067c090810103a625ca0a9c0150502130c67b4015850203dc0b4805b00ae015400a81e30a3e131425e85cf19ae3ad440e88d3111e054c2ab81b311de0a3c18082d90a861e843c8919d02b60c44244884b0c7e058417788be8623150c3d0875706aa0da446283f505f60bf43b942d9897a234c02d805508760eec1b4880d11890a3e01887ff00b6015402591890c3e1fcc3fb80b10f561e443a9904320d210ec05483c10776018c2df835506d20dbc36e88c512120f1c2af41e3802a0a040b488e30b9e22842ab88c709960b64687401581ee05a402b8055002a21d447185cf1142155c46382d9102203447408dbd00b22044068832505863a9c6848e96802b0a0402d805900ae0154025851f0cae173c66b90231f663c7475a87ff0062126c09080af103a054c0d981e311a6155c47785410f421e7c3c8904b03a6410c8ce91890672005418841e38936195c28f85410f421e7c3bf904b03a641e48c48335002a010a07bc16900ae015444981e302a606cc07b82d9123903de472828100b601542618cf90fba1f943bf87530a8222842ab80f711a9078e472828100ae015440f84c51b7a06cc16a891d19f21f743f2877f0ea632a446a8557114215020b4c169051e224a0b4c01f002e03c40b48cf681df03bc7cc416983c622841be81690b9e16ea0b4c37d05fa195c14084c300b23ecc02b8f1d00b6408c24d80ff06fa026400f801701d205dc08e8f4d033202cc37e870321ca0bd40b4437d8cae173c1408059111e21e426184591f6603fc433882510f2026400f81771e9a05846b8886a83c70a0402d805900ae007c00b84630a1a140c0f185cf19ee195c1fd888f0986408c7d98f1d093603fc433837d01d10fee2e78061050216ec32b805b00b2015c26190231f663c7424d80ff05fa0164231850d0a06026402b801f02ea20a413883fb0569078e140851f19ed03de83c86a50a8d02de057845d0941020e7778cc31bf501860f1828100c203dc04184c319e9020e04181e3016e0a3a1ffc05900ae3ecc1488f1c816f01841ff80b7031217ac02c80610cee020c07b867500b632621ffc0b700c2016402b8d5707f70c043e2437d8132007c1be831302e90df602c805719450c3617d88208107078c04182f504cb0bf441640d980b60154705859d1c41020e04c801f05e205dc17880b703c60a0403080f70c960fec286850f09fe344433e87dd0fca1dfc3a9853f163e33d400b80830e0241e4069883107de0fa473740b783c60a0403080f701b2099467a80b70cd217ca05bc64b0cda130c33e87dd093212741be80b707fe0c3420082f5116110063188099003e14340ba8502861b0bd418643ff8132007c178817707f6143458f43fb8c62035664a8500816f1dfc2618701016e034c41487fb01a907e617a889681ab03543258261023a016c02a804b05a61de46fa81f900ce1f4c36e85630d8102de05b80af08ed0df63368cf50c5a03ec1a5c2fd10010c3645a8519116d099607b82650502147c0f1828f85fa213a06cc1e30502018407b80d9051e147c186833b05a621f219dc4c319f21f94386833b019a213a19ec2f511810cee09981b5109d0c3614780610502130c67c87dd0efe03dc06c851f03c6015c00f80171dda0a54273887d109e03a40668e7c852b0a0446a870101a6213a147c0f704cb33d40f140d983c60a0403080f70c62036413284bb099e344429c87491022026c02b82d3089e3baa132c66d113a098433488df0d721a84325805b00ae19f44b787e30fb60c0439d87450d660a642f581fb051e0d2c132855b0b1e23742ec8f0e851f068c3108265084e0cec1bf876323760bd418642658c9616842e288e081b319b433481e30502018432584c30a42146428e828f114e23ac1308cf912de1f6c3a2829901b2114c24b8265119d036612c87890946074c366833d01b10a3e14080610986078c325828f0cfa1f6c3a2878909460a5413082990697166c1a542958cda18b2147c2810a3a14642908061098619dc07b805b00ae188431284971e160a3c1328fcb09e10a3e14084c30cda192c44f8cf912de1f8c180873b1d7a17ac2d085c511d9099602d805700aa372402c8ed70d7219a431486310136012c011850d0a021f9c64a860707be35ec1f383ff07f6100465f8ee10c6e3bfc7848e471da200d40548d0283c70a0403080f70c6221d426181e30cd22214132851910f20a3c22988710a1a14041e2888b03d2221a147c0f710ea0a0413281e300c21ae4261864b0cfa1f743f187db0e761b543a2828f06fa19b44338669110a192c14c82950c460c0435985eb0b461714445437d8f12192c26184a30cda219c334888500ae16742cd85951e4e17644408d4711150a3e32584c30cd2221433688670cfa1f6c02d849d01f6201c1be828f05a6232c35586cd0b323fb21bec0fb100e0b4c3bc426583c619b44338061050203dc43a84c30c96016c02c805704ca0df47d28ed701f6201c67c84e70fb621c43c4847588a6127a1bec28101ee01840f182650cda219c43a84c30c9619f43ed874506fa189424d829886fb192c030828101ee21d426181e30cda219c33e87e50ea61f6c3c487dd0efe015c02a9089100e0df443887010a82032c0d986a886fb03dc43a864b00c20a0426181e30cda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3047c4449588660d2412b447b827a0e04006c00d08f3004c37044578856107c29f44518ace34e2222c50b0a05104605c8116880f06bc08c44018efe178a1ffcd6d0a010fee0e28fa300bd043e0878156878f0bf4541437da0f21b5c67c436588321112143c2871b1a2a0a168c46109a612ba15dc6650d110a1e1438ac90d7a16fc1438ac905a21bec56582bb15361a1483086630cca12ec5618abd0c8613bc2728abf127a2aec28f80fb08a61e3c2fb8ac4867b0b440f882830c6618f434286990b090a1e1438ac30b8a2b1a143c2871582171c563433b89861fd2188cebf0056036c14242e1819e11f215ec06d1f550a1e15d8a9b0c9216fc42d81f10ace161c2c283550d2a0dcc1b2836f1d7e2aec1418287059e032c49e84cd208e1f743bf847908a2114c320866f15790aee15d8ac9057a199c203909d008a2b1c134885b1d622b042e08ac30e5a082479a87cf05610aee13482b905c20aec56142e1857209a442d867104120ac416f872d050607bc3e78f348577170c16f8ac0855f0aec33682690f2a064c35c831b0d260114157906706610b6607284e709110ad615a8945099224fa161cad715de132c4a742b5899e1334567429592823d4a0e9c5f103a50a3e30887590af107e60fc828f059206ea147c9d905f627cc37b82f7143107e60f081f914aa0a3c52b8d3514ba193452d85c720aa157452c428f94b6078e2f881e284f707c43ca42518fc61b546a341f983e206ee0dd89d883c717040e9cd1d0d7506ee17d89f2837334c489e86ba83270adc84e4169897e3f0c84d41538b3a164c7f5414f8f561dfc2bf827b08f504060cc810281ff068445e40ef858232b206cc50d1a3102de19386b08097005435c806100961ac467588748117176c128404b802a022c66a828101de012c00a8061016e03ec06c40f79f2e0a447ec40ef8986131440e40b7802a015c0458eed0d72018419186b08117012c32f801500c20a0404580ef01f603dc2728871016e1d1c3bf89670e0103de07780fb0d6a018435883010502197c13082970e8e1dfc65484e5163d022e045801501df018406cc1f71015022e025865f002a018407d808b111e41243ed8745016f1ae435881f7060221ac131829681170054030808b05ea07dc45f408b8096098400a86b901f612ec030896f06021ac2025c01500c207dc64681f910cd0056030828100b6016402b80150976022c67b8cf90fb6412c06c88930a3e46240c483010bd6012c43382b50c7a16f44428d99110d012e06c8281002a022c67b88930096201c28f84bb19f21f6c3c481010c4a4222025c4bb19f21f6c82591890a3e062412e87fd0fca1d4c3c487dd0efe194402c805500960474273887108a61c0483c84570a7e128424f80b7032602ac20d91310822455407f88d881b333dc04580150976018414080ef01ee05a406c811d029a053c162852302a622b206cc015011633dc03080ef01ee05a425d828119f21f6c82581b90a3e350406c88a883730afc456416989760a0415f8523115a229c0c4812b8bd6048206cc4bb19f21f943a987db0f12412c328805b00b2015c28f918903120c042f5825d0bfa0ad412f812b0b3a333406c8f0d093e0ecc0cf845d203e02a434087f90821054e24a805900ae015428f818902d23b747ad8ded02a63a620b4c05b00ae167406c8f751e1a3ab40a9c0a705c200c41a340f780c200540458cf701de098407b82d3020104ae02d805900ae3e9c76e859709361b32080c0150976022c1408cf70a3e06242f58cf90fb6412c02d805700aa040409088191a82206a090c05b00b23262080ccf90fb6412c8c483070a3e06243f287530e1a1d1432880fb0532374478681bb08521b0c3b481b90a8903de0308015011633dc07780f705a6207a07bc101050103be25d828119f21f6c82587dd0efe03dc077829509ce207c080c0fb067503de25d82810132016400f80f7115a37dc19e40f799f21f6c825805b00b2015c28f918903123fa47cc83010bd606ec1558c99114d03be02c851f01de4622057c5bf045d022e04588e300c22e7c04582d511c5022e140808b111e224c28f85ce811703dc045801500c20a0402d805900ae02bc32f826101f604042e7851f09ca235422980d1195239f473f8e7b0efa1a0c36685590b3616e44884101811602bc07d811d107902be07b808b00c20a040a987ed1156048402c8057015e0c9408082b48243015c66081211d2204947414121824204ac76541538502173c29182810b9e147c161816881ef007c00b808b023a03a2057c057015e2e8445540af911e016402b815281170054030828100b2015c05780f7029a074c2e7888f011622ac0a9c2b1020309c4676408b829a032c25d8153123a0404375808b05221de20e9c0af002a0a0427787ec82d3016402b82b104e20cf207bc0af05a603da045c4530cae016c02c805700aa12843c78dd11dba3c343c584290b3a029c3bf808b20f103de057801509760a0402b805502a206cc07b87ed111e04040a9c4e711a50406473854081ef13bc00a40af82a60a0200ac0610502015c02a8169002a055405780f70202054e40e887d0b9d04062628f8a81ef211447140af80ae01540aa80af1022133c7c540af80ae01540aa84c31f1621f47fd401582d20a0402d805900ae03dc00a864d02a6426c3ed904b19ee) (ReplayFast.packedGroup 6 0x40a033c0051c72004c00782151c56063c3b581a5035236a47128cbb1c61004e0548796801f1e5c00782151c5609640fd8e3103b20874292400f8b1a003c71d85ff020200040e4400f800638d410a8e2b031e0e9c1cd8e3f1c6606f401a8e411a0201d411e8e368007085471580031c4606bc7188259000a38e40d38e270156003c6d4841b0d86167472080051c72000c71181a71c4e02ac20d81ab1c4a01c40c782151c5601440d78e3104b21d543bb8e3d0a7a003c6d4844307ce03f438b809d0b1a182c350853109e613dc71b8d0107ba00d4719400f800a38e420d80031c4606ac7128071031e08547158051034e389c05581af1c62096407e8717226244ac71e809d001e38ec2488533070a1084350858d0c163902001cd910005003e1db83b11c7e1f647194003800a38e40078e27083602ac0018796801f001471c841b042a38ac3b581a5035236a47128e3d1c6202a424e83d0800b1e5c0028e3f001e38c40d481af035a07647138e230ef638f405383ad074638cc71a8035068e3412007c013001e388c0d38e27014e38f40028e3f031e019c0df853b076638ea033c013001e388c0d38e27014e06ac71280711c7a0854715825900a2063c38e87130eaa0214213858d0c4e38d2009c005002638fa007c0051c7e003c009c3b30bfd003e10a8e2b052209640028e3f00261bf471380a7041e003a009c709218a08547158291000a38fc0fe800f844638a2002c2151c5605c40538e27034e06940d48e231c4a38c4148800f0dfa0c0c83780050dc6019a007c2151c56003c0b880a71c4e069c7118e3d035238c400982031c69004e1488595093a157c009841282e3003c10a8e2b031e05c471a859508f6096471881d9105a0876867806883b306a40d78e27024a388a080c2151c56040471e417182e238dc03a82151c5638f400783a11c7617fc080c0690dba455487b87e91c6206bc0d68e231c4a124c3bd810082e30854715800f031e0e841cc85ff1c6601a401a86dd0dbe1b9431587110e3e06f472081c904a638b40b8807a839317fc10a8e2b00a2063c87880711c4a06ac0d681c8837b096c0de4171872616341cc8e33074238ec6b08bd507ce11341fc8c3b02e207642bb85c91af20d7a0b8c4f3031e092416d81711c4a140c0b7863f01660bbc0d78e22801f023c71e84271c6a003c36e806904070e842ff41c9843a38c2007d0e70c5643dc04a82151c5620c42c68cf102da080c71681c9001e108c71182911c6206a47138e3d0ede124c1d08e3a8847063c04e81ab1c4a38f42118e37069209241f282db171920c687b88311c62189c71e4831835206bc0d68e271c461dec71e876f0846123c24a8e368c4f023c04a82151c56063c04e84231c6e0d2424a83a1043a06ac313482d831e06bc0d68e230ef62eb471e46fd834e069471186fd1c4914960d481af035a389c2928e228f5b17fc3cbc76b1b511d8e38b87628bff38ec3cb8131034e389a0c8c1911c7d14963d68e24842b0854717444784b6105c21784330bfe38f471c8e37015218342928446904702a46804821886e095a04bc595012d203610d8e2e90170ea471a4205845638ba083c3a91c75002e0cf804f0522002c898914f22ba003c102400b8012002c08347ff9c5e0c8c7184113823a04940898e228ffb015404f4345883a38f2024c34500911fee1c085951c7d1fe62138e3c8feb0cac7174065815201923b5c2291c5d0a8e1518e2e8ebb0ce41e7876b22561d723c6c07319e51c16009878c8a3b0fdc28e442b885638f20dec5930e0a06f23f6c19d1c791c16000800b0e09183603a84191971087671187970c19064610e8e2e828b06447138145018238940cd83251c6106460c88e2505a63b223f3c9271252132449947e18506427402280ea8f8b13342678bf089530bdc4b844a589521294320479f9eca376c0948ec485872c3457884c915b10ad615a82c28f3b25944b447998e06262a3c5c67309651de63bc878b13a603444e5478b819a033c5424779927e247c06989368ee7337c6f9436587d20d920dec25b1971040e0cc906f21da1c4c08181bd02d51da60b88b928eaf24b451c80d113ed1c0e49a8d9313fd05d606381748de710f42a3418188a612fc23b417f82fe0602370c36f053913d628884e309e91b5e2718d208d8318cc31e85b28d6b18f42c346ab8c6634aa2bbce290aee38ca354c6f316e61dd22f3c4690a110b1e2ed82c68b07179c2c144d781ba042426b81548d1311bc28046859b6e323a206c4df08191a0e4d5843d12f51a062e189ba8ccf0c9c15646659ede2d142e28b468403072c10046558f5615fa1fac3f518a215fa0fcc1f914bd18de68888e28c5b2fe42e18bfe8c53132451e4625899a2642311c98d134626b230fcf150c0117f67cd8ef105223f722f9cf850055178e3348d508aa3154464f45bd8ba6358a2ddc5d3045d0b1e33382c68b73171c53045a38c8e1a3c66d45a18a3633722cdc6510a3242022cccb7f0a22134402384848b2f02ec05f85028b1f17042f886552109161661589bd098230022b1c3d906a5157e2ca82590f31155e21488228a8b028403245438d723e3c35841819c763a1c0c08e8e8a731e7430c452399a604c40928eec8a4314447d4451d885a1f8227fc0f91001128e03980711c99126e4f182fb13f9126608f8e2e892f)) (q (ReplayFast.packedGroup 6 0xe0538fc48003019c00780030002164c2ca8e41053e38d2001c00300ae01647118e2b000a002404788a68013000c3b58da900b238ac006828b001238a410f8e2e8013080401987a6800b38bc00183230ed636a402c8e2b00ae003471185bf001200047188fc1033e338c089800a8007003c0028e410002027c12d876b1b52000420b80130d8638d40af84331c7238f471b860f0c1a000c0ce81a303a238947188e2d05d61f340e58e2880271dac02140058ed636a400090ef1c72027c0098417086e10d471a8e371c7a16bc03a876522561d9c86286e7014600cc714820d1c561dac6d4800900021fa404b80691c620a2c089800480cf081471f40439b520036053800b8fea389a004c0851c6a1fe471e800f010a38d40218e410b3a00247118067010a38d40218e410b3a002471181a1093a002c00640438012388c0d080851c6a127400580ad0126010c8a780910522389c1938e308087010c7128027004a01cc03a8e2d011a38da048c0930012388c0d080851c6a127400580ad061e049424c82291b51023621a824902e60f92006c13d001a0e1a021c0431c82007c0008093013e010c72080091c46066403880851c6a013c0058417086a349c71b8e3d0ece0ce424e837e8087021471a80431c5616740048e23011a019e0478066811b002471180431c5638bc0428e35085206640058071009e342c862859d043e32847144067810a38d40048e23015a007c0008013013e38e42168e3d011a38da021c0851c6a002471180ad003e009400080910086004c71c8cbd21de082c2168e411c7a0a2c10c8e371c7e1644046404380e2002471181990016013c048804301fa41bc0428e35015a0094105828b00cd02460c8801f00020574004808502b616fc04880930b1a0024711819900e2021471a800b1c5e086c8848da88123378436085b30c760322042c00f0012388c042808f85221ffa021c417008502160048e23009e002c0568043082e10cc21784371c7a38dc71c8e41034201d40098d27229e1c8c2498e3b07360e9c7198e3f0c1e0d92007c2151c55002600f8001013e003c7158091011e38b420b80851c6201440608e2500e2002c04a8e35086610dc71e8e371c82067427b812d0bba349c36e86cf001102560078e2b0122023c716841700a203047128071001602b404a8e41086a38f471b819d01fa43b41718774812b105c0608e25001616743f6878c81230214718876b1b52029c002408f810a38c40478e2f05420512047c417001e38ac02880c11c4a01c400580fd1a1644c487690c522560244720808f086638d42ce8705082e0e02047c0c11c4a01c40058417001e38ac02880fd21da02b4012808e8013105c1e98339066e38d4719839f073636a40048068812302b40128435011f38f40488e36810b030471280c3015a0094180808f012a43b40628435010a38f2062c0c11c4a009c06180c5012a43b418080ad004a38f405580859c6e1dd4172808481570f941ef850f0a0502560478093018238940cd800f1c560144038800b003e00040ae80fc8127007c0008013013e10c471c408f818238940cd8301001e38ac06180ad003e00940008e410126004c04f8e39085e10b471a8e3d1c6e1a8c27b8095092238ec047876d079e02160428e2c811f004c71c8e3d085a38dc27b808f21da1c5c0b585310a6e06dc0a38e26812b1fac3b18534812739040608e250336003c715805100e2002c04a842b01fa44c438b912b0126123c0558e350b3a11e41c340ab891e0304712819b003e00042558e3d1c761a8c29a853309e613dc71c8e37089212da049c0c11c4a01c4005819b001e38ac028842b1a4e1b3c71e80930b3a164c71a8e3f092a0e8c71b839d1c7213dc1548e32812b39042c68093818238940cd8301001e38ac02880c3001600940428e2d03a20b94049823f0bba38dc3c68027003e000420b841f07be112471c409380e2002c0568739226e43b486f816f085210942798e3517aa38da042c2ef0491003e15180c5018600946538ca50416003c71a85a90b621902007cca5194e031406180250416003c720858d01823894005804301261fb40424093885202b401280131c7210b410c8e371c7a38fc19c84f707021d743af8e2d21ca02463ba82db049102166528ca7001e20346d48e4108521634038910880cf03fc71e400b842a002a021c01f0002027a007c5a70b59002e000800b003e027a005ce2b04a638b4012824904b6390421a8e37086e38d419c8e3d003e094c71682591c6202540498091015a009c00c82db04e60bac71287750e2a44ac83b8e2903961b240198da9045a1fea004ce3b0262001671783251c4d000e2c9825b02da1cc4391872b088d00060028e39068a001471c801300ce389c0008da9001238c40d781ad1c4638943bd8e3d0016000c71d818310dd000e0008da90006202a005c0031c6a049c0834009800a38e4009800f000236a400480671c4e000c71a82151c5601440c7825901fa1c4c71e853d037e0ea43d64009800a38e400980031c6a08547158071012238940d581ad1c4638c471e800b0926041a000c0671c4e001471c8013042a38ac04280710002002471281ab035a388c7188125068e010a042c0671c4e001471c8013001e0854715818f197238f412c8e31035e06b40ec8e231c4a1dec03486e30306) (ReplayFast.packedGroup 6 0x15411781f108f6148c14084df0976026402d80570046005c0c98151050a106c0d9863f0c661aac02e8551016e151c2a0843b11420ef4281850f06ed15460f881e10f4615443ef8581120635342af45818b86171c486457785961afc0e283308abf07c448240b78d7202da295c6b900c202dc295449380ae01542af84eb0926018435c82d3016e05422afc01f002e11e4078434b8696201a2abc80505fe20022a8c7a10f461eac3ef86790992151646688d10d76233a291c2cb0a4514f641b82ff10b914ee075828488f3139c23c453985fe212a29bc5eb1aa114d640e881b103e352440c45338986166a298c41b0cf114ae02b8055003e005c078815100951406708863688572074404842b103513d628086bf0796016c02a801f002e13d4288836f01d20ed436883bf0c7e1604141452580ae01540e284eb0519148e275850089db13b4280c05700aa07140ab42b7856e32b227bc26b032d13ce28b869e8997143429544b78502173c7e4887c895723446a388cc8947207c26388e4893f016c02a84e7181512762e289028933171c2e0890e8927016c02b84b1002912462e2805b00aa2184352853886fb12fc1be447b89ce03941f3447989a6138c025447181ee3bb2223c05700aa1dca221c4ef09ba13a40254305860a187a21bc5c70857194c10e44278602109a214c45319d1109e02c80570bf910962f68610806b00d441144239ae6360c546442193c20bf4549441d89ce0b6220dc6510ca6227220cc6510ca62a7417f8a06882710d46a842d981ca0b2c16c83e780aa015c0aa42d98d2618fc16583e705b10ffe1e2835287fb2ac417f8a1a85b30924188836305b10f9e136869287cb033c0c043df9e762b6c25f8ace85672a2c2648a8480070acc709902d20363df40018f1687bb354419043398ca20ce21e9c4e30a221232048d0450915014e19a805280d30244034405380a610a489643d18d1e0f4216cd04505b10f4632083cf88e20f3a097c12f08d6353a1e7c46f005505c65d881711c920fbc78842018d6e0d5c2a982010a9d0f365f98c69186212f460343b785fa2d1a174c4bf159905d60d682e902e9028605085568763372c62f41a18c8e2e0a0cbc31705d901460cb81a11d99013e02780511dbd0eb602a803d0be50e7e80281531f350e6657c8b09161a06e45804387812624c4069895c870b0bf44ea438185f20bfc555437f8322288c17b89e286eb0dd41bf8969097e258a1bfc4c1099a2dba1bac96116c2131c5b341059902321c2e08c7a80c70414031420f86b235ac0644095841e0c2c27383df012a211a1b2c43d0c31029652f84c9148101fe052807e819b1c0c3cc8a41019a2cda03fc3eb00fd0d7e230865c80ff106403f434796420bd417e8a2082e705cc28340c7818e05ea1a2c4590a52127a1a0c30523110cf617a8a168673194c3268b70866f196432f8b8081c7267462b40dd81ba038c015420f8a1a083a097c66f025d04060f881008667195c6c4432d87b21a22191c50b07fd09262738248840b1af4102431b8a2a3cf2187c02f0a890aa633b82a883371adc0cd430b8a1a0c2a181c06f09450bae230859885cb175c19e42e380321f3a154c64d0cb5068e35e81a283f7156c2e184bf03f50a8e1ac84c90aa10a7e69e867e851f10ec30c42398d7208e409140a781f6029a145c66b1afa3b6425742738a36331a0fdc1fb20f1093e1e187f1078109260718371091108fe27483f2847b097c3e9422984c62d4a081c5d90205087e1b18484843b1e9433d42158d4e420c30a420f8bca147418542058cc616aa101c511049d080621887d083fb131c7b041fb989215e20ecc0cf0e9a0602093c1ed024d074670a84311ac504160828c7f0bee320a082c5ef0be231f2031cc81190e17b4642404d9ed63bcc0928dfe8023028401780630dba43dc871806f009a06842138d05093a43c4008810503f60e1a0e4cbeb099a266a0dfcb990c2100ce2f88032837b145424241b78a3e42220d5c5d7182d06967aa8ed3024a37920d1c2cd050618cc34340978636025a0cfc6bd1e91066e33481998c061ab2088c78b189e04443d9419185fe0be455c418380b60d020b9c50102f505c65d88f0082df006c01280ea82d71d5c0b580cf01a6256a0b5c983019a2cca0aec6bf192d056e1658282828f19a43584145813a113a032c065083632da09ec0bf1aa904c617c8bb6825f137c199412d933a31b208fc6571b121e3c39987f7023e3342093c32d0b0d048e21e861082271eac3a18c910af5041e26f8cfc82073e7c6d8832d18823952080d0ad0bb21ad207fcb690b0d03261ac8578818b0dd468640c38ace172c74d40c18f2a01140c940ad8726082464c40a78cfe04cc38687e481470e4c657409784d21e5415b8d32812b009c00e80e88127024c06780d113f5024e51e80cd166902465fa8091099a133c5ef409197ea307c5fa84cb17d1023e28c8c32811b303c28f8c38810b30f477b8c5480d301a44d58989097a266203ecf8b00fa39f40978dc280fb04a40918db880d301a4794897e80d313244be40679c3238743518e028087305c10c8d84806717042ad828e8027148c3cf400f860a098c07d84c70db1003625f8d64801706941fe80071f0d002631e862f0559001e05d8176800b107405283eb09ee05ac38c90ed0d9e1bbc1e6800700f9))) (q (q (ReplayFast.packedGroup 6 0x323453485ef06be291c1e7863b00120c046be84bb18290f9e1f383ed07f70be45d243ed85f22ea21f3c2bf041219c439683d107cb0be417e8b1c87a309a40c9835d01720ac21e7c2091cb50f2e50d82f713b50d7e28f84c303110d7607b879486970be4532433594aa0bf45a0422b85923e1c1358bcf03d607bc3248691027a08ac06f80db061d0cae09e8dae86231a74242430f84d62f3c16481ef20ee3e1c0e3c0bb01d506a60d481c6861b13441af42e582c23ba2048c0fb1de1002e048800a834f11fc06f82550c8104660d3811885b30b6417283eb07d23982172cfdf07de398a16cce651fde0fb47f042d78c0e1aca0bec17d06ad06663358198856f1ff411740d59c1a0352151c26b09ee41d40ad400b862e0b2400588550ed2071a14dc1c51ab1024600f800b862e2e4c27b82c90016215200ac01501210a0600a83d084cb00541e7412f802a04ba06ec01501b904f600a813c84ab005468a422b802a3a12088c0150221081600a910a809300540244201802a43ba0fac0151a7d074e00a8542834700547284151802a3e3a09cc01507f504ae00a8310820700540814127802a377a090c0150f69047600a8ebe81f3005422440f7802a3cd2077c0151a2d039600a8c40813f005404f40c9802a4142015c0150055029e00a904481371d6409140578b8e015a04cc6210191025e1ac82a30c3618745ca857880cb365464f4061899a015a02dc66d012d01661e483590a6e169202bcd951a85015600a820104a9012e06d8021802a3d7a00fc1f70c62142c06a4017824e005600a8059002e007c27481a2803f005435e8fc90096015c00a8fc90096005c35e82830c662e7200bc01505aa005c00a86bd117607840108443003e1414472401f802a1af445d85d111be0b9447081e311b9005e00a83f3002e139400a4017802a005c22183f2802f015400f801700b6018403280eb01f1019600a85d1013612dc3038c9c80c30a0400a85cf0a3e015403280610a0a12da032c01519b214144564061802a0a042e7851f091e03ec28280150b9e174404d89110bb60b9448d860b12160c9c2e084271025016e02a80150d7a007c00b84e90d0e18cc29d4055802a1af4276805500af0184221868680ab0054277801509da173c14081e10f7a1a2c10283e705b216fc065805700aa147c46a891112161c8438040578baa005202ac015040a138446f87bd11ca1a2c2df84ed0b9e078446e81d31235012e00a82cd05ae012a010c3f3002b00542ab80590592008400a801f002e015414d80ea80ab026402b805500fa03e426c81c680b333bc18682ff1049008600a80590696016c00b801f002a0164074804b19ee131c0108065104a1dc4271883280cb41243ee877f05fa0f9423c887080b7338402cc01500b6016402b82c900ca064c2538289050a088c35580a7103a246447188ab121203e407d8499064e109c77d40a785920194144822300b2016c14286ab03c2129c0c9841b093a029c1938fdd084e22943ea88a6814f005407c84ff05fe2012032c2c90136016402b806504f6355c3ca82b71f7e0c040f082230c16039424e80a72009039648c8909123a06e448740a780ca016402b8d5705921e5411181e1064e0c047df82b704f6005402a849d014e12ec25180131036205c0e98818814f005c04080150a6a01540538cb51cd202846fe40a780b2015c02a81a48143096c0504065802a007c00b80eb08e60b24040805b00ae0154032881d10c6212c47188ab01f63b9c6e18e43005e0c3c03c86df118a1c441b48ee5066a0d72032c015003e005c07582c90836019425d80a710362044261828109ea205c24885c7103204ac21540a78976106c02c805700aa133c263801305022274470832709ea237424885c711be174c2fe4065883619f43f187e50daa1c343a9806510520bfc42b4065802a155c00a801f002e03ac06582c900ae015403280a700b206cc193813309c603da053c4e30025019600a801f002e03ac06582c90102026402c805700aa0a040e38013034a32d42418101088e0cd405381b51d8a394c09c854701f600bc03240a7909221046a385eb0b3a04844214023898e029a010c05700aa01f41958dbc802b14940fa802100ae0154115822301de008c07281510a4e018405b80148047149414081f5004612ec28084c305b233da072c0170102047402c805700aa0f2c072801508f6099442a831702963f647cb8df91dda1b2c733447b85ea209417f885284cb099443543cb803e005c41980f10dee0f2a077c021044608ac29281f5004616fc14084c901de1f743bf847308f6032c293852b002911ee380853c87970be445840ef8a62322c33c80ef0ca223920fac05b00ae12c2011c86300460084111822b0dee0644425402385f6223a010c0210a72218a010c05700aa008c23d80210c920b2c16c81570796016c02a83c1077e3de420186fe804311ec02c8055002e008416981f5045d11ee011847b003e005c16983e7093e03c223dc05900aa22e2011c4930a460a0426f82cb08f612ec02d805900aa08bc0f88023019615143e085b70bd6157c3ee87e30efe1b542a887010955157e20d90a88aa323846a388dc8a8b07c40f0849d0a8a1f742988c8b19260adc48845458f561dfc2a2870111c2237435d88de893b07c42c0855f0b021272011c2cb00b2) (ReplayFast.packedGroup 6 0x86c4fc8499001216fc1438a8b150210f474a85c9152e19bc1c98e5d0e963854544843508d20db219fc4990436171c04a85bf16622d044fa8b27099210f42d485a7057a256464d81b5067e1bca10dc4990b8a13d410d84990b8e111e61d8422843712642e284f505f60bf424c85c7012a16fc255844704362762223c5bf088d12ae004849905fa0bec4e6865305ea19f43f186d5139e0a1c4ef89d9087a3a542d689e4843712ec04386770992133c25580a3057a3a3415a87e712ea086c42f44ab8986132425583de8b3b18542ce8b628c2b13242618b60888f0fb415e84468c1b316c2e18c628b9f29b42e18a6485670acc17f89ed099227ca04ac5cf0932171404a860d139627dc33481f70a69183624c85c509ea173c04a866905fe0be40fb8a808bff132417e8d968b9f126417e85c5012a13d433482f505f607dc4e740958b62025461d84990b8a13d204ac5b1087616fc2e780950932171430384f50be617fa303c48f0b6117fe2da89f90b920bfc4ff89f313d61d2c4f845cf8b6210ec2df84990b8a173c22585ff13f2181c2f98d868c0f00242e2833906fa27b44ff89ef0c0712fc2f7867d0fc61b5430a437d8b7e0bfc17c8a87150a2a045478121097e1afc1be867d06aa1f74735877f04ea06040e287788bff1afc22585bf05ea0bf417d89d313ba273c2f9812113aa141c3b88355123e39ac0e282748be745cc72e45cf893217142d8843b0b7e45cc27a8e5d0b6a27e42e482ff13fe27cc27e89ee8b932a1c54584fd152d16d617e82fb13aa277c0fc84fd13c916c624c85c7084512b60e284ac8b5f28dc0c08a468a8f06d42a345ad8bde1852084c66f02110db61c9866f06d916a633485a88b5710c41ee45a985f207dc58e45a78b8e169417e89f916822ce427e8b488b4b07e45348a63148e13f62f78e0489cf06d46b4436d8bce35f425c84df1d9104261c985bf020e15bc1b0836d00560424097442d8bde31ca0acc1590172055a04ac50d061610b404a43ed97e6171c1f6421f89a613f206ec0a701ba03a4015836300290376273848709ce087c06e459d897e2daa2cdc01308f502ce05986a88b330f041e1838d06ed0fb66bc83ec8b03194c58945018c9e1402046c08d0a36306a2bcc4df1ee515a66b0851d077d157e2af89dd05f22aca2afc2ff05ee2872052c0a505fe0b0a223c7c5088d06b60ba81ad0aaf03cc142455186e20d8c08e42d18cde0e4c1684545827a12ba2a1c63f095d14f60e185548a7709ac37b907505d914e61218537862a07fa29ac2f713d114c617f82f9150114be29389e68a570bf46bb452785fe29fa292c2fb123d148e17d89cc8a0f0bf44f2816913a9028e33780a28a0319443298b6c89ff24b417f894889eb12746c344ed82ea0d5a274cc470a32309a268ca5505fe2ba225bc3010cd22bf2258caa505fe2842255c2ff1461124e18a8f5886570cac17b82f905ea272a195c32b15020bf44e7432b85fe0bec4f440db859e1924348826b0dee3e1c0f581ef01b60954195414d829605341984009991a0022248cf8501d5123e1b7851109c6123a07fc1f101fd123e2df8311090a1194233848e8013002413d84930b8a12442588d868927002413d8493092312442e2800909561272258c009095716fc33882090b6a2e9c657449184ee1242251c5c51b0d127e24885c5093b0bec6d044998922124e54982ff13f5124617d8420891f07cc0f6802a891b02ec83b43118b0e162c31d831081ff16fc2c380ff0ad215ac1f2447f89b23a3223dc6231ff511e65228a34866b0cd43128be088e711cc5f184c7130511ce26684bf1325112626784c31325111e4d284c913010ec61d88c36827704ec155444388c61434215c1730176141a150c2a10561109e323868f08c6190201ec371078600f4246441b8a5e1fca1f6cf4317e10a8613482a1022a02e414243e581ce106a1e8c3d112aa131c59643d1897e13344ab41c9839212fc263898a876f0edc61084cf13350ede2618f4086970ac417187e0868f0d8c01542c58e5a0f42004c0090b8e170c16283450012170c2e382c514d90d1617f8afe858b1cb410480090b8e19c415f835f07a20d1a15ccb3503b2257214ec29d183a131c4d4429d899e130c4cb400980120d141f682b914ca0b141f28511053a3ce41b1834b076d0f96637864f057e29945fc89b3019e133426c8d3b1d3e3114076816f08d20304088434b81be0d72162c2c509b201b40e2810e868b0fb41a28c8d18f10d161f68c23069626cc26382b918de00241f28c45173614a4328904b0f1233742c8834487cb26cc53281d917f20f941db441b81be00aa1a5c3ed00121afc16081c5079e0d2c5d443ed8b8a0ae41f38a6087cb064c27180df0bca0d8c1ae410b857e0714275806d02ae042c0648076879f0c4c19842b9857e19c4104872d07a20d7c1f282b8866b131c25f8980857327d417a8a1a815b0d8c2f24009801202b462d85c518b20ae419a435f86260afc6b740ad815a0c7e53282ff15ed0ae615c835e815b00241e785c514c20afc1048d6f06020c7c534833b148e02b466785eb1256133c60a43cf801217141e782b906be0f9e17f8af2879f00242e28313057e35bc17e8b4486bf1bdc0f7864904e21a442df867104120ac4171802104aa08dc61f400987ce29942e28a610412298c52a85bf057e)) (q (ReplayFast.packedGroup 6 0x4bc2d98353090217ac1e28f670f761f7c33c803d0671059650982f916b9045e2088f93022d04be09782ff05ee249450081fd142d04be09782f912762ab40fe8a98825f27344ea81fd123d003e19c80230122163400a8f2b001e0bfc17b8a251eba07b2048c09105fe0bdc50f400f802a0ce433c87dd0f721f6c04886850aba059401c87d3001e2a6417c89cc801f003c17c8859127605b4556400f939e275448f800f13c9024655a82f913bd008e164826b1f0e1bdc83b80bb00420d7c1158411019607848568015061e002c07f83390cf21f743ed87ab0f12174c1b186d10046134409782ff1256291c0488a0a825f2a8409789da804700545ba857b0c422a8c01182ff14b2292c49781b714ed008e00a894b15d6277c0118ade858b157416242cf8efe2f946ca8b57178a07646084023836a008a162c4531fc63c0a15ec0151452019451d42b98c7e13b42224299859e0b7c2e680e484b3029c368424583c23caa114c1ef008e0a220b6c45d02d9077e1f280f70511031613683e5018a047206bcf4f1d6e3dfc06b8e1a83a3174c33781d10579069e2188e148337156431e8f310af504ae2e983930cde066a08dc2cf023a04aa051c2c90ce20824162403d8d1a1ae401e85e9076900f61b485150d1a03fc24580e7090a19a401e80a3065a047207fc2c90c7e119c2328020807b174c3348afd063a03e401e80a30c7e18f41368d0d07ca0e341a982470b65028e1648649179e0a140f781a6807b174c3a4803d0c7618fc2338465005603dc05140a786e20d8c1f280a70dad028e103824503bd00d675583b8802b00d400a85bf01fe04dc0804035814608a405180350012005408d81ec814717142e380a3002a00d400482310237046c115830f00da036e27580e0806b00d406d80090961036e01a80090b8e282c17f8aa0806b00d406d822984360bfc1a285c315ed036e01a822881470f9c10d4035806a036c12c80150596107405183ed03da09ac37b8f870096078483b84930196001c0ec8287051a348c53982ff16050a3651582ff158d0a1e51e82ff15a9096618f80db802a00d416785c70462036c13586f71f0e012c0f59077054614e400381d909a2096417f8a27087a169212cc5c715ba2bd41438afb087a13f2118c3fd05ee429a051c41d0b7e028a108cad105fe28da01ac03504b208442e1834514d9084600a8259006a08445d48c6f18ea043430690570fb6412c3ee87b904d608c463c821100162ea212cc0350453086c2e285c707cd084617c821a806b00d400a41f38366072e7c18de2806b00d418781cb03db07b451082f713c107b617c82ff156d072e01a830f026b171c1e585c705f20bfc55840358b7e07b40e580350396171c26882c90ca619f43ed904b025e291c4ed82f71436002c2d28a690c1e0cca097c6530cfa1f9438682f905fe2ac44a38ec71f0e06d477c403583e60b24329867d0fba1f6c3f287ab0f72412c3a2870d0ea604bc108893114e6293453280fb045228840058f870dee29ec06581e106760ccc28f8309060e04d42be8457006a3962114c341045212dc53d42118ca619f43f2875305f20bfc55b800b129a2b846f48b0a83e7296c17f8aec83970a742e381ca83db0e4c33784d3033715bc0cd41cb9e8a30620b6c74501f62d4c14c81cb04b205b439486c50aca116c36641d98ada0e341b0846f0ac506ce57e831d1bc5066e2a182c9179e0a140f78544831325d42638bbc82df1324576416989be0b3c0368397212615e40c1812b82560094010415b8cd6074a09bc1f101ca056a097c91502ca241a072c63d04da09bc0728eae81ff0dbc07f4101894e42b4080816f04de039208dc51109c61afc1648649192e1bdc2f481eb03de029c3a4410d8d0226ca084c6690336074a025c2cf00963e1a070c2cf038a15dc061c889035e0a32051c3930212028c0b38106814716fc15e81090cde0e4c2b78095025e0954086811b0862113a04ac1ef01c100562df8095002a07cc0518665091e04dc25180c2826f3d2c1b981ec818707cc05180150cca123c07689f9012a27ec5a58b3512ba0e1c26682b9167a136474f80c3169a18142fb8eb881870dec192805e814707cc4fc8015012a00242d88c3b0186123c0518b0f093214bc1b686bf1d2a07644f689eb104e27bc4ff84bf0bde07b4490904901f613e40b48c150312180c3f289f106b60c24183852d0e1a142c4118555036604da0f6c4eb00da07b20ecc0a3091e0bfc5428a870422076449b42118012028c587848f0b1a16fc275909307220df2051c5670c8a16fc23f84d90cde0e4c0518f2f0ade0844072845108da1a5425a86408437173c2e285b883e7127c0f98607002907ce17d82fd05ea005404a80090b7e274c4e789cd1d2a07cc48f8f4b057a0d5428341f38ca61dc46a989d513ae13643c341ed838a0b4c256815901e1030e0f980c281bb0ba45f384cd132d005624c85c504360cfc2d88d8706de16fc5d98e6b0d3a0db41b781f303da037400a80bd09190db6298853513950cfe24c85c509ea086c24c85b118762ecc34e86e105ea0bf417d828713b2273c21e8e950b69086e24c85c50436361c24c85c7088e086c4fc8499001216fc19f8567095627ac4f9843d13960bdc4f48e9513fe1d2c27e89f113de11a433783931cba385421a836c89570be417f833f0ace) (q (ReplayFast.packedGroup 6 0x2dea192c2c90dee0a0c3198b9f04da09bc31e863f051212ec2788483074e077c179c35304530f140d0837e83d318cc31f83ec83670dfc7b184070fba1f8c0f682310abe1eac36a8707199618643098039083e17c42fa8aa91596208c1be414585920a0c3198b9f028901ee164807b0f2a096c0a2c6f7072904d61bf813503d9039e192891e80f70b2414490b50dee0a0c3ca80e50c6616fc2e9821907ca045c0a2801d01ce08a4278801303663544410807b077506ce03484f1068a11c418083cb06cd051616482830c7a18cc31f828916aa04742a8814503a60e242098352828b0b24141879505122d542a880e5216a174c1f281170dee18e431f864907fa0cc40ba837301b2051434e848509760ecc17983c507de06860f6809103d2157a0a2c33122960c042df90b50d3e0684240814507c2004c20a81b3053a0edc489809083670a840de8683036510561b3841186fe101e7b187e303da08c42af82ff05ee1b546a385f114490ff62e985bf0d36121425d83f986360dfa1f7c3cb06950c6e7b187e3063602421f2c5bf0dee0a0c319863f05121e541da80e704520f9c1f283310fae0fb625983a709710f9634c869b0d7210541f243e78c660ecc1d1854287cb0f9415ac3cb05690f960b681ed046202441bf805707963d7456543cb83da08c40488f470abd0ed6141828903b2134c5aa439785b22efa01dc6e9041a00ea1cac00f06fd0e1e129837e87030c247b1419f833e12e212dc283045e09b410542539c960da2008cfb11c2e39c478d9021002240da0cfc141095d06168a59073033d02c612d82531fa100166e08e171b6637640c28e13016200121becdc71b9a0fbc6d5436786ce253a1bdce1b1e3e3dfc7398f4f024a2c1a1b9c7950dee0c821b8d02f207a17747e7436981223cac11843679296253469b895086b735c418982df892e0aaa11ac40f05bd06f64e281bd010505c60b88a2d170a2b245e4823502c23aea150c2d917b1082610482a086770cec7cd43579332268429489c88697253c5738aa715722bbc57182e513c50b7e16c8b5e834b047416f4129845a085c35540a1834a0d2c0948ee71c860284779434b9cce3f9c0508ffe834b3e5c0948ed282a7054c2c985951fd9054e7c885911f39013602681530349011e0238490868b248c17f893886833dc479f8e6d160e381a19fc3db0a110cee6928feb1de240146149000866f0fe46b342919fb63bbc1488f98851f26fc14789b8859b0b34345413194ea30bc601813118cd030e0618330865b26544cf85291385071e4c289b1133e3b044bb40c1832603040e38d7086371b5418d41499be237ac6e78e0300ce0522192c2f912750c6e2af81ed0bda184a184c7dd0efe11f40b643078c9209ac14042ad8ada16dc6a28352854309a433882ad063209a433882a0806325c417b894e805f25ac17b893c800300c4017800085e717a4040840e837b30c46298529190d06ce4cc89c9036603162f781be8043145407f81bd090e0d9c06f80c50041023e2f785ed18590216047808485d317b42af42df87ca0a12167cbe901f62d9a165c40706ad064622984770efa412c0c883cf0366180417f8b0c857b0be45d742b994ce0be45d542af85fe2c2214cca7905f22ee2042cc1d18d614a4042408f9dee023c042404585060a140229064851f26c40f189c282631c94098425f97fa06e4602420f841e29d2029c41d1806114c48b82cb08ee1e0c3be877f0e6a412c3c487a105f22ed415186f7190a078432b851f0dd60ccc2bf853f08ea15040ca825d088217c4029424594ea0bfc582420f85f22ed20a7c5c10ab6083a04cc099029d017602e8556847b19e43ee855d047a3c0a0fec4bf13a907d61798da7000d07ce15e8a6281270e1c049898683b318cc2a1838b0239031631f80c4826f176409b40e58bb20392025c26b009506de285853c80170a8c00540978992025a0d9c651066d067631982b882cb143c196413988ca0c6a097c69103e902b613487e0800b0674002403d88e61612011c4db0271003e00a82c9001e1074011867104d2082413d8795213a263c157835f055a0784065816d012208c41808b7503da1ec43a78181149e193430f4023801e025408d803d004612ec007841d00da0384051c3df05fe11e426484c31461008e00780950236008c01ec39508d619bc26f84ae8047003c04a811b071a0a6403685d3083a0b2400a84190cf21f8c36a8023046202440f6868506aa0a3c1de4023802a19e43ee877f005209ac37b8f871baa14e40f080cb000e008c0ec8f2b059e0af40c082ff15a5008e10885af03020bfc56e400f8146003c25d812b001e12ec1648117025e003c164826b0dee41dc18782c90dee3e1c05d80f7092612ec0568006801f0b2401e81b7001e19c4134820906961e52007c023007a06dc118816d01220b2400a800f0cde174c1c981f303c22dd479587b10c3a1934329874f02ca11dc06582850c7e09bc0d941f38cde0b24141863f04de07cc36041b7859217342b381f11d5e129c0238b5482db0e0450a82f713a5003e01e802301220b2400a86770832045c09784f1021204041188f2b03c20a0c12f800e807b028c2e98023059200f411880e505bd00f616884190046024400a82450ae603fc16482d10ba6008c048801505060a24319863d04da15441f28411071a) (ReplayFast.packedGroup 6 0x52631e86330bf504ee5cf84bb071607840e585bd070d04566428bdd1812348c63d40df8772089c1dd404d805a013406f80c1059209fc0228149022a0c047e6806909e208240f881e1030a04ec158864b049904ee01682c904263ff208ac2c9005a044610682aa81bf013401681ef03d6037c18980ff022a044409d4115809a00b416484d3041a0d6a06fc2c903aa00840ea83f301be0b240268149005a07bc0f58089022a18c409d81ad054e094c0af850d005a0b241024253868e121209dc0df005a0b241ae8363090a1a6c13a820d027500e601c80632079045616481150059075627284bb01be0b240268149041200b40f881d50c96057c126c1e1045b0dfc10dc1ed042f19e43ee87ab04621aec2af420584460884193820483ab00b4164804d0292045613f8d33063204540ea4205824a188c100ce751c3e3e045838f5082930b240268149005a19cc13f804503ab0834158418580120a641cc80850209057e004837e8293013401681ef03d6134c230811082430834333410d89a60d8c1c583be806b00d45ec40c78bda10b2055c7ab002a3cac5e98d9504bd023607c8041081d021604281b902f10196143828d00ca0c7a042c2ff14dd020e17f8a7c80cf171c2e289af17ee4294621404d805a088c11080cb03d607c40f782c90082019c07b81a505c602fc05d804d021a06145c9814906020c9c090815f08660e44284808503fe0b341cd840f03aa023404180ab018e26441cb86eb136d07560928623068240c47918e1f1ea239d47c0903707d20752092cdfd1ed2049477841ff89e201a42cd4185821a013403382c903fe17440c2825683ff00b43e6810d009a019c07b80bb017e0b240f881eb03de069411182210c9213c403486f11ffa0a4c0ff8201092a1422100c3910402143c2cb4201889e16620ffc06909e22f5400a820f00720dc2086c02d00ce03dc05d804d071e027c0a4839304460b2415d81f103d607bc0d2810d01ce07fa0a2c299028a0ae20ffc2b51ff90436016806701ee02ec026838f013e05241c982c903e2088c15d827f0c9204320f4caf902f30bfc53341638b82171c53782ff1601053e1578a7882930c545c9410d84420784073810c828b17042e3812d857a29ba086c4bb0d2e12942ac80e30e6a15ec11840e38fc63d8c1bf404d805a019c07b80bb059207c417181eb03de069411182210c9201341df83c106ee0fdc20180f9080a00ec5c386ed0361013601681eb059207bc03381a5061e0132063c5c109fd02ae4d285c1134d0236055808d0b823034274408d811a313428c8c2c815702ac2e083b0815702346324085810a020c4cb89c7130e1bac4d4404d859200b411181eb03de019c0d2804d09e2174407b80bb017e07c4171820d0f9a061430580aa8167347c1748090815702ac19d81ed046217042af404d897600b403380f7017e0b240f882e303d607bc0d280cb09ba33fc096864b009a0d5418780c6809b00b4111820d059207c403380f705c602fc67f81eb03de069405d80410442032c0f083bd087605240a282db17260c0419383150402081407c80b30732013408282ff03f209cc529404d809a0d044da897b06b22622059c2db0166086c071810d0c1a139c31640b39ec61f8c36a8619009a25e41a0404d81063cdc7f58ff5009a02cc7784145828a0dfa0a4c0bb0b2e0cdc2f341458876005406c412d805a0b240f8806701ee0b8c05f84b882530bfc53c40e38b8a171c6398bf718b205e462140d99ec61f8c2cf81ec818f0c241bf8e4b0cf902c61c0837e80cf00b4111822104fe07bc324802701d603fc1b1806707e60efc1c5807a80cf00b483a802d03de009c07584d309ca088c07f83630c9209fc110807b077a0b2424084bb03e2019c34881ff0a6e2e1c07c85e880f70e3424a834d0cea00ec3204067804e03ac1b1820d04460884156867500ce110c03d407f828a094c0318039208101ee0a2831b08220d2a033c351054a1902027c36107aa0d4a01cc99d025a038c28c8c34806b300c63e814f18ed00b6164828304da192414486390c6618f403383ad00d618fc5aa8551005a2bf418e81d302ea0e2406c8353048e3542016c2c90f2a019c03583b5022e0a0c1448b550aa21c9c32486390c6618f413683ad00f61bdc1208217045a2e7c072863f025200842f280c70c0a052401a835307120e9415b818f005a0054082820f133a341a016c04f06fe0a741db802d007217c42f7844918c100e67dc903b202a3e347e88e77016200e4126807e805b00b42f79034806b125401a4149829200540318105133a40f20a4d03f0636018a0a2c01506fd04a6164828300ce192414486390c6618f413683ad00f61bdc5cf806b16aa154425d863f07520bca073c37f04360fec0f640a194f230c44e28b7d177231a41728c5280f70e34094406785921bdc141826d0c662e7c3ca80e5051242d403d8635064e02dc0a2825b041616fc0f4832500ce12541ce83a3014205241e580e68293103c16c814900c62f645648bd10f922f6a0a4c4c7099e2f0a050c471063608d2033c2c9050618cc5cf807b0dee0a2401b8795016e41cc0a2825b0c1618fc31e826d0c6a07a4192820b064e09bc033806903be154406c802106a63aac1dd406785920a2485a86f7050609b4120879508e2019c050834480cf3874033814902c6))))) (q (q (q (ReplayFast.packedGroup 6 0x10741f9803903c20dfc00a8e4b06d207b47258015046205b41e5809109920b0c5578305153d00e601e809502360e2c0208039005209940268bce806f00f404a811b00da010401c8165005209940138137083a0b242e9807f015e1664142856902e6142434d8037018500e601e804107e6107409b803903c20dfc01d80150672028c1b4403b807a025408d804105920e2c235803b050a013631984ae807700f404a811b015e11ac1c581370072078420e806d0082009c0bd83f3005219240588579020e10ec1aa8361024e145c2f4804d00761a7c325832f06fe00541b480ad016608c2058c223007102be1c5856d03a100e601e806d012a046c0208bcf00fe18f4319863f05920a2406583f3083a04dc02680e700720dfc047c3cb07bd00e630280e301621cec01c8355067206841b48679078a08c40b6855f03da02443ee87db06a615d4162808f06f101fe31e8633071a174c06c81a70781011663084c917f9010601e84ef026e010426f8044808300f404a811b00520104132841d026e13bc26f84bb00da0b241448bcf019601fc0d6914b0c12142428180d9078a1a6c10580af022101fe0b284ef097601b40a6869b08560d241a183db1a8a113c06c83bd0b7e0fe2020c03d026e01040f084df09de12ec098860500fe04c401e81370082078427784bb0b7e0e1a098c03d09de0e52020c03d09be13bc25d8095023600a409b841d00da0b241448bcf019618fc31e80412296182406c820b045e0ca42df83a7075e0d4c1e2811181c61d040d08063028a04c206cc38d0ba61b02020c03d05920a248bc84ef0976025408d806d00820e241ca825b0c0a0ecc0af408381060b0a056c31f015a03041fa818703163cb2060c62903f102b65e584c91781027e1b0808c80d719e43ee87ab0efe15fc23e8210809b0e2c0cf4041829605040d8809e807b0b240268041094e064c14482851f0e07ac0f786330276029c08e8b9f029207841bf8015067200f41b4404583c212ec1bf801506720da2020c0d900d609fc164804d02c60114088831901920104289845f05920364026806b1f9a07c40f580c103c212ec26c8209026a0dfa020c2c901b2058c056804d00d609fc02281110632032404f8fcd03e207ac06081e102ce010406f838f07220dfc01e8134808301ac0f081f102c60b2402680d904fe0114088830109b208240f580c1097602b40b383190192027c0208fcd0446088419383bd086603d409a84a90731030605380c082c7013403581eb014d04d600482a904350366035822101b10496601861f17f50366035804d03d6029c18780d881eb049416c8bcc807b00f406e81c903c60cd206cc06b03de01340f580a701d60b2413f804503e2078411187cd01ea036409a80270d7e058c0e180c90786153c289837682c7190c01386bf0662004c2a9805f2296182c2899059051e349400a89c502c626d206cc2c901b2013207ac06b044607bc02681eb014e07c416480f509b2190c33a80eb0c92060c2b8860500c61bd47c241838c8619d407586490ae2005434b8f8481eb03d403541358a16165a07ac04d0592088c06cc6430729029e28880a701fe2e3a035c649179e18f4026863f04da0b2437b879504b218cc31c849100d600fc02380e5173e09040958117026a03d4193805f08760dfc007801501b20a5401e818f1eed03d635f8331006e070c181809f01920c8c1e183bb0b7e174c10c843301ea060c1ba8295007a0a440c4832d06ae063e06e8f47066906261ba840f05b20624107818502e1062626681888307103c0d9413585921e5402686f70c922f3c31e863f04da09643198639092201ac0958117048200fc0238b9f01ca032c35f84bb03060c040ba832706420c0c0c7813504b616fc1d985550a2606ca09ac4bb05921e5408b804d0dee2f3c31f826d04b203943198b9f0d7e174c09a83a10aaa06dc5ea8513001e083c0de823502e206144998999032226220c2c2d901f62f1a09ac4bb0c7e0ef4360843b089a15242f58503026a04941a089790c2e1f2c3ef8d5b12660d5c4a7897b00f239d20c1c4bb05921e5402686f70c922f3c31e863f04da09643198639092201ac0238b9f0d7e0cc42a681c3013e060c1d3839104b5060e164804d0d7e0cc40e1809f077a174c302815f845210e20a2cf6718e2177a095cbcf0c6618fc3ca82c909b212bc095838f04b6027c1f381c300bd04ee26c81d8809b0514164804d1f0e064c016828503de04740af813b022e18cc5cf863f03e206a40ba8183069214241108041040a33140ff8015020a188c09c81bd137a26d4341858e83070b2401681ef009a064c7c38285023a05148a58175035204ec08b8633173e18fc1118221030613c40ff83c1077e147428441838272154422783bc82bf452c31e8633071a174c70a4145859201340c9813b022e0a143198b9f005a07bc08e863f03e207ac0a281490416088c110815f00fa060c1c483c30912113c034816508f5057e1118221077e01f41b1806908e21e747fe4149871a08340a44145859201347c3802d02760a143198b9f032607bc08e863f03e2078425d84f10272154424584cb0d3609d4111822120e6113c1de838d0c1201fa09dc2c9005a07c40f7804d03260a147c3811d04de0764319863d0c7e04ec5cf838b039600542de8144827718cc31e863f0275) (ReplayFast.packedGroup 6 0x4c164800f021200ec22580050a26117c25d800b0002000c07b81ef023a0a140f8864903d6029c008864b03c200541b440058026003c16481090076112c00181f1001619240f7800101ee07ac053811d050a0044335864b017e02ec22280cb0a0a0b8c04086b90d1a059c2f483e307e2001402f80df10420c9c359400583c212ec2a58221044603d4018801d00ce0012010ca3f17162fbc16781611d85007610b801d17fe2f9c5b28bf917122fb42ad870704c61d6a00ecc130f35004634685710921000e000800f00160b2400981090d721414346864905122f3c05e86330c7a09b408e80e5033a077c57e804703a60eb401f817d063a16ac3eb812b016e090412d83dd0aaa017c2df85eb048e144c25d8003046a0a840b88185002100164bc803c8007140416c80910462000c128867880072f04609823c8003003c00582c900260424282868d0052009c00e80a701d6040414482850102078431f86330c7a04ec0ce8afd03a605f418e82410b56082c20b838907ba17ac123835306c217a41f8822106aa0b2c00083c100fa16fc0018295004226844c489b5000a2702010cf7701ba1f2419a4003838e000c008c9a1131226d4002c05912f5000e2808217007900061aa84bb075e152c6628001002a26844c489b50db62702000c303002208040e38051000a000c017800101520f241f58d01128608cc72f40138026003c1518095023604dc20e802d010200841b080350cd2011201acafd03a60c742d583d5081d008620e800f05461ae409b8095023600b4014868d059219240108265006a18cc334866b050a00dc04e805d067d00de35c806d089e05440a68223049d00d657e81d3035a0cfa016c00f0d721a341648649179e18fc319863d15fa074c0d68389067e013c010c5e909e5004e0078505059200b40f581f103de090c27b80350c6619a43358285022e008401581a5017601a42788221010200dc020803b1ffa41cc1eb8015002600e41a589b5137a3d1c4e040418cd219ac034864b03c216fc116403782ce102c2df803704ae113c06f4021804e0b2400780350c660a14334802d03de07c4324822101d60d8c0248021044601041e14049804e03ac35c868d09021a7c2f48045807602741ea809e80771ae40a882d6806b003c164802d03d607bc0f885050d1a192457e831d006a00ec01581a5023a13c41108285092215c42e9804501f20f041c88150808b059c2cc8041877e10bc227403d932e26ec4c381fb136500ee01a800f15fa0c740168505044200ec278803d06c203e411183c2807b0b2401681ef004e00ec0758035022e003c28284f103d6090c27b822100fa01a457e81ad04ee022405b822301ae05fc00a893280770b24007802d044203fc1b1803b050a04e4265863d0446074c1c483bd1d560d4a01dc363001e2bf418e81f10d721a34324827f046e0d3c04f85e90d3e120411183be806b003c01681eb048613dc0f781f10a0a192401a802b023a11b46ae83950ae100d60078afd063a00d201cc0a118d230c426289c4806f41cc111837a806b009c1c5846b1bc5003e01e800f021600f4164800f0aee13ac03681c502ae06bc1b98223012a03840648168801f00f401b804b0052003c1218736801f00f420e8037026e362c04a82c900961bdc7c38493004e09ac83b8177008a00a413280cb03c201b4324803900f6003c00a814f04860bb4180803b0cb200d412a8085073100ee61a8c6d181212f408a4035848a17bc30087f30f561ee40f4857d1ece0d541ff400f801e00e401b803d012a0b2402586f70926009c135907702ee01140148265026e362c20e806d00821bdc0f0802700523e1c13586910c9201ec33a8063029e012401a84bb01060eec32c843b037e0c0429d40358196045401a865900760c041cc861f02f10106007803d006e04dc164809500961bdc249802704d641dc0bb8045083a00a403686490ba2174c12a82810c96053c02084bb0b3210ec29d8301010603141224041801e00e401e8037026e0b2402586f71f0e124c013826b20ee05dc022841d01960784014811500760c04092804118ba1bac612404180821ea43d8904b0e9e180423e835917b101065ba8c6714ea014c617400f807200f420e80a3007a107401b813705921bdc04a804b1f0e124c013826b20ee05dc0228039001e392c0208677005219d418380cb0cf21f743d5877f033616bc17f8af51eba2bea020c677079a019201cc03d006e04dc164809500961bdc7c3841d03c21a44036864909c208ac26f838b007216fc00a8169077e018c082843b0f0a14ec3258301042a04a41cc4039807a13841648037045604dc02586f70926009c135907702ee01140f0803900c6053c020830107320bfc53a87c914cd01161ec809e807300f427080370456392c20e813700960e2c26f82c90dee07840368039014a0104180804d008a13442648210808b06e430f8044809b030414382ff02dd010601e8037009600a4135803b84860bb201ccf8701961bdc0f0806b0cf20d543ee87e30776019436a843b0c2214ec18080ab018e07cc17f8af4806f00dc7e6837f007200f401b879503c209ec20e800f00120aa40f680a3042d00e601e803705921e54134806d0ce6137c090810e806f00e401b803d026e010420e83f306fe0054047831a807300f401b81370082)) (q (ReplayFast.packedGroup 6 0x25c504400d942628141ac82f50afe28043d88dd70e9e0034503400f802a279c329800703c2002e3e189f88013193400381e1002a45dc82a87dd0c4215743d587430f2227e4507857f04fa00e41aa80cb1476132c10f83d314a2292c52c853307d2312a003c003000e000421140078016323400380011d2a0caa003c00b0d7200040048003003a0b4c195800f062e07dc42a84bb0c6619ac0e0806d09321d843a88c9502aa001c359830b0bd610dc2ce400f8d720004195831703ee192c24c800f0cf21f8c36a8b970c2500760008009003e0072013c047007d007e01b84cf0079007600a8001001219fc3f186d5093200f41b28034801f170c2e38f070cc9002e0058015001e006e000802e801f009c25d800f0c8e0004004801b065600ec17e82fb0932133c26189d5123e274421e846105a601b412484d7003a27742e9866f17220434077401d806638041aa851b0bca275a00dc009004e12ec007864700020cac01d8499003a133c261843d006e014c169806d08c2135c12483650f8e412c00f8d870ba6006c12a8207021a00b200fc5f1006616841aa85e5003d009e00a8009004e00c417e81f914f6012c5174031804e00046cd89fe804f002401382fd03f20bf417d8c8b0fc61b54000849906ca2742013c001003a003c0048c8b0fca1d4c0008499007610f439f8d4b0a3e014c1688d86801f003c005c0010015003e007800100120084264803a801f003c00082fd05f61264010805713a1003e00a8009001e0004159400f800200240078040803701b42dd400f80620082004c01b0f2a1afc00481c5008a0caa004c00900361e54005c0030845002600d879500a2009c00d80090f2a002c6cf805505f6126417e8def0be22772005c2bf001e138c04380090016015402c400b952e257c59f800b098e399a02cc4991bde17c46c3400f89c61444339830d05d610241b180e9004a003a02ac35f0655009e00d8795004e014633681f70655009e00d80090f2a000c028802105fa0bec0138d1b053d0146028802722ee1f740108d950039006e00a801a80a72a1c17f89ee80a3257c59b8061165500c602b801c8037006c35f85210406070c064401b80a200c400d84bb038a01b40ab84ad0d7e01dc2a9844b044a04fa00dc0030002006a028c0510a22191c0018001065617a40ae405185a600c60008003004e006e24c80210846015c14f80311a360bec4f540178036005a017c02f05f63772017c02f13c900ee01d81f880830104594404f8bd6048a026c4bf0851012e21e8d2880930d5406583d280731eac01c404785fa2d3a022c2c1079d01065a18097166900fe49082f912a500e61ac8098801727fc03c8b2a8007000c01c803f0006000415f832b001619cc363403f80060b0400085d900da08bc6c0832a80730c4c015400b84e20c4c39b81db001500ae000832a803f2a2417f89f080230bf417a8a00800b0bf429140038002126400180050002004400f85ff0041007e00880030002005454882fd05f60bd44e689d113b2273c329843d0cf21f8c36a8039084a3a5424e4011800a000c00082b30021004e01d89f28023000c00080150022220c33c87e300261b540fc803913d5004600080150d720db418b80191c1e2c3c3d286788007000424c80050002004425d801f0006009e01b84cd004314ac6c740038d7e0b4c0e2806d018617640e2806d081a05640158003003603c200fc01109760014000801f00420bf417d81fd13a500861e8829b06d9007e33587b700aa0a2c34e846d0205004600080150022007c54882fd05f63d744f2401f80220014000801515220bf417d82f5139a273c1308e95003e375c4ee802119cd0046000801513f200440098f5d13fd0046008801f06d9007601889ea803327e42f585ed0d5e19a46c3401186da3a5418b82f1003a05dc0128019004e090c0d14005800a12ec0084037806e0bf42924037926e0bfc49040058002126401b8005000200d400080150cfe1f8c36a801303f200e66ba8e5715c9004e6ce82fd007100160008499000a000401a4005800a1ae401f84630a1a004a01fc4630a1a159c3348503084e05d40a340138bb20dbc2c38503099618f42b580130486065a002c015000a19fa01ec1bb00770bfc17e8a8a800b1f8c36a8037000200542ec836f0b16161c34e863b0c7a18bc245800504722a5201ccf5d13f100de2ec836f09c60c4201ac0311b6a27aa018c2ff078d00be17e8a96805b19bc097402b8b9617cc7464029898a37a2010c02114621164519402388a612f46d2402188aa114c52140138d72004c079401d8d72004e04e831d05ad00461b785d90621003e015813d017212ca005c2df05dd00160fa81dd1baa36b40034003841608ba000c00f00b6003c009800100da008c06d40018592003c00981090a0a19240058001000607840f581f103de03dc053811d050a032c008864b0cd600ec22580050a26117c25d801d0062005410b8987132e26ec4d987210301007600982c9001e042400286490016000c0f881ef000203dc0f580a7023a0a14008866b017e02ec22282e30a0a007415c82990042170409640218076112c289845f09761ae42aa81d7013a032c0f08029004202341d783270bfa2d6c17b8aa680431ec43a782470042368c23b402996ea1aec63e40219802300c2f68020803b) (ReplayFast.packedGroup 5 0x2262018c2f50012193c0f3835f0012193464688c2805300a4000872f111900a63ee80310f7e00a2018c7b900ea01cc1d5856105ce079c2f585e30002225417e88508013002411f8042801300fc0188009008a00fc018800905fa2132004c00107e6362c01c80410012139440740098082012417a83f300ea139426e88b31192002401a889a80930fcc272887280830fcc25d8383008200dc0678826808301d403881430f261e041f984bb07062d640698802807321ec17e883a806300fc47e88e90002004c17a80391c8a24041f984bb0012000445180130082236c26a84e100622054068838280830fcc25d80710a5213ec2778814807f0104021803f008f00041f984ef006d00fe023800100120fcc024803f09ba012c42888271072393c415404b80e201bc0da80cf031a1c6c3c0870105fa21da01fc03f0025012600086bd009207942d14049906a21ca023c0011abd0116000889080830104021c001109a0bf4448404180021984020882705f207dc43640418cc207dc417403f85fa20fa01ec001167500ee17e8a48800b0014211402180020082013c05305f60e12012c001004d005e01280168073000458c8b1a805b17bc01640359d663a72019c153073d00c60008d2f165d00b628f87af066500a600089f8803f00040054015802a244a00ec4bd0a3e114c08f4019802a19ea008c093019a17c40b5400f80521be4752400d8e024254014400b8fde126a004c2710626010a003c41b0665001600a800100120034195802f1c1e0bec00286510ca62a72002c00d1522001c002832b05f600240178e0f0aba19ec82a87dd05fa09e43e9800b13aa11644eb400b8a2a0352002c00b06562a4400680210aba0014329826105fa0bec0268e0f13a9003600685270ca60cac00583170d7219ec3f186d509320064309400d8656002c18b86b9152215744f389cb0ca6415433d87dd04961ee42f0801913f5002e01780098002002454889130841002617f80010012277c48989e08013193417d89f913f617bc10e4007800200540058009001a194c00381e120aa0bf42ae8a28801b0bf4501400b802a002a004c01500120bf4005c00703c2003435c800b13f2157482a8b0f0332056a005c58100150036441800a80130054004800f001a001c0f0801d0022194c6bf867b20aa1f8c2ae86d514ee29ac52c887f0d7219a418b86af009e29ca008c00703c2284c50486b91afe28340088669062e1abc5078a110bd6026c5ba401d800e078400e86530cf61f7408980490ca900760f08a130476281c32887c3141d003600381e1003e003400e401f8ca619ec82a87dd0aba00e451d401d940a))) (q (q (ReplayFast.packedGroup 4 0x27ba007c00f00560dac00e402b800600046c58037047e004c01f803916722cc44fa81b500563f3458840319a6a000a00ec0031912175c3178582802306d4006802b162d003e001803f000200e411f8d8b002600dc0078b3d166a27ec0da802b1f9a2c52007c00f007a000c2e880011b1600dc01c80ed047e004c01f803113de27dc2ed85c10df63a8c4ff8011003900c600185d10002362c01b803901da08fc009803f0d7a06d40678e8b0bb60b1c37d8ea30232170473e8ea1007600c2007c003000200e44f682d50006000401c803f165a362c01b823f002617445998041001e2cda020c08b000500fe8478002807b0b54001403b81f600b201cce09000500d6001865f01f609841f984bb0d7a0344200870b0e8e04cc0e68296806300b45bb851f16f1006e22986570d99005611f8002800f12f4003400b8a8e425417040038002002c00180010932005454840038006006a015c0cf17761304387401fa3121b4c7894005800a07da006c0cf0019001600f8003805607dc3178005000600043199075032e0caa002c001191a0012016c03b0079002600480fc80533b8c789401f8cc2007a001c5890005006621e802c8013002401480190012194c3268031006a00046468894806b000443440318012193c0f3864d0ca60bd401888af1d2a) (ReplayFast.packedGroup 3 0x2cd400c808b166d001e001800113f2002c11f801300720fcc25d800700822cdc00c8b34800f000c00089f90016362c01b823f0026008c2df8c17000e0104004c01113fd001e001800b07e612ec6b2877f0f421df43c48001047e004c01185bf182e0d6401484530aba362c01b86570a3e007c003801b0a7e42242a084a104ba06542fc82dd016a073c133843f10ca0022005c003000200e401f8b2d001e2c9411f801307e62cf421e800b06aa0d6459c81ab0baa27e4018802d0bda1cf416a80170cc218147fc83a1041600ca005c001007e2cf4001803f0002362c01b823f002600e4596800f164a10f41f984bb0016)) (q (ReplayFast.packedGroup 2 0x92004c003211e001419e800780060004003800f1b1600dc11f801300722c8c0058041165600344f5400780060044003800113f2002c6c58037047e004c1f984bb0082005c00c8b490356002200bc00300820044000800b1b1600dc11f8013169a00344fd4011800600044fc800b047e004c01c83f30976) (q (ReplayFast.packedGroup 1 0x1400a908f0012002c06882fd03f200bc39280268017011c001400980720082002c00705fa00240018039000a001c00082f512da323450080351b16) (ReplayFast.packedGroup 0 0x305aa000c00380010d7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30342 : (runProg 6 (evenMask 217) (s30342,get4 s30342 0) p30342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h78 h84 h88 h96 h100 h111 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u86 := (R u96 (R u88 (R u84 Z1219 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s30342 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3974 u78 78),(R (R Z7766 u28 28) u111 111),(R u1 Z4 1)⟩,⟨(R Z941 u20 20),(R Z4952 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1960,Z5781,Z1960,Z1960⟩,⟨Z2851,Z6850,Z2851,Z2851⟩⟩,⟨⟨(R (R (R (R Z294 u69 69) u72 72) u78 78) u86 86),Z4290,(R (R (R (R Z294 u69 69) u72 72) u78 78) u86 86),(R (R (R (R Z294 u69 69) u72 72) u78 78) u86 86)⟩,⟨Z1328,(R Z5194 u86 86),Z1328,Z1328⟩,⟨Z2175,Z5868,Z2175,Z2175⟩,⟨Z3107,Z7049,Z3107,Z3107⟩⟩,⟨⟨Z514,Z4671,Z514,Z514⟩,⟨Z1553,(R Z5305 u86 86),Z1553,Z1553⟩,⟨(R Z2342 u111 111),Z6264,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3422,Z7266,Z3422,Z3422⟩⟩,⟨⟨Z654,Z4862,Z654,Z654⟩,⟨(R Z1788 u36 36),Z5508,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2599,Z6600,Z2599,Z2599⟩,⟨Z3710,(R Z7486 u111 111),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4054 u78 78) u86 86),Z7825,(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R Z4976 u78 78) u120 120),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u7 Z1990 7),Z5801,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),(R Z6882 u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4342,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1373,(R Z5216 u86 86),Z1373,Z1373⟩,⟨Z2212,Z6024,Z2212,Z2212⟩,⟨Z3211,(R (R Z7134 u28 28) u111 111),Z3211,Z3211⟩⟩,⟨⟨Z548,(R Z4735 u78 78),Z548,Z548⟩,⟨(R Z1605 u87 87),(R Z5337 u120 120),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2408,Z6332,Z2408,Z2408⟩,⟨Z3472,Z7289,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z723 7),Z4881,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1849 100),Z5565,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2634,Z6700,Z2634,Z2634⟩,⟨Z3759,(R Z7609 u111 111),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4098 u78 78),(R Z7852 u111 111),(R u65 Z67 65)⟩,⟨(R (R (R Z1070 u69 69) u86 86) u87 87),(R Z5020 u78 78),(R (R (R Z1070 u69 69) u86 86) u87 87),(R (R (R Z1070 u69 69) u86 86) u87 87)⟩,⟨Z2050,Z5822,Z2050,Z2050⟩,⟨(R u121 Z2964 121),Z6900,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4418,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1426 96),(R Z5262 u86 86),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2246,(R Z6092 u111 111),Z2246,Z2246⟩,⟨Z3317,(R Z7185 u111 111),Z3317,Z3317⟩⟩,⟨⟨Z576,(R Z4775 u86 86),Z576,Z576⟩,⟨(R u65 Z1689 65),Z5397,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6428,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3559,Z7377,Z3559,Z3559⟩⟩,⟨⟨(R u96 Z790 96),(R Z4899 u117 117),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u100 Z1869 100),(R Z5714 u120 120),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2667,Z6746,Z2667,Z2667⟩,⟨Z3823,Z7654,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4243 u86 86) u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u57 Z1239 57),(R Z5042 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2112 121),(R Z5843 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3045 121),(R Z6993 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z480,(R Z4610 u120 120),Z480,Z480⟩,⟨(R u30 Z1450 30),(R (R Z5282 u86 86) u120 120),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2278,Z6184,Z2278,Z2278⟩,⟨Z3353,Z7231,Z3353,Z3353⟩⟩,⟨⟨Z609,Z4803,Z609,Z609⟩,⟨(R u100 Z1739 100),Z5464,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u57 Z2518 57),(R Z6536 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,(R Z7446 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z864,(R (R (R Z4934 u78 78) u86 86) u120 120),Z864,Z864⟩,⟨(R (R Z1921 u69 69) u117 117),Z5755,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6790 u111 111),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3861,(R Z7743 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3990,Z7776,(R u1 Z12 1)⟩,⟨(R u84 Z952 84),(R Z4959 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1965,Z5788,Z1965,Z1965⟩,⟨(R (R (R Z2875 u87 87) u117 117) u120 120),Z6863,(R (R (R Z2875 u87 87) u117 117) u120 120),(R (R (R Z2875 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R Z4299 u117 117),(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,⟨(R Z1340 u94 94),(R Z5200 u86 86),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2186,Z5964,Z2186,Z2186⟩,⟨Z3121,Z7069,Z3121,Z3121⟩⟩,⟨⟨Z523,Z4686,Z523,Z523⟩,⟨Z1572,(R (R Z5310 u86 86) u120 120),Z1572,Z1572⟩,⟨(R Z2347 u111 111),(R Z6284 u111 111),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3428,Z7273,Z3428,Z3428⟩⟩,⟨⟨Z663,Z4866,Z663,Z663⟩,⟨(R u100 Z1792 100),(R Z5548 u120 120),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2611,Z6632,Z2611,Z2611⟩,⟨Z3716,Z7533,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4062 u78 78),Z7833,(R u65 Z33 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z5008 u78 78) u117 117),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u7 Z1996 7),(R Z5807 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2949 121),Z6887,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4358 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1387,(R Z5221 u86 86),Z1387,Z1387⟩,⟨Z2223,Z6036,Z2223,Z2223⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7149 u111 111),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z555,(R Z4744 u78 78),Z555,Z555⟩,⟨(R u96 (R u88 Z1641 88) 96),(R Z5370 u120 120),(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨Z2413,(R Z6364 u28 28),Z2413,Z2413⟩,⟨Z3500,Z7301,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z739 71),(R Z4886 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1853 100),(R Z5574 u120 120),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2655,Z6713,Z2655,Z2655⟩,⟨Z3775,Z7618,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4110 u78 78) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5024 u78 78),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u100 Z2057 100),(R Z5828 u117 117),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6911,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z436,Z4555,Z436,Z436⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z5266 u86 86),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2254,Z6116,Z2254,Z2254⟩,⟨Z3321,Z7198,Z3321,Z3321⟩⟩,⟨⟨Z584,(R Z4779 u86 86),Z584,Z584⟩,⟨(R u65 Z1698 65),Z5407,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2491,Z6444,Z2491,Z2491⟩,⟨Z3579,Z7386,Z3579,Z3579⟩⟩,⟨⟨Z811,Z4903,Z811,Z811⟩,⟨Z1879,Z5730,Z1879,Z1879⟩,⟨(R (R Z2690 u20 20) u36 36),Z6757,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,⟨Z3827,Z7674,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4255,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u121 Z1265 121),(R Z5046 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2121 121),(R Z5850 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3055 121),(R Z6999 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4623,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1485,(R Z5292 u86 86),Z1485,Z1485⟩,⟨(R u100 Z2285 100),Z6204,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3372,(R Z7251 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z620,Z4811,Z620,Z620⟩,⟨(R u100 Z1749 100),Z5473,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2541 121),(R Z6552 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,(R Z7451 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R Z888 u20 20),(R Z4938 u78 78),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1925,Z5759,Z1925,Z1925⟩,⟨(R (R (R Z2821 u86 86) u117 117) u120 120),Z6812,(R (R (R Z2821 u86 86) u117 117) u120 120),(R (R (R Z2821 u86 86) u117 117) u120 120)⟩,⟨Z3866,(R (R Z7751 u28 28) u111 111),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4014,Z7785,(R u1 Z16 1)⟩,⟨(R u84 Z999 84),(R (R Z4963 u78 78) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1973,(R Z5792 u117 117),Z1973,Z1973⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6871 u111 111),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z4307,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1358,(R (R Z5204 u86 86) u117 117),Z1358,Z1358⟩,⟨Z2194,Z5984,Z2194,Z2194⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7079 u111 111),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z535,Z4706,Z535,Z535⟩,⟨Z1579,Z5321,Z1579,Z1579⟩,⟨(R u126 Z2386 126),Z6300,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3441,Z7278,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z707 7),Z4870,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1797 100),(R Z5555 u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2619,Z6656,Z2619,Z2619⟩,⟨Z3735,(R Z7590 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4078 u78 78),(R Z7840 u111 111),(R u1 Z37 1)⟩,⟨Z1023,(R Z5012 u78 78),Z1023,Z1023⟩,⟨(R u71 Z2013 71),(R Z5814 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2956 121),Z6892,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4382,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1391,(R Z5229 u86 86),Z1391,Z1391⟩,⟨(R Z2237 u111 111),Z6052,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3260 u111 111),Z7159,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z564,(R (R Z4748 u78 78) u120 120),Z564,Z564⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5376,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2425,(R Z6392 u111 111),Z2425,Z2425⟩,⟨Z3506,Z7326,Z3506,Z3506⟩⟩,⟨⟨(R Z754 u111 111),(R Z4890 u117 117),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u100 Z1859 100),Z5580,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2659,Z6725,Z2659,Z2659⟩,⟨Z3782,Z7625,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4119 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1099 u24 24) u54 54),(R (R Z5032 u78 78) u117 117),(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨Z2083,(R Z5834 u117 117),Z2083,Z2083⟩,⟨(R u57 Z3021 57),Z6928,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z456,(R Z4578 u120 120),Z456,Z456⟩,⟨(R u84 Z1435 84),(R Z5271 u86 86),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2269,Z6144,Z2269,Z2269⟩,⟨Z3326,Z7208,Z3326,Z3326⟩⟩,⟨⟨Z593,(R Z4783 u86 86),Z593,Z593⟩,⟨(R u65 Z1704 65),Z5422,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2502 u111 111),Z6464,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3611,(R Z7395 u111 111),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4926 u78 78) u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,Z5741,Z1895,Z1895⟩,⟨(R u84 Z2701 84),(R Z6761 u111 111),(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3833,Z7687,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4274,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1274 121),(R Z5050 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),Z5855,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),Z7029,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z491 u78 78),Z4646,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1497 u94 94),(R Z5297 u86 86),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2291,(R Z6224 u111 111),Z2291,Z2291⟩,⟨Z3378,(R Z7255 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z641,Z4824,Z641,Z641⟩,⟨(R u100 Z1753 100),Z5480,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2556 u117 117),Z6572,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3671,Z7466,Z3671,Z3671⟩⟩,⟨⟨(R u84 Z905 84),(R Z4944 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5768,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2830,Z6825,Z2830,Z2830⟩,⟨Z3881,(R Z7755 u28 28),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4030,(R Z7820 u111 111),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4972 u78 78),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u7 Z1981 7),Z5796,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2904 u24 24) u54 54) u64 64),(R Z6878 u111 111),(R (R (R Z2904 u24 24) u54 54) u64 64),(R (R (R Z2904 u24 24) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4315,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1365 u28 28),(R Z5208 u86 86),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2202,Z6008,Z2202,Z2202⟩,⟨(R u126 Z3201 126),(R Z7104 u111 111),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z544,(R Z4722 u120 120),Z544,Z544⟩,⟨(R u96 Z1585 96),Z5330,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2402,Z6320,Z2402,Z2402⟩,⟨Z3449,(R Z7284 u111 111),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z716 7),Z4874,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1845 100),Z5561,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2626,(R Z6680 u111 111),Z2626,Z2626⟩,⟨Z3752,(R (R Z7594 u28 28) u111 111),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4087 u78 78),(R Z7847 u111 111),(R u1 Z45 1)⟩,⟨Z1044,(R Z5016 u78 78),Z1044,Z1044⟩,⟨(R Z2024 u111 111),Z5818,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2960 121),Z6896,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4394,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1422 84),(R Z5233 u86 86),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2241 u111 111),Z6072,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u126 (R u96 Z3294 96) 126),Z7169,(R u126 (R u96 Z3294 96) 126),(R u126 (R u96 Z3294 96) 126)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4769 u86 86),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u1 Z1672 1),Z5384,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2459,(R Z6412 u28 28),Z2459,Z2459⟩,⟨Z3522,Z7364,Z3522,Z3522⟩⟩,⟨⟨Z776,(R Z4894 u117 117),Z776,Z776⟩,⟨(R u100 Z1865 100),(R Z5584 u120 120),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2663,(R Z6738 u28 28),Z2663,Z2663⟩,⟨Z3803,Z7632,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4197 u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5038 u78 78) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),Z5838,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3031 57),Z6953,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z462,Z4594,Z462,Z462⟩,⟨(R u84 Z1440 84),(R Z5276 u86 86),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u100 Z2273 100),Z6168,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3339,Z7221,Z3339,Z3339⟩⟩,⟨⟨Z598,Z4793,Z598,Z598⟩,⟨Z1729,(R Z5427 u117 117),Z1729,Z1729⟩,⟨Z2507,Z6480,Z2507,Z2507⟩,⟨Z3632,Z7417,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4930 u78 78) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1902,(R Z5748 u117 117),Z1902,Z1902⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6777,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩,⟨Z3854,(R Z7737 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z267,Z4282,Z267,Z267⟩,⟨(R u30 Z1293 30),(R (R Z5054 u78 78) u120 120),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R Z2160 u58 58),(R Z5861 u120 120),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7038,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z499,(R Z4662 u120 120),Z499,Z499⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5301 u86 86),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6244,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3386,(R Z7262 u111 111),Z3386,Z3386⟩⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R Z4856 u120 120),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨Z1765,Z5502,Z1765,Z1765⟩,⟨(R (R Z2581 u54 54) u58 58),Z6584,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3691,Z7475,Z3691,Z3691⟩⟩,⟨⟨Z932,(R (R Z4948 u78 78) u117 117),Z932,Z932⟩,⟨Z1952,(R Z5776 u120 120),Z1952,Z1952⟩,⟨Z2839,(R Z6844 u28 28),Z2839,Z2839⟩,⟨Z3895,(R Z7762 u28 28),Z3895,Z3895⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3975 u78 78),(R (R Z7767 u28 28) u111 111),(R u1 Z5 1)⟩,⟨(R Z942 u20 20),(R Z4955 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1961,(R Z5784 u117 117),Z1961,Z1961⟩,⟨Z2868,Z6852,Z2868,Z2868⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z4291,(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨(R Z1336 u94 94),(R Z5197 u86 86),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2177,(R (R Z5869 u117 117) u120 120),Z2177,Z2177⟩,⟨Z3117,(R Z7050 u111 111),Z3117,Z3117⟩⟩,⟨⟨Z515,Z4674,Z515,Z515⟩,⟨Z1565,(R (R (R Z5307 u86 86) u117 117) u120 120),Z1565,Z1565⟩,⟨(R Z2344 u111 111),Z6268,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3424,Z7267,Z3424,Z3424⟩⟩,⟨⟨(R u30 Z655 30),Z4863,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z1789 u36 36),Z5535,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2607,Z6604,Z2607,Z2607⟩,⟨Z3712,Z7495,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4055 u78 78) u86 86),(R Z7827 u111 111),(R u65 Z27 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z4977 u78 78),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u7 Z1992 7),(R Z5804 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),Z6884,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4343,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1375,(R (R Z5218 u86 86) u117 117),Z1375,Z1375⟩,⟨Z2213,Z6028,Z2213,Z2213⟩,⟨Z3231,(R Z7135 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z550,(R Z4736 u78 78),Z550,Z550⟩,⟨(R u96 (R u88 Z1637 88) 96),Z5363,(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨Z2409,(R Z6340 u111 111),Z2409,Z2409⟩,⟨Z3489,(R Z7290 u111 111),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z725 7),Z4882,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1850 100),Z5571,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2635,(R Z6704 u111 111),Z2635,Z2635⟩,⟨Z3760,Z7612,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4102 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R (R Z1072 u69 69) u86 86) u87 87) u117 117),(R Z5021 u78 78),(R (R (R (R Z1072 u69 69) u86 86) u87 87) u117 117),(R (R (R (R Z1072 u69 69) u86 86) u87 87) u117 117)⟩,⟨(R Z2052 u36 36),Z5823,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6907 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4419,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1427 96),(R Z5263 u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2248,Z6100,Z2248,Z2248⟩,⟨Z3318,Z7187,Z3318,Z3318⟩⟩,⟨⟨Z577,(R Z4776 u86 86),Z577,Z577⟩,⟨(R u65 Z1692 65),(R Z5400 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6432,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3564,Z7383,Z3564,Z3564⟩⟩,⟨⟨(R u96 Z794 96),(R Z4900 u117 117),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u100 Z1870 100),Z5718,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2668,(R Z6754 u28 28),Z2668,Z2668⟩,⟨Z3824,Z7667,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4246 u86 86),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u57 Z1248 57),(R (R Z5043 u78 78) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2115 121),(R Z5844 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3046 121),(R Z6995 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z481,Z4614,Z481,Z481⟩,⟨(R u30 Z1455 30),(R Z5283 u86 86),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u100 Z2279 100),Z6188,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3355,Z7232,Z3355,Z3355⟩⟩,⟨⟨Z612,Z4804,Z612,Z612⟩,⟨(R u100 Z1740 100),Z5466,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2521 57),(R Z6544 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3647,(R Z7447 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z882,(R (R Z4935 u78 78) u86 86),Z882,Z882⟩,⟨(R (R Z1922 u69 69) u117 117),Z5756,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6800,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3862,(R Z7748 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3994,Z7782,(R u1 Z13 1)⟩,⟨(R Z969 u87 87),(R Z4960 u78 78),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1966,Z5789,Z1966,Z1966⟩,⟨(R (R Z2876 u87 87) u120 120),(R Z6866 u111 111),(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4302 u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1341,(R Z5201 u86 86),Z1341,Z1341⟩,⟨Z2187,Z5968,Z2187,Z2187⟩,⟨Z3123,(R Z7072 u28 28),Z3123,Z3123⟩⟩,⟨⟨Z525,Z4690,Z525,Z525⟩,⟨(R Z1574 u32 32),(R (R Z5311 u86 86) u120 120),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 Z2377 126),Z6288,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3433,Z7274,Z3433,Z3433⟩⟩,⟨⟨(R u30 Z666 30),Z4867,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u100 Z1793 100),Z5549,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2612,Z6636,Z2612,Z2612⟩,⟨Z3718,Z7553,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4063 u78 78),(R Z7834 u111 111),(R (R u65 Z34 65) u69 69)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z5009 u78 78) u120 120),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u7 Z1997 7),Z5809,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2950 121),Z6888,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4362,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1388,(R Z5225 u86 86),Z1388,Z1388⟩,⟨Z2224,Z6040,Z2224,Z2224⟩,⟨Z3255,Z7152,Z3255,Z3255⟩⟩,⟨⟨Z557,(R Z4745 u78 78),Z557,Z557⟩,⟨(R u96 (R u88 Z1649 88) 96),Z5372,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨Z2415,Z6368,Z2415,Z2415⟩,⟨Z3501,Z7303,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z742 71),Z4887,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1855 100),Z5575,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2656,Z6714,Z2656,Z2656⟩,⟨Z3776,Z7619,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z88,(R Z4114 u78 78),Z88,Z88⟩,⟨(R u30 Z1081 30),(R (R Z5025 u78 78) u117 117),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u100 Z2061 100),(R Z5829 u120 120),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3018,Z6912,Z3018,Z3018⟩⟩,⟨⟨Z440,Z4562,Z440,Z440⟩,⟨(R u96 Z1432 96),(R Z5267 u86 86),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2255,Z6120,Z2255,Z2255⟩,⟨Z3322,(R Z7199 u111 111),Z3322,Z3322⟩⟩,⟨⟨Z585,(R (R Z4780 u86 86) u117 117),Z585,Z585⟩,⟨(R u65 Z1700 65),(R Z5409 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2493,Z6448,Z2493,Z2493⟩,⟨Z3606,Z7387,Z3606,Z3606⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4921 u78 78) u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1888,(R Z5735 u120 120),Z1888,Z1888⟩,⟨(R u100 Z2695 100),Z6758,(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3828,(R Z7675 u111 111),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4258,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u121 Z1268 121),(R (R Z5047 u78 78) u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),(R Z5851 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3056 121),Z7003,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4630,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1487,(R (R Z5294 u86 86) u117 117),Z1487,Z1487⟩,⟨(R u100 Z2286 100),Z6208,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3373,(R Z7252 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z621,Z4815,Z621,Z621⟩,⟨(R u100 Z1750 100),Z5474,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2542 121),(R Z6556 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3665,(R Z7452 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u84 Z892 84),(R Z4941 u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1928,Z5760,Z1928,Z1928⟩,⟨Z2825,Z6814,Z2825,Z2825⟩,⟨Z3868,(R Z7752 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4022,(R Z7791 u111 111),(R u1 Z17 1)⟩,⟨(R u84 Z1000 84),(R Z4965 u78 78),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1974,(R Z5793 u120 120),Z1974,Z1974⟩,⟨(R (R (R Z2900 u24 24) u54 54) u64 64),Z6872,(R (R (R Z2900 u24 24) u54 54) u64 64),(R (R (R Z2900 u24 24) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z312 7),Z4310,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1359,(R (R Z5205 u86 86) u120 120),Z1359,Z1359⟩,⟨Z2196,(R Z5992 u28 28),Z2196,Z2196⟩,⟨(R u126 Z3195 126),Z7100,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z540,Z4707,Z540,Z540⟩,⟨(R u96 Z1580 96),Z5322,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u126 Z2388 126),Z6304,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3443,Z7279,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z710 7),Z4871,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1799 100),Z5558,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2620,Z6660,Z2620,Z2620⟩,⟨Z3737,(R Z7591 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4082 u78 78),(R Z7841 u111 111),(R u1 Z38 1)⟩,⟨Z1027,(R Z5013 u78 78),Z1027,Z1027⟩,⟨(R u71 Z2016 71),(R Z5815 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),Z6893,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4383,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1392,(R Z5230 u86 86),Z1392,Z1392⟩,⟨(R Z2238 u111 111),Z6056,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3261 u111 111),(R Z7160 u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4749 u78 78),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1659,Z5377,Z1659,Z1659⟩,⟨Z2426,Z6396,Z2426,Z2426⟩,⟨Z3517,Z7337,Z3517,Z3517⟩⟩,⟨⟨Z758,(R Z4891 u120 120),Z758,Z758⟩,⟨(R u100 Z1861 100),(R (R Z5581 u117 117) u120 120),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2660,Z6729,Z2660,Z2660⟩,⟨Z3789,(R Z7627 u111 111),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4190 u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5034 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),(R Z5835 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),(R Z6936 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z459,Z4582,Z459,Z459⟩,⟨(R u96 (R u84 Z1437 84) 96),(R (R Z5273 u86 86) u117 117),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u100 Z2270 100),Z6148,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3328,(R Z7217 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z594,Z4785,Z594,Z594⟩,⟨Z1706,Z5423,Z1706,Z1706⟩,⟨(R Z2503 u111 111),Z6468,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3613,Z7405,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4927 u78 78) u86 86),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1897,(R Z5743 u117 117),Z1897,Z1897⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6762,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,⟨Z3835,(R Z7734 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4275,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5051 u78 78) u117 117) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,Z5856,Z2136,Z2136⟩,⟨(R u121 Z3060 121),Z7032,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z492 u78 78),Z4650,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R Z1498 u94 94),(R Z5298 u86 86),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2295,Z6232,Z2295,Z2295⟩,⟨Z3382,(R Z7256 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z644,Z4825,Z644,Z644⟩,⟨(R u100 Z1754 100),Z5481,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2560,Z6576,Z2560,Z2560⟩,⟨Z3672,Z7468,Z3672,Z3672⟩⟩,⟨⟨(R u84 Z906 84),(R Z4945 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5771 u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2831,(R Z6840 u28 28),Z2831,Z2831⟩,⟨Z3882,(R (R Z7756 u28 28) u111 111),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4038 u120 120),Z7821,(R u65 Z22 65)⟩,⟨(R u84 Z1004 84),(R Z4973 u78 78),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1984 7),Z5797,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),Z6879,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4331,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1366 u28 28),(R Z5211 u86 86),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2204,Z6012,Z2204,Z2204⟩,⟨(R u126 Z3202 126),Z7112,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z545,(R Z4726 u120 120),Z545,Z545⟩,⟨(R u96 Z1586 96),Z5333,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2404,Z6324,Z2404,Z2404⟩,⟨Z3454,Z7285,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z719 7),Z4875,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1846 100),(R Z5562 u117 117),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2629,Z6684,Z2629,Z2629⟩,⟨Z3754,(R Z7595 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4091 u78 78),Z7848,(R u65 Z62 65)⟩,⟨Z1046,(R (R Z5017 u78 78) u117 117),Z1046,Z1046⟩,⟨Z2030,(R Z5819 u117 117),Z2030,Z2030⟩,⟨(R u121 Z2961 121),Z6897,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4402,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1423,(R Z5258 u86 86),Z1423,Z1423⟩,⟨Z2242,Z6076,Z2242,Z2242⟩,⟨(R u126 Z3302 126),Z7176,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z573,(R Z4770 u86 86),Z573,Z573⟩,⟨(R u1 Z1674 1),Z5385,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2461,Z6416,Z2461,Z2461⟩,⟨Z3524,(R Z7367 u111 111),Z3524,Z3524⟩⟩,⟨⟨(R Z779 u32 32),(R Z4895 u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1866 100),(R Z5585 u120 120),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2664,Z6742,Z2664,Z2664⟩,⟨Z3805,(R Z7646 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4210 u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5039 u78 78) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2097 57),(R Z5840 u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3032 57),Z6965,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z469,Z4595,Z469,Z469⟩,⟨Z1447,(R Z5278 u86 86),Z1447,Z1447⟩,⟨Z2275,Z6172,Z2275,Z2275⟩,⟨Z3341,Z7223,Z3341,Z3341⟩⟩,⟨⟨Z599,Z4794,Z599,Z599⟩,⟨Z1730,Z5429,Z1730,Z1730⟩,⟨(R u57 Z2509 57),(R Z6484 u111 111),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3633,(R Z7420 u111 111),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4931 u78 78) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1908,(R Z5750 u120 120),Z1908,Z1908⟩,⟨(R u100 (R u84 Z2712 84) 100),(R Z6783 u28 28),(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩,⟨Z3858,(R (R Z7738 u28 28) u111 111),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z268,Z4283,Z268,Z268⟩,⟨(R u30 Z1305 30),(R (R Z5055 u78 78) u120 120),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5862,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7040,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z503,Z4666,Z503,Z503⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5302 u86 86),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6248,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3388,Z7263,Z3388,Z3388⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z4857,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1777,(R Z5505 u117 117),Z1777,Z1777⟩,⟨(R (R Z2582 u54 54) u58 58),Z6588,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3696,(R Z7476 u111 111),Z3696,Z3696⟩⟩,⟨⟨Z935,(R (R Z4949 u78 78) u120 120),Z935,Z935⟩,⟨Z1953,Z5777,Z1953,Z1953⟩,⟨Z2840,(R (R Z6845 u28 28) u111 111),Z2840,Z2840⟩,⟨(R Z3899 u78 78),(R (R Z7763 u28 28) u111 111),(R Z3899 u78 78),(R Z3899 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3982 u86 86),(R Z7768 u28 28),(R u1 Z6 1)⟩,⟨Z943,(R Z4956 u78 78),Z943,Z943⟩,⟨Z1962,(R Z5785 u117 117),Z1962,Z1962⟩,⟨(R (R (R Z2873 u87 87) u117 117) u120 120),Z6857,(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R (R Z2873 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),Z4294,(R (R (R Z296 u69 69) u72 72) u86 86),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨(R Z1337 u94 94),(R Z5198 u86 86),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2183,(R Z5871 u117 117),Z2183,Z2183⟩,⟨Z3119,Z7062,Z3119,Z3119⟩⟩,⟨⟨Z518,(R Z4682 u120 120),Z518,Z518⟩,⟨Z1566,(R (R Z5308 u86 86) u117 117),Z1566,Z1566⟩,⟨(R Z2345 u111 111),Z6272,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3425,(R Z7269 u111 111),Z3425,Z3425⟩⟩,⟨⟨Z657,(R Z4864 u117 117),Z657,Z657⟩,⟨(R Z1790 u36 36),Z5540,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2608,(R Z6620 u111 111),Z2608,Z2608⟩,⟨Z3713,Z7506,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4058 u78 78),(R Z7830 u111 111),(R u65 Z31 65)⟩,⟨(R u84 Z1010 84),(R Z4978 u78 78),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1993 7),Z5805,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),Z6885,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4346,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1384,(R (R Z5219 u86 86) u120 120),Z1384,Z1384⟩,⟨Z2217,Z6030,Z2217,Z2217⟩,⟨(R (R Z3232 u61 61) u64 64),Z7139,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z551,(R Z4737 u78 78),Z551,Z551⟩,⟨(R u96 Z1638 96),Z5364,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2411,Z6348,Z2411,Z2411⟩,⟨Z3491,(R Z7291 u111 111),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z733 71),Z4883,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1851 100),Z5572,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2651,(R Z6708 u111 111),Z2651,Z2651⟩,⟨Z3762,Z7614,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4103 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R (R Z1073 u69 69) u86 86) u87 87) u117 117),(R Z5022 u78 78),(R (R (R (R Z1073 u69 69) u86 86) u87 87) u117 117),(R (R (R (R Z1073 u69 69) u86 86) u87 87) u117 117)⟩,⟨(R Z2053 u36 36),(R Z5825 u120 120),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6909,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4546,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1428 84),(R (R Z5264 u86 86) u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2249,Z6104,Z2249,Z2249⟩,⟨Z3319,(R Z7192 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z578,(R Z4777 u86 86),Z578,Z578⟩,⟨(R u65 Z1694 65),Z5403,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2479 u64 64),Z6436,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3572,Z7384,Z3572,Z3572⟩⟩,⟨⟨(R u96 Z803 96),(R Z4901 u120 120),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1871,(R Z5721 u117 117),Z1871,Z1871⟩,⟨Z2671,Z6755,Z2671,Z2671⟩,⟨Z3825,Z7672,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4253,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u57 Z1251 57),(R (R Z5044 u78 78) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2117 121),Z5846,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3047 121),(R Z6996 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z482,Z4618,Z482,Z482⟩,⟨Z1461,(R Z5284 u86 86),Z1461,Z1461⟩,⟨(R u100 Z2282 100),(R Z6196 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3357,(R Z7249 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z615,Z4807,Z615,Z615⟩,⟨(R u100 Z1741 100),(R Z5470 u120 120),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2524 57),(R Z6546 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3649,(R Z7449 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4936 u78 78) u86 86),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5757 u117 117),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6808 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3863,(R Z7749 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4010,Z7783,(R u1 Z14 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4961 u78 78),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1971,Z5790,Z1971,Z1971⟩,⟨(R (R Z2877 u87 87) u117 117),Z6869,(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4303 u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1352,(R Z5202 u86 86),Z1352,Z1352⟩,⟨Z2188,Z5972,Z2188,Z2188⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7076,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z526,(R Z4698 u120 120),Z526,Z526⟩,⟨(R Z1577 u32 32),(R Z5312 u86 86),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u126 Z2380 126),Z6292,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3437,(R Z7275 u111 111),Z3437,Z3437⟩⟩,⟨⟨(R Z674 u46 46),Z4868,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u100 Z1794 100),Z5551,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2613,(R Z6644 u111 111),Z2613,Z2613⟩,⟨Z3719,Z7566,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z35,(R Z4066 u78 78),Z7835,Z35⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5010 u78 78),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u71 Z2007 71),Z5810,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2954 121),Z6889,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z387,Z4366,Z387,Z387⟩,⟨Z1389,(R Z5226 u86 86),Z1389,Z1389⟩,⟨Z2225,Z6044,Z2225,Z2225⟩,⟨(R Z3258 u111 111),(R Z7155 u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z559,(R Z4746 u78 78),Z559,Z559⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5373,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨Z2418,Z6376,Z2418,Z2418⟩,⟨Z3503,Z7305,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z745 71),Z4888,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1856 100),(R Z5577 u117 117),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2657,Z6715,Z2657,Z2657⟩,⟨Z3778,(R Z7620 u111 111),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4115 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R (R Z5026 u78 78) u120 120),Z1082,Z1082⟩,⟨(R u100 Z2067 100),Z5831,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z3019 57),Z6920,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z452,Z4566,Z452,Z452⟩,⟨(R u96 Z1433 96),(R Z5268 u86 86),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2258,Z6124,Z2258,Z2258⟩,⟨Z3323,Z7200,Z3323,Z3323⟩⟩,⟨⟨Z588,(R (R Z4781 u86 86) u120 120),Z588,Z588⟩,⟨(R u65 Z1701 65),(R Z5416 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2498,(R Z6456 u28 28),Z2498,Z2498⟩,⟨Z3609,(R Z7392 u111 111),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4922 u78 78) u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,Z5738,Z1893,Z1893⟩,⟨(R u84 Z2696 84),Z6759,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3829,Z7676,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4259,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u121 Z1270 121),(R (R Z5048 u78 78) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),Z5852,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3057 121),Z7014,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z489 u78 78),(R Z4638 u120 120),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R Z1495 u94 94),(R (R Z5295 u86 86) u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2287,Z6212,Z2287,Z2287⟩,⟨Z3375,(R Z7253 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z623,Z4818,Z623,Z623⟩,⟨(R u100 Z1751 100),Z5476,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2547 121),(R (R Z6560 u28 28) u111 111),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3666,Z7455,Z3666,Z3666⟩⟩,⟨⟨(R u84 Z894 84),(R Z4942 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1931,(R Z5765 u120 120),Z1931,Z1931⟩,⟨Z2826,(R Z6815 u111 111),Z2826,Z2826⟩,⟨Z3875,(R Z7753 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4023,Z7817,(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4969 u78 78),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1976,Z5794,Z1976,Z1976⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),Z6873,(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4311,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1362 u28 28),(R Z5206 u86 86),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2198,Z5996,Z2198,Z2198⟩,⟨(R u126 Z3197 126),Z7101,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z541,(R (R Z4711 u117 117) u120 120),Z541,Z541⟩,⟨(R u96 Z1582 96),(R Z5324 u120 120),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u126 Z2391 126),(R Z6312 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3445,(R Z7280 u111 111),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z713 7),(R Z4872 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1805,Z5559,Z1805,Z1805⟩,⟨Z2623,(R Z6664 u111 111),Z2623,Z2623⟩,⟨Z3738,(R Z7592 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4083 u78 78),Z7842,(R u1 Z39 1)⟩,⟨Z1032,(R Z5014 u78 78),Z1032,Z1032⟩,⟨(R u71 Z2019 71),Z5816,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2958 121),Z6894,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4386,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1393,(R (R Z5231 u86 86) u117 117),Z1393,Z1393⟩,⟨Z2239,(R Z6064 u28 28),Z2239,Z2239⟩,⟨(R u126 Z3291 126),(R Z7167 u111 111),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4750 u78 78),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u1 Z1663 1),(R Z5379 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2427,Z6400,Z2427,Z2427⟩,⟨Z3519,(R Z7356 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z771,Z4892,Z771,Z771⟩,⟨(R u100 Z1862 100),(R Z5582 u117 117),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2661,Z6732,Z2661,Z2661⟩,⟨Z3799,(R Z7630 u111 111),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4191 u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5036 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),(R Z5836 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3029 57),Z6940,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z460,Z4586,Z460,Z460⟩,⟨(R u96 (R u84 Z1438 84) 96),(R (R Z5274 u86 86) u120 120),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2271,Z6152,Z2271,Z2271⟩,⟨Z3335,Z7218,Z3335,Z3335⟩⟩,⟨⟨Z596,Z4789,Z596,Z596⟩,⟨Z1712,Z5424,Z1712,Z1712⟩,⟨(R Z2504 u111 111),Z6472,(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3620,(R Z7413 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4928 u78 78) u86 86),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1898,(R Z5744 u120 120),Z1898,Z1898⟩,⟨(R u100 Z2706 100),Z6764,(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3837,(R Z7735 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4278,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1280 121),(R (R Z5052 u78 78) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5857 u117 117) u120 120),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3069,(R Z7034 u111 111),Z3069,Z3069⟩⟩,⟨⟨Z493,Z4654,Z493,Z493⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5299 u86 86) u117 117),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2308,Z6236,Z2308,Z2308⟩,⟨Z3384,Z7258,Z3384,Z3384⟩⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z4849,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨Z1756,Z5487,Z1756,Z1756⟩,⟨Z2570,Z6578,Z2570,Z2570⟩,⟨Z3677,(R Z7471 u111 111),Z3677,Z3677⟩⟩,⟨⟨(R Z915 u86 86),(R Z4946 u78 78),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5772,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2832,(R Z6841 u28 28),Z2832,Z2832⟩,⟨Z3883,(R Z7757 u28 28),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4042,Z7822,(R u65 Z23 65)⟩,⟨(R u84 Z1005 84),(R Z4974 u78 78),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u7 Z1986 7),(R Z5799 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),Z6880,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4334,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1370,(R Z5213 u86 86),Z1370,Z1370⟩,⟨Z2207,Z6016,Z2207,Z2207⟩,⟨(R u126 Z3207 126),(R Z7131 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z546,Z4730,Z546,Z546⟩,⟨(R u96 Z1589 96),Z5334,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2406,Z6326,Z2406,Z2406⟩,⟨Z3469,(R Z7287 u111 111),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z720 7),Z4876,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1847 100),(R Z5563 u120 120),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2632,Z6688,Z2632,Z2632⟩,⟨Z3756,(R Z7596 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4094 u78 78),(R Z7850 u111 111),(R u65 Z63 65)⟩,⟨Z1047,(R (R Z5018 u78 78) u120 120),Z1047,Z1047⟩,⟨Z2044,(R Z5820 u120 120),Z2044,Z2044⟩,⟨(R u121 Z2962 121),(R Z6898 u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4406 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1424,(R Z5259 u86 86),Z1424,Z1424⟩,⟨Z2243,Z6080,Z2243,Z2243⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7179,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z574,(R Z4773 u86 86),Z574,Z574⟩,⟨(R u1 Z1675 1),(R Z5387 u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2463,Z6420,Z2463,Z2463⟩,⟨Z3527,Z7371,Z3527,Z3527⟩⟩,⟨⟨Z780,Z4896,Z780,Z780⟩,⟨(R u100 Z1867 100),Z5708,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2665,Z6744,Z2665,Z2665⟩,⟨Z3806,(R (R Z7649 u28 28) u111 111),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z141,(R Z4218 u86 86),Z141,Z141⟩,⟨(R u7 Z1149 7),(R Z5040 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2099 57),Z5841,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3033 57),Z6976,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z470,Z4598,Z470,Z470⟩,⟨(R u30 Z1448 30),(R Z5279 u86 86),(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨(R u100 Z2276 100),Z6176,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3351,(R Z7224 u111 111),Z3351,Z3351⟩⟩,⟨⟨Z605,(R Z4796 u120 120),Z605,Z605⟩,⟨(R Z1734 u36 36),Z5430,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2512 57),Z6488,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3642,Z7428,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4932 u78 78) u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1919 u69 69),Z5752,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2735,Z6787,Z2735,Z2735⟩,⟨Z3859,(R Z7739 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z269,Z4286,Z269,Z269⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5056 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5864 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7043 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z509,Z4667,Z509,Z509⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5303 u86 86) u117 117),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6256 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3390,Z7264,Z3390,Z3390⟩⟩,⟨⟨(R Z651 u69 69),Z4859,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1779,(R Z5506 u120 120),Z1779,Z1779⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6592 u111 111),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3707,Z7477,Z3707,Z3707⟩⟩,⟨⟨(R Z938 u20 20),(R Z4950 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1954,(R Z5779 u117 117),Z1954,Z1954⟩,⟨Z2842,(R Z6846 u28 28),Z2842,Z2842⟩,⟨Z3911,(R Z7764 u28 28),Z3911,Z3911⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3986,Z7770,(R u1 Z7 1)⟩,⟨(R u84 Z947 84),(R Z4957 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1963,(R Z5786 u120 120),Z1963,Z1963⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6861,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R (R (R (R Z297 u69 69) u72 72) u78 78) u86 86),(R Z4298 u117 117),(R (R (R (R Z297 u69 69) u72 72) u78 78) u86 86),(R (R (R (R Z297 u69 69) u72 72) u78 78) u86 86)⟩,⟨(R Z1339 u94 94),(R Z5199 u86 86),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2185,(R Z5872 u120 120),Z2185,Z2185⟩,⟨Z3120,Z7064,Z3120,Z3120⟩⟩,⟨⟨Z519,(R Z4683 u120 120),Z519,Z519⟩,⟨Z1571,(R (R Z5309 u86 86) u117 117),Z1571,Z1571⟩,⟨Z2346,Z6276,Z2346,Z2346⟩,⟨Z3427,Z7272,Z3427,Z3427⟩⟩,⟨⟨(R u30 Z660 30),(R Z4865 u120 120),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1791,Z5541,Z1791,Z1791⟩,⟨Z2610,Z6628,Z2610,Z2610⟩,⟨Z3715,(R Z7525 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4059 u78 78),(R Z7831 u111 111),(R u65 Z32 65)⟩,⟨(R u84 Z1012 84),(R Z5006 u78 78),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1995 7),Z5806,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6886,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),Z4350,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1386,(R Z5220 u86 86),Z1386,Z1386⟩,⟨Z2219,Z6032,Z2219,Z2219⟩,⟨(R (R Z3233 u61 61) u64 64),Z7141,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z553,(R Z4741 u78 78),Z553,Z553⟩,⟨(R u96 (R u88 Z1640 88) 96),Z5367,(R u96 (R u88 Z1640 88) 96),(R u96 (R u88 Z1640 88) 96)⟩,⟨Z2412,Z6356,Z2412,Z2412⟩,⟨Z3498,Z7292,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z736 71),Z4884,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1852 100),(R Z5573 u117 117),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2652,Z6712,Z2652,Z2652⟩,⟨Z3763,(R Z7615 u111 111),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4107 u78 78) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1074 u69 69) u86 86) u117 117),(R Z5023 u78 78),(R (R (R Z1074 u69 69) u86 86) u117 117),(R (R (R Z1074 u69 69) u86 86) u117 117)⟩,⟨(R Z2055 u36 36),Z5827,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6910,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4554,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1429 84),(R (R Z5265 u86 86) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2252,Z6112,Z2252,Z2252⟩,⟨Z3320,Z7196,Z3320,Z3320⟩⟩,⟨⟨Z579,(R Z4778 u86 86),Z579,Z579⟩,⟨(R u65 Z1695 65),(R Z5405 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6440 u111 111),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3574,(R Z7385 u111 111),Z3574,Z3574⟩⟩,⟨⟨(R (R Z806 u72 72) u78 78),(R Z4902 u120 120),(R (R Z806 u72 72) u78 78),(R (R Z806 u72 72) u78 78)⟩,⟨Z1876,Z5723,Z1876,Z1876⟩,⟨Z2677,Z6756,Z2677,Z2677⟩,⟨Z3826,Z7673,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4254,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1256,(R Z5045 u78 78),Z1256,Z1256⟩,⟨(R u121 Z2119 121),(R Z5848 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3048 121),(R Z6997 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z486,Z4622,Z486,Z486⟩,⟨Z1464,(R Z5290 u86 86),Z1464,Z1464⟩,⟨(R u100 Z2283 100),Z6200,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3359,(R Z7250 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z618,Z4808,Z618,Z618⟩,⟨Z1743,Z5471,Z1743,Z1743⟩,⟨(R u121 Z2535 121),(R Z6548 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3651,(R (R Z7450 u28 28) u111 111),Z3651,Z3651⟩⟩,⟨⟨(R Z887 u20 20),(R Z4937 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1924,(R Z5758 u120 120),Z1924,Z1924⟩,⟨(R u126 Z2815 126),Z6811,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3864,(R Z7750 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4011,(R Z7784 u111 111),(R u1 Z15 1)⟩,⟨(R u84 Z998 84),(R (R Z4962 u78 78) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1972,Z5791,Z1972,Z1972⟩,⟨Z2884,Z6870,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z306 7),Z4306,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1355,(R Z5203 u86 86),Z1355,Z1355⟩,⟨Z2189,Z5980,Z2189,Z2189⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7078,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z529,Z4702,Z529,Z529⟩,⟨(R Z1578 u32 32),Z5318,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u126 Z2382 126),Z6296,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3439,Z7276,Z3439,Z3439⟩⟩,⟨⟨Z705,Z4869,Z705,Z705⟩,⟨(R u100 Z1796 100),Z5552,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2617,Z6652,Z2617,Z2617⟩,⟨Z3722,Z7572,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4067 u78 78),(R Z7837 u111 111),(R u1 Z36 1)⟩,⟨(R u84 Z1020 84),(R Z5011 u78 78),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u71 Z2010 71),(R Z5812 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2955 121),(R Z6891 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4367,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1390,(R Z5228 u86 86),Z1390,Z1390⟩,⟨(R Z2236 u111 111),Z6048,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3259,Z7158,Z3259,Z3259⟩⟩,⟨⟨Z561,(R (R Z4747 u78 78) u117 117),Z561,Z561⟩,⟨(R u96 (R u88 Z1652 88) 96),Z5375,(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨Z2423,Z6380,Z2423,Z2423⟩,⟨Z3505,Z7314,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z748 71),Z4889,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1858 100),Z5579,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2658,Z6716,Z2658,Z2658⟩,⟨Z3780,(R Z7624 u111 111),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4118 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u30 Z1084 30),(R Z5028 u78 78),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R Z2080 u72 72) u120 120),(R (R Z5832 u117 117) u120 120),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u57 Z3020 57),Z6926,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z453,Z4570,Z453,Z453⟩,⟨(R u84 Z1434 84),(R Z5270 u86 86),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2261,Z6136,Z2261,Z2261⟩,⟨Z3325,(R Z7205 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z591,(R Z4782 u86 86),Z591,Z591⟩,⟨(R u65 Z1703 65),Z5420,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2501 u111 111),Z6460,(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3610,Z7393,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4923 u78 78) u86 86),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1894,(R Z5740 u120 120),Z1894,Z1894⟩,⟨(R u100 Z2700 100),Z6760,(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3830,(R Z7682 u111 111),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4271,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1271 121),(R Z5049 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),(R Z5854 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3058 121),(R Z7024 u111 111),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z490,Z4642,Z490,Z490⟩,⟨(R Z1496 u94 94),(R Z5296 u86 86),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u100 Z2288 100),Z6216,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3376,(R (R Z7254 u28 28) u111 111),Z3376,Z3376⟩⟩,⟨⟨Z625,(R Z4822 u117 117),Z625,Z625⟩,⟨(R u100 Z1752 100),Z5479,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2548 121),(R Z6568 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3670,Z7462,Z3670,Z3670⟩⟩,⟨⟨(R u84 Z904 84),(R Z4943 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1937,Z5766,Z1937,Z1937⟩,⟨Z2827,Z6823,Z2827,Z2827⟩,⟨Z3880,(R Z7754 u28 28),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4026,Z7818,(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4970 u78 78),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1977,Z5795,Z1977,Z1977⟩,⟨(R (R Z2903 u24 24) u64 64),Z6876,(R (R Z2903 u24 24) u64 64),(R (R Z2903 u24 24) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4314,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1364 u28 28),(R Z5207 u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2200,Z6004,Z2200,Z2200⟩,⟨(R u126 Z3198 126),Z7103,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z543,(R Z4715 u117 117),Z543,Z543⟩,⟨(R u96 Z1583 96),Z5326,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2396 u78 78),Z6316,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3446,Z7281,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z714 7),(R Z4873 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1817,Z5560,Z1817,Z1817⟩,⟨Z2625,Z6672,Z2625,Z2625⟩,⟨Z3739,(R Z7593 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4086 u78 78),(R Z7846 u111 111),(R u1 Z41 1)⟩,⟨Z1038,(R Z5015 u78 78),Z1038,Z1038⟩,⟨(R u71 Z2022 71),Z5817,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2959 121),Z6895,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4390,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u96 Z1421 96),(R (R Z5232 u86 86) u120 120),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2240 u111 111),Z6068,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u126 Z3293 126),Z7168,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4768 u86 86),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u1 Z1666 1),Z5381,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2454,Z6404,Z2454,Z2454⟩,⟨Z3521,(R Z7360 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z773,Z4893,Z773,Z773⟩,⟨(R u100 Z1864 100),(R Z5583 u117 117),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2662,Z6733,Z2662,Z2662⟩,⟨Z3801,(R Z7631 u111 111),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4194 u86 86),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5037 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2091 57),Z5837,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3030 57),Z6942,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z461,Z4590,Z461,Z461⟩,⟨(R u96 Z1439 96),(R Z5275 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2272,(R Z6160 u111 111),Z2272,Z2272⟩,⟨Z3337,Z7220,Z3337,Z3337⟩⟩,⟨⟨Z597,Z4790,Z597,Z597⟩,⟨Z1717,Z5426,Z1717,Z1717⟩,⟨(R Z2505 u111 111),Z6476,(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3627,Z7416,Z3627,Z3627⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4929 u78 78) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1899,Z5745,Z1899,Z1899⟩,⟨(R u84 Z2707 84),Z6773,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3839,(R Z7736 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z247,Z4279,Z247,Z247⟩,⟨Z1288,(R (R Z5053 u78 78) u117 117),Z1288,Z1288⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5858 u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3071,Z7036,Z3071,Z3071⟩⟩,⟨⟨Z496,(R Z4658 u117 117),Z496,Z496⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5300 u86 86) u120 120),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2310,Z6240,Z2310,Z2310⟩,⟨Z3385,Z7259,Z3385,Z3385⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R Z4855 u117 117),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨Z1763,Z5489,Z1763,Z1763⟩,⟨Z2576,Z6580,Z2576,Z2576⟩,⟨Z3689,Z7474,Z3689,Z3689⟩⟩,⟨⟨Z917,(R Z4947 u78 78),Z917,Z917⟩,⟨Z1951,Z5774,Z1951,Z1951⟩,⟨Z2836,(R Z6842 u28 28),Z2836,Z2836⟩,⟨Z3885,(R (R Z7760 u28 28) u111 111),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4046,(R Z7824 u111 111),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R Z4975 u78 78) u117 117),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u7 Z1987 7),Z5800,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),(R Z6881 u111 111),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87),Z4338,(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87)⟩,⟨Z1372,(R Z5215 u86 86),Z1372,Z1372⟩,⟨Z2210,(R Z6020 u111 111),Z2210,Z2210⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7133 u28 28),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z547,(R (R Z4734 u78 78) u86 86),Z547,Z547⟩,⟨Z1592,(R Z5336 u117 117),Z1592,Z1592⟩,⟨Z2407,Z6328,Z2407,Z2407⟩,⟨Z3471,Z7288,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z722 7),(R Z4879 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1848 100),Z5564,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2633,(R Z6692 u111 111),Z2633,Z2633⟩,⟨Z3758,Z7599,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4095 u78 78),Z7851,(R u65 Z66 65)⟩,⟨Z1049,(R Z5019 u78 78),Z1049,Z1049⟩,⟨Z2045,Z5821,Z2045,Z2045⟩,⟨(R u121 Z2963 121),Z6899,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4414,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5261 u86 86),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2245,Z6084,Z2245,Z2245⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7182,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z575,(R Z4774 u86 86),Z575,Z575⟩,⟨Z1680,Z5389,Z1680,Z1680⟩,⟨(R (R Z2475 u46 46) u64 64),Z6424,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3533,Z7375,Z3533,Z3533⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4898 u117 117) u120 120),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1868 100),Z5711,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2666,(R Z6745 u111 111),Z2666,Z2666⟩,⟨Z3808,(R Z7650 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z152,(R Z4235 u86 86),Z152,Z152⟩,⟨Z1235,(R Z5041 u78 78),Z1235,Z1235⟩,⟨(R u57 Z2100 57),Z5842,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3034 57),Z6980,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z476,Z4602,Z476,Z476⟩,⟨(R u30 Z1449 30),(R (R Z5281 u86 86) u117 117),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u100 Z2277 100),Z6180,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3352,Z7225,Z3352,Z3352⟩⟩,⟨⟨Z606,Z4798,Z606,Z606⟩,⟨(R Z1738 u36 36),Z5462,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u57 Z2516 57),Z6492,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3644,(R Z7445 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z859,(R (R (R Z4933 u78 78) u86 86) u117 117),Z859,Z859⟩,⟨(R (R Z1920 u69 69) u117 117),Z5754,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6789,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3860,(R Z7742 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z270,Z4287,Z270,Z270⟩,⟨Z1322,(R Z5193 u86 86),Z1322,Z1322⟩,⟨Z2166,(R Z5866 u120 120),Z2166,Z2166⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7046,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z512,Z4670,Z512,Z512⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5304 u86 86) u120 120),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2330,Z6260,Z2330,Z2330⟩,⟨Z3413,Z7265,Z3413,Z3413⟩⟩,⟨⟨Z653,Z4861,Z653,Z653⟩,⟨(R Z1787 u36 36),(R Z5507 u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6596,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3708,Z7484,Z3708,Z3708⟩⟩,⟨⟨(R Z940 u20 20),(R Z4951 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1956,(R Z5780 u120 120),Z1956,Z1956⟩,⟨Z2850,(R Z6847 u28 28),Z2850,Z2850⟩,⟨Z3967,(R Z7765 u28 28),Z3967,Z3967⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30342 ok30342)
