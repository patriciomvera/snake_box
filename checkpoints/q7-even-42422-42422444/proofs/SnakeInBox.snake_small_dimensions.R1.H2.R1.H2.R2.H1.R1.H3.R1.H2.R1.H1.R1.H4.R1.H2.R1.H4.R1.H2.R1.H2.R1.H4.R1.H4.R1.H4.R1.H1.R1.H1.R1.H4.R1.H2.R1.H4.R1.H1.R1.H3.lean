import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s29453 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963853892201398296) (lf 155653) (lf 155653)) (node (lf 14966841503) (lf 8043699249423435006004) (lf 14966841503) (lf 14966841503)) (node (lf 860289795624386718) (lf 7305766411889671651336) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 131407277777123) (lf 972891881472655422) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 112711552868493) (lf 94568200896536) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282290339) (lf 8412697182392592056374) (lf 12282290339) (lf 12282290339)) (node (lf 99740291179273090748661770) (lf 7674638249566820237332) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 811059)) (node (node (lf 46732801187861) (lf 7896026204447548293148) (lf 46732801187861) (lf 46732801187861)) (node (lf 792728653582860428) (lf 8043744303011894837332) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 8191246166121964421146) (lf 6107603027) (lf 6107603027)) (lf 3211543)) (node (node (lf 119307817394325) (lf 8043699245025388494892) (lf 119307817394325) (lf 119307817394325)) (node (lf 65424633159703) (lf 1053967665586847844) (lf 65424633159703) (lf 65424633159703)) (node (lf 1558295504352788506) (lf 999917875672891430) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3359063))) (node (node (node (lf 1597603) (lf 94567060668460) (lf 1597603) (lf 1597603)) (node (lf 10805780625) (lf 117659824472116) (lf 10805780625) (lf 10805780625)) (node (lf 11880144581317376917571) (lf 828744804203675660) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 9076870068535266394310) (lf 1071975472529522768) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433735) (lf 837753101628162072) (lf 1433735) (lf 1433735)) (node (lf 15637733513) (lf 8043699252721969889338) (lf 15637733513) (lf 15637733513)) (node (lf 1679437) (lf 999917874464931860) (lf 1679437) (lf 1679437)) (lf 8523800663)) (node (node (lf 117108525670533) (lf 8634031075386093895708) (lf 117108525670533) (lf 117108525670533)) (node (lf 11879702699) (lf 1026937271729553492) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 7305766425083811184672) (lf 1744981) (lf 1744981)) (lf 3162407)) (node (node (lf 87421711769747) (lf 8412679162496524402732) (lf 87421711769747) (lf 87421711769747)) (node (lf 9076653869361651925158) (lf 5903624711100845686792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105784551419033653416149022) (lf 8781650071668893925418) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3490145))) (node (node (node (lf 11074183301) (lf 117656804655190) (lf 11074183301) (lf 11074183301)) (node (lf 15235113123) (lf 125356405981236) (lf 15235113123) (lf 15235113123)) (node (lf 125358554316994) (lf 936849886958714892) (lf 125358554316994) (lf 125358554316994)) (lf 61030076604459)) (node (node (lf 5436219409) (lf 8634103130781108699160) (lf 5436219409) (lf 5436219409)) (node (lf 1400875) (lf 981886979791339578) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 7305703369191469744150) (lf 7449747535) (lf 7449747535)) (lf 1720444884563509310)) (node (node (lf 84023517546408279781031942) (lf 6862999537914772619308) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1450159) (lf 1035945570495938646) (lf 1450159) (lf 1450159)) (node (lf 122610110882003) (lf 118759605174308) (lf 122610110882003) (lf 122610110882003)) (lf 3391803)) (node (node (lf 18143888236565) (lf 94566456492076) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228341787) (lf 7674521149379438624776) (lf 4228341787) (lf 4228341787)) (node (lf 7181492323) (lf 1044953872617766960) (lf 7181492323) (lf 7181492323)) (lf 3342703))) (node (node (node (lf 9731907717) (lf 1106046) (lf 9731907717) (lf 9731907717)) (node (lf 15369412773) (lf 102266795671606) (lf 15369412773) (lf 15369412773)) (node (lf 1035941177349128326) (lf 8191029990041315360788) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 69826438324303)) (node (node (lf 3422740499) (lf 8633850931400998748188) (lf 3422740499) (lf 3422740499)) (node (lf 1053944579064430763) (lf 12483231802) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16040845519) (lf 8560226081394077073430) (lf 16040845519) (lf 16040845519)) (lf 3293449)) (node (node (lf 18143619768341) (lf 8633895976193365557292) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282388627) (lf 128657491050586) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571222) (lf 909828290939273254) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3490121)) (node (node (lf 6375612447) (lf 819754094670823476) (lf 6375612447) (lf 6375612447)) (node (lf 368669) (lf 972867688592605192) (lf 368669) (lf 368669)) (node (lf 1603338648727339044) (lf 999910180299456586) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 10201653272) (lf 286739) (lf 286739)) (node (lf 53328528777241) (lf 8043735278220454035508) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819243169) (lf 8191246156226359771144) (lf 12819243169) (lf 12819243169)) (node (lf 131407277777095) (lf 8560199086184591867974) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112711552966797) (lf 8412526029114077249560) (lf 112711552966797) (lf 112711552966797)) (node (lf 15503646887) (lf 1026920777310273590) (lf 15503646887) (lf 15503646887)) (node (lf 129206509478091) (lf 1044936278552674324) (lf 129206509478091) (lf 129206509478091)) (lf 2023635)) (node (node (lf 99516071190675) (lf 7896044218846057807900) (lf 99516071190675) (lf 99516071190675)) (node (lf 96768634421388) (lf 981901273442500692) (lf 96768634421388) (lf 96768634421388)) (node (lf 5839151171) (lf 7305649331493499338784) (lf 5839151171) (lf 5839151171)) (lf 3326231)) (node (node (lf 119309428072601) (lf 918828890439909420) (lf 119309428072601) (lf 119309428072601)) (node (lf 101717107957911) (lf 15436021862) (lf 101717107957911) (lf 101717107957911)) (node (lf 122060489244874) (lf 972874287944171562) (lf 122060489244874) (lf 122060489244874)) (lf 3359067))) (node (node (node (lf 1409359877) (lf 12080021515) (lf 1409359877) (lf 1409359877)) (node (lf 2885984291) (lf 8412697181293080428596) (lf 2885984291) (lf 2885984291)) (node (lf 1859779) (lf 7305631306099873546252) (lf 1859779) (lf 1859779)) (node (lf 9076870068535266164902) (lf 1044957173837004894) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695919) (lf 954846691940007960) (lf 1695919) (lf 1695919)) (node (lf 12416491657) (lf 918836587021303866) (lf 12416491657) (lf 12416491657)) (node (lf 1495239061920104460) (lf 828750302432985110) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 7986667575)) (node (node (lf 7822122132367603810436) (lf 8634040082585348653084) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226795) (lf 14228062292) (lf 12819226795) (lf 12819226795)) (node (lf 14564368595) (lf 8560181050895361425440) (lf 14564368595) (lf 14564368595)) (lf 3309863)) (node (node (lf 120407060603027) (lf 963864886713696300) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653868811560468630) (lf 828743704423596040) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1004422578034032798) (lf 999900284157935664) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3424613))) (node (node (node (lf 73735) (lf 786443) (lf 73735) (lf 73735)) (node (lf 10773132750418740527108) (lf 1035926878798266420) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125358554316932) (lf 7305766414088694906892) (lf 125358554316932) (lf 125358554316932)) (lf 1630361895557480490)) (node (node (lf 14026940557) (lf 126454038577176) (lf 14026940557) (lf 14026940557)) (node (lf 96218878664867) (lf 981886981804605498) (lf 96218878664867) (lf 96218878664867)) (node (lf 6375989319) (lf 118759605059606) (lf 6375989319) (lf 6375989319)) (lf 3260675)) (node (node (lf 100615985504407) (lf 810742497369554988) (lf 100615985504407) (lf 100615985504407)) (node (lf 1450129) (lf 14362329174) (lf 1450129) (lf 1450129)) (node (lf 135804653084887) (lf 7674737337554715590692) (lf 135804653084887) (lf 135804653084887)) (lf 3309887)) (node (node (lf 2214830101) (lf 1026915281496997932) (lf 2214830101) (lf 2214830101)) (node (lf 105015911276699) (lf 7305604282303086018568) (lf 105015911276699) (lf 105015911276699)) (node (lf 15772459235) (lf 118760007991358) (lf 15772459235) (lf 15772459235)) (lf 3424627))) (node (node (node (lf 106507) (lf 6715317487938654404632) (lf 106507) (lf 106507)) (node (lf 125905692565637) (lf 112162400469046) (lf 125905692565637) (lf 125905692565637)) (node (lf 7047094343) (lf 828750302298767380) (lf 7047094343) (lf 7047094343)) (lf 13503584176538181550126)) (node (node (lf 12013707411) (lf 6715425576528734748700) (lf 12013707411) (lf 12013707411)) (node (lf 26941055131685) (lf 963882478497087564) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510223439) (lf 7305631313796454940698) (lf 6510223439) (lf 6510223439)) (lf 3244301)) (node (node (lf 1261025489527685140) (lf 7527109346167288709164) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1482805) (lf 125352379449440) (lf 1482805) (lf 1482805)) (node (lf 119311441764505) (lf 1044936279760633894) (lf 119311441764505) (lf 119311441764505)) (lf 3293515)) (node (node (lf 4228112407) (lf 7527109350565335220276) (lf 4228112407) (lf 4228112407)) (node (lf 69823216672799) (lf 828755799051681800) (lf 69823216672799) (lf 69823216672799)) (node (lf 15638241445) (lf 1044949475108126800) (lf 15638241445) (lf 15638241445)) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 10470088732) (lf 1204357) (lf 1204357)) (node (lf 10625756950164884619280) (lf 116560312827956) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1515697) (lf 8781587002582412951560) (lf 1515697) (lf 1515697)) (node (lf 128108608413863) (lf 1044953874094161990) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 918828892453732493) (lf 810731504266543128) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416508069) (lf 1026920779055136822) (lf 12416508069) (lf 12416508069)) (node (lf 120410416439491) (lf 7674737328758622568468) (lf 120410416439491) (lf 120410416439491)) (lf 1728691)) (node (node (lf 117110136283283) (lf 102265050841116) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 981901275455766612) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 828759099197227040) (lf 14295916739) (lf 14295916739)) (lf 3277083)) (node (node (lf 7969822186296669536392) (lf 8412670155297269645356) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015642841255) (lf 15704506474) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826911) (lf 999900283755282474) (lf 1826911) (lf 1826911)) (lf 3490139))) (node (node (node (lf 2483200005) (lf 100064618610742) (lf 2483200005) (lf 2483200005)) (node (lf 11208532131) (lf 981883683269722164) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 7305658327697637818380) (lf 14161633475) (lf 14161633475)) (lf 7047274597)) (node (node (lf 2214731789) (lf 981868288093667352) (lf 2214731789) (lf 2214731789)) (node (lf 15637815433) (lf 8634031091878768312378) (lf 15637815433) (lf 15637815433)) (node (lf 114912724082829) (lf 8560009908611962896406) (lf 114912724082829) (lf 114912724082829)) (lf 135805122822326)) (node (node (lf 7822230220957885309060) (lf 8634103132980131954716) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040583343) (lf 119861129461846) (lf 16040583343) (lf 16040583343)) (node (lf 1761367) (lf 1044953871544025120) (lf 1761367) (lf 1761367)) (lf 3178801)) (node (node (lf 120409073901723) (lf 8634058105779951190060) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515703) (lf 8559955857719852957704) (lf 1515703) (lf 1515703)) (node (lf 53332689952801) (lf 7674737344151785357360) (lf 53332689952801) (lf 53332689952801)) (lf 3408231))) (node (node (node (lf 1122439) (lf 15301640203) (lf 1122439) (lf 1122439)) (node (lf 12148056227) (lf 12080578612) (lf 12148056227) (lf 12148056227)) (node (lf 5839118407) (lf 8560181039900245147660) (lf 5839118407) (lf 5839118407)) (lf 130857656139978)) (node (node (lf 11879587985) (lf 10201530392) (lf 11879587985) (lf 11879587985)) (node (lf 129204227498147) (lf 102262635233338) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448519) (lf 7453376400973216923670) (lf 14027448519) (lf 14027448519)) (lf 3350935)) (node (node (lf 118209782145171) (lf 810742499382820908) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959873587) (lf 14630518874) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415255) (lf 972891879727824932) (lf 135804250415255) (lf 135804250415255)) (lf 3162439)) (node (node (lf 88521223348365) (lf 1053936879261270060) (lf 88521223348365) (lf 88521223348365)) (node (lf 104466155454618) (lf 6493974564656153624584) (lf 104466155454618) (lf 104466155454618)) (node (lf 15504007363) (lf 909835988728627270) (lf 15504007363) (lf 15504007363)) (lf 3375481))) (node (node (node (lf 1155085) (lf 702645112806801432) (lf 1155085) (lf 1155085)) (node (lf 30239724199971) (lf 954863184614424630) (lf 30239724199971) (lf 30239724199971)) (node (lf 180326886932550) (lf 8560009907512451268628) (lf 180326886932550) (lf 180326886932550)) (lf 131407344877742)) (node (node (lf 14161207443) (lf 810733701276532764) (lf 14161207443) (lf 14161207443)) (node (lf 3020251149) (lf 125358016593996) (lf 3020251149) (lf 3020251149)) (node (lf 14027440332) (lf 7305703371390492999706) (lf 14027440332) (lf 14027440332)) (lf 3244303)) (node (node (lf 84122774184073) (lf 837764095133827116) (lf 84122774184073) (lf 84122774184073)) (node (lf 101167217918116) (lf 15704342624) (lf 101167217918116) (lf 101167217918116)) (node (lf 14564376728) (lf 7674737338654227218470) (lf 14564376728) (lf 14564376728)) (lf 3490125)) (node (node (lf 10805829783) (lf 837768493180338228) (lf 10805829783) (lf 10805829783)) (node (lf 96114251522628260181950494) (lf 972874285662470152) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 61029942616103) (lf 130856380727406) (lf 61029942616103) (lf 61029942616103)) (lf 100064618266635)))) (node (node (node (node (lf 1335431) (lf 1026915282100977708) (lf 1335431) (lf 1335431)) (node (lf 10805829785) (lf 963869282746941492) (lf 10805829785) (lf 10805829785)) (node (lf 5033746499) (lf 8560289124092278980616) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941383) (lf 8191291228506517274698) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302673) (lf 837753100017549336) (lf 1302673) (lf 1302673)) (node (lf 11879637129) (lf 12214796342) (lf 11879637129) (lf 11879637129)) (node (lf 981897982156300482) (lf 7674755343157132083220) (lf 981897982156300482) (lf 981897982156300482)) (lf 8121147495)) (node (node (lf 99516071190661) (lf 918820092333621276) (lf 99516071190661) (lf 99516071190661)) (node (lf 7449468971) (lf 116556689047636) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 936849888300892192) (lf 14430134419) (lf 14430134419)) (lf 3244321)) (node (node (lf 50031738724379) (lf 954857687056285740) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802505322663) (lf 828739306377019400) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825498701903) (lf 8560181056392919564330) (lf 69825498701903) (lf 69825498701903)) (lf 3342687))) (node (node (node (lf 1122437) (lf 13690830859) (lf 1122437) (lf 1122437)) (node (lf 11476983971) (lf 98964100350004) (lf 11476983971) (lf 11476983971)) (node (lf 15369674957) (lf 828759097855049740) (lf 15369674957) (lf 15369674957)) (lf 15638249700)) (node (node (lf 3288473609) (lf 1026904284635856920) (lf 3288473609) (lf 3288473609)) (node (lf 1044931881714614408) (lf 8412679170193105797178) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1695823) (lf 828753600967917590) (lf 1695823) (lf 1695823)) (lf 25233924200)) (node (node (lf 47832447000599) (lf 1053928082765594652) (lf 47832447000599) (lf 47832447000599)) (node (lf 1369121227842879504) (lf 117655798022230) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 65426780905495) (lf 972870989006585892) (lf 65426780905495) (lf 65426780905495)) (lf 3391797)) (node (node (lf 981886983952629915) (lf 1026915279752134700) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416622745) (lf 6124994647185017716744) (lf 12416622745) (lf 12416622745)) (node (lf 193520556703776) (lf 972891880533131312) (lf 193520556703776) (lf 193520556703776)) (lf 3457387))) (node (node (node (lf 1122313) (lf 128650914381831) (lf 1122313) (lf 1122313)) (node (lf 12148121765) (lf 7822257256844736544822) (lf 12148121765) (lf 12148121765)) (node (lf 118211393151171) (lf 828744804740546580) (lf 118211393151171) (lf 118211393151171)) (lf 1071985919098699946)) (node (node (lf 1204243) (lf 6862963500321660567580) (lf 1204243) (lf 1204243)) (node (lf 129205167055019) (lf 126456320278586) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972619) (lf 8560181045397803286550) (lf 14966972619) (lf 14966972619)) (lf 3178761)) (node (node (lf 7896026202252887867526) (lf 7896026213243641315372) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12148170915) (lf 8634103167064992415834) (lf 12148170915) (lf 12148170915)) (node (lf 135804653068439) (lf 828759099599880230) (lf 135804653068439) (lf 135804653068439)) (lf 3342663)) (node (node (lf 87971467526284) (lf 6863008549512073887796) (lf 87971467526284) (lf 87971467526284)) (node (lf 483373) (lf 7674566185375712411656) (lf 483373) (lf 483373)) (node (lf 8634112179769926238370) (lf 1044943977549987910) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473785))) (node (node (node (lf 81000834017446539126980612) (lf 7822194189957278826520) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10847144907794593103878) (lf 8634040096878999814198) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829174317131) (lf 7305658332095684329492) (lf 58829174317131) (lf 58829174317131)) (lf 1076488969238724782)) (node (node (lf 1220629) (lf 810733702887145500) (lf 1220629) (lf 1220629)) (node (lf 97318390292645) (lf 128656551526476) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027440272) (lf 999900282681540634) (lf 14027440272) (lf 14027440272)) (lf 3195157)) (node (node (lf 119307817394327) (lf 102266124582956) (lf 119307817394327) (lf 119307817394327)) (node (lf 1499191) (lf 8456700000) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 972891879862042662) (lf 50033349713947) (lf 50033349713947)) (lf 3391829)) (node (node (lf 12819095707) (lf 102266661453876) (lf 12819095707) (lf 12819095707)) (node (lf 12819292335) (lf 936849886690279432) (lf 12819292335) (lf 12819292335)) (node (lf 61029808136231) (lf 7453376422963449479230) (lf 61029808136231) (lf 61029808136231)) (lf 126452897726475))))) (node (node (node (node (node (lf 286725) (lf 83571944194072) (lf 286725) (lf 286725)) (node (lf 8191210140627843104918) (lf 112162266251316) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819308721) (lf 972881982243979272) (lf 12819308721) (lf 12819308721)) (node (lf 128108608643271) (lf 8781587032269226901566) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 95118293049477) (lf 774702706844860440) (lf 95118293049477) (lf 95118293049477)) (node (lf 15503515811) (lf 119858981978166) (lf 15503515811) (lf 15503515811)) (node (lf 99740291233317385855918090) (lf 891813891221798932) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 679987)) (node (node (lf 83417800140907063963435012) (lf 100066027552796) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 96768634470564) (lf 963886874932985940) (lf 96768634470564) (lf 96768634470564)) (node (lf 5704933443) (lf 8560181047596826542106) (lf 5704933443) (lf 5704933443)) (lf 3227927)) (node (node (lf 119307280490633) (lf 8633995055385167888428) (lf 119307280490633) (lf 119307280490633)) (node (lf 11437512784544503578662) (lf 15301804132) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066955) (lf 1044953871946678310) (lf 122610245066955) (lf 122610245066955)) (lf 3408215))) (node (node (node (lf 873787397950718084) (lf 981883680853491723) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 725166411895472272) (lf 963869284357554228) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1630403) (lf 7305586270103599759372) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266394278) (lf 8560289163674697580624) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695879) (lf 112160387203096) (lf 1695879) (lf 1695879)) (node (lf 12416589989) (lf 8486421110491804434490) (lf 12416589989) (lf 12416589989)) (node (lf 44535388921869) (lf 1071975468502990868) (lf 44535388921869) (lf 44535388921869)) (lf 8523800631)) (node (node (lf 117110136348821) (lf 116558702215196) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 126458065109076) (lf 11879702695) (lf 11879702695)) (node (lf 22817710162) (lf 7674737335355692335136) (lf 22817710162) (lf 22817710162)) (lf 3211559)) (node (node (lf 102815008792731) (lf 8634040091381441675308) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361651925142) (lf 6051198663690790535176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245099727) (lf 891813893100847152) (lf 122610245099727) (lf 122610245099727)) (lf 3514795))) (node (node (node (lf 1220741) (lf 14630838362) (lf 1220741) (lf 1220741)) (node (lf 8338730055520019054755) (lf 1026919679140855860) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 116561924341892) (lf 118759604977676) (lf 116561924341892) (lf 116561924341892)) (lf 58830516477995)) (node (node (lf 9731940489) (lf 125354526933016) (lf 9731940489) (lf 9731940489)) (node (lf 58826892337187) (lf 8412697184591615311930) (lf 58826892337187) (lf 58826892337187)) (node (lf 5302214727) (lf 7674638250666331865110) (lf 5302214727) (lf 5302214727)) (lf 3195139)) (node (node (lf 87421443301523) (lf 7527082324569524437036) (lf 87421443301523) (lf 87421443301523)) (node (lf 1450157) (lf 128657222615126) (lf 1450157) (lf 1450157)) (node (lf 119311441748167) (lf 999900283352629284) (lf 119311441748167) (lf 119311441748167)) (lf 3162431)) (node (node (lf 18143888236557) (lf 8634103141776224976940) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576050203) (lf 972859992011096072) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181459523) (lf 1071975470382039088) (lf 7181459523) (lf 7181459523)) (lf 3482023))) (node (node (node (lf 10268778629) (lf 1032203) (lf 10268778629) (lf 10268778629)) (node (lf 15369281669) (lf 837769594705231926) (lf 15369281669) (lf 15369281669)) (node (lf 1035945575395639430) (lf 8559964871516177481748) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 69826438324271)) (node (node (lf 5570224147) (lf 94568469331996) (lf 5570224147) (lf 5570224147)) (node (lf 1053944578930204834) (lf 12483280954) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8781650092566125297862) (lf 8781587010278994346006) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3326217)) (node (node (lf 13745439023113) (lf 100067101294636) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550824099) (lf 14630715482) (lf 12550824099) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 936849888703545382) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162443)) (node (node (lf 2080595991) (lf 8486322028001467220020) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 828753600028393480) (lf 1564735) (lf 1564735)) (node (lf 195720049893412) (lf 1044946176573243466) (lf 195720049893412) (lf 195720049893412)) (lf 3416479)))) (node (node (node (node (lf 548883) (lf 83571944390680) (lf 548883) (lf 548883)) (node (lf 53328528744465) (lf 954862083492184116) (lf 53328528744465) (lf 53328528744465)) (node (lf 1564849) (lf 8560199052099731406856) (lf 1564849) (lf 1564849)) (node (lf 131407277777063) (lf 972891882009526342) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 774704907479523460) (lf 8486313005409049673752) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 127005875298467) (lf 12214599734) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410282221763) (lf 7305766418486741418004) (lf 120410282221763) (lf 120410282221763)) (lf 2023603)) (node (node (lf 117108257235091) (lf 837755299040804892) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 8412697198885266473044) (lf 1433647) (lf 1433647)) (node (lf 6107586579) (lf 828753601639006240) (lf 6107586579) (lf 6107586579)) (lf 3490073)) (node (node (lf 6789122479188201341064) (lf 7896161321232462676012) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015777091751) (lf 15436071014) (lf 105015777091751) (lf 105015777091751)) (node (lf 122060489244826) (lf 891813892698193962) (lf 122060489244826) (lf 122060489244826)) (lf 3391835))) (node (node (node (lf 2483101701) (lf 98965107179572) (lf 2483101701) (lf 2483101701)) (node (lf 3422855203) (lf 8634058110177997701172) (lf 3422855203) (lf 3422855203)) (node (lf 13624729795) (lf 828752500785184780) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 1071978771601277022) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 927837191354318982) (lf 8043744270026546003992) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15637880997) (lf 7896161328929044070458) (lf 15637880997) (lf 15637880997)) (node (lf 182524098199564) (lf 7305631311597431685142) (lf 182524098199564) (lf 182524098199564)) (lf 16577781975)) (node (node (lf 7822230220957885309074) (lf 119857237147676) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16040452267) (lf 14228111444) (lf 16040452267) (lf 16040452267)) (node (lf 14295916693) (lf 972891879459389472) (lf 14295916693) (lf 14295916693)) (lf 3162411)) (node (node (lf 120409073885339) (lf 981879283209945132) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416639157) (lf 7305577260705321746440) (lf 12416639157) (lf 12416639157)) (node (lf 122610177982622) (lf 1044936280431722544) (lf 122610177982622) (lf 122610177982622)) (lf 3457381))) (node (node (node (lf 188423) (lf 9060679776) (lf 188423) (lf 188423)) (node (lf 10773348923200854310916) (lf 128654940913716) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630279) (lf 7674737324360576057356) (lf 1630279) (lf 1630279)) (lf 131407411962027)) (node (node (lf 10805715081) (lf 1035911485635477528) (lf 10805715081) (lf 10805715081)) (node (lf 102816082665643) (lf 1026922976333529146) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731143) (lf 999900282413105174) (lf 7449731143) (lf 7449731143)) (lf 3285391)) (node (node (lf 118208171548823) (lf 8486313016404165951532) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466419) (lf 117656200872022) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 972886382169604132) (lf 122610110881943) (lf 122610110881943)) (lf 3326271)) (node (node (lf 88521223397525) (lf 126455380754476) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911211163) (lf 8559982879317617229832) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789635) (lf 999903583229689918) (lf 15369789635) (lf 15369789635)) (lf 3473779))) (node (node (node (lf 221195) (lf 6862891440528599253016) (lf 221195) (lf 221195)) (node (lf 125906229436549) (lf 8412670160794827784246) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436399625) (lf 7305631310497920057364) (lf 5436399625) (lf 5436399625)) (lf 131407411994831)) (node (node (lf 14161191059) (lf 6862999529118679597084) (lf 14161191059) (lf 14161191059)) (node (lf 3288703019) (lf 963882478899740748) (lf 3288703019) (lf 3288703019)) (node (lf 6510223437) (lf 828752501724708890) (lf 6510223437) (lf 6510223437)) (lf 3260685)) (node (node (lf 1261025489527685128) (lf 7822257251347178405932) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 3557072917) (lf 125352782102624) (lf 3557072917) (lf 3557072917)) (node (lf 14564376788) (lf 1071957877524906022) (lf 14564376788) (lf 14564376788)) (lf 3391821)) (node (node (lf 6375596055) (lf 7822257255745224917044) (lf 6375596055) (lf 6375596055)) (node (lf 11732412989545260630046) (lf 7305676339897124077576) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 127558718603428) (lf 1071971072872398928) (lf 127558718603428) (lf 127558718603428)) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 10469212171) (lf 1335429) (lf 1335429)) (node (lf 10625756950164750401552) (lf 954862085102796852) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1515681) (lf 999917873659625480) (lf 1515681) (lf 1515681)) (node (lf 131407143526599) (lf 1071975471858434118) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 918828892453707908) (lf 7822239225953552613400) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11208532105) (lf 126456051843126) (lf 11208532105) (lf 11208532105)) (node (lf 129206509461699) (lf 972886381095862292) (lf 129206509461699) (lf 129206509461699)) (lf 135255098540210)) (node (node (lf 86321931657349) (lf 837755300651417628) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449485359) (lf 1026937269984690260) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 7305703374689027883040) (lf 14295916691) (lf 14295916691)) (lf 3293467)) (node (node (lf 7969822190145161576584) (lf 8486457131592242069548) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015642841239) (lf 128651317149802) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690034775) (lf 1044936280029069354) (lf 53332690034775) (lf 53332690034775)) (lf 3211615))) (node (node (node (lf 9463472261) (lf 12214919222) (lf 9463472261) (lf 9463472261)) (node (lf 11476967587) (lf 1026919677798645812) (lf 11476967587) (lf 11476967587)) (node (lf 14295867587) (lf 7453232280287582666764) (lf 14295867587) (lf 14295867587)) (lf 8121032807)) (node (node (lf 3288473613) (lf 8486484142194890063896) (lf 3288473613) (lf 3288473613)) (node (lf 15637880969) (lf 116560715481146) (lf 15637880969) (lf 15637880969)) (node (lf 13758980237) (lf 828752501456273430) (lf 13758980237) (lf 13758980237)) (lf 206716307161192)) (node (node (lf 1237015) (lf 125354795368476) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 981902374564741206) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232641470487) (lf 1071975469308297248) (lf 52232641470487) (lf 52232641470487)) (lf 3211569)) (node (node (lf 120409073868947) (lf 119858310889516) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639129) (lf 8781316786604770230280) (lf 12416639129) (lf 12416639129)) (node (lf 193520556818512) (lf 972886382974910512) (lf 193520556818512) (lf 193520556818512)) (lf 3457383))) (node (node (node (lf 1237127) (lf 125353386246244) (lf 1237127) (lf 1237127)) (node (lf 15369281699) (lf 12080627764) (lf 15369281699) (lf 15369281699)) (node (lf 6912860231) (lf 972891878117212172) (lf 6912860231) (lf 6912860231)) (lf 130857656139946)) (node (node (lf 14027071633) (lf 10201579544) (lf 14027071633) (lf 14027071633)) (node (lf 129205167038635) (lf 102263037886522) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966989007) (lf 7674737329858134196246) (lf 14966989007) (lf 14966989007)) (lf 3514795)) (node (node (lf 118209782210711) (lf 6863008545114027376684) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691405347) (lf 119854821277786) (lf 3691405347) (lf 3691405347)) (node (lf 118211661586583) (lf 8560226089090658467876) (lf 118211661586583) (lf 118211661586583)) (lf 3211591)) (node (node (lf 87971467575444) (lf 11543707692) (lf 87971467575444) (lf 87971467575444)) (node (lf 104466155389082) (lf 828750301493461000) (lf 104466155389082) (lf 104466155389082)) (node (lf 15504007331) (lf 936857586492899398) (lf 15504007331) (lf 15504007331)) (lf 3408249))) (node (node (node (lf 42334217707533) (lf 6641602569237720039448) (lf 42334217707533) (lf 42334217707533)) (node (lf 56628540137507) (lf 954863185017077814) (lf 56628540137507) (lf 56628540137507)) (node (lf 180326886850568) (lf 7305649324896429572116) (lf 180326886850568) (lf 180326886850568)) (lf 1076488969238724782)) (node (node (lf 12013756563) (lf 8412526031313100505116) (lf 12013756563) (lf 12013756563)) (node (lf 3288703013) (lf 1026932873280389196) (lf 3288703013) (lf 3288703013)) (node (lf 114912791199888) (lf 891813891624452122) (lf 114912791199888) (lf 114912791199888)) (lf 3260687)) (node (node (lf 101715094462613) (lf 8412553061706957799468) (lf 101715094462613) (lf 101715094462613)) (node (lf 101167217918100) (lf 128650914381920) (lf 101167217918100) (lf 101167217918100)) (node (lf 14564360344) (lf 972886382303821862) (lf 14564360344) (lf 14564360344)) (lf 3244369)) (node (node (lf 12819112095) (lf 8412553066105004310580) (lf 12819112095) (lf 12819112095)) (node (lf 12819325111) (lf 855785093397463048) (lf 12819325111) (lf 12819325111)) (node (lf 57731273252903) (lf 1044957171689521246) (lf 57731273252903) (lf 57731273252903)) (lf 112159246352395)))) (node (node (node (node (lf 1597575) (lf 11543085063) (lf 1597575) (lf 1597575)) (node (lf 88521223381137) (lf 8412679166894570913844) (lf 88521223381137) (lf 88521223381137)) (node (lf 5570617411) (lf 8781695088973470040072) (lf 5570617411) (lf 5570617411)) (node (lf 135805726941351) (lf 8560226109981379395658) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433745) (lf 8412553050711841521688) (lf 1433745) (lf 1433745)) (node (lf 15637815463) (lf 12214845494) (lf 15637815463) (lf 15637815463)) (node (lf 1053955576194228418) (lf 972891878654083092) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 8121147479)) (node (node (lf 117108257235077) (lf 112160655638556) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228243495) (lf 8486529211176512684116) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 118759605141536) (lf 14698569923) (lf 14698569923)) (lf 3277089)) (node (node (lf 85231410240267290920763402) (lf 954857687458938924) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135802505322647) (lf 7305541231908302716936) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701855) (lf 8781541985277836836906) (lf 69825498701855) (lf 69825498701855)) (lf 3375457))) (node (node (node (lf 10000375941) (lf 1053958868151468039) (lf 10000375941) (lf 10000375941)) (node (lf 12013854883) (lf 98964503003188) (lf 12013854883) (lf 12013854883)) (node (lf 14295867525) (lf 7305703363693911605260) (lf 14295867525) (lf 14295867525)) (lf 1925227)) (node (node (lf 5435957257) (lf 1035911484024815640) (lf 5435957257) (lf 5435957257)) (node (lf 1044936279761125512) (lf 8634040099078023069754) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5436465227) (lf 7305658333195195957270) (lf 5436465227) (lf 5436465227)) (lf 69826438225983)) (node (node (lf 84022336846697872777953286) (lf 10469965852) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1369121227842879504) (lf 125358687682646) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12618104422856248672326) (lf 972874287541518372) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3359031)) (node (node (lf 981886983818403986) (lf 1035922479141093420) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12416622745) (lf 6493929528659879837704) (lf 12416622745) (lf 12416622745)) (node (lf 1859683) (lf 8560226095687728234544) (lf 1859683) (lf 1859683)) (lf 3506539))) (node (node (node (lf 1677795333) (lf 128650914381835) (lf 1677795333) (lf 1677795333)) (node (lf 11611185285) (lf 837769592691966006) (lf 11611185285) (lf 11611185285)) (node (lf 127007486173379) (lf 7305586274501646270484) (lf 127007486173379) (lf 127007486173379)) (lf 1957999)) (node (node (lf 1543675923) (lf 7822194192156302082076) (lf 1543675923) (lf 1543675923)) (node (lf 129205167022243) (lf 1035930177333149754) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714443) (lf 7674755344256643710998) (lf 16040714443) (lf 16040714443)) (lf 3211529)) (node (node (lf 7896026205551489900678) (lf 8043600165833586163756) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12148170899) (lf 125358956118106) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 7305703377987562766374) (lf 135804116066455) (lf 135804116066455)) (lf 3375433)) (node (node (lf 2214846491) (lf 7822239241346715402292) (lf 2214846491) (lf 2214846491)) (node (lf 483357) (lf 972865489569316872) (lf 483357) (lf 483357)) (node (lf 1876069) (lf 1071965575314260038) (lf 1876069) (lf 1876069)) (lf 3506553))) (node (node (node (lf 81000834017453136196747268) (lf 774702705234247704) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 10847144912193109417990) (lf 117659958689846) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979623499) (lf 7674593213570546450452) (lf 58829979623499) (lf 58829979623499)) (lf 974947)) (node (node (lf 29139004497941) (lf 810733703289798684) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390292621) (lf 1053954471447314508) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027423888) (lf 1044936278955327514) (lf 14027423888) (lf 14027423888)) (lf 3227925)) (node (node (lf 119307280507017) (lf 837764096744439852) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638307680279) (lf 126459138850916) (lf 34638307680279) (lf 34638307680279)) (node (lf 1558297154224275530) (lf 8191291208715307974694) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3424597)) (node (node (lf 14966579355) (lf 837768494790950964) (lf 14966579355) (lf 14966579355)) (node (lf 12819292319) (lf 118759604944904) (lf 12819292319) (lf 12819292319)) (node (lf 65427854647335) (lf 7674737351848366751806) (lf 65427854647335) (lf 65427854647335)) (lf 1105931))))) (node (node (node (node (node (lf 548871) (lf 1026904286984699928) (lf 548871) (lf 548871)) (node (lf 1318945) (lf 918833288083767348) (lf 1318945) (lf 1318945)) (node (lf 12819308705) (lf 7674737322161552801800) (lf 12819308705) (lf 12819308705)) (node (lf 128108608643239) (lf 999917877283504190) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 112710479093893) (lf 774702707247513624) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282355879) (lf 981884782378696758) (lf 12282355879) (lf 12282355879)) (node (lf 99740291233317385788735498) (lf 936849887495585812) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1666396739890462770)) (node (node (lf 83418980732527781374738436) (lf 819740902544556060) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 96768634470540) (lf 117661971955796) (lf 96768634470540) (lf 96768634470540)) (node (lf 5704933395) (lf 8781587012478017601562) (lf 5704933395) (lf 5704933395)) (lf 3277079)) (node (node (lf 119309428007061) (lf 112161729380396) (lf 119309428007061) (lf 119309428007061)) (node (lf 11437512784544503578646) (lf 15301853284) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245001371) (lf 1071975469710950438) (lf 122610245001371) (lf 122610245001371)) (lf 3424599))) (node (node (node (lf 1089541) (lf 12080021511) (lf 1089541) (lf 1089541)) (node (lf 1335331) (lf 963869284760207412) (lf 1335331) (lf 1335331)) (node (lf 1663171) (lf 7674521151578461880332) (lf 1663171) (lf 1663171)) (node (lf 8781695141208057757862) (lf 8781650092559614853200) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1433759) (lf 8412670144302153367576) (lf 1433759) (lf 1433759)) (node (lf 11879620745) (lf 8633995063081749282874) (lf 11879620745) (lf 11879620745)) (node (lf 182524299550794) (lf 828747003898052630) (lf 182524299550794) (lf 182524299550794)) (lf 7986798679)) (node (node (lf 117110136283269) (lf 954848890963263516) (lf 117110136283269) (lf 117110136283269)) (node (lf 16040468655) (lf 128657088397396) (lf 16040468655) (lf 16040468655)) (node (lf 186922681647124) (lf 972886381901168672) (lf 186922681647124) (lf 186922681647124)) (lf 3227943)) (node (node (lf 120407194837147) (lf 117659287601196) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076626847213796245654) (lf 6124985639985762959368) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245099679) (lf 936849889374634032) (lf 122610245099679) (lf 122610245099679)) (lf 3375461))) (node (node (node (lf 1351813) (lf 126452897726560) (lf 1351813) (lf 1351813)) (node (lf 1351717) (lf 1026919679543509044) (lf 1351717) (lf 1351717)) (node (lf 125358017364100) (lf 999900281742016524) (lf 125358017364100) (lf 125358017364100)) (lf 1630363545429098570)) (node (node (lf 10805715085) (lf 1026904285978066968) (lf 10805715085) (lf 10805715085)) (node (lf 90067113590792198824411146) (lf 119859250413626) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 891813891356016662) (lf 6375989323) (lf 6375989323)) (lf 3219847)) (node (node (lf 100615582834835) (lf 7822230229749414133804) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879686289) (lf 1053959968602800214) (lf 11879686289) (lf 11879686289)) (node (lf 119311441748119) (lf 1044936279626416164) (lf 119311441748119) (lf 119311441748119)) (lf 3244351)) (node (node (lf 15944730714125) (lf 125355869110316) (lf 15944730714125) (lf 15944730714125)) (node (lf 11584834533905444192282) (lf 8559964864919107715080) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7181459491) (lf 891817192172601406) (lf 7181459491) (lf 7181459491)) (lf 3359091))) (node (node (node (lf 10268844169) (lf 6346382606463792283672) (lf 10268844169) (lf 10268844169)) (node (lf 99517413499013) (lf 7896125297933001785398) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575865442438) (lf 7305604288900155785236) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 13503516619794991923246)) (node (node (lf 10134659219) (lf 774704905868115996) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064422562) (lf 116561923440716) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1712209) (lf 999917874599149590) (lf 1712209) (lf 1712209)) (lf 3178765)) (node (node (lf 18143619768329) (lf 819749698234925100) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550824083) (lf 14630764634) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061472918) (lf 118759605190694) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195211)) (node (node (lf 4228112411) (lf 100067638165556) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705591) (lf 7305658325498614562824) (lf 69823216705591) (lf 69823216705591)) (node (lf 15638241507) (lf 118761215950928) (lf 15638241507) (lf 15638241507)) (lf 3359103)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83571944439832) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625473221738958618640) (lf 8412670159695316156468) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1564833) (lf 972891877848776712) (lf 1564833) (lf 1564833)) (node (lf 135805324288199) (lf 8560226107782356140102) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 918820095555379332) (lf 98966247473176) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8486322024707295297670) (lf 100063611977782) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206375243971) (lf 7674701299961603538964) (lf 129206375243971) (lf 129206375243971)) (lf 1859795)) (node (node (lf 99516339626131) (lf 8412553052910864777244) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719403) (lf 8634058127770183745620) (lf 3288719403) (lf 3288719403)) (node (lf 14430150867) (lf 7305658338692754096160) (lf 14430150867) (lf 14430150867)) (lf 3195163)) (node (node (lf 7969714099905612644488) (lf 8043735273822407524396) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015777091735) (lf 126452293894246) (lf 105015777091735) (lf 105015777091735)) (node (lf 122060489179290) (lf 936849888971980842) (lf 122060489179290) (lf 122060489179290)) (lf 3440987))) (node (node (node (lf 1409392645) (lf 837769595309211702) (lf 1409392645) (lf 1409392645)) (node (lf 6644080675) (lf 119858847760436) (lf 6644080675) (lf 6644080675)) (node (lf 14161600707) (lf 972867688861040652) (lf 14161600707) (lf 14161600707)) (lf 1908841)) (node (node (lf 1187857) (lf 963853889584152600) (lf 1187857) (lf 1187857)) (node (lf 15637717129) (lf 954865382027067450) (lf 15637717129) (lf 15637717129)) (node (lf 182524299550732) (lf 7674566193072293806102) (lf 182524299550732) (lf 182524299550732)) (lf 16577781943)) (node (node (lf 7822230218758660702340) (lf 1026906483659112476) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226791) (lf 981902372954128470) (lf 12819226791) (lf 12819226791)) (node (lf 14564368533) (lf 8560226086891635212320) (lf 14564368533) (lf 14564368533)) (lf 3195179)) (node (node (lf 102815008776339) (lf 8412697176895033917484) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416639157) (lf 7674512142180183867400) (lf 12416639157) (lf 12416639157)) (node (lf 122610177917086) (lf 1071957878195994672) (lf 122610177917086) (lf 122610177917086)) (lf 3506533))) (node (node (node (lf 319495) (lf 9060728928) (lf 319495) (lf 319495)) (node (lf 10773348927598900822020) (lf 1053941276905127988) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5839052867) (lf 972886380558991372) (lf 5839052867) (lf 5839052867)) (lf 131407411765419)) (node (node (lf 11879456905) (lf 128653061865496) (lf 11879456905) (lf 11879456905)) (node (lf 129204361732267) (lf 1053944574500405306) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449862223) (lf 1044936278686892054) (lf 7449862223) (lf 7449862223)) (lf 3293443)) (node (node (lf 118209782161559) (lf 98967589650476) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691421747) (lf 1026940568519573594) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415303) (lf 8191246171619522560036) (lf 135804250415303) (lf 135804250415303)) (lf 3350935)) (node (node (lf 88521223397517) (lf 128654404042796) (lf 88521223397517) (lf 88521223397517)) (node (lf 102816351084699) (lf 6051252706886319079432) (lf 102816351084699) (lf 102816351084699)) (node (lf 15369789603) (lf 1044939579503476798) (lf 15369789603) (lf 15369789603)) (lf 3506547))) (node (node (node (lf 352267) (lf 8412417942723020161048) (lf 352267) (lf 352267)) (node (lf 8412526040113556504708) (lf 8634031089679745056822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047012361) (lf 7674566191972782178324) (lf 7047012361) (lf 7047012361)) (lf 131407411994799)) (node (node (lf 10403111059) (lf 7822230220953321111580) (lf 10403111059) (lf 10403111059)) (node (lf 26941055131661) (lf 119860458373196) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223377) (lf 828753601236353050) (lf 6510223377) (lf 6510223377)) (lf 3162383)) (node (node (lf 1261025489527668744) (lf 7896044227642150830124) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1387137825643986964) (lf 15435874400) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311374647448) (lf 7305766428382346068006) (lf 119311374647448) (lf 119311374647448)) (lf 3440973)) (node (node (lf 6375858207) (lf 7896044232040197341236) (lf 6375858207) (lf 6375858207)) (node (lf 11732696719070832476190) (lf 828759097586614280) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1892455) (lf 122060287705182) (lf 1892455) (lf 1892455)) (lf 3506559)))) (node (node (node (node (lf 1597573) (lf 918828891043889196) (lf 1597573) (lf 1597573)) (node (lf 88521357631641) (lf 954862085505450036) (lf 88521357631641) (lf 88521357631641)) (node (lf 1450145) (lf 1044953869933412360) (lf 1450145) (lf 1450145)) (node (lf 131407143526567) (lf 8560289158177139441734) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81605370723245044590002182) (lf 819738703118647320) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15637733541) (lf 1035927978309894198) (lf 15637733541) (lf 15637733541)) (node (lf 129207314800843) (lf 8191246162823429537812) (lf 129207314800843) (lf 129207314800843)) (lf 2023543)) (node (node (lf 99516339658901) (lf 837755301054070812) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 1053958868151566420) (lf 3154468903) (lf 3154468903)) (node (lf 14698602707) (lf 7674638256163890004000) (lf 14698602707) (lf 14698602707)) (lf 3178785)) (node (node (lf 7969822190145161560200) (lf 8634031084182186917932) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 100617327796375) (lf 1032312) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825498701915) (lf 7453376411968333201450) (lf 69825498701915) (lf 69825498701915)) (lf 3277151))) (node (node (node (lf 10000343173) (lf 12482723851) (lf 10000343173) (lf 10000343173)) (node (lf 12013838499) (lf 1053941275965521972) (lf 12013838499) (lf 12013838499)) (node (lf 15369609411) (lf 7305676342096147333132) (lf 15369609411) (lf 15369609411)) (lf 8121032805)) (node (node (lf 5435957261) (lf 119856968712216) (lf 5435957261) (lf 5435957261)) (node (lf 828759099600830600) (lf 8043744288718243676218) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027432077) (lf 7305649325995941199894) (lf 14027432077) (lf 14027432077)) (lf 206716307161192)) (node (node (lf 30238247673875) (lf 126454307012636) (lf 30238247673875) (lf 30238247673875)) (node (lf 1450033) (lf 1026938369496318038) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 828753601907441700) (lf 47834326425623) (lf 47834326425623)) (lf 3244337)) (node (node (lf 837756402579759250) (lf 981879284820557868) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416639129) (lf 5903633718300100444168) (lf 12416639129) (lf 12416639129)) (node (lf 193520556818464) (lf 8191246178216592326704) (lf 193520556818464) (lf 193520556818464)) (lf 3359083))) (node (node (node (lf 1368199) (lf 15436144742) (lf 1368199) (lf 1368199)) (node (lf 125905692565667) (lf 98964503199796) (lf 125905692565667) (lf 125905692565667)) (node (lf 6912925767) (lf 999917873928060940) (lf 6912925767) (lf 6912925767)) (lf 130857655943338)) (node (node (lf 14027202705) (lf 6641602571436743295004) (lf 14027202705) (lf 14027202705)) (node (lf 102816082649251) (lf 125356808634426) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040730831) (lf 972886381230080022) (lf 16040730831) (lf 16040730831)) (lf 3547567)) (node (node (lf 6715326495144419672198) (lf 7527091331768779194412) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282405043) (lf 119855223930970) (lf 12282405043) (lf 12282405043)) (node (lf 135804653068487) (lf 999917875538673700) (lf 135804653068487) (lf 135804653068487)) (lf 3227975)) (node (node (lf 87971467575436) (lf 11543756844) (lf 87971467575436) (lf 87971467575436)) (node (lf 102816283967642) (lf 7305631303900850290696) (lf 102816283967642) (lf 102816283967642)) (node (lf 15772442819) (lf 118760544862278) (lf 15772442819) (lf 15772442819)) (lf 3424633))) (node (node (node (lf 80999653353768227677749252) (lf 6715389545532692463640) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 56628540203047) (lf 8043744286519220420662) (lf 56628540203047) (lf 56628540203047)) (node (lf 180326886932488) (lf 7674584206371291693076) (lf 180326886932488) (lf 180326886932488)) (lf 131407344681134)) (node (node (lf 14161240211) (lf 8633886960198017777692) (lf 14161240211) (lf 14161240211)) (node (lf 26941055082509) (lf 1026932873683042380) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912791199888) (lf 936849887898239002) (lf 114912791199888) (lf 114912791199888)) (lf 3293455)) (node (node (lf 119307280507029) (lf 8486340038001930223660) (lf 119307280507029) (lf 119307280507029)) (node (lf 99517749035156) (lf 983136) (lf 99517749035156) (lf 99517749035156)) (node (lf 1794139) (lf 8191246172719034187814) (lf 1794139) (lf 1794139)) (lf 3342673)) (node (node (lf 14966595743) (lf 8486340042399976734772) (lf 14966595743) (lf 14966595743)) (node (lf 12819325103) (lf 891813890416492552) (lf 12819325103) (lf 12819325103)) (node (lf 56631493189671) (lf 1071978769453793374) (lf 56631493189671) (lf 56631493189671)) (lf 117656804573195)))) (node (node (node (node (lf 1335443) (lf 11543830572) (lf 1335443) (lf 1335443)) (node (lf 10805813401) (lf 8486466143189543338036) (lf 10805813401) (lf 10805813401)) (node (lf 6644359235) (lf 7305577262904345001996) (lf 6644359235) (lf 6644359235)) (node (lf 131407143297191) (lf 999917878491463760) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695889) (lf 8633913979596758794264) (lf 1695889) (lf 1695889)) (node (lf 12416508041) (lf 100064014827574) (lf 12416508041) (lf 12416508041)) (node (lf 1053962173263995074) (lf 8560226080294565445652) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 8121147447)) (node (node (lf 117110136316053) (lf 918820094346887196) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468967) (lf 8634103163766457532500) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 999900283084193824) (lf 14698569875) (lf 14698569875)) (lf 3195173)) (node (node (lf 85232590831888008332066826) (lf 8043744281021662281772) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135801968320663) (lf 972854494452875272) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825364451415) (lf 972891880130478122) (lf 69825364451415) (lf 69825364451415)) (lf 3408225))) (node (node (node (lf 11074117765) (lf 1053958868151468043) (lf 11074117765) (lf 11074117765)) (node (lf 15235080355) (lf 8486529193584326639668) (lf 15235080355) (lf 15235080355)) (node (lf 15369609349) (lf 972874285930905612) (lf 15369609349) (lf 15369609349)) (lf 61030076801099)) (node (node (lf 3288604689) (lf 10201333784) (lf 3288604689) (lf 3288604689)) (node (lf 1044936280432230536) (lf 963872582892437562) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5436465223) (lf 7674593214670058078230) (lf 5436465223) (lf 5436465223)) (lf 1720444884563640414)) (node (node (lf 84023517438318590189256710) (lf 10470015004) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 167129056133136) (lf 1026938371241181270) (lf 167129056133136) (lf 167129056133136)) (node (lf 12618104422856248672278) (lf 891813892295540772) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3408183)) (node (node (lf 981886983952621714) (lf 11543511084) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515673) (lf 828744803935240200) (lf 1515673) (lf 1515673)) (node (lf 6913040483) (lf 8781587024572645507120) (lf 6913040483) (lf 6913040483)) (lf 3285391))) (node (node (node (lf 1677860873) (lf 1106040) (lf 1677860873) (lf 1677860873)) (node (lf 15369347237) (lf 8412553067204515938358) (lf 15369347237) (lf 15369347237)) (node (lf 127008023044291) (lf 7674521155976508391444) (lf 127008023044291) (lf 127008023044291)) (lf 69826438324327)) (node (node (lf 1812111379) (lf 7895981168451274506268) (lf 1812111379) (lf 1812111379)) (node (lf 837765199746654370) (lf 128655343566906) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14966972615) (lf 972891878788300822) (lf 14966972615) (lf 14966972615)) (lf 3227913)) (node (node (lf 7896026205551422750854) (lf 819749696624312364) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550856883) (lf 1026940570264436826) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571270) (lf 855785095410728998) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3408201)) (node (node (lf 2214846487) (lf 7896026217641687826484) (lf 2214846487) (lf 2214846487)) (node (lf 434221) (lf 8560009900915381501960) (lf 434221) (lf 434221)) (node (lf 195720049893474) (lf 936859785516154954) (lf 195720049893474) (lf 195720049893474)) (lf 3539321))) (node (node (node (lf 95118293082253) (lf 8412490000317058220056) (lf 95118293082253) (lf 95118293082253)) (node (lf 88859811120685952352403462) (lf 963870383869182006) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829174300739) (lf 7674611227969055965204) (lf 58829174300739) (lf 58829174300739)) (lf 974931)) (node (node (lf 46731190542357) (lf 6863008536317934354460) (lf 46731190542357) (lf 46731190542357)) (node (lf 95119232770189) (lf 13691191372) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 7453376403172240179226) (lf 1728595) (lf 1728595)) (lf 3277077)) (node (node (lf 88520954912905) (lf 837764097147093036) (lf 88520954912905) (lf 88520954912905)) (node (lf 30239992635415) (lf 128658162139236) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154224275482) (lf 8560226090190170095654) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3473749)) (node (node (lf 12819095703) (lf 837768495193604148) (lf 12819095703) (lf 12819095703)) (node (lf 105015911309487) (lf 1044936277747367944) (lf 105015911309487) (lf 105015911309487)) (node (lf 108203214782563847118798886) (lf 972886383914434622) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 774702707851493400))))) (node (node (node (node (node (lf 155659) (lf 1035911486239457304) (lf 155659) (lf 155659)) (node (lf 53328528793625) (lf 918833288486420532) (lf 53328528793625) (lf 53328528793625)) (node (lf 1564857) (lf 972886380290555912) (lf 1564857) (lf 1564857)) (node (lf 135805726957799) (lf 1071975471321563198) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 112711552835717) (lf 6715425574329711493144) (lf 112711552835717) (lf 112711552835717)) (node (lf 15503581351) (lf 981884782781349942) (lf 15503581351) (lf 15503581351)) (node (lf 120410416455883) (lf 118759605043220) (lf 120410416455883) (lf 120410416455883)) (lf 2023651)) (node (node (lf 86321931657363) (lf 7822257242551085383708) (lf 86321931657363) (lf 86321931657363)) (node (lf 95119165653132) (lf 963886876946251860) (lf 95119165653132) (lf 95119165653132)) (node (lf 6107619411) (lf 828752502127362080) (lf 6107619411) (lf 6107619411)) (lf 3293463)) (node (node (lf 119307817394313) (lf 918828890037256236) (lf 119307817394313) (lf 119307817394313)) (node (lf 101717107957927) (lf 128658296356966) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 7305703380186586021930) (lf 120410684874907) (lf 120410684874907)) (lf 3490135))) (node (node (node (lf 872488965) (lf 12080701492) (lf 872488965) (lf 872488965)) (node (lf 2617548835) (lf 981883681256456244) (lf 2617548835) (lf 2617548835)) (node (lf 1728707) (lf 7305604284502109274124) (lf 1728707) (lf 1728707)) (node (lf 9076843046387410583718) (lf 8781695128555888640080) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695903) (lf 116558433779736) (lf 1695903) (lf 1695903)) (node (lf 15637815461) (lf 112162668904506) (lf 15637815461) (lf 15637815461)) (node (lf 1495239061920104460) (lf 7305604289999667413014) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 7986798647)) (node (node (lf 6641530511650192507012) (lf 8412679153700431380508) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11745452199) (lf 1053958869091172436) (lf 11745452199) (lf 11745452199)) (node (lf 22817710100) (lf 8191246169420499304480) (lf 22817710100) (lf 22817710100)) (lf 3260711)) (node (node (lf 102814874558611) (lf 963864886311043116) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653869361651826838) (lf 6493920521460625080328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610177982670) (lf 118759605272624) (lf 122610177982670) (lf 122610177982670)) (lf 3391845))) (node (node (node (lf 1105927) (lf 1106016) (lf 1105927) (lf 1105927)) (node (lf 55528894341157) (lf 126455917625396) (lf 55528894341157) (lf 55528894341157)) (node (lf 125358554235012) (lf 1044936278015803404) (lf 125358554235012) (lf 125358554235012)) (lf 1630363545429098538)) (node (node (lf 11879456909) (lf 1026904286380720152) (lf 11879456909) (lf 11879456909)) (node (lf 90068884478223274941366282) (lf 981886981401952314) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 936849887629803542) (lf 7449731147) (lf 7449731147)) (lf 3227907)) (node (node (lf 118207768879251) (lf 8043591158634331406380) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879686289) (lf 14362280022) (lf 11879686289) (lf 11879686289)) (node (lf 122610110881991) (lf 1071957877390688292) (lf 122610110881991) (lf 122610110881991)) (lf 3277119)) (node (node (lf 18143888187405) (lf 1026915281094344748) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276715) (lf 828747002958528520) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504023779) (lf 936853188446388286) (lf 15504023779) (lf 15504023779)) (lf 3391859))) (node (node (node (lf 684626317392527492) (lf 6641530511643681980440) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 125906229502117) (lf 8043699250522946633782) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 7674539170375017906196) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13503584176538449985582)) (node (node (lf 10403094675) (lf 774704906270769180) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 117661435084876) (lf 1417261) (lf 1417261)) (node (lf 5436465229) (lf 1071975468637208598) (lf 5436465229) (lf 5436465229)) (lf 3195149)) (node (node (lf 18143619751945) (lf 819749698637578284) (lf 18143619751945) (lf 18143619751945)) (node (lf 6863008549520194945170) (lf 15301640288) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798001593970114710) (lf 999900283486847014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260747)) (node (node (lf 6375596059) (lf 819754096684089396) (lf 6375596059) (lf 6375596059)) (node (lf 69823216672815) (lf 972868788104249352) (lf 69823216672815) (lf 69823216672815)) (node (lf 15369789605) (lf 999913478834339920) (lf 15369789605) (lf 15369789605)) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 10469212167) (lf 1106053) (lf 1106053)) (node (lf 87046200935750735069642768) (lf 8634031088580233429044) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12416589985) (lf 8560226073697495678984) (lf 12416589985) (lf 12416589985)) (node (lf 135805324288167) (lf 999917877820375110) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 918828891648401540) (lf 810731503863889944) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879637157) (lf 125356540198966) (lf 11879637157) (lf 11879637157)) (node (lf 129207314784459) (lf 7453376399873705295892) (lf 129207314784459) (lf 129207314784459)) (lf 1859763)) (node (node (lf 117108525670547) (lf 8633913981795782049820) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 119860995244116) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 7305676353091263610912) (lf 14698586323) (lf 14698586323)) (lf 3244315)) (node (node (lf 7969822190145161576596) (lf 954857685445673004) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101717107859607) (lf 15704457322) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410617757850) (lf 118759605223466) (lf 120410617757850) (lf 120410617757850)) (lf 3473755))) (node (node (node (lf 2483134469) (lf 963870384875814966) (lf 2483134469) (lf 2483134469)) (node (lf 2886000675) (lf 981883682867068980) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 828753600296828940) (lf 15235342531) (lf 15235342531)) (lf 66527500755045)) (node (node (lf 1140957193) (lf 963853891597418520) (lf 1140957193) (lf 1140957193)) (node (lf 15637881009) (lf 8412670162993851039802) (lf 15637881009) (lf 15637881009)) (node (lf 14027432139) (lf 972865490508840982) (lf 14027432139) (lf 14027432139)) (lf 16577650871)) (node (node (lf 7822230220957683957892) (lf 10469769244) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 8412697199984778100822) (lf 16040452263) (lf 16040452263)) (node (lf 118761551708308) (lf 999917875270238240) (lf 118761551708308) (lf 118761551708308)) (lf 3244331)) (node (node (lf 120407194820755) (lf 8486484153190006341676) (lf 120407194820755) (lf 120407194820755)) (node (lf 101717107974297) (lf 972858892499451912) (lf 101717107974297) (lf 101717107974297)) (node (lf 122609909481630) (lf 7305766433879904206896) (lf 122609909481630) (lf 122609909481630)) (lf 3359079))) (node (node (node (lf 581639) (lf 15301640199) (lf 581639) (lf 581639)) (node (lf 11611185315) (lf 1053941277307781172) (lf 11611185315) (lf 11611185315)) (node (lf 6912794691) (lf 8191246158425383026700) (lf 6912794691) (lf 6912794691)) (lf 129207851638955)) (node (node (lf 14026940553) (lf 1053925883742339096) (lf 14026940553) (lf 14026940553)) (node (lf 102815948431523) (lf 12483035194) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448523) (lf 7305766419586253045782) (lf 14027448523) (lf 14027448523)) (lf 3318163)) (node (node (lf 118208171532435) (lf 810742498980167724) (lf 118208171532435) (lf 118208171532435)) (node (lf 3557187619) (lf 1053962166686449754) (lf 3557187619) (lf 3557187619)) (node (lf 119311441649815) (lf 8560181053094384680996) (lf 119311441649815) (lf 119311441649815)) (lf 3457347)) (node (node (lf 86322065875085) (lf 1053936878858616876) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466155454634) (lf 6125039683181291503624) (lf 104466155454634) (lf 104466155454634)) (node (lf 15772475619) (lf 1071961177267748926) (lf 15772475619) (lf 15772475619)) (lf 3252619))) (node (node (node (lf 614411) (lf 85772107743256) (lf 614411) (lf 614411)) (node (lf 1368103) (lf 116560447045686) (lf 1368103) (lf 1368103)) (node (lf 7047094281) (lf 972865490374623252) (lf 7047094281) (lf 7047094281)) (lf 131407344877774)) (node (node (lf 12013723795) (lf 7896017197248293535772) (lf 12013723795) (lf 12013723795)) (node (lf 24741897609229) (lf 112158239883340) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502292496) (lf 7305658335394219212826) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3211535)) (node (node (lf 88520954929301) (lf 8043618180232095678508) (lf 88520954929301) (lf 88520954929301)) (node (lf 99517816152213) (lf 126451891093600) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311374647448) (lf 7453376409769309945894) (lf 119311374647448) (lf 119311374647448)) (lf 3457357)) (node (node (lf 10805829787) (lf 8043618184630142189620) (lf 10805829787) (lf 10805829787)) (node (lf 11732696719070564040734) (lf 7305703361494888349704) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 61029942616135) (lf 127557845844072) (lf 61029942616135) (lf 61029942616135)) (lf 83571943604235)))) (node (node (node (node (lf 1204359) (lf 94567060471852) (lf 1204359) (lf 1204359)) (node (lf 10805829789) (lf 8043744285419708792884) (lf 10805829789) (lf 10805829789)) (node (lf 104465954111648) (lf 1071975467697684488) (lf 104465954111648) (lf 104465954111648)) (node (lf 127008828350631) (lf 8781695123058330501190) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187975) (lf 7822257240352062128152) (lf 1187975) (lf 1187975)) (node (lf 12416589991) (lf 128655075131446) (lf 12416589991) (lf 12416589991)) (node (lf 129207314768067) (lf 8560181044298291658772) (lf 129207314768067) (lf 129207314768067)) (lf 8523817079)) (node (node (lf 117108525703317) (lf 7896125283639350624284) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 14227865684) (lf 4228243499) (lf 4228243499)) (node (lf 14430134467) (lf 891813892027105312) (lf 14430134467) (lf 14430134467)) (lf 3211553)) (node (node (lf 1269787) (lf 116559775957036) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 5903588682303826657288) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701911) (lf 7674737340853250474026) (lf 69825498701911) (lf 69825498701911)) (lf 3318163))) (node (node (node (lf 11074084997) (lf 13691314252) (lf 11074084997) (lf 11074084997)) (node (lf 15235063971) (lf 12080382004) (lf 15235063971) (lf 15235063971)) (node (lf 15369674947) (lf 972870987395973132) (lf 15369674947) (lf 15369674947)) (lf 15638257893)) (node (node (lf 2214731785) (lf 981868290106933272) (lf 2214731785) (lf 2214731785)) (node (lf 1044936280432230564) (lf 963872581281824826) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 114362968260748) (lf 7674584207470803320854) (lf 114362968260748) (lf 114362968260748)) (lf 25233924214)) (node (node (lf 30238650343447) (lf 128653330300956) (lf 30238650343447) (lf 30238650343447)) (node (lf 1369121227842879504) (lf 14362083414) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 52232641372183) (lf 7305658340891777351716) (lf 52232641372183) (lf 52232641372183)) (lf 3309873)) (node (node (lf 981871590655615122) (lf 981879285223211052) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515701) (lf 6051207670890045292552) (lf 1515701) (lf 1515701)) (node (lf 1585320401457250336) (lf 8560181059691454447664) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3391851))) (node (node (node (lf 1630343) (lf 15704342539) (lf 1630343) (lf 1630343)) (node (lf 125906229436579) (lf 7527109351664846848054) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768159698950) (lf 1044953870201847820) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 129207784521898)) (node (node (lf 7674638256168252833928) (lf 6715389547731715719196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 129204361715875) (lf 1026922978078392378) (lf 129204361715875) (lf 129204361715875)) (node (lf 13893198023) (lf 8191246163922941165590) (lf 13893198023) (lf 13893198023)) (lf 3383707)) (node (node (lf 7895918115861830975622) (lf 7822239236948668891180) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550840499) (lf 8486529214475047567450) (lf 12550840499) (lf 12550840499)) (node (lf 122609976533143) (lf 828755801064947750) (lf 122609976533143) (lf 122609976533143)) (lf 3260743)) (node (node (lf 86321998758028) (lf 94566456688684) (lf 86321998758028) (lf 86321998758028)) (node (lf 483381) (lf 7453205256490795139080) (lf 483381) (lf 483381)) (node (lf 15772442787) (lf 999907981276201030) (lf 15772442787) (lf 15772442787)) (lf 3449251))) (node (node (node (lf 81000833945388945089052676) (lf 6862963498122637312024) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10846928735012479320070) (lf 963870382258569270) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 828753600833699860) (lf 1663051) (lf 1663051)) (lf 131407076245678)) (node (node (lf 7748434236364146507923) (lf 98966515908636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288702989) (lf 126457528238156) (lf 3288702989) (lf 3288702989)) (node (lf 114912791199888) (lf 118759605092378) (lf 114912791199888) (lf 114912791199888)) (lf 3326223)) (node (node (lf 88520954929289) (lf 8633913990591875072044) (lf 88520954929289) (lf 88520954929289)) (node (lf 101167217803412) (lf 1032288) (lf 101167217803412) (lf 101167217803412)) (node (lf 52232909840411) (lf 8560181054193896308774) (lf 52232909840411) (lf 52232909840411)) (lf 3375445)) (node (node (lf 10671579287) (lf 8633913994989921583156) (lf 10671579287) (lf 10671579287)) (node (lf 12819325087) (lf 909828288926007304) (lf 12819325087) (lf 12819325087)) (node (lf 65428391780423) (lf 1071984267011932264) (lf 65428391780423) (lf 65428391780423)) (lf 9060483083)))) (node (node (node (node (lf 1597587) (lf 11543085067) (lf 1597587) (lf 1597587)) (node (lf 10805813393) (lf 8634040095779488186420) (lf 10805813393) (lf 10805813393)) (node (lf 6644392003) (lf 7674512144379207122956) (lf 6644392003) (lf 6644392003)) (node (lf 135805189808295) (lf 1044953874765250640) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302663) (lf 102264782405656) (lf 1302663) (lf 1302663)) (node (lf 15637880999) (lf 7896125300132025040954) (lf 15637880999) (lf 15637880999)) (node (lf 1053962173398212802) (lf 8781587009179482718228) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 8523800679)) (node (node (lf 99516339626117) (lf 8412670146501176623132) (lf 99516339626117) (lf 99516339626117)) (node (lf 7449600047) (lf 125358553464916) (lf 7449600047) (lf 7449600047)) (node (lf 8043744303020015894674) (lf 1044936279357980704) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3227941)) (node (node (lf 85232590957989897410068490) (lf 963864884700430380) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7010591510958326464662) (lf 5534689829625983565832) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364451407) (lf 8191291210914331230250) (lf 69825364451407) (lf 69825364451407)) (lf 3440993))) (node (node (node (lf 1155205) (lf 14228185172) (lf 1155205) (lf 1155205)) (node (lf 12013887651) (lf 8634103146174271488052) (lf 12013887651) (lf 12013887651)) (node (lf 15369674885) (lf 891813890684928012) (lf 15369674885) (lf 15369674885)) (lf 61030076801067)) (node (node (lf 5436088337) (lf 83571340214296) (lf 5436088337) (lf 5436088337)) (node (lf 1044936280432214152) (lf 963872583295090746) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 6376005711) (lf 7305676347593705472022) (lf 6376005711) (lf 6376005711)) (lf 1720444884563640382)) (node (node (lf 84023517546408279848181766) (lf 6715425585324827770924) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11879702701) (lf 126458199326806) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856248573974) (lf 936849888569327652) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3522871)) (node (node (lf 1286173) (lf 94566053838892) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 7305586267904576503816) (lf 1531963) (lf 1531963)) (node (lf 7181475939) (lf 999917876343980080) (lf 7181475939) (lf 7181475939)) (lf 3309935))) (node (node (node (lf 9739988966106397196292) (lf 983051) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148056197) (lf 8633913996089433210934) (lf 12148056197) (lf 12148056197)) (node (lf 963883583311200390) (lf 972859992816402452) (lf 963883583311200390) (lf 963883583311200390)) (lf 61030076833839)) (node (node (lf 1812127763) (lf 8412490002516081475612) (lf 1812127763) (lf 1812127763)) (node (lf 1053937981860438178) (lf 1053944575440011322) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 16040714439) (lf 8191291199919214952470) (lf 16040714439) (lf 16040714439)) (lf 3260681)) (node (node (lf 1253401) (lf 8412535047308448284716) (lf 1253401) (lf 1253401)) (node (lf 12282388643) (lf 126458467762266) (lf 12282388643) (lf 12282388643)) (node (lf 8191327264458147414166) (lf 891813892429758502) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3457353)) (node (node (lf 4228128799) (lf 8043600170231632674868) (lf 4228128799) (lf 4228128799)) (node (lf 434205) (lf 828752500516749320) (lf 434205) (lf 434205)) (node (lf 1603338648727339044) (lf 118760813297738) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3187075))) (node (node (node (lf 112710479126669) (lf 8633850929201975492632) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745419427) (lf 963870384271835190) (lf 11745419427) (lf 11745419427)) (node (lf 99739700883462732043010058) (lf 7305703368091958116372) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 811091)) (node (node (lf 46732801155093) (lf 7822239228152575868956) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318390243469) (lf 112158642733132) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 7674737332057157451802) (lf 5839167571) (lf 5839167571)) (lf 3162391)) (node (node (lf 101715631349909) (lf 7822338316140471222316) (lf 101715631349909) (lf 101715631349909)) (node (lf 34638307581975) (lf 1053967665184194660) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224209946) (lf 8781587019075087368230) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3490133)) (node (node (lf 14966579351) (lf 7822338320538517733428) (lf 14966579351) (lf 14966579351)) (node (lf 105015911309471) (lf 1071957875511640072) (lf 105015911309471) (lf 105015911309471)) (node (lf 108203214755541699262988326) (lf 8560181067388035842110) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 918817895927611416))))))
set_option maxRecDepth 524288 in
private def p29453 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cc605b80491e613dc61e181e5062e0faa7a6c04d1e993bee06f804b1df5394602b8e509edf033c72b4f6d81a63982146c0550519118602b846082ab014c0aa415b80a6056a0aec05302b90566029815882af014c0ab446380ae118a232c05708c9117e02b845e9ce710ac7394f6b80723992719c0551c653cc6798805e9de707c4029816f1de53da62ea80229e2b12d427a4f0581723c5277ac0bd066d1cb6782872c9da700cc0288ed2812b02542d88ef49ecf07d4111446780ae119a7b2c0d309f13cfe2d685af1dbf14542c747498f2e1d22392c31b009a079479f8edf0e4a1f3c3a2400383d2000a7b1c59713391ca603480b305ea00bc03a46cd801a1b343944f6181b6058409d4f5f803e00442234f5d81ce008a7adc14501ed395601c8e5484f3013413c406780a2019a04ac0c1097e0252379c6f301293d6606a84d101553d5e06a8f5589a602aa7a9cf0f00f13d461a080aa8dfb1ef437e4f4f876a0e823d8c7c70f613d3618a8ede8ea71d4c3b2c7e10ec93d2e06882229dff025477f813c954b0e5c2004aa3954a2aa432e8aa29e8f07940358f469e930dfc0014f4781be0dfc78c4f45804e01e2397c6dd0e5d3b9e77380948def1bdc04a43f18d760fc27a1c52d02ea15ca7a0c04902ca04f2376c6ed01293b8677082788f8f1f8c3e386849e7b012479e4f3f87860faa79ec02b00bd3cee0b280b7061e000a778c0491dd9000e0248f090f2e1ca413b800900063bc2784c0490dc21c1c78443ef8d760fba3a3c7bd0e8d3ce604a8ef59dea0842387c7030e1d1b1600680950d8a1b0a79bc05303fe152c0ab4f3383ca01ac7994f3584660c123acc74d0eb13cce1f5819b0e921e5c3894f0f9e1e0252377c6ef01291b2e1e180950d96066a798cf1b04193cbe36e86e89e5b141c2c9857c858b01b416247418fc61d0273ec0c705fe39f23bac21d03a51b4636887748d9b1e5c3664f2b8ace05e42ae4ecb8a023b2a369c6d30efd13ee27d85b49e531a5c35a4f2785fe07623c5c7e30f151f563eb87d48deb1bd404a47798fc61de2792c6a10b2e1b02791c1f908011f963f387e51d813c8626a80aa9e3f13842d64f0d81863c32395c7df0e553c763e787249e371c6436ec7cf0db93c560268f149e33012c04a8eff02813c5e05384009e2b00a402f46e78fc21b9a774c6851dd21e9273ec03d01151c8e036804d045e39f416387231e271f843964f1183b6070c04a80771e1f1bb43ef86e49e1b00cc0454f0b8eb21b4604a86d10ded1bc637880948eab1f3c3aa4e7d845e09e2469c0351cf9233646488d30cba2332784c05f000204ea783c075066e1b9c782c7e10e653c0e26780aa9e033bfc04a47378e6e0252381c7cf0e053bfe38187cf0de11cde379870502750cee19d86cf8d9e1cda37fc7df0dfd3bf6025802b016e0594776c05f1db3025476c86d88e231ef438847219dda1c8277dc1e302753be619683a49def1f7c390470d8fc21c323a8c7df0ea11b2e38686c58fc21bba002c19d0e1a1c4436286cb0dde1d9c04a800508fd1c5638a820e9dcf3b9c37a4ef59db21c52779c0e502a93bc609d805f1ddf1bfc776c7df0db13bae38b86f98fc21be2774c7e70f893b9e13b8ee58d9e1ca2771c7e90f6f1f8c3db4ee18e52025436786f49dbf08bc13b4edd81da06f276dc337012a1cc476cc7df0dd93b5e04c8ed581361002769c0c300cd38f671e86b29da309847444e418ac2158c26e85aa8e7f1a5c72046d58daa1cfa767c23b047a1a4a766c3db11bd3b2e2928ec98efe1adc369c6d30fb51b5e36b87e49d8f08242da4ec5829a0e92761c6990c661aca760c6970d811ce63f187388daf1b5c3e886b69d7f0d541b94ebd8d2e1ada75dc23700453ae635186c08e771f9c39d4eb78b663ad63bc87e30f393ace10d8eb1822e074a757c50d0ad2045c2974ead86ae04741b94e1388aa384a755c13907091f263e486848ef71f5c3bd470b8da61c2a754c7770f131f9c3c44ea78d0a1e343eb87c89d4b14ec3bb87818fce1e02751c3d107a60d8c16f4ea1803a007c2ec4e9f84820cac16f4e9d843e01fc0ea4e9b8d523a6609c853c9d2f0ca416e4e95864e0b7a749c5b309f71f543eb879e89e313c404e84fa9d2313fc2914e8f8022007c2214e8d87a20f541198e8b86520b7a72ec42b1cb93a261db83709d0f30342348c069d0b0ce4741c7210fbe1cc23a1c7df0e853a0604e80a7044539fe02b84610d56117a73ec051019605f403347058f7a1c1273dc6030c1a1a4a73cc35706e139de0fa85ac9ceb028c0114237846a08dc349455f8d56157c02b84d708c139ce02b84d708bd39c626c849e9cdf06242b94e6d89c202aa735c0eb0a3d39a6343868d0ac116de2ca85b69ccf032c0f88177044539960658051030e019a731c1810ae5398626984f89cbf0c9433b4e5d89ae12622b2c5650d12157a72dc5610abe1aac72c4e53884a394a72cc4d10b57015c21184608b4f16ac05385a69caf134427c4e5580a2033c0334e53895e133c24c4e5189a2117a727c5170a321a441b88e4d84d6095c0114e4b84720b72724c7d30f4f1f8c3d34e4780860762722c47b0b01390e07580f503a5390635a8e3f8d7e38f63e88e3b8fce1f9271cc69b0d6d38de34e86b69c6b144428980229c6708e4193828c9c63164c717c5070af538b6275845508e1) (ReplayFast.packedGroup 6 0x42fe28085249d571aa475550bd88f6192285dc50f0b1d42e630086928fbb1a743ee46d58daa0e123eec3850d6e1b5636a87dca16f1dfc85ac7db1c6d42ce2ca857c8f531ea43f550b1807e023a720c14d0a1a3902857c23f04821a4a3a9c69304820f5227bc5af013213da242c4c30832115c3a98484a15b01bc26286eca1570c6c0f686f0a15302cc05e8b96a14f089c12450a5877204641bb50a383f20f2c0da50a18d3e1afa84fc1f3015542760fa80aa88cb137c232509b86420be484cc23305b9425e20784051b5d425600f90771c6a04a23f2c7e50fa1424e280857ca123392435a45558a2e15542178692a11b014c846508f8a2a4052846c0570ac9422e01384a300ed4226020812ca10f3d4c37450859e5e01d2841ceef0279420619480aaa0ff03cc0de4eff80963bfa397c72f058941f6176907b845e0b1283cc045004541de2e890758d5a1a4a839c09d013619d2838c34701020c12396c30d066e1cb4162506f861a08a417482c6a0db07dc076815ca0d71374232444989ae1122630cc5f18c2151c62d4f0183ba3c0409f506987963a5a833c64707c60b041e75065818e023a831c3f306ba0f3a2cfc59f0cc21af2830c08903b1417e2708e5ea0bb38ec35e505b93fa0f744be5059840a16d282bc4ff0a49414e27f9052a0ab165c79285b50f421fb2829cf250a4a1dec3f5505184b20dc2826c1152099413e08e904d87720dca825c5150b1504c607381b4825704c4008812a889310ac2304441888200542245049807e12cc823c425088541162ca85b4a087143c29750418fa63af281fc7790f4e177433f8522a07b13fc81dc7790a4540e61338374a06f0d5c1ba503587720dda819c1ab03ad409e34b85c9091e16248138650894f13ac2535031829a40be3578566a05b1abc1d1502b8b2e16d2814c26106ed409e32d85910d79409634685eb008a109c22150238a1a14ba810c6af029a0e8a80fc2d307a940762e48650a037123c2c450198f3a16ca80bc6af029a15a42b050158356162a809c425004540462e68022a01f16542bf500d8d661f4c3bc8526a0171f4c35b500984b20dd2803c5cd0b96008a802c4e50b65400e2878588a0031f5471b4fff82460dd27fec2d30ca53fee2e485ea9ff30b4c1e74ff78ede1e3a7fac357079d3fce11982de9fe30edc73c4fef80de01b47f34fed9e5a3fae3c68fe98faa1ada7f3c5bf0c913c8e19483cb1e453f9603784c70dd93f8e06280aa9fc33a740554fdf8846117a3d8c7b10bf93e761068f9d00e93f7601f808c9eab07d40698f549fb71bfc3724fd9838e01d27ebc5cf0ca13f56019808c9fa7168c7e8c5150b113f3e0fb80ed03693f360b981549f97077c7984fc983d20dfc09d42eb862a08bc1754fc781ce07bc0e581b49f8b06d40dc80f50b111b3636682789dcf01ac026831b03ca3b9a7e1c08903a93da62eb8f689f83184c30c86929f7f1764349442d885e10b434946cb80da0c5c3654fbd9e22110a7ddc4d108c13dc63d4878d0af51d1e3a38f709f73164c1074721844e3cf439082769f6f0d541b84fb5897e1bb27d9c4230a9e39427d8c1ff02a91c5637f87149f5f02bc013805e9f5b0f0c0f2819a9f570fdc0554fa9840239b27d3c0cd00cd3e96094813101d20dc27d1c6770cea173c32b4fa181ca05727cfc20f00ee3e7637387169f373c44223474f89c23e0a1cdc39b07261a4a210c4210e9d39b61988e6c9f33172432b4f978df61ba27cac5cf0c4d3c6e78d820e9f27108c2a384dd08bd3e4625084429f1f12dc221400d827a1c140064f8d89a213ca7c5c0c509f13e2621184429f0f008422242eb9e0a1b6439582ea9f0b1bb438a4f83866219da7c0c10d04a2008a7bfc1bf025d1c3e09e870f03390bae17582c69efb0b9c0474f7b89be16aa7bcc03700cd3dde00e81569eeb07f47b9c0e502a93d8600e80ef06e609b27acc5e9088d3d4e36e805e9e8f076c0e080291e613d162f48f418846111a79dc72f00bd3bbe777805e9e2310a421386929df7017c7778efa9e0f0c3c77ec0b3005e0bd43f14ee181a613ca3f3c1570d5e0e821d3cf1d04ed0e7e1cf868b074d02560608094800b01bc00247e380d23c1a3f0c0691ea51f7e0268ee08faf02c478847cf806a019a3e6c1dd1df9157e2af85608f970c4419e47c986363d1a3e2c1dd1ec11f0e02b8f588f8307747a047bf83ba3cea3dec0691e891c8e18a872280bf012402f419b80d6066a13bc04d04ed01e6034807880f701a403d42c780da0b1a0cec06b0339067e035819e80eb01a403a448180de120222bc04f08ad09f6026827c84f7013413d41418096050209ec04b027904fe025813e8277012c09d447f80de11fa241c06f090501de0348076890b01bc24247a98fae1f223c2c7d70f091e8e3eb87a88ed71f8c3b546c78f9e1b1a38fc7cf0e3d1bee3e786fa8ddb1f7c37647638fbe1d8a3d0c7a30f411e463d187908f0f1e8c3c3477f8f461dfa3b8c7a30ee11d863d1876088431f0c21047b98f861ee23d9c7c30f651dbe3e1876e8ebf1f0c3af47ab8f861eaa364c7e70d911ed63f387b48f5f1f9c3d7474d8e9a1f023ccc74d0f311e5e3cb87be8f2b1ef43ca471b8f7a1c6a361c7e10d851c763f0871c8d0b1f34342474f8f961a12364c7c50d0910863a78420801b1b2400646c78d8e0032361c6c30019)) (q (ReplayFast.packedGroup 6 0x64298856905e611b48898de71ac6331c68c8de90a92150405b81dd088e1bf42ed85e51a7e1a4c0158f3d044e1b6436d86ff0e3a1f0409f824d01be0de41bf836919ea0d9c1e48dc68dfb006c0078f5885e7015c8898dd282db015c02a805300a2006c00b800f003213b40b5816d17ea357c6628dd708de37546ec82f3190614b42b9856b1cc6111c0af85310a92150468b85db0bca17a40ee86931a7a00ac79e82270db21b6c37f871d0f8204fc12680df06f20dfc1b48cf306ce0f246e242f382da015c0b5805117ea37540298cc500aa357c27484eb09da03e40b180db05e61b6436d86e10dfe1b9c37c86cf1f92371437e8c3f1022202441bc409031520260b5805100ae05b45fa8053198a058c404481180a6015c66280db00a22fd4014816301f201546af8097008e003c6d1830f06720b9c047808b096606fc6e8810500de1484376857303c6062c0e68cf28dfb014402b8bf50052006403b87bd038e07141738d1719e641a42048d8b05da368a179c05100ae2fd40148053198a058c02f416d82d6015c029816d174e335a0b6c2f302d62174051809f00ae05b42d78c9482db0bcc27684eb02d605b441b88110ad614840c4815f013e025c02b8017001e00a406d8ba71a4e14a45cc8c4f0dfa06fc0e0808d1a0212cc5dbc589036d1bf602a80571aea00a408286fd0dbe3cf47828d4d054636d25ccc1c717312e9e17980a3013e16ba5d1cba319d207146144ba3838e070461348118146027c40848618da63a4242ec2f30146027c41b8185102120de17980a3013e15c4408c5af224d0bce0b682f31022104c605912490230bcc0b6816b00a6204420987fa9023059c0b28c608ff7015c0298cab02c631aa387c6970d79140e2dd85dc8807123c328420786fe0c6c780416d82d6014402b8c090ff613a427680a3013e301c0b6815f030a06245d58bd5040e14c42d7420780a2015c0298bbf03ba036c02a8be51dfe0c6c1878c0108062fba0b6c05702d60144603805517ca014c5df84e909da027c04b85710a6205b45ea8223080a30040f4837f06361f245e481cd03962e6c5d5806901b63c620b6c05702d60144603857300a62efc40481610a5a2eaa0b5c4e909da11a4235885d0d721f4c3e887db0ef238ec3d0816b107e3a4429385230b6a03e433e8503040a05b4103816105e70ef440442078ff601540298051008e2ee443086c10d7a077c18d85f91e16115a0b6c05300a22fec0c5857282d71c3c235805102d62fdc5fd416b877a1c3c42e84690d721f6c38584eb106e1fec23584e909da0154028880902d605b45f384390c720abc15585ed17e22f8418782270fbe07a40ee8c03080a2f6a0b6c7fb10ba1ae43ed870b02da05ae02a805300a22ee40b58439040e18e415782ab0bda2eec5d18bb682db217435c87db0f423b1c408870b1f2e05b410282f29747089c88742f380a2302c830881d055e0aac5d382f317451c3e42e84690d721f6c3d087d30ef211ac0288c1917fa30548968c0b17621c3c82c805108d211ac60a80a3013e210e2b485ae8e1f0144234846b182a13a427585730ad620fc0af85310a461c3c28088428e1f11a42358051182a302c5d8912d18321c3c209912a981706145e5c52d0ae51c3e0ee857501b61c3c09e8bcb0e0216143b28c0b2267106423f4853808e0dfc18d87f11e0120ae410882b048e214a5fbc46b00a214b40298bbd175218b442e86b90fb61e845fb905990123e5e0b085b497ef014c028905903152e6603b8f9702091fce028806900de1fcc5cc84b317ed44c677f87f50ad21fba897c05700a22ec42348baaa25b015c0298051178a11a45df512b80ae01445ee846917a93166029805118b1385609b81350d89306602b8051183238542378c08983311ac2348c18a25303fc293512780ae0144609846b1c1d449602b805308d633540b28d2498d33cf436c82750dd9316662c8c691752014c0288161177931a60298c5900a22f4a62ccc6902ca059c62c4c6998d2058c6545123978205845d6505d82c6331a3cdd05d0f3544860b2816718b9447e88b8804a23b11ec254511b80ae014c0288cc517ea059468b511980a601446638bf902ca346288bc05700aa44562e38626a227028c04b84f8a22303fc82b510f861e1f7a886c0f301d2074a885c35d07a1442618e8278a20f39d4230510589be1182552c32d154919e604e809b0cf1440e2599101884a126287fc0dd038a067287ec31301661bc23b4c4810cca1e5c3b443f183da0c7c1f8414183c6037c0a050fb809607ac37a50f9818a073404550f7812e1094021802282df05bc0ab427d862a09f2863c043088922962438fd28e1f078c06f81c102c21c3a444d0c70cc921b644488a510da03fc48f48a581f604044524889911223cc07e8a0ca1eb1f4c3d385dca1e71a6435950f18a1a43be35786928d031a041b650ed8b7e1772875c3af1d7d43a631a85dca1cf07cc84050e583aa074c01d808ea1c71dc43d650478bd6011482350e18b920b3432950df8d5e157286ec489096d436e1ad811106e91ed62ca857a8f4b16fc3d287b50c8943660448304a1af355c6b086411ad5435612c8300a1a709641bb50d181fa415a867c0f90a49433634290cb8efe148a35fc65b0d7d432626386698cd2431e3cb86f4a18b0f9439f50c38b7e177a860c47b0af5) (ReplayFast.packedGroup 6 0x144004815f0ad20624279805b173e2e847088bac80b70154029846b18ba31ec7858bb8801305fc2b8800f0036000422285e902fe001c221852d0a52025417985910146028404b805700a6159c27986ab082219dc02d800910a9016e264805500a611ac62e8c7b18ea320464f81eb044e02e418785f90ff21f7a004c05500a22e942fc8bb28003001c0bf8c0b049a02541798053000214dc8898c5c8003093417980950992001c02a8053083611b420e911318ba31ec0f586d1183e12cc64c8419055e3204037830f017211b402380010de2057c02d87550bea115c00482731e311b4688984a1177202bc013805518f6011c63e8bba883b028c04b882a883701440518097183109de36884ee849b211c003809500a211ac17985b108262e8204ac00702fe0bcc02b9113049a324404a85b10839025602b8051175611bc64b8ba900a6316c0f584bf0176015463c8047012a106c3788f1d04ee18e42f682ab04f2089c63942778bd231cc11387cd04ee31ac1bf84051915025602b8051175611bc64b8ba9097e014c62d801b001e31946358095088a17a43fb87cd18e5025602b805318b601445d58165175207ac05d8591008e025460e84b3191e1624856850f0db21bf479e8c72812b015c0298c5b00a22eac0b28ba903d6011c03480950ea131962ba805700a22eac2378c971752014c62d81eb097e02ec023818918ca1bdc3cc85a10a6215c2634c22704ed319604b8057001e01a4037806b183a323c63281cd184f12cc0464ba980aa015c63c830f0ea30abc63f441b8146015c034806f183a440c647424d800e302c0bf420780ae014c34686870acd001e889817f00ae0144003852d00172ea4641846b1909001e028817f05e601540298047049a13241038c8517f2331c6b1846d03d614dc6f486fd1cc634fc88c8d19005602dc02f86d90ea21bfc09f87c1000e002c6348456840f0bcc126805102fe11ac2348ba91cc62f4c05f85b100a2398c5e98053177a14dc0f5801b001e110c25087f3099201440298bbd00aa2f8c02385731096057c20d8206849b05fc17980571906374c7318d170b62014402b8bf52236093468b47f58d221a2c2b3444f8da6148a0bfc2f30b22423402a805300a23b0c8898c8d192605fc22784c91b6a2fc46068bc317ce030418785370fea0aac87d8be11dca089c13b837f1806101470a444f80ae0144603417f991a113c02b85fb184e014c7058db319aa12fc18782ab1a9605fc69285b10fee1f32227cc8d0b22423402a8053099235d4236846b1af233746dc82ab03d614dc05c8f0b1aa21fd40af805b044e443c22785f49e17132402381eb0a6e1fd4000c0b9061e1bb477f86d90002017a780c41b0e7d324e02b8f01192611ac64d4f0180a22eba761c0a3012e104427c8c8d80ae3234737cdd51c8311ac6f24db59aea36d270ac591211a014c0288bdb181a2f0c708c5b10a6e2102680c335055e36d46ba8d009b6b015c0288e87182935d6235846d1c3d353611787de9a4f1abc72047bd8172015c02a8d37186200ac17a90870f79340602b85fb055e36ca674c1e91e9132563f28f28991b01445fd47338e3a1cca63ec30f044e0bd43f0807908a61ba478e827898cf06ac885424d8036003c22385db016e015c02a8053002e11ac2378cc51bb2357c0ee86fd1a7a00ac1138f3d0db61b7c38e871b049a083c1b48f7e98c334642358d16840f081c39f884c82ff027c04b805702fe088c0df81d11e0e3132627c3bd1005309e02b80551ae517ee705846f1c2110762098c6a85e70bcc423441b8bf20c74378875508ae002c20e841b1e320e041be86b30d921f42179c0a3012e01440b682f30bf6306627c8bac9803202c35b8ec30d721a54403862d0c6a447a42ec5c70bd5208634686870ac517ee051809705e613e42fd47618d7211d43b087da8bf705b40288c0d00a205b46058bf88beb0c3c02386ef0dea443c3618ee50bf617d407080e304ee1b2470a87d10d66202a314c5850b590bce1798629181620823ebc06b0fad2086410862d02da2e9c42e4bf786363d2242ec8210c520bcc0b680a3012e13e41558d51055e36e442e8bcb877a202a42ec0551af20c3c0298cdd013e025c0af81651a56088c0df81d11dfa314a410c62905e605b4051809700ae208460584f91c1520861798629181611b4051809702da13e470f462982da028c04b88210c5211b4415c4f9193918a60b680a3012e015c41546258c521a1c312482b89f23242410c2f302da444c42e882110562eee1558c74905718b45dc805518f600ac029830f17762e9c1db882a977702e417383370e6a104c36e8c6d2242017a410c05518f6176c21c85e918ea00ac113882105ce092c38f8735055e320405c830f066d20863168097001e023c60f882105ea2ee61578c80904320845d3ce930d7121768898c9b00aa31ec0298c5d0036003c00c85730ad639bc22386fd02be14c463685db18ea02dc0ee802b1e7a089c36c86db0dfe1c74157813f0f82092c640837f01be0b9c1748c8d18ce41a463e4541804e3bb2179c16d0146025c17984f919090bce1798541102306045e5454182da028c04b8540901313e46e942f380a60bcc0af8bcb1992059468d42f382da028c04b82f30a8313e46f242f38a820bcc5e545418a5a15aa179c16d00aa014c00d8017001e))) (q (q (ReplayFast.packedGroup 6 0xce6029805700aa058c65d81890052025c023806905ea3c1c0df80fb1ece429c66b871f097e42aa162c05300ae015465d830f2226334c0c48097008e003c1c081cd058a329c389871100d6079436786f309760ce466882e70966023a1c0c09f012e088a162c05300ae015465d830f014602840238019037e0734653806b03ca3eb40ce819b197e15d41df910305ba334417384bb1db501d617a80748547106c000817f081e015c0148053054602ec02f86d90dfe0e041628cc101b63f2484b438180ae444c12682ab081e00a402a8d5b00a6015c02a8cbb017606243f7804700be1b642028d6d062207a437684e709761ffc3de84b31add0b1605d830f1e0a1b84367833c8547000420d817f00ae444c1268189101618b420780551ae236c4238830f01721d7c3ec82ab0d66352434e8720849b103c1268163080a093402b8055054635dc7068db71bfe0c3c05d8ce88547015c02a846f1ae236c46fd830f017233a2126c05700a6334c2378cd8842702e402b805500a633546b98dfd061e33a20bfc41b0002015c0bf8d170426344c151824d058a015c051809708de13cc691424d80ae0934162c2af1a510a8e02b80531956036c07c87fb0052006c0078c29015e0b141c086e900ee12841518d091e7a1b6c37c810508fb1484221438180ae30a405780f90ff61fda162c057185202bc0298cab00aa343407c87fb005206fc5d182c51a420bae0f48bf6858b005c04f81b5077e015c8518d0f058a0bbc1518d08858b015402b8d0d045e0c540578f3b0589084e000805700a605fc65580db00aa343407c841b0ff6027c00b8f05061e1b6439586ff1f92348410981bf05d630a45d190a3036a343c1df907c85d7000420d817f00ae084c0df80f90ff601546868f050dc21b3c18780b9012e003c04582e7066d093623784b51a45084e02b80531956036c07c87fb00aa343478286d90dfe3f2469086db0e3a1be437380b90052041429082131a46015c00d800f0886128425a80771851084e02a80571a1a02e404b801b001e00642378d290dfa110c2238d090942176c1138077049630a417382e90116343c83481d282ff000420d805700aa014c05b816722260bac126817f03ba32ec6698cc10fbe3c1436f871b042505fe20d800102ce00a402b805500a605fc6b88cd31b62036c78286d90db61bfc37c87c1020a14c4290856b1c1505fe20d800102ce02dc01487df02fd0936175841b016e0004014805700a60e043ef847d049a331223ec3810fbe106c23782eb000202dc014824d00ae014c1578cd888430774798438185d6444c20d800100ae374c029805719a6036c0b380b70052340402f86d90db61bfc37c87c1020a14c4290856a86fb02dc02f42eba226106c0008167016e027c04b805700aa014c00b800f037e071c0e082eb1ae2334c6258cff03ba022c0da82e7077e0df473e82fb1a92365c79e8227062a1cba1bec017013e06d41df805300ae334c02a8d711b622e647828f490db237ec39590a320f6365a175c001038e06fc20d8167016e015c04b805500a6003c237885305d6331465d8c2319b2022c17382af19822e64782833b86761b82175c017037e027c000841b08de214c0da81c700ae025c02a800f05d6357c6188d77011a022c15784b31ab635bc03784bb06fa1d541e58d371ada0c443e6437d855e0aac18142eb83ba000406d81bf002e106c2378853038e059c05b802900ae011c4068c3f18a20abc61d8b991e0a1efc7a486d90db60e041be8c490dfe428c3e08c3500da0bac3a886ed0a1211f42e18420901b106c0008097001e023404588551cfa0bec406846f00ae2e7c25982af1736353c6cc806f10552e7e25d84b31737015c1578e0890ab215404b800f184d21565cc809f002e07740da8167016e015c5cd885509d2211a5cdc06d00de36541e58f491bf12e6602b8017061e0c6c18a8daf2146361a42ac1dd02ce02dc01480471dd9214e0e081bf02ce02dc02b809700aa014c023800f174633bc6798ca71a0602340ee84b319fa0abc03784bb19e23c141878ed890570c543e6424d83ba0932406d113083600040b380f900ae014c0288dd303161fe63ef88028fef00a47a947999e5e3c1218ec31d062a366a20dc05100ae014c5df800117ea106c2098bd503ba036c0b0813d0e061c648898c05017e1f7c10781bf038e1e645cd47df8b6205b23ccc05100ae014c5df81dd01b6058409e87070d9e025c007808b05ce1f7c3cc8bea8fbf02fc028805700a62efc0ee80db02c204f438187190e023c4c02a8be5013e005c0368315045e3bfc16284e9077e083c0da81c117911e6604b800f01160b9c02a805700a22f9417d8bef061e3bd2368c1c70da11d5604b800f05fa022a3a8c06d045e1b0a368c0b100ed17d60e38f9e883b00b40588b988837028c04b84f900a2015c6028bf50836301c0c48bd5083a16c4423441d80ae014429880a3013e16bc604441b8a62014402b8571180d0bce02b80550d56189a139c37f0f7d09360b2817f9e36017a04ac2f500f1016e3ec86b8801316843cc8708800f011c05b81650fde202c4298f01101900060bf80a3012e006c00780950002110c2968007001211ac23684f319390026028801b001e110c29680a3012e44bc2798bac800f05fc00d800f0002110c2968095000e0bcc051809700a6) (ReplayFast.packedGroup 6 0x30c7ea46298a1e162a098c1fb026117d63498f110b87174c01145098d2e38f435e44e78846394225dc3d50801103e3049104880b08e474a43a7815e421402f433989b218a2179c5d5091a1942125c0e507123f320c4c231051905fe33780a90ce105ae169830280bb00fc04540478072019a007c6990b7a43d435a40078bf24422000c05300a2001c0b5805d0002003c2098bb4801f028c04b84f908d6014c2098cac8003014c003816b00ba000402a817f005211ac2368167001e12840239113197a338461282af0da21e646614047801e028c04b84f90942059c05b846d08d6014c051809f00aa011c65e8ce109660abc66d8cc300de130c20c830f1e0a1b643b186ed08fe07842ba85ad19bd003e0b380b708da11ac01480530146025c02a801b001e13cc65e8ce1088a176c2f482af196e330c1138f3d0db61b9c38e807504963df4612417f80a2001c029911317821f7c4234075838e01d20b6c1cd0119001e19c8001080a001c316816d02c2202c3b08189067200040b6816103ba036c01480b70ae214c4841416d800201740b58339080a001c0b6817f05e50df6280852282ff028c04b805500a2011c0b18bcf17b205fc1578b9717a200b485484f309420e9a003c40502d60004003837d02c6028c04b80510826103a1bec339000e1014179c8031802093612687da800f101419c81890002036c0b081dd0ae215cc4058c010a621f6409e875f0e0a1b7c0038439100a18d423a802906f9001e25d800102c2062419c8c010fb61e843ec875f101615cc29485710a620774202805d0146025c02b805500a613cc2d985910992081c2b382f30d5e201c3198475000e35f225dc00102c20ce440144518dae1af2202c339000210140b087f8889f0724107441b805a17d2202c05d08d60ce40c4800102d60144227841322562e5c157857317a2030422884b308722f5c0378419080a0174235805100aa2f3c187816b2256000406d8031083511460288055179e0c3c04b801b001e111404785db0bd20b9c5e68031044e092c38f8735066d106e0288055179e011c31c85ed0556106c5e6444f800201740b58339005a114425080b508d6104c89582af055601445e88055179e01c40238bcd0612113a1d3c3a70809114602e816b08d6104c007801b088a01c4028912b0bd20abc5e6830917a20bd440b84eb1029113e17a87fd074f089c187809518fa1ba409b83a6889b006c0078f8e8837089c366440f89f22f62202c2ab17990e060ee80bd1dfd0ce61de816a858b02c47ce42a380d201bc619420d8e360832138c6b90a02113a0c4c271031200040b18bcb02d509c6051809709f200040c4816300ba11b4235816b00ae014c13885650b222e9c627427180ba06242358db508da000407c80a3013e006c007827108aa14dc29c8e1d0d6616a43ed90430f42111c2d98637108909c6000818902c60174236846b01f2014c028884110021ae40c687db040a09363d085b883130624126911300a2000407c8053031a2f6c3fc8c0c849b05ac02e91130002036c0c48051181a12f402a805117ce011c207840517e2300c18780c106fe07a439b87ef07661fc20c4c051000205845ed816d882605ae000816b00a20174029816d177a11ac889905c82db0154028816b0002058c5f180f918b2014c206839f17e60dfc419416b80a205b40008053177a036c8898c8d17f2017425e816b03d614dc1268bed082a0622126c05100a62ef402a8be30036003c18780c11dfe44c47c887f282d705b4028805d22262fe4234805500a605ac425827110620e7c1f1824c84e3212c0288053177a01545f1837f049b3254426418982da01448898bf90002014c07c818b0ff22f4a0bfc0a3012e3c520b6c16d016e02e4057805d08d605fc6d28c39031234420bfc0a3012e13e402b816d016e1054630416d800200a402f86d90dfe0174235800100aa014c0b69113198e358c06d8fc9081a371a0b6c17f00a2000407c805303161fbc36c86ff0db60174235802900aa011c68c8cc71ac61f140ee80db027a1134228816d0d8505fe028800101f2014c0c586db0dce017423580290146025c2798803094212d4126817f0b223a4c600424d99521b44610417f80a2000407c805303161fbc36c86ff00ba036c0bf8d1d042707ac29b813c82ff000406d86d90dfe1b6c014805d00aa011c3e087c503ba113429b84510d86359c0b6c2710dd9017620d805700ba028c04b816d1bb211bc404416d8836017402b800100a633140b191131ba602ec06d80551abe0144023801902da375c0f584bf042605fc6d1830f1e0a1b64376806d00d201ac6c58c3f19e60ad417e906882ff017420d800100a6015c662816301b605fc8898dd3017605b46eb81eb097e1024109c05300ae331402a8d5f008e0e7c6e2831b06fe1fc439b416d80ba015c0bf8053198a444c6e980551abe16440b68213049a0f8c1bf839f1061093602b8da308123712109c41b0002014c02b805d198a058c10991131ba616440b6880300aa028c04f8051066a0ad442186fc8427106c02b805d222639ba02ec17f00ae103c02e8db300ba05fc000841b049a058c2028212849b015c0298cd48313028c7c5405d8002106c0bf840f00ae014c0c49113049a0aac151816300ba334c6608cb5080a333c19c8c2307020b140e680dd194d)) (q (ReplayFast.packedGroup 6 0x384224ecd491a6e10fc21b8439093a2944737850d1cda0d741f990630d5e10146db83a900a638aa737c4f10b4e28dc50b8e6e949f293c2ca8a2a9d17045c75990b103ad277634e869b13b93a1e3138621050e19d2737ca03145a36c45254a17942e28c42c98a24942f165c2ca8a169cdb28dc5018a2d14a627942ca8dd6840f16b41034e4b81420b7a0f9c1f303a538f670483d09c5738240118e15834e33f2709c9b51e5a269a708c1d903a642c40d38097004538261b18365004534be2e682428eab304c3aa8d2e9bff0c8416f4a778d361a7453b4dfb839e0f426fcc1051dd6083a69bcd371a93143c3e681ab0b1e13646a44dd79c6e13ac7494d4988721ffa69bcdb51a6e10e42d38d751a9234326b8c3dd13a5352621f84370a1a365c1ee898508f6352440e85c70d5635c26dbc3630b9a1a4a69bcd371b6b0f744ea4d719ae2349269bc4391aea34dc2788d0d1b2e16541ee89851b6311ec6cd4daf8b82197483390a09b3713ac70c4ccf822e333a6ccc6ad0512171c31b86229b2f0f744d94d958d2e16546c3ce930d6d35de1f9835d07521ef41d981569aeb0f744de4d7186ca1a4a6b7c6270c4635b626f845e9a6f34dc26c83390b5a356e05282011d45353e1ee89969a93165432289ca9a6f1f3421c8425093933be1608cee9893141c6244c8d87e6418c3578c8c9a4f03e410281d28fe31fdc60487f09a4b008c1b185f49923418c1f98c909a43165c7634d138f1a1e1474d4d118a761e143c64d0f8c6a2df2686c3dd13992cbe2ca8b2e9a131ab42e986929a0716742ca8b3891f70f8447d4d018d5615c267fc405079d33f61ea8e8b07a133c627585b299df0f8c1e94ce98d1e0f3a27dc4fb0d6d337e38988f899b7173412985ea99b31aac3494cd78b2a1e343f5900f179f2f3c760499387ba266a429c99b1326214c4c54cd587ba2632669ce931e51334684890ec8c8b19147718cc08f5b43b486587ac99070f7c6414ccf843a0762662c0ff0a4926c64d883dd1455330e3f68cc18cba1a7c35e4cbf9fd21db42524cbd87ba26d265dc34d0f8e402a65bc3dd135532d635b8ca98fa61e9c3fe49ad87ba26b263fc28918fd26a61ee89d6910b259c4d481391109022e062808a994f25141f088ec98f331e43d64c9f8b2e1af2364c34d0d4e1b2264cc5eb087a4042604cc73090e06ac3fb858b0d220f4419484b3087a0b7c0ea8c090032439a649c6ad0749302603f81d51812075a648c4050f7932362028c8c991f1abc0a68560991b0ec43de47fd8c6a43b23fdc3dd11c919162e0865d0c891fc63fd87fd0fe206ac0ea81d7043a04b2645c3dd11b5320e1ee88de99030d741f983d098ff1ab43de47fb803a007c3fd4c7d807a023263dc62f21e531e63bf852698eb0afc337830898e714740d9858a98d70d7483b4c658856135c24d4c5d8d220f4262dc25d06051e663cc856498b31aac3154c5186860adc15c83bd00cd313e71a852f084a043c0114c4b97721cfa624c59d0af530fe29784251eb92cbe2cb8b2e98771a5c7f44c3987620e7a61ac01d003e0b94054849e98671e2c80c4c31803e00540964ac987ae2b22614c01d0379309e1a6836c984b02245e54c0180363002611c289074130861228ba4983f145c0114c1d81fe3b2a60cc20520c1302610d812c980f19ec3594c0583460752600c0a3093d2fbe26d832b17dd2fde12082330bd52fbe1728021093d2fb634b8feb17692fae1d18be583ee03b40db4bd78d0614925e8c4db0ce92f3e1f1819707a12f361ef893297970d0c5524bc9857a0be415d4bc187be24825dec65d16452c062ca859716012eee2ca8b5e977319745234bb58a021ed25d9c02306ca1b8628c86928d9b1b843664bad8f6a3aa42914b6f96a62ce45b7859d0cba38aa5d5d03f0fa52ea62ca8c94974f011422347e386221f8a397c72f0325212e07f889c8fcb1f9435b476990961da25d2c34306112e8e31b85ea974316fc3e34b9f8dae3c925cdc1ef01552e6612e85ea972f1f4c3594b8d8686105a552c25d061127de11c832705c9242e3bf905691eb27e41ed88f691e30d14184485590aa0f7c1eb890a90ab27c41ed88f090a71974709484d909a0f5c1ef8906909b23b41ed89ea90970f7c1eb890e908f0cac33a48459e52210e71b89e68ed327dc1ed88f4898f131c3b4484184be3e02365c1e50d9520ce0728f608fc702cc3f1400f8c5e003a03ac0bd00e9106e058841a906301a487e433d81820cf227bc4d309ed20ae2b48d26903f033c3e74095805e025240bc1f50b5d20560168fd8901b059c7a347cb817a1f2a19cc1fb06711b4601686d082df07c40b7480b83fa2a92404c3b72051201e08a90ea900b192c74f4803864e392a3f8c7f10ffa023a400c03d04d91ffe212849a8ffb004c00a87fb85be02a424d45818cfe16023fcc1ab0b191fde0d587f38b161a441ea47f18136027416f802109351fbe270832b01551f7e34583ce8da744443698e388f9b06ac31447c587ba207a3dec35d07411e6686f8ef28ec31a3c313475582ce00a47e5475186ae0f42397c15b1f420652339c4db06561934339472189c21c7e10085ac84fb08bc13e471d9bc637dc3208d928e270f7c1f0894e8d4b1a9434d86a117191bf635786ad08c51b862fd8e868d9b30542fdcd750bf50e9e01383a68ce301440618e6c8cdf) (ReplayFast.packedGroup 6 0x145c349476f8b2a1a5c7f4878d0fd601ac760819707c61d4224ec49d00d51db62758eb706f91d563c6877b06f919fe65e8505807e075a24ec7911985005e33f8a51093a01cc00b867f0a0a16440d5875514a61a5c36b8a4b1d82330438783e30eda291a33fc67f1ae11db61e983d10cb61014348868b0c5631942c7467f893a01cc0d585050b22320400b8d7507ba258c6eb89848c93136424d450583561fc42c644a98506189a23cc3b51d890e161d9902085e30d341c242c5877a0652039c017058a1274587895500e628145098a2f149a14043be4073858a005c24e8b0f12aa12a432489df128e28ac5188a0109d6208c85b85230a4e3a4433f86830a0a1db423c869d0d6e1f4c3ed876b0f6e1e8425685b30b7201cc178859b0c8e198c35d87dd02c23bfa3b6c4a520021db2324ca030a0213ac3b7837d08f61de4527901889530b1400b849d161e25544ff8a09141e2514275847b12fe19fc4c087d30ed61edc25482f10c9125fe507847b12fe28524c0ce3713b525fe2ca8c330f6925564f08a391416255451342c5961e005c162476f89d61dba3bec4eb08f61dbe29184a50ede1df24aac69d13350b1624e81bf12fe27041ee82c5136a273c4c389d70a0211ec5d642c587ba25544ad8981136e1a7427586b70fa61f6c3b587790f4212b429385b30b7200b407f859b058925561ee89551a6e259c4e8869d09d611ec65f49558a020f744aa898913060d3434e8bed0b2a3fa435b87eb0fa61af431e87c6938312744bf83dd137e27044d5869713373b241be497f96de33541ee899b12fe266469bc6970b2a13ac6c34b0f893a005c1d88b0e997b074c0eb80c5011d2c3e83184051902069c0d183f30f7a0e7c3578157043a105c1908b0e981314047224b0f85be147e00980210885081e2e39074812f11ec5f6406b8a0242ca00bc06b1d3a005c04b908f0a2a22942d2858f091610f428f83f501470004055409780d6320424e843d014618b431b8097086a147c20681d301f2081c3bbcd7114a1081e54a900c812f025c59440a38eaa17ac21a8e8d0a3e3824203840b0145025e3168637161e2842035c017093a06ac0d181a7087a081c3bb85eb086a094c73a8e2b093e16b40298097211a13e42b984b7077a01aa3bbc62d0356065c00b849d0c6e32343bb8a1114a221143e9877918030df4516477798022ca465e85010eed30065878a950d661f4c3bc837d1b2d2fde2e0865d0c8d2c3e5b78993164a2ef42848595161d2dbe1ee898e8eef148c3bb83dd13521e244df90b31369214e1a6869d0705081e0d381a3035617342e58e75040e38aa3aac68f0b9a33f228fc3d107a60d8c70940a380a2015415e406b839e07340c580511cd9005e00b81ab093a147c6ad85af014602a425c84d3090e13742708ea30b1e10d421e86910a3a008c2b583d5044a10146408407081a102c0ae8cf71bca37c46d38cc91baa359468d806b03c602fc2fc910e8a3f30243fc444d89b216ba050c49f096d005e24e856b0a3e02842268407002d113621e8435093a2fdc1e783d306c60d9470481cf1cea025c60084f90899005e21a843d1d661d5400b805100a62dba3aac43d086a38ac00e8e6e8143147c24e856b087a10d40508bf71d52390a28fc5a7093a15ac21e8435037e17a428f8a37142e35543aa8ded080e104469b8dbf1d863604783868b1bf631523aaca37142e169c0df8ca11c86104c2038e0505661d5228fc49d0ad610f421a8853014239ac759851f1a923b0e73585e50d260d941de812c9d67087420681cb025a005c71e47df961e3cb4582451f887a10d428f87df19fa38ac0d3906d00a22dbe0c9812c8fbf0d940968e750fbe105c158819300a641b471e47df87ea0fdc1e48fa11fc201440c9451f9a9236da050c853087a10d40508bf716de10343ef851e96df10d421e80a117ee214c5b78ea9880e3a7e1e78e95800238225b7c49d0ad610f421a8b6f0a3e1a1c74a85ea97ef2fdc7094e95887a10d40ec84b51da6094c71580570d99392e70f8d310b6238a228fc49d1d3e38ac00b91170a3e3a52050c8530b4e10f421a849d0bca17a40508413080e074c0ec8d37034601fc82484b51c961a2c35886070c1a0f3c27182d51c25392e24e8e9f1c9502862f48853093a15ac21e843516de028420a821f081a019c69b82b49d3f007428f8db69a6f01542028d259c120f3a050c49d0bd217942d3843d086a074c69b81d90346069c03f9049096a3a54050868b0c0e183430784e31c960b5600c824305aa02aa050cdb71a4a39d402a8057014219d43154e958d6236dc725c0011c552dbe10e81d320da063a429c49d0ad610f421a8c8120c6068c0d384051aee1bf47098bf70c5a2dbc07c88529c27392c7154b6f9902069c1f983b11c22087420b82b10329214e64081a3034e418c2028d770d5a1a540cb8b6f10a6149c3bb877f0f121f6c35983dd1c25214e0bf856b164a0f744294b6f9902068c0d39063080a35dc356817f0d2a15ac74a86b316de2e3a74ac7d30ef2149c58b4e9388be1892737c253193139b61298e2a9c87169c51b8a171bd9000e6648d6517f6369c6438dc906360dfc0b180b900052a5634b869d0d322a525b7c5a716de2de2708cc8107e6068c0ab839e9a9318dc3584d379c86147a24ec43f086e10e424e835702460dcc1ba82570826)))) (q (q (q (ReplayFast.packedGroup 6 0x66c68683e906ae292c0cdc3e906ba0d941b187750dae0f9c34283dd13aa258c2df8697037e0efc65d86b70fa61f443ed878b0f6e38ec3d08fef13661654285859f0e1e3b042da85b30cc6077c05f881d10361bbc386819b0afe11ec4d289848d0b0f9c36b877507d20d741ee89630b7e32ec4d98501132d0f9e34288430dae1dd41f4835d06ae0d941b1834b1216294c4f286971d5e16fc0df83bf145a21143e987d10fb61e2c3e38e3b0f42209c4468829104a142c760859f0b6a0f9c0ef820b0de61c440cd857f08f6280c4d2c43b133b10cc011490b94a6165451648438dae1dd41f48357069616fc5298697145a284428087c720811dee06e8f328daf1a143ba83e906ba1a443bd81ab0b1e11dc84785910b7e0f7436b89a912cd1dee348908f0356163c23b85910b7e0d741ab86d7133a210a36bc6970d6e1f4c3e887b71c763f9c6778ec08d0b1dd41f4835d0d22293434283dd1b2e16fc4b189a519751a161f483570d22293450b868506ba1dd451689af13ca1b5c4d8468587d21a44526877506ba0d5c1a58a170b7e28b44ee89af1422279451089b1032e140410e81d30d0a03e448547759ae20fa41ab8a508daf065c08b877487d30fa46ba86d68eef1a342888d6e8beb1aac2fa45c38ba2170a254c5d309511b5e1f4877b0dae20f451a46d78b7e1b5c3bb8697133a1ada3efc2d50fbd28e668480228ef71b5c3bb869707d21dec51a8b15130228545a7477b87d21dec51b4a2b83560f423bdc6d70eee1a5c1f4877b076e0dcc07c8ecb162d1dee36b87770ef60fa45a84a0f8a02260e2ce87f08ef71a5c0d583d107aa0f8c16089828eef0fa45bb46d787d228e4317c83d0ef50fa61f48d0d07d218bc3bb86d7145627861ee85950d2e283c27e8501132e1adc2ca87d30fa21f543db8e3b19ae20746d78ec108f6272c1f189850d560f3c21d90af13c21a4a515c59507ba283c4d2c5071349283e34b89df8fe21ada36bcdb507d30fa436b8a4a8fe31f4c3e8878b1c762f3c2be477f8fa61f443ed87790f021e843f846d78c5e1ddc1f486d70efe045c757821d03a6065c4d7c95514411dfe36b862f0eee0fa44d7877f191a27943bf850d0b2a38dc3e987d10faa1edc71d8cd71b5e3b0423d8a4707c6280c35583cf08761a4c85785d11c251dfe69389df20c610143bf49df93ca16544d8ca21111a141c70a49af87d2294a36bc77707d21b5c6468ca9108b18d4422477f8762384236bc62f0efe1ddc1f486970dae28824adc7e507c60f440cb8e448fcb1a5c3f246d78dae3c941f183d1032e2552317c62f05aa0fa44d8862f191a16fc4d7862f05aa1ddc1ee89a912b526be3178c8d07d218bc16a8a2b0b7e1ddc4ef89a99c6e26763e987a721d118be1f4862f0fbe365c516462f8eee0fa4693877f135228b44ce9063190210140d18d770d5a26c41ee8b6f0c5e26ba4cec9b10b7e0f744c6895b133a13fc65d462f8cba18bc28449a98eee1dfc1f481ab07a20f544d48a4d07c613f41ee8a0f134629567928c3b0fd5283e0d58c810b7e32ec4b149a983560b041f18697141e260e35b87d30fa21edc71d8fe71d8211dc2c8858c8eef0fa43bb483f9352295216ac1ab1d1a33f41ea840505a91f7e2878a4c87d320f43bd877f07d21dbc37b87df16c120f60918e9a9077094412f80228fbf1a5c31a8ec28def1a5c0d583d11d1a0f8c1ba80f90d6e1f4c3e887791c7614947358ec087d31dfc3bd89831cda1f7c586883b107a29b42ca8e370fa21f6c71d87a11d821c3c2da85b307ce0fa426080bf0dee1d3400786648fbf260c3bd877f0fbe1a5c76147df9cda18bc7448e8d04a2097c0cb883f164629bc7158e370ba21f4c3ef86ab0ef91dfe65f8b2b0ef6260c3bf4a159d523b2a3bfce6d16ca14041db837301f214943bf90b51535264e4c98a149d87390c1228e889d6f0cc419686248ef71dec4e94ea380e212aa16ac1ab07aa090401083d107ee423c28a85a30b1e0b5474e849a8ef71dec7514eb38ef20df2751c3dd14a111e635784788ef71dec5ba4e6d86ae41346938e6c8ef72ca45ca83571d463fc4746819700d61e343bd90bf1d5303e474d4ea393062d8a74dc3b706e539be28b90769cdb418c1f983ab080a33fc3578e109cd7164427e90149c930f7450d4a4387ba28323d5c3dd1485016e3d5805a9c8b3fac8494e3f9c7e1ae265dc69d1975390e3598e3f9c92430a70ace371d3638163c087d08fbf1e2c3ef4dfb9fee12926ebc3dd14651e5637987950b41356e1ee8a3699ff0d7467f87bc9a93267c1ee8a18996f32dc5134d27803a3852689c08503b133560cb81d28f471e8c3cf49ad935a28a24e4c9c907ba291250fd06d02b200741b28cfc941f287c5078cc3a0aa349c8294cc187ba272a65fcdb514a530ce33e857c8f371e6c2da4bed8b2a165c5984bad96ca3cb45a44b6f8b2a3d8a455c5950b2e22aa587c5bf0c8d293e32e89ca8ea71d4c67e4a4d835640542c78d5b089928162458e0893ff0f744e249e18ba238aa2d4c4d90b51275e3aa909293a306ac85d49c181f2149a4dbc5070b26344c796499b8ac2158c26e85ac930f074c0ea803b025926060d589810ea101ce04e85ae802f005c039898383561d441ab89819d1a101c73c497f9c7e1ada4aac69b1fd9208e05384f28fe3415c7cb853c80e701cc1ab8ed08efb) (ReplayFast.packedGroup 6 0x7745ed4f31806e3aea1a3c347067e02aa797c0431d1e04a278dc04308853c661ad83729e2b034c7904f0b848a178a782cc8717f6058c6644f0186120c1c19f82e49deb165475c4eeb80fa23c2772c0a5014e19d2771c653100618aa76ccda71a82310c7838d649d9305442b18b7f0ac13b1e0a883a49d8b38a4707846d18253b0e0a283a49d371a2434580f69d3328f453e4bb59c12008c08381a70a322ed2749c6ad051235ba736c0c3011d0a5e14b83a89cd71a3c34383a29c9317341298e458502090a71cc70d0db538ae30d8692830b06140c182bc9c2b16242c78fd303f602aa709c4cf09e5384635686269baf143c28981bc9b7f173412a85ea9b1307bc0de4d7783b2075407390889ae3010c0964d0386c206f250acd03142a2d4a6adcb2f0045355601181a71c792ed60a380f6813f06f404f80228fe7069c07b477d8d5e1df2352c6a50fe52c361358b0c8eab1d545da4d3b86aa41da370c6ab0dc130a661482dc9a73363c6d382ed188530f60de81d4986f08041e84c2d985a362461e82ef1a7530b661682e905ea30da616cc2d05da34e2693cd5518aa0bd46df4d0d947a3392677c4d30b5d20f60d4883c99cb1454877481b90363a4a66bc95b21bd330e19083250ca532be19082dc904702644114ca99a82310c17a8da698df07dc0ab4c6186ae0dca62fc1f701da0552599c1f9037918be599862f16892f0e1ab904c975f0f741eb89708e9b0f641eb89508e972f0c6378baf02ca317a333c6670e9a1d2a5edc0db02792f0e5ed8bc302ce32ba5edc16102c62f6a62cc3fb133530ee19482e4979f0e941d083c383fa055a18bc31707852e7e226858e8ef71124324855c87870f0c3bd4b7f89ba11825aec1bd03a51f9e3f3839e96b331845e94b579b9237b435d8df0965f14740d48b2f168319242c74b2f8b12162c24d81a91ce92c860d2858a8f7f33245fd8da71aca1efc68d46d58d2e1b5475e4b0d9c9a29345864b158d5a28f43494b0d821a0dca585c42314991b2e06e86ca96130e94583c0f10d252c066d38d4105d2363a540c46908de2fd253ec6af0dc129b62f5868f06e129ae0868022949b0d641ad8022947b0d7c51e4a3f947e062c0a581bc948715442a28692947f051c0c54a3d86c2008a51ac4d309e525fe34b897e88a31a5c2284a1f89d616e250ac597166522de58088b6941b164c5834a0582460dda4f0c6af0a320d8434949df9c6a008c087852e93bb07640eb8215037927262c8850893631abc76249af811212da4d4c14d073d269608a837693031a441d0495b8ae640c42b548b79606167458448ab915622c42ce88ac915f22dc2c988ae92ab054c817490b81d203ac349419b8d2e066a422c3610741210e03e81d4907b14742c547f38d322d0200dc5c905a6194c3f9883d05a6172432b865309b6207400d868b011210f486c848d060e382472f85e9222d1fce40e81ab0fe60f4c0008fa8907b0b4c2e486570ca6136c880482787ea3eaa412c1a307a5006e1ea83cf034606ac1fa80ab0036126420590d8903b01f41a3830490371aac31147eb9fe63fd23efc5631f62157237bc43b03561bda3d5c6970d362d223bfc6970d3a2a6a3bac1ab0b1d1d4e17a83a68def1a44502858e8de70a041d246d78846118a342c2bd1ef20ada331c631171118be23d8ae885ab167416a459f952a1aca285c3dd13c9127609c8cc887d320ec1b842d58a0e3a620cdc6a10d4629f200bc19b002e0b544dc849d0336005c16a89b91bae20f40cd801705aa26e41f4849d86ae375a1f4c19b05aa005c4dc8dd703360b5400b8b1307d22d345b48b6b0d2e28521f4c01703360b545b48b6b162626e42858dd685ab005c0cd82d513860fa424e83571079127600b819b05aa2dfc5c08b1d1386127400b819b05aa2dfc5c08b1d13860fa4285c3570ded12765ac876f07d30f7451f42d5802e0b541ab819b07cf27fc52042d5802e066c1f382d50fbe0fa44d6849d13922784520449d87d2005c16a87df07ce066c4d6849d0d36164c28389df1391127672489a087d320f416ac49d191a127416a83e70336005c1f489c9135a165434b895b0b3d0fa624e82d507ce066c00b850b0c5e0fa43b78b1e87d3005c0cd83e7093a0b54285862f16160fa43e987d10ef21edc71d8daf16ae1aac33181a30d0a16442d684e109ba3ae405483e31fea101416f824118b11a16693904d002e127416a819b16160f9c1f487d30ef2142c31787b70fa238ec6d78b570d56198c0d181550d0a13f42b985608d0b005c24e82d503362c2c1f383e90fa61de475485248cc73a343a9837509fa433a317c3e70d3a005c0cd849d05aa2c8450a8b5c893b349c1f3819b002e18bc3318e6d20c610144e48b2f1902068c6bb86ad032e26b424e895507ba268224eca0d093a28f2331c19b002e18bc1f3866313922cbc4d686850d2e283450d84ff13bd1a1634b83dd0d6e26444d084ff0fe1198e31785a7002e066c1f3904d0a1615b450f8663165e33943428eb920021faa342c3e306fe3fd42028d808cc71a7459e8b2116ba231c2c985070efe38e2317c01703360f9c0d583d107c626044e486970c5e0f745cf89a08c5f28346618a1a8b3f290c4c8450b94d62a043b78a9087d338dc54043e7802e066c4e387ab06ae18ba0cdc3e7033635d21f3c19b07d20d5c6ad89488337)) (q (ReplayFast.packedGroup 6 0x141c2ce87e50a7a0dfc6c042c79626283c5a6422f96ee18b409c916d045e0d441f286d5192a14dc30686ab0ad637f42038dd4845f2ddc3168f290fa61de409c8e91155904e609a86ab166a1a2c76891591a9104de1eb8a18826b1a548058b77162e3eac09c86ab16062c5c3a0868b1d660dec355916d16ee0f941a881bf0d2a22b475e86d50fca25fc3e88137026a13342d0873b1fd21e4c1c183c51e2608bc18a8cb5058d0dee1eb904d143104e63558b03162e1de409c86d306f60df4596437b8ef21b4c5bb868b09fe3af41bd89ab130625c21bdc4ff0ef245b45bb868b116245bc1bd859d169e16fc65d904d144d0dee75e87d10f0213fc34a868b0fca14f41bd87c70b7e1fc45a748b186fa2b02369c6ab0d161a2436941398d562c0c58b87790d161a2409c86d39d22113455b41398d561a543458139133e22b45968c1d1d9622c450c413996ee1aac75e916d0d1604e42ce88af13561b4c513877920ae22c607c9008827313fc3e887810d2a1a2c29e813911621fc444c51718d164132754c3e506a204e436a4b0387ba1de4355868b22e228645818ea90a4d45c67488b16a2df3174169865b079e0f8c4bf516d8d5a2a2a8b4c6ab0d1240a480d81a522d145ae1ec89f0889b40542268774a2d31ccc2d7444d85d211328b3c3d715a5459631a85e2a2c708042d7516185a6195a8afc0230bae0b6c8aec48f0cad456e34786870741456612e8ba2a13f0cc484f4fb5817e3ed28abc03f202531ee46488d118f6230a8aac17f0cee136c32b5153810a35528a8c4b3216108c61189078a29f05e40ab514d9e46105a8a5c0d32227135427c508fa226423a790c5e90569103e211840e9c57035479040f581e603d430fc6170c3e1a4a30ac6151c554526260831f0de13c861928f20a28f029c04c84f8a28b42bc172514383fa05728a0c299082d2c1e0778b0689e7133c25784f2a27f077c18886eca27b13542d74f3782f23cda83ccf1120f1160e26c85829a9b01b46a64e839d0609ea85cc607217144ee03e81d8a27315342a186928313062415f4a919c6e2a4289bca3d20593ee60a9871b8d5e1582388c7110e36236c07f88d48e3703ec07e89448e2321e4432810110e506760f88156825f010c097413d83c61c14388871b027a3ee40ce4143828603da89ac425088d44c61ea81f9079d44be07981b4841b0834375512d8a1a3362895c2890579449e345868f0c411d863458760a24b060c033511f8a5a111a7ddc4491f7612da88dc2591349446631a869b19a1445e00f851b20bb163c82e8588a223087408b90609a4b443c1678d24a21f008c0d98e3c8def06ac37b81d5221710341e8510985a605ac18380c7011943f612c8302a1eb152c0c550f38662194a449c0cb1ef1221e4438893020221a2877c4890ca143ae3158638a1cf036c0f5813ca1c71e9c2f150cf895a438c2f150cb83563202864c2d320c53ba677485dc84f30c3c13c50c1896a3f72364c5bd0d9124960f48bda918b0344184418d831a0acc0c74247911e091c46248bf924a03fc47c42c5843a0b12457c8ab115e22fa85dc6ad075142de2a38e728b0710c42c1849ea16b242c01150b38b1e04c42c450ada07e2e5a855c2cf07a93e1e0098f869d33099c42e4c378196088a5dfce9900451fe624787f88e67138426c8fd685d307ec61b42498092012c0278bbe845302e4186822900560ba419b87330491345605d80b71a2942a61888efc8033008400c80131a490cee19d8f3ca14f1434850c6af029a158a736c5950e1d37e606d81dd1bf100ce0198e6ca02f143480b4ea59d2213fc75250978a0e43022dbd0bf1d6a16da84ac0e701d6162a847c32b1e290c6e18d827a93031a244c044a98d5612a47f68022a11b0cac1724c3385120ada3c4c5951c761e2461986bc9f2b19d47ca8676a1130a641c75085866219d2841cbfb02ca3322229c04f08a61bb283ec0df027941ee85782dc993b07e41e58fc4992f32742358c96a0eb0bb41868336a0d342bc74b505980224162833c94d07ae25e282ec1fb03690e5e0228023086e3fda1c7c397071e105a396c22905d21cb282cc01f08894156010801f06ce3c42637c0ed18dd414e01a812c88cf135c21584669747171c5d1504186860c0a818ced3056940a6247858ea03303940ac50118b16163c26c8425104e38f2806c11d06ed40061ef894292d30f5c4b44ff7808a09b27f8ca4d004604241b94fed8ba211743134feb82463afa3d4c7a90d813fa62d0819d0e1a1e4a544cacb07ca2a227f3c2191fc30fec20b4fd98b922e8a7eac2611f613f3624b85889f9714642b14fc98766087420b43ab87563afa7d8c3ab1f6d030606084bf1db53eb602290129f57218475e4fa180a638f407680229f3f17e42f88dd89f3b0b6416580169f2f07bc0698f029f2318442d542e181ba076c0ce424185c20b7412086509f1f19344234f8b8b92194a7b1c05300a23d8a7c0cd6506fe372262ec5cf1ff917f60d58c5c84eb09d42fe4f7f88ee19427bec5710a5d3d9e326849a9ec7087408b818a9ec30ef40c94f5d9abe14dc6b34f5982c605845ee4f538d1e1a1c1d24f499ffa0b4c6744075805a01d219ec31306793cce0b08f3297df19345f74671840219c204ac0b301292056058881482df03940b74f478042425279dc06f21911cde02587369e67) (ReplayFast.packedGroup 6 0x3aea742c4b31da64124757866e9bfb078c83e46e38eb21b8c02f433d8432105a003c227000e3c7439a8dfd067a369a700c03f084a12cc2224dfd88d611a45fd82b11bdd0fbe18f83ee9bf70f2c04c809b166630a4073913a8cd307b435d86689b73048408785c28fab33c43ce879f0f4e1f54603cc0721d12eae5d586b89b671a6c43086b69b230d447554cd589c219d22bec501217e15f407c8cd49b030a2461c4d5189aa427a62dc34318b5353663d8e33079d352e5c4865d171d15060348049015e15026a4c2f501663a121d7c3af1fe2046475f4d2783c2077c64a40ab9c2a12540558b218b4a2c82681c1ab197933fe2e785d305c9331e32b8651065619da65dc043223d32de2b180e50fbd328616d8242990b342c65c816517c531ee196828c849700cc0c541738a1a408c0218445003e10a4211855d0ac607fc0b98155049643c25a2c3f306ba408235fc3d712f519ee2dd867b0d7e194a593c8cf168a15a45934c558a9631ba2ccca5107ae2b82210c165084113a6274859919a5308e1f083db12f52c2e02b8b0a983f004c00e812898270074010851f1932111a601c11f021a170a5f8c0431f352f860628090969f00fc7cd4b4d87720dc259ac1d50076074a596c041007a075a589c049061e3bb24d8c28113612c0e0758c1e93530ed414283f9135128e61aa8d3b14712b3607381b69593039c0f781b6956f031401d808c955b29343494aa58c56189c32d862d0a111e6e2ca879a94fb13ac57648919122279c51d8a25136e28c2519c657060e136c8814a0f942a2de24c1c6630c6a18cc5bd46638cc62e0a45cd1650c6a424245ac02105ba0b8c19582f29163155c7e84793877626923a0c2d3060d1a063d387390d02177a1d1c3f3190203b41d883a28e1729341ba46219f6201041d54525823e0dd20b4c6b902d21c2c3ed43a78ba2117431043278cfa149211cc2591f6106ee00f8015024d06860d080fd01fe23da0d0c92301f62842060c4d92139014e1cf805303761e4c7828299034206ec02987931e0a0e9c1cf8055082e07bc11c81b7037a0e8c0e690630d5a16a4193867308ce3e5c14980c083430e9c1b083a30d5a119c0dd80530f263c141cf80550b521d048a081a1043e073414c828505263e5c05584db018122b618f8efc8f270e9c2b84711998e32140b18bf88da7459c51d4137826e2ada2d0c593169110ae5648a30874f06ec81686d30e2208e20ddc053074e0e7c07385a10376072c1bd83390f261abc816902f1d9e0d74215809f024215ca3c9c1bb0396014c2d0857106f506ee2d080e700a606dc0dd81ef06ba1e4c1bd489996a22fb45b247f196da16545c5478d8086049a029c0530086014c1cf80e700aa0a0480945a1873e1d040e5914080a716841cf914100a607bc11c902c8e830e7c8a0857f83de30da029c0530b4222bc0cb8477073e39ac8a081ef04720e8c35682930bd622d43a0857e8b43168438882390f251d063c687d518f51c4673580a703de1c443a081bb06ba1e4e81685708e83440c0ec471186c229f42b845a983f616a22d0c5a10da70e9c357902d0ac20d741b0863f83f606f22d0ce5300a6168472e86cc8b43394c2128053073e015425985a1008a28f431f45a180a60afc2d0863f87461ab423386cc8b430d741b0841503b206ea11cc35d1a05014e1cf805306ba0d8411c81bc874f1a2434883a2847307bc14d841680a7014c5f2902d07460e7c344829b082e07bc0db80e70ae214bc0298be5205a169c2b7839f00aa168414d829505420a1420b8fb103de3a040958fe31e0a22bc31c8ca11a4e2a943884053837e014c816839f05360a541508417039607342b885a71e0a22bc6098c551a4e0e9a029c5a10c7206fc02981f718de03b476e86af0fce418c11c829505360a8420b81cd174a33fc2e490f10efa1a4c2b980230aa610f427886d30e460c4431f8c428e472fc46d9846b1b711b4e7008c0308d637f231fcefd0c1f35445f0846b1a9503066218de51a8237546e48ded1be2369c03482f5009e0c7c0f680c08b431ab4611457b8b9e172431c453d83de088a299c069061a0bb476d43c588f637ec84b423180aa08c218ac3151a990dee8418d1a85ab15a4811413986b6043481c413582721a2c09a8b771d7a0b1c344868b0d5604d42268b50858f141c4c141398d562cda09ac1350d561a2c3448139156e0f5c50c81230a5e0dec2b8413982722b3a117c4970ca104e68b68b770d560f947548139045e1f942ce917107ae289a117c3e5115e1f9209cd16d16ee0f943f281350b2218a40cb8b7722da0f941a886950bda3af43ee897f0fa61f4429987410f8e1cec1ec83c5070618fc3914135a2da2ddc355868b0d1204d409c822f058e113416a853d155a0f644c783d71d32282a29ecb771f5604e216acacb1d5222e41eb904d14650b1e09c813516ee1ab434582d5169a167475e87e5058e2a2216acb771d7a1f443c08e3b0fa61e2c35585a7045e04e48b680010d2a456429e85070b3a0b543878ec10a76196c1f183e50896189414185a11132200c1de8f8b0af636443208acc8b431a1c345801707a23fec32881a704c6404a29ec9ab07b22b0400b8ffb04c232da117c139026a45b45bb853d045e18dc5a6422f8d561a2c344844d045d14f635585750b4e18b479487d10f02183c35586950ad6))) (q (q (ReplayFast.packedGroup 6 0x117c01185190c2e187473f80f50142194c5d98309100503d607a858a8897217422340a188461184050885d08890a2e01c828b00ce014401c828108460a2488383610dae1df42dd851908c22dfc37e844b04de0164647901703063ef407b88a5032e17fc5918b5f0fe2275a2ffcb530c661a6423985ff0f5e1d6a5a9cb7516522d8c4eb859517290a2e211803900a2027451e846108be0a2c30b877c967b383c70e84691c510f1634d83c48efb1df45df43af967a0eba5a5c6931693147428d8022967b10c469d4b318772105a593c5c915ff1e7c66343278ef20c9a57dd16109b63ff247cc3db07ae23e2579cb671676165c5c24aef87be2902170c2e11c721bc2575c09d013215242d74ae983b6078c6554ae78bae0b443294ac785a60c12560c1630a812af626d8f66953f147407b43c983f20f248974a199476167450c4821904239a2543c051006a42d253fc1af14f316948254a77930618e46f74a759bee3e7c6b44a67865243ca532c5d5092e1962518ce730c5504060d0886f02022232517c3db07c225aa511cc23122628561ec88e4942712542c6858f1f521a3432c4a0f83fa0552378c029016e059c02f406d80da0c3437848f581aa13e2003cdf11a8237946ea80071ac922fe6a58b9491531a44288851310763ffa311c68b0d1e188a02ec05d096d18c631885bd0bb9223e16885d71c89222603282b48487175c121487185aa3cc4211902e90b7136c24c485982a203da410cb7f10411e7e3368fd68f0328f43c04787808a3d123c2c24f04b6008a3c1ce8f025d1e063578ef9226d1d7630185aa8da71b4c45f80fd01f6284a369c8a910e20404447464398e23d64658463d853627dc180459384ba3fea29fce33051a0cbc7c5453b8d161a448a244c78c6a24ca215c8f5083f0f5c1ef891086ff03bc8a141378d1e1a2c34890af13ee423431140578ad239cc02b835906be0d8c3478d6d047e196411d841f06fe1b4c2b48e7308be1374801805706b20d7c1b1868f1ada08fc32c868b08c608ec6b7862d083e0dfc09b8a7708963ca43e887810856289c1eb8ac08857141c2ce853a86ff1a3c34584631ade18b4739845f09ba400c728844b0b2610e41bf83c50d661f4471d842b14ea29e453f8a650b2a36c2215d0030856131c1f28ab5157616546d88a9e898f1b0477a8898885728941eb8abe86ff1a6c26386b314fa1f443ed8e3b0f021e8431e842b0b2e3c9429f837f1af518f65438a670b2e33c22c9c62d1ce6117c26e90030896164c34d84c70d661f445418ac51c7618bc1eb8a308c5f0f947924593878a164c6688a1b07ae2ae22d9c5b313da0f6c47745b387be0f5c484459394960f5c55d44c78d36141c2c986b31c0a14ea20fc5691ce635b4231845f09ba015c1ac823f06be0d8c347868b047635bc8018659083e131c5c78d6d08be13741a5844b168e285432144c7a0062b1c1eb8a2e883f18b42b48b5316e62ce454685070d52107c31b8b68883f0d2c2df8ee880af15a47398d6d0d1e194402b43c58d3a1a5c53f4057966215a402b845f02be0f1426385070d36107c26e80a91ada0d2c22585b30b26190c29d8b6105ca1e0c70487c7087610fc2df8af08b672cc42b4815f078a131c20f834b08962ddc283869b0b3a14ec3c187870f161f1c3f6870f0c7a38ba263c41f166e112c02b84c70d3a1a5c53f8a3d087610fc5758b3d09d61d72263c45f09ba394473984c70b2a2d22263cdb115ce10e465a8b3a883f2d0c23185ed0696112c5b885070d36164c29d87830f0e1e143c587c70fb61fb43cf8e31083e1acc2d984c70c6a33c45c0843915f5131e7608c9f063e13ac26343c588c617b422f84b90a42112c1e2885b164e21645b98b930a0e164c350853b0f061e1c3c2878b0fda1e7c7968f25193e41142d9831f03ca02fc44443c59ce6117c26e90031ca20d2c22580570c5e141c1e28a0f16f21a845b0853b15de1e0c21c8ba116d10f1602b8e731ca2117c26e862f015235b42258593078a2d84511843915f90f163508a15147a10ec1e28afe9447164c283834b0896015c5b086430a760b943c18e090f8e10ec2df8af28c5f400c59c862f087638245268abd07ae288a50ac19b0d522a72321c5070b2614ec3c1878b0f8e38c431e86431b4118be3178b4b15d228546cd4b618a0e344484b475d8c6a11c43ae875f0f4e1f6460343c58b2613ac1e24b318ad2117c73984dd1662400c5a84b318ad239cc22f84dd200641d45b28e7308be13748018d6d20722d8c739845f09ba400c0548d6d1ca2015c669843916c22cc488c8b5a99a7400c53e8e191c4a2d843208d9f05ca382421f8cd30c6a2d6a83ac56908be39cc26e9003113140e63478650a05f042c08d80229aa3034c6a843ef83da0fba1d1c3610745402e100913c993f1a8464f50098916445a7f6c0b320e92cbe00e8b2e9fd3130c8994fe781aa444a1d3c6ab074d3f8e0c187ce9f2f07c48a74f8f8776446a68ac0b91a293cc62b490a69e271aac7f64eed89b63e3a170c1c105c13b861d98fe6956f074455b4ac983962b2276ec1f71db93b2e06490c09d7701447984e158a2a3852584c36116112cbe0088b2e9067004441946a58d2e1a92684c35f1a113aae2688ee0801300245ed418983120af2754c0c51fb92ede2868eaf176d05b6062816c8b5316142d44e998082) (ReplayFast.packedGroup 6 0x1abc7644c7d98fa0c127b4c62d0bd610fc69d4f67886a3262410c5cb10413a8675089e09ec714342b34f57842e06948724b218a2a2c82120c2410ca93d5628790b2871b0e341d24f51813202742d64073813201ca7a3c03f03b133fe28786928fd340f43f44329865233fa387c8b70e1d3d1601d83089e5b0ff41ff80a29e4b1a441ca8566991f0054647438d86aa0e340ab80e506e53c567748c3e93e704944f94f03884635b277ccef90a5e10cc6db4ef988762e825a7cb4f096d3ba6021852e9dc708040514ecf87be21ba3b7c6350edd3b0e1ef893497d70d741f98beb19013ab61eb889e9ca30f5c56749f382221f52486c3b10692105a479c9f311e60f5c486481986c23b0a3b7cb671d5a39441d58123163e2e147678ad507e61dbc40c8b5a9d9f08e41ec89c4953f06a454f4e519306290463f8e509d830fec0ab4c7f87e60ec463f4ead92662bbc11c83e1138927ce1ed83df13e53a665848bce9cd328f43be44518b2e1142728c3d715a92bbe577893298070edc63083571d12094412f8825160633642fa8c030b9e04440848e4c99b32c0c66c4e4f8a2e17d2726c3571d120edc12f8e8d18c2391607381289bf3020c222482586ae0edc828466b98ba19ac3368827104a028a0b0c1611bf138f682585151c7a3f42454c123115138f62b98c5f0abf15942af845d089122a6454852e9c730d0c8188ba49c6b0edc8694e31876e3e3c86982590686047c15f8eeb00cd38be335866d014528c62238425096d26de5188fd6833342bc171411d833226da02ac11d00a91b2628386c89c5714342fa4e258a521a4a70cc1f102b538560d183469c1f2b2c32c4a27944e075a704c12318c1085682a844482bb06540c8821502b9381602382b49a230aec15b80391f4d307e09183aa83e707e40f94375983e0dd21eac3491a21000600083d48bff00042ff47ef80021fba5cdc00117352d2e0008b4a969300045a4477d80021df21d7c001075d1876000861c90e300044384db980023a62454c00111511e1600087849b6f00048174a138002284a3c0c0010f0136c60008db8815700040554d5180023542385c0010e15030600080c0982700046094b0380022c0a2e1c0010b8517d600085f4980700046014aad80022ab251cc0011471368600091529b3f00047814d9b8002455a6bdc00120f1356e0008fac9aab0004715499d80022672692c0011a492c560008b149a97000488746f780021bda69dc001200d2ece0008bb29a2300047a8439780020e5a254c00109510d1e00083469a1f000478a4d0d80024042674c0011fe1334e0008d5a996b00046aa4bb580022ed2658c0011c2932ae0008d0c961b000458648278002209a4efc00113bd29360008a4c947b000451e483b800220ea64cc001193130fe0008c3e989f00046274c9d8002404a647c0011e8d31c60009080984700047aa484180022102603c0011ead2efe0008e4c976f00047274ba1800238d25c9c357077641425c0cfc50b192dce1228b7296f3173c7714b738686210a5b4c089060d2b86219843b15c12d861698ce922c1274600081ab13a2125c71e45fd8bfa1dd23a7c74f079640a25a9c4e11e7d1d3e247915d0caa173c3a74b07a0361fe4346848f22ba32742c6402380022d247e6802295c3000422290290366457a568c693159700047b44a6b8ad2410a1f4c00107d1296e03e8ac694af0ef420b47f780021fdc80a82cf1691289e6c481d894330f2c0dc4a178002047c5354a1581ca055a4eecb0702ad2566133830891bf048c4ee8ffe8afb16542be484381120c22417cf81199120661ab8a2a8dfb087c42143d58d222d2416d83d48a0b010c282461f91c60f7c4a6424b8d260f3483d4055877a413c81a861f142a3afc869868b0d1e0d6c1228569049620ec02b8f630dfa015446f882f0d66256440c482f8d361a744174959a1c61f4a40cc3d91031237e31686271305092e1de90d3206a097c219824b0c3e1bf481a825f077a434c219824b142a15a475f88df12031a6c34e895907c2240246fd03504be0ef486984330496187c12283d907b622e446f4a15823a413c4eec6910a5d275e14a90ea905b194432b832b20f51ebe194853a8dfb0f6c50a461f87720474869811d206a0114827835b0c3e1bf43d787d58002008a3d7c11d206a01141dc8ead086610dc125875b92e60f8448646fd8dfa0ee47568ae1023a40d41dc8ead1d7e413c1ad861f0eb5092e08e83b91d7e3abc65e821d03b241b4125475b808a091431a87af1f5a008c21989d709d61f543ad90cf0b22400c03889dc8f5f1ebc41649d794ae1ebe34e88b88eb722e434e895307c223f237ec3b91d5a047475f904f206a09141ad861f0002296c568869d008a008c21b88b91595187e1ac904e8c3b36dc5d945ff921614ac74c44bb9bb237a42358bfc853b343c5c7428b942e2864513423b8ad637ba050c3d712d5014614e80510bfe00e421186d708c2156c2a980a9013a019c0a68ecf0519014601c842305420a4c028828b053202842ff8e330dae2dfc23084490152029c146801d0476304c5db84bb05aa185e0be84168bff028401c842305420a4c028844b050638d430f8e35205e015c29740a1853200e421182a10526014472a80671da6027473f846108be185c1418a8701ea3e4c05040f5a046112a050c42308c2)) (q (ReplayFast.packedGroup 6 0x4945c34b5f8d561a3c5af8a4c970f096418189f720a2096415a8ed300ce435404d853a96f710cc4dc4b5f88ba18aa41dc3550d5a0eb414483a502a239bc41d4b3f82220fa2591c25f00860dda582c9d7224d2bde4f9883b06ed2a4e1ab8f9b17e2097c81b4a6188762932289c3bb149a2982288c3b70d22144c28883e8951f28441eb8ab293230f641ee89f892f30d0c15f40a1814225141ec89ea81430f74050475b8eb60f64766491193220f8448f48e392f224441ec88e292f30f6c1f0897886eb095c1ba4a8181323d5a530cce9003a0fa242bc8571fde214217fc2ff20c904de1db82590686209482881370605064e0c98a172285291e12f90a4924f247c82b892694570f7c4814a17832a03940c9493f89aa19d2170c57705c1226e0d8889b0b1a1a44174489b8362163a43ec89b07b221f23a6c74d20b50f9e1f383d907ae24fa4dcc9c504be09444dc49e78402159a4ecce951455272e348835b0fbd27161b88377023e29324dcca17149a0dca0fec20103fa1592334c4cd0cd10f3e1ab8e791fe60f3a16fc0a505be26e21bac35906e926e61fb8ff492cf0f7c645463387ba2192137c26f0c66260c3168261076e29b24a5c1a7196a10340e9463384de3264319863512ce09bc1928b7b15262e1c34e89b908722bdc4a5825d086e3da45978b5f08f61adc3e9876b1d462f2a4dcc26f0c663b0a4bfcc7d0605259e458826f0c5a18d43198b7b148e36fc5cc85bb0b960c94549834d0d3a2c8c76190cd0d6e13fc28087d3167e2d7c3bc91290a4e232407c83d7177a2ed40419032929718cc1378cc092830f5c1ee89749267252c1ec89f4925b0314182450b824610dc46f852f0a262efa1a8c50b12c509be1a8915904dd1dee130879284df0d4413788eb0ef6005c30f477b86a209bc3bd88eb90123b4446cc43706b227ca3bdc77b0ded23564f283d714c12086130900c8def20844a643518c6a2d9c1a8863504de2e1431a8343064a2a3c3168e370fa61f6c39c87a111aa2b544128a4107be24cc46c8af11086022412286f7184e2d6c07c8c19208923662758cf11b2a16443e68b5a91ab0f6c1eb89331c6229021a8c635138a3a4c00b835090bb2a045fc846d1ba5214e6db82d4835b279c1ee8966828706b40a148378a1a16242c78cff0b4a44ba3f8c92d07c226e2137c26f22b222c413782611f4d1fae130885c8dab1dec41b894c8c3f187c4e587f08c4702941fb87ea898f131c1ec83db07ae2352263c4c712820f7c46c44c787c20f7447543e793b20f744a9426f864a18d45478b1f04de2cec4308e3686a30f84263426f90a618d436a83e7064a2a3c12c8e370fa21cec4128325151e1a5c3168ad506a20f944bf83830cb609bc3118e888dab214c36a86351d7a1f4c3bc88c3148244a458f46d58daa214e31a8b848dab0f9c31a86ab064a18b41de834316ce2904547834d1d7a1f441ef8e3b0e7624cc10e841707c625fc42986d51dea196c137813316b60e9c31182bd056e2c1428a8eba87cf0f9c31a8c031d253ea604d82870d093a4e4e283d915a933661dd83571cf23184128825f0212170c66c497387ae0f744b943e78c6a0f9a6b7c29305520e9260ec43713bd2ef63198ad89777242c09447ab807a01040ec476f8b8e44542118d6e87170afc1c582b88edb146476443258f560c943b7862d1faa1db464c49cb86d20f7430f47ab8c661eac192876f0c5a10fc21b83dd07ae0f7c4e58ad9126a36fc5dd47ab864a1dbc316876d8b8e3f3421b8e92864b1dbc7ea876f0eda0c9464c862d0d5a171c3d54bbb87e632d25c5c3f3082d2c160838a9e864b1dbc31683250b922e6458283dd0c66272a582c76f0c5a17243b686ad0f570a2488a84231d250c963b687ab064a2e2c58283d707be30745dd8ad9126a432c5af4b0597161db45958b25177a2c142288b1697170c940af876d0ede18b435685c70512366488a8ee509be27748428d80864b0da41eb83df0ef60c944538ab312460fcc1a18fc8864b0c943b686331f5a2e2a752cb490b1120662348ea4864b1db43b7862d0d5a171c1448d99222a41cc77284df01460c9440c8fa906ba3ab240cc62d0d5a0a2488a83b510320adc7ffc4231fe132663198a4697771a6435b87d30ef244a2458c77b129a1fc441bc01710430f644fc47f187c223da3bdc3dd07ae187c00b89788edb1dbc53f87f11f9a1abc3168573106e1a342e588211d9234ec7f88c990ef61db42788573007218b445886cc906f1dbc7e6862d17322eec130883697771dbc3168b991f9a3ec441b4a7f8d5e18b42e48ffb156a2e6466d8ff11ab635ec213835d10591fc63b787f104ba09847e688378c663304523476d8c661db45b68bbb17151db63198b6d16462bdc3b68b5e8fe30ed40a6876f0c5a17ac73583e31f9a172c3478cdb0d5e20dc7de87d514fe18cc5c58b5f0fe21f9253fc76f0c5a17ac3478479050a0ed40a68e6b114a29fc051806508160afa41bc62d00c6010c41b82be9f9b18b42e382891e2627847e64ff184c6094c3ea4fcd8c5a2e8c66d82630fa92f5e35b87d30ef21ce45eb836c9f8b0fe41cf40eb81d635c27d6cfab167d3ea63568ee5210a277485d4e69886a39a27d3c5c70c5a17aa1c3c387072a06427cfd07322252ad62e489e087ff0f5c55a414982920ffc1cf4f8187660fec0a4839e9d93) (ReplayFast.packedGroup 6 0x270614e8dee934725b45c748d791ae3a241bb868b0d1e00d45dd48d7876e13fe1568dee82fb13fc0be856f04de235c4d0c3b71bdd266622184f1132b108c36648d789fe05f446e896c8647026c19143bb9272451c76a84f886470294111417d89fe262c19183b909fe09bc4b688d71f6e39e41bb80f9023205f41dd815d0a2610d40468bcb12b326642cf48d7855a0c8e1dc84ff132a0dc47db835911ae057415f83230575064e1dc8b310ad6064a46bc3b9132a0ddc08c80f91cf23edc27f826f12da26840ae85130b3e1f4c3bc843513462adc4ac88d693470d0c47149a189fe26541dc837701f20dc434586911cf23edc137856b0e5e02948a283c50d6641044ccc7d30ef2235e29388d6932b098427f896d13170ee4137823a92db057431c445b86820a3c051845b0c4a3f9c36649618d5a3d3a1c6c3550d5a0e841fd83550d5a0e3240cc9991032271a1ddc09b013203341dd470b86ee046473c870b12b20c0c046809b2289228645083d91105095e6ad842504ae111a3d2c7a5218506660cc84fe92bf11ac7134929968e2d8c2ce8b94914f3de4033812506ed217642e84ba8c8314b421988a684f337ac6ee86411b19089e494880883330edc02a857110f2089c0cc8dee844f089c6ea827917f6108c01c845f013a019a13cc46f09ce3792113c46d08d22fec72a8de4833317b402a81991baa257c5fd8ed3055a0a841588c431a8235946d382270cfa09e24afc46b1bca255e2788899886614445308b3f0a5d066602a87eb1ce618243068ddf1be219046c785d30a221a4c1ab81988b43168444c45d38d1e17442e987ad93e60dca27fc4ff0f59206663c90ec8f5b2dd4468893b168e2ca45ca90d11d6a348227fc3b90ad62e545ba893b168e2ca42cb86a11bda01cc7308de509d62bf427f8b830e160f844e944ff89fe20643d6495389d62bf244ccb3716ee167444c45a197da168444c493981523c5a498c20122c602a4200426b84d624e243cc8bf10f124a62f488d906e123ae14e88eb11b9249e49c83e1139d09ae1ed8ade826f09ac31c8137124d09ae494826b0fe124a613388db91b60dda493ce4d0fe1248669d8a3d21e124463d390ec9213143c44e84250b1d241e83b85c316290c864218b690642451247ec57120850a0e1418a768e171c2c1338371023223f2482c56b1ac91c2e21a8267087a1c2a10dc21b227524061b590c291fb10d452648e19fe22e8a453ca6106e522762878b410c51225e7858a0490ff10dc1bf43758f5e06ac4c3426b86ea0d5c73c8c6119fa09ac722487d993a26ba410d0ad141506868ac825d1041040608081a1114d21e60bf8df08e5b0f5c39648659c660ad2191c323051909d62e0865f04e9208618183091c6640c20a1c3650285201e3458f2481d714ac07541f983f228623d7c01f165d1e4e1e387ae8cfb0c3c6a4463d9466194a299c0b30a6504f605c8b1281bf037c09e41e583ca0832055c5150155188e0098c12893b02f489f43c383c23ed219dc0b906750dfe58689c482bb0eb40ae8239100e31fc471415d875a291c28985d102ba1aac66c845d06fe1dec08a8793043a0f0c15389d716620cc40f98400878708743c98cd9148e144c78983a7050e0a3c77283bb88022cc21bfc3ad02ba336402a826f07761fc446b867d0c2e1d6a0aec3ad148e144c00f8055076e0f0c82681150f2608742b5815d031e0a941bf8b3087870eb402a826f07860eec48087f111ae1acc33e87d30eb61de44e0880887770eec1d643c3876e09bc1ab88251cf231847688901048a03e435987d30ef2127472183c2893b2444493905707c226821e1c77904de0f0c31183e1207e265202ac3b7104201521d6c49d10ca3ec441d83ac893b0edc43289b9003e238424e86ab0a2e11742f1c5730fbd12762f1863d076e2384137886b0ade21fc43c867d1bde18dc43e889707b22ae424e8a5c912f268424e895e90f321e41ec8a59112e127455548799316255c24e887890ff21fc1ec889d1576127452f487f90fe258424e89a291c321942f1863d076e307c0918a0516f620241b98511137214bc2118425048a416433f868b0d1e317c2b88f630b2207ec0de8fd31d0e0a545528b850efe22e2432c63d0bc6219446e875b11ae1fc4137867c91bb0edc130880911b7010c7d248d7945e241c1ec88da90cb219446b883b1f61235e31e85e30fe209bc46b824504c21d6c72186970d3a24141ed8a6291af219428686ab076e0dc41bb835913e611742968cb690cb178c31e83b711c215c4432886ba0323c640ac486590ca0f841ec886b11fa1274484486590ca0f6c43b896d093a254a432c8d711ba127443248e1876e1ab41aa82891d7e0e841d281111d811fc63f883e107b2243a3f8c97707b623822f1c63d002e178a311c9c307c224c22f1c26f18fe300c1e286b30fb61e843e987a70c7a39341db8c6106ae39e47468623159a144407383e904be09441228ed10ae230fc21990030bc616443f88cf115e118f61a18259026e210c4128bb4826f20941a183b721a6096409b863d1f4a1fae4128b868cfb334433e87ac8787248482b8928875b1ab41aa8289075a3afc1d083a5021a0f0a30bc6370fd50eee1dd905121a62e4c12c8343060627dc3d7861705692ef604088f0976b45645c384408c7b00ec01a863d05692e1e1a18e35076e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56422384230d9a12d48a38cef0b1206f40ea8415057d056601d83e90a1604741db8b231331047601d83b702b204742f48435138904760ac803b058a0edc5918639023a21ac4dc8427085210941b48259071a13d42148427003e008417983af21720d5c45a44f592da005c450438d80760edc16281590c72047443588991372109c214842506d20a54841837b1e0a072c0e880f906de163c85c82f312da103425b882f09ca2a745428a710b6e2a321b4c36906f60dc43458e79058a0e341a1829b081620b4417896d11290e361b8868b1cf20b14421882d12da23421b4c3710d160ddc07c8e79137222640e8862d082a2e9441688b512da30b440c89ce82b300ec16283b7164613c41f4850b0bd23a3c2218fb106ee0564211863706d206fc3078199181a337401584211a562adc20a8c530ea61c8a1b4cb230076142c2218423058a3ec4747815906ee147c27881bf06d20dec55b8415056a0a34719830b0c1e1c8c1c68efd08ca2e721f4c8a908810e3660682291b390b1608a82c480770edc01d42df9eb22f12049c7f11c861d6a030c35719fa0b7c566403b8076015428885710a5e0444030802106b20fa2030c03b00aa024c45380990692032c28885710a5e044404e841722c60184067809b0bde43dc2119003071a100473c82ad0e5d0e3601d80550a2215c421b852f06aa323c53b4093812600ec2fd860b16460e3486d83711cf20ddc15f835916162934657852d06820d2421984f50d990e362fd803b04a218941c682bd1646182c04980550a2217bc2ea8823117a3ea446d83570c2a3f5a46dd0990cad208e2ea801f07560d546478d7b0732105c7408cc68c4b2c8c21285ee871b0d241a0828f04a22c8c2fd803b071a17bc00f84230866189441183570d6235ea411c03b012617ec1a0834904a22c8c2f784230866007c84d885d09eb208c27a46258ec218941b988d98a5a1b321c6c341051e09445918093071a00ea45ec2bd031231ec3a8438d80aa0eac1c6811110d2426c475486999020fcc3f5cc6f073d182e12c89788bf7024c01d8b230af617ec86d83711cf20ddc348868b06b2236464e86390c1620b23e1c199115e3872305c3431fae182c15a45fb80761eb4288852f164600ec049826104a217bc21285110c720dbc85c8fd688cb11ac6264199833222f21d6ce7308ca4072171c491014504a64e08be2823b0a241c64093807604a41b8835906ee04943f58fb11cf217bc171805510d614b4212842311b210cc7aa84f101261b344b6811d185a102c20a829b105e0dec434411d910626d44b2897b137e269c08e88e4825300ec09487c304c2255c4c18639182a1b5c2fd4129807601541d681288fd700ec02a87ea914713c436647c380761eb602a85708ea30c8c20b45ef949a1eb20ccc4eb114504de21989f2825306645c7403b80760edc094837706e21a3c3458359150e10942f783b702520dc434781370d1639e4348882c8bdf0edc094837700760dc43478035026e1a2c5dd81831f6239e4469835b0d220d0c87e8ba5082e428c3379029126217ba397c5a1167917be2d08dec825300ec1db8137006e09841288259025200ec12c8f0d0bde04da2f9c4b70be3123428945ef84c211041308065006e28c418ec4f909aa0bcc2894193904e0c7201dc193076e236c01d8261076e17bc53b41298882111c21282f3003e175432b832b025117be0c9856e807717bc0c983b7026e17c41b88e7906ee0afc15a868b1f4a1844305803b174a2de22f8c193026e23741db825f04a209642e78447084a195c00f879f02530b740948c608bdf0edc0c988db076e064c130856f14ee04dc0c98341069217bc2b782a70d9a39cc2e782611fae195c30c8a93213517be8a38fe71b3e3f5a0cac1950be217cc6ed41959abe17bc6b54193948e06547d88b4d149a0d641db81370ea20afc15a819304420864397853f0c711d465238195169a0d641ad868f076e39e409b8343195e0eba22dcc9d1f310ebe64e8656832b291c1db8137075e065415e856b08b6064c11082190a26007c39781891c660cbc46b472f9c5e0a1c7eb84930145116e1db826122561f0a0cac3af148e04dc2b581950432144c1dc83490d9a116c36b41958ad60d0414783af04b2291c1db81371ec2065450b836f08162584397906d1596451c3a890990d9a39cc32b496184c225843e1c983134113d627a84d51b3e383a312c4f510461f0c26a8624877313c47f382f2875f09641288261148e0edc09b82a70af618e41d782210432144c71782f308810ebe20b819307720ebc18ece970cad01367148e4b18ae370470f8d831a62078425f8069061e013418e49c39baa39045fd49c19abe11ac6b143b987722e2c0c949a3a2aa194a4c5c32b05b923ae46b8e5f22aa175473a48d79596194a43ac8d306ed21a643483e110e91c2e69e846b1a7d0c760588f38853b3cf423586d91bb633cc6e8831d15d23f920becbe71ae611ac6bc413782fa04dc14e83b70ade23ac46b429d87721c2c14e8a6d077205f4385856b13810a760be870b04b2262c4934137826e0edc0be829d1f623a2473c82bf05760d641a0828d02ba09aa14ec17d0ad604dc130829d134104de0be870b076e04da385c9a3076e39e40be89c30fe23a243458691076e0d0c38549c392da09aa4d1c17d04c2268a1ddc3bb082d) (ReplayFast.packedGroup 6 0xec1ab8041043a04544d282c50316105c0ec814b0a9600f40e98401149a28fc04d8fd10916023a020c35b0d161a441db803b00820442092c2b50bc6184431c404186b20d5c1ad868f0d16046400383b70076048c502862516f6190c33f824509e2317c7b181fb037a3f4c09282bd02623a1c4c1817f008222fc54a88b91d2504c640188db065e1962092c3b7000e190c1ab83590c4a2814347868b13ae18e4092866d11b504963168007076e2dec4b69085082e08145ba81250f3a1e9c44b8b82824b287c57e4119824a04c408c8007076e0dcc08f810d209a00ec4dc8e4f02b315cc53b4119824a04c41b7835706b6001c1db803b06820d2412f8119043a062c0a581d901460bfc4528b5c8263001c1db803b024638241b98b2316f61114212834106920d6c17f8cb1144d04961db800706e200ec50289a506ee043408cc68b0d22044632185e2812712347cc4007800e00ec1aa86211faa04943578f9a80c3024c5114007824a001c098826104be3d02020ce1712be306a003c1250222001c1db803b02320dcc1b88ed1008209444c1863902b2144c03082bd0312353463d80a92012105c73b875280c300ec1db811906e20dcc0208ed1130618e40ac851304a241441a083491cfa086403083b90be501861e78061114a209a10cc349068218e44c1824500820edc84d815d228e3f9c18e8d9f01261c7449341598ae637ba08cc3b700761a44345835b06ae0d642f18a470a2640240ac82610c72086415e818918f60294054811884330d5c01d835b0d161a442f18a470a26056412c82610c72260c12283b7069208647f3831d0126089e45f8df6843309841db815d8c7221720acc3b706ee1fc421a83410c720a3208cc4170b5a1d4a088c03b0d56049400383b71806044412c825104be04641b986910d1e0d6c52685e3116a05643b09127050e05747cf85f111b5057612b83af02b9056601d8c0304b222d412286170d5618b44eb865b02b2195c7cf815da0e601720accc030c2e11dc246815d17061e9413541198d560dbc58185f5021215cc65b41118076300c35583b706ee0dc4348868f06b60d6433a85e3023205640888341068632bc10c9127075e335210cc3af0431044615a8417050e044210cc341053633542e14125800e0edc3208898822308042004007800e0edc10c835500761abc216862107563ec47ea823904a204948838b7f0222146441982490e350866003803b0d5e0d54310821900aa3ef210cc0071faa049431c84f1000e174c1d541259f6220ec01d400789e20edc01d812506820d2400382270262094412f82a70432142c124c573227210bc6744219876e00ec1b78a4d08b2142c05185730a9e08640c54227800e0edc113825104be108c2f74227800e04c61db864306e1001e254812506820edc11380070f5a0a32003c227095204941a18341076e00ec31682a70c720a6c73c837706e22edc345835b06b241ec2f1811908b6327401d83b706e21a2c1ad85e306ee056466a8e79026219d4278800702be03e40ba824912b222fc49390d716b209e46a38bff016e0a720acc1590acd174e30586cc844f0edc254822709e22172146c37105760d641464227844e18e2254c3b7007612a422e85d30f5a0edc78d83768ba7174c896835b06b22bda254c4a90c2e1102254c125076e00ec2e9912d06b60d6457b80150eb60a3c15384a88eb700ec1db85d3225a1aac02a89cb0a5a0dda092c1250eb6208c40c4093952a024a411c7ad0fe30edc01d8371056a1a44345835918f61fc420b81190a26108c33a475b824a1d6a40cc80908811d6e3ad87ad84c211023adc3b7057e18dc22046759cc63bcc2b1415982ea1572092c3b700760154092837718c22024128867502b21d6a33ace811272105a0acc37704be0dcc526835b04a238d46308159052a200c14383a71ab63e8a0acc37306b61a3c3458c6106ee143402a8b5f1ab620dc0ac8417105a0c8c33a4159949a0d6c5078158824b01541db87ad06b20dbc15a81250fe331ec3a8828c824b1eb40928a4d0d16044401d850d00aa117429687de8f5b04440928055076e00ec1b88ed11c5609443adc63911791d4e39783730d221a2c795472f9de6398c2b245c38d56170c315464396462c2a232c46518a5188e25a9147187918564ca84468c1714b479745fb8c0644e22dbcd2d08d634a2288c64302ce0594631450b9f121b3227ac5cf07d31b8472787d4871b1124882901c86f74404663418f8b9e44b20acc68b16be11743908f62823b224c43a403b876e047401d8159031e04540868123023e234c40f837b1da6019c04d80990692105c25b825706d1063e1db811d00760eac1bb8373054a0d6c1c6841703b2450c0c78ed2871b0874449437b82b20edc08e803b022a047c4698067013602641a4841706d209841f443699f6239e4200411d823a05663d6856a823b00ec0ac83b7023a10d41bf411d807605641db8b7b06d20114223801f084e047451c8a76823b0edc01d82c510d604741bd8f04823b0da4022803b02b20edc5bd8447084a108c21382c5023a1b348a3838c86f70da401d8159076e2dec162886b008a111c2128423084e04741bd81cb0b1e169c2d08ec4871b33bc7628589115d0da601d8159023a0edc1bb810d1ece0edc591803b11be04743118377021a32741b886911cf2)) (q (ReplayFast.packedGroup 6 0x3a3c320427f800e09fc36a820a84ff082c2e4844d0cea2e8c13f837b09220dc4054809d014e34bc28f8c2921623a2c0ea803b008e13d233ac44d085a1a74003820b0d6a17245d1837b0152268c16d862f0cdb1964310c3dd0c4119663e9877907c918be21f843713be1f542968625834e19fa226c0070416113431786f686832e8c2e48e8f0a3e04c404d80a906822c9c8a88425193a3c6c01c81d909eb104c15a444d835609442828e9513b20004226862509ea101c206840b0a7e075401982b48c8710fc60e464181061ac482a87d489d30f74274463387b227ba317c3dd20cd18962e48ca1174609fa310c9bd130a26cc2758d9513a90cf619e8aec8c2f2d941be8b2a8c2b2b141be8ab28c23173469d80831e0101365908eeb009a02ac1a382cd060517d61eb896e8b37265c1be89b289d30f5c4bb43e598022842126c01b14a627e4317824d07ca3bd213ad16b1291093600d8a21145a27e405590c50cb64382105c5e3174a19bc1a1915918b638cc15a8007085a17d427883bd06864564173824d0efe1acc0bf87d90fb60f7c3d987a1101e24bc481893d1026246c49b886f126a287c2758cf104ea1974274859b04163b6c6de45f58bc6316c00382d30855093647b8a03146e223435c84eb041209322f9c039088517c64b38ca68bdf17bc1ef86328bdf21cc1f088668bc7001c30f45d387c2400213fc5c91c6614fc13f89a28b87138480e456d87be25422aad0af20d232bc20b411d91fa049c00e82dd1d2e0472289c48f0806458466384e1014e2e02288c2d30c79023601f808d044e08ba285d109007e1d02254c6ab176512461bd8371015208fc4d1448b891e100c663822709aa0172232c07d010610be717822e885b18b47fd826e801307ac00443cf85a218f21dbcf11076d0f2669d8b4a8777173c4db43b98912028a1dbc2371f7d0ebe5968cbc875713c46f243a595aa2eac5594377a15a26321b9c03f1e010dc609880a906f50da6140828502610d6e890912286b33e1c78885d886af1f5458180e50ac10cf61be8ae484e734cc6c28c1719ce370c1398e06865f1fac1e8432d8ada37ba08acacb022a1f52117cacb045e1f5218ec88901450bfe2708cc685c7325c5d842df8892400c5bf855520d50b16452848f198d0a7662f81d2851b11247bd865084f338bc328426b8a5e408c344877684cf144416f8bb084c311945ce425f8b9e1e7c46d42599692162a12bc7650e2d09460d5851b092e163a124cbad16ed08e62ea8115916a0452113c09b013a19da10cc761052621720c9c66f10c9062632b898b0ca10496219812520ba12443ff41718c7206220b2c0cd0611052e2309105089202a41204125803e049209ccc5f1eea0f4209bc8bf1be904c616e89a2824b125c82e411f83d633e208ec3410ea101562d3805482330a546f74115891a195a088c71f0ac904365cf858a80c3458c20b4055925237b2026c4951fa5010659082e3196100ee20a81d4806b2ff468f81651999001e1db8007007600d47d883550d5e0a4c1d2815104a235ea01ac035000e00ec4dc8021003e010410e8bc3022a26943bd8f8f055a09141528293082e076478983e31d2e00cc4c181d312722ccc7c18a6509163f442c88227152a325445c8b84808326e400a801f000e00ec769811d00ce026c04c8349082e0da420081d504b2005c60181ab1bf600de56589a2806b00dc003803b1da220245db868b0d1e0d645438035030605c43218562806b00d421b8bba806f00dc003803b04b241441a188251c6a1a2c347835911a62a1c20b8041056e31d418490fd127231ec5de8ed318e211740c181fc806f001c0868293054a00dc122803b055a09440268c6106e61a44345868f06b62934789811100aa019408c83c9023e116422481931306018208fc939023e159c10084251e7d047e0a5817b0aba16b480484408233105c19e8e671cca158c4cd844920b9044600382a5006e0474084c0671dae105a026c03b000e0434156825105260a9401b8f0d11a60dbc08886ab130604640af805500ca060c0848ce902e2047c7b785550099047e003803700761594730844104ae017208cc6ab1e1a207c08c84b7026e44d208cc9830c1637ba088c007021a00dc01d825116060dbc088818319d205c421685628223001c086803700760944581836f054a234c20b80671eea026c04c809d0802300c78885ef08c215cc2b1410d86e2001c1bb8035149a0d64345869111a639e401d8041021a0adc20b8c7b065a202c200845d13cd04360208371000e0ddc01a8a4d0076033414c80671e26060c4c18dee80830dc40038377006a29344698e7900760a84158863916be105c22e83310802026489281fc800f01047ea80410c420d5401d86af000e0edc7f58f9a8083001c1db803b0082043443f826702722edc4d28371138a108c34585e2821b01040038f8f0082001c1db803b1372096482883431c62007c28b8a050d160492020c0411012001c1db8041007621fc08a85731da21a2c32189ca8083046400383b700820dcc098810d0396442a086c03b076e001c1b9810d023e04441b8841707ea08642fa81888433145c4204131800e0edc0208373023e048c8268119007604c42b9861507763d947b684d10e5d04c600383b700820dcc08f810d0076044631c8e4f1371010608c8007076e) (ReplayFast.packedGroup 6 0x1e843ec875f0fa617c63b587a708b511e679487d3000e17c423c46158be209ba308c573190d17c6003861f068605ac2154275975e09d22b6c01f0ed9156600e894a8a930c7c334453d8e9e2c1a293c0a9164d13d604e8a1283f337ec0fc44e989d20f7447d44e98ada239a256c3df07ae2452248c16b0e823bac0418491104e2bec3478acb034e407a255c69d14e5129617485ae89230b4c5b083d31e92136c70a448585a63ff48988e2f134511e63d387fd149511c61f1865b1e9111765d58a1088b718c467884eb0ffa16542cb84a5090a11c2226c31304ed0f9e2878b14873b327475243998d5e054428c899a871f044c7a343878cb63dfa1b8cab506550d061da8dee865f1abc197432b887e10dc490408d876602320abc0110242289a019c157068600ca13fc4e9149500ce13f8033065509fe0ab83430bc5082e1ae83f320c6101419741578416055c13f833d8c6e30ca124c3e90faa1a4422e856682af00cc1058007085a0d04124833d06060f2418489f700e20ec415a8ed31d5e3b8408b8fc9043a1a940e983e318761acc6eb801d0fa6055c0de876b0e7e32542c8858908ee12ac55183d71896292a1a8c50d20463ba40dd8ec9024d0d06019820b04920cf4181830907620d047e484171da6073415a8c8113ed0d061fc83f309210cf601982490657001c36a42498066082c1248303061219bc1d882b513ee0fcc754841685670fcc61d4249849200cc105827f11c60d741f99063080a0cbc046c08d056909fe1d8820a849300cc105824904fe0c0c18489f70cde0ec415a427f841600cc471824986ba0fcc6408c8d06120ec48108417018a14f2103c3b1056a0e3c0c5408d8766105c0bb8c3880673f64019820b0b92023421b843f1ff60dec10380a9013a029c1a1829b134642c412488e3185200ea124c3f305b63e8461c420784160ec401985c9011a10dc21f8a3d21e2001c21686a50d661f4471d824904fe05ac1e786430ae23f241f1820702ad09fe2e4837b0152268c053809d04fe30a41b48e8b1c0909fe16d862e84931724019837b013a001c7ee8ba50c3d081e2d086c0823b196c12485a10a1100ce10585c9011a10dc21f8a3d21e23fec003850f04fe081c1d8811d05662a041b48033021a0d242058415035242c43f3811703b10ace28785c9086e10fc51e90f118b60b443ea8643021e06a47ad85708067001c1058ffb0b92023421f8437147a09fc2878207023a06fc1d890f106d20ad40198ccf0ae23b6208ec3b119fe143c878832b19860d0c14d89a305663e0408e432b87620cac5d2866f1d520ad41cc841686570ec41b482b5056602647708046856704347e781b5073e00741fc813082af1f643af815707ae2afc56d8aa91c5a2b4a0abca49144a281c7168a3a811b3a3c28f820b07622e8c2e48ffb085a0234159837b013a029c0ab834305360dc4858835d07e61f9c7a7821d08f21a540ec86b301f2010c3e987d1193a1de471d901d0a4e196c3878b2a82af1724105808d17460acc1bd80a7013a0a342788e8f0762001c216832b174a05ac041904908864074213865b1e3e256c86f86a50d66196419e83e31f9230c402381571e0a1f0a19ec73f07ae2b8a195c20b011a0acc003842d0cda1ae2159ce8f0a3e2e8c2e482b3174a020c824822f05fe008a159d0cb174617241b48340811b082c00382b3011a0d0c30f42b3974617241598ba51fba02741bd42b39d1e147c2e4837b06e2029c159408d9d1e147c5d1832b011a2e92195ce8f0a3e082c1d88ffb067a0a8401c845b045e0cac16e83f31872399c20b433d841617245d1833d0ad6001c3c1851f076210b415a828506a204c46408c6f1e0a17ba1a8c191070e0e7434986a509fa1acc3e987790a4617c219ec28d1d1e147c1d88ce50a2a0d7466b85a3198e023464e8ba500720da415a42b3836e320213fc3f320c60b6c6a5424d842e3f820d0cc5b0686068410e914d1d61082e1058007049a09fc15983c911a909fe003824d11aa093413f820b067a11345378a9714d22a2c54d809715050cf613f824d0416001c00b83e684ff0934216827f14de09c454142b3800e09341a8427f8416093413f800707ce01345378a9b1f5629ea13fc01b0356094478d867e849b001c216827f049a0acc19e91590d3a1ad43e88e3b095a13d41eb8a531772431227acad9158a2b3c571865d1cd912b652583d715b9124628f82e4867b082c13f833d079310dc21f82c9059e0c0c2058e9e867b10b434e827f049a0acc35a87d30ef21dac5d28071067a12ac25683c908f629f45a843c989d62dc2164c9df0faa14b44a542b384fe082c126869d000e10b43d786b50fa61dac22682b3087e10dc28787d51dd6456462d8ba5215e0b2403886b1196211dc2558a0307ae2a9a159c27f049a082c3d7844d0c2217ac003851f1e02366c1b3808307922d242c78589039e07348ac8c5b068605fc35889f71876105c2a4855905660ef43a588cd04e5113677581ab0a0a242422184271a19093613f842d000e082c34e86b5089a1f4471d8eeb003612441eb824d146d12465718aa7158a34dc567444d889a143c13f820b086e172421f804d22b2316c35882d119fe1f54079910d042e0432226c20b04fe006c34e8007085a113435a87d30ef219641eb8614889b082c13f801b000e01345d291590a3e))) (q (q (ReplayFast.packedGroup 6 0x3e04281c10002176c1f18331001e00dc00b862f07ee173c0ac8e9d03f2065c329865b0e7e06b4448834d0fba0f744424037801e0cc41f180850382000449c8ed7126207cc6d88037022a1d3464a828b07ba0f5c5b7897083e7074c0f98dd71ef900de1e2866c801f02140e080010d62003c00b83f50be2344c0e98f23034e00da2f8c10f02422b2c4d182db078e2e84568400f87c60cc41e286b3001e17c2198c3c5010a07040008117199e044c0e981f300fe0cc430b8017034e2b2c0ac461783820004042811703e6333c20084b30f3e19b2198c1c10002021408b81d31e46044c1988017034e0fd401b433183820004042811703a63c8c0f98ccf078a100419884b30caa19b22f8c7d10e76250444589e3143a36444fa411f8be2047c65245f183c6079c665429d9eea0a72042c5f1081a176c0e08001010a17c4179821d01120d0c5d290d9048a096c12784130d721f4c3d387792186292c34080f903ae18840d381ab1f3a21f4611893f0ae62d5c30b46218f4e430c525868107ae212c55842f3843e085c0448343174a436416680a3091226bc68782f3174d17c60e08001010a02240ea85f11e460d0c86c45f183820004042808906862e9420b83bd1aed021604285ad8382005c15bc27f0d7224443e941599c5e0ee2089c1131a25021600081c10bb6021415b821d0b5a173c0ac45ad843a085c10f83b91c5e0566209815887cb195c16d8e331fee381215bc085000207042ed83e50d1e175c2e78d4d0b36101c20582b70f5609b215bc57b056d166e2eb85d51b42391c65a457d891e1dd21f2c08507ca1ae43e987790382000413a859a87cb070400083dd0d721f4c3bc827507c90f6e5b783da8773194c3288f9d077112462d68f1f21dd09d624784030ff206ac44d8b52810b00040e08085040a09d42e78a950d6e1f6c3d0857d0922419a2bec68d091e406c81481cd1eda12da13ac1c1043e085c102800108ba1ae43ed87a10afa1d3413a90450bea251a2bec6b90fb61e84248c3dd07b227c44fe904513dd1176247840322ba062471787ef211e004c663858d21f24372042c001010a24e476b845d0d1a1a1c2e79069152a3e0c35a86550fa6123c319445d88ba24e40e08491022b123c20186751c5e331a042c0010382021403f834914ae17c2042c1c1000215f4310868d0d0e175c2e78085077a105c2aa905f0caa0ce40e98b35020e0452042c5cf152a1ad43e981c1000218cc3469029035217c40428aca8c4315f40e080010bb618841de84170922123c201915d0312138482f823f22d223d45a7462183821244247840322ba06243f7801d03f6261a2bec0010afa0ef420b86210d1a173c80d8a950cb1188600081c10bb612442478403203619d434486911aaa2d3a2bec0010382190431086750923070435c87d30ef21e2c24886b90afa1f4a33ac48f034a1632320c68d0b9e406c54a86410d6d12461ee84908c430704000862103a6261c84a890b0d2a196635a86418fa618ce3bc857d07ba0f5c4b5837d12dd15f63c58779038218cc4a48951128a15f44a346338f161de40e083d90e9a09d44f5857d13dd188631084890ca238bc31983dd07ae003c4ba4633801e24ca310c6b90fa6065c0518aff08ee123c310848f08ee1e2c1ee83d712e225f4807896e8c431e2c3a68275201e18cc4a345f183b207540738d7089230f5c4b7897112fa15f44b5445d8402299c20043a5903a209a000c3a50002294c35c87d30f4e07041eb8ae308ba1ff45c8445d89220b4c22e8245103a209c32085de874b07040008f290fa61f4471d87a70d2e17c450183d7154e0e946688af88be33ca43e986210fb61e843ec875f0be118860008a371e521f4471d87d30f4e070472883a50ffa2dc21d2c49105a60e9422ec4911ff22d8412783651ab50e9612283e30cf6177a000ccbf0c420f8c0e08f29192a1f4c3ec87db0b221e9c3b5875f0f42000432c87cd0d9216546cb859506ef116c50040018c420f8c64a8591038219d410e83a5002e000422e83dd0d2e19fc2ca837688bb1a5c36a8820800306ac80a8b3500010e9622e85db07ae0e9233fd0ad131d19d61f18c950b221a5c0e086750b2a19a4360837707ba19fa360c1ab107a10344c3466988ba0f741eb8bab12d5188665f86690cb21b240e080170d82188436a46318c6232d236acf290fb61e843ec875f0fa61dac3d3845b14051b266ba8a368d8306ac28289d08cb33ca43ed87a10fb21d7c3e9876b0f4e09d422d865907ba25a232ccf290fb61e843ec875f0fa61dac3d3865907b2250a33fcbab141119d66ba88208cdb334413f46698bb6110232cc9f108b627a2320c5bb15f518c616d8e9e8c5f143c57041c18c6a001c0e0863114a512b62568a5287b726ec4ae899f0d9226aa0e0c69719a2001c0e08a4b07be24dc0e0c0070c3e18bc79487d11c7619041ef81c107b5190679487d11c761a5c495892f1cda165432d86c107c63d2421543879cda0e1c3da462f80b6187c215848f22c22d84346853c88e30b4c7fc8afb20e2209a1edca2b13c9070647b8a2d146e0f6c7368ef508e227e2035c8f7145a284451b90bf00d6070482246158a1e100c80d865b1391016e31a8479048a016c8b2447988f2001c0198aee88f3185423c862f0c630f7c49e462f800e294c23cc47907be24bc48d8f290fb6) (ReplayFast.packedGroup 6 0xec41bc82dd1b1e09f478e87351fda369c15282b11a8237bc177832509750eee2b88a7686530ec42b8818d831a29da18dc571076229dc1d883790d5a0a2463f814b031a0fe41fd831b1b1e3a5c5e4832905ca0d0c4ee83bb0f7e18246a889c2863706341fd83b1051235945fd83791e9a3c7477b87350db20c6c68d86f1190e09e43c6431b9e96088c0628da71fda310a0c6c3b105123594356814b18fe17b41bc8dc91b02063418d8c6f068632bc3938cf70e8e363a2f8c2cf1a5d15f6637857c8bc310fc5d043c9925a25fa0fcc2b703f10e8e12e8343074638e428182b504c217c21d1cbcb010e316c3578281050a07e41d182e51a760d746728bea83f3172421e8e68808345643578c5b17961784020814d04c226a45a2882b05ca172455a828d007e110c64e8517010a159a020c5e10686097462d8bcb22b213c408d8e3905020a1430b824d1dd6020c02083c90ae615b40fc8d3b072a1df21e4c37107920b9230bc25d1c720a1414086170da615cc0958c9a8c2f1abc1b883a3065517865e58c5b010e178413089a9168a185c17245e19796021c12e83431086456471c828108721b4c7d285730bc2185e2e48e688a071abc281460f908600ca22ecb49204d0e8e62d83a305c9043612e803322b20d0c62d8bcb1c721174126808305020a148658b49021a0b940d485c9092e1f52101c361040517c603184350fa9178645f817f194516f61b48fc50261022e1028a1e807b00f40454485887200ca11cc239087a1f5219ec6ad0c6e171c6cc82891c22137c19e83d5090a1dba19ec2890b8e1ab431b8b091c223ffc19e45bb8b92100a2d6c495048115f650a81d28ac310d421e8a3c892f125c04280228a571c4c3fd4519935e11dc3aa448587f6054c1cf43fd942a07621a2c35d1ff2407c1fe8509090a0d1452d45098baa069c565878501061d02105cc910d5e082a281c3611d8d136e4d1836921320ad225dc9bf11060824472448d810a400a15bc35f056d11762d3892909e2046c2b88e1c87ff31bc086424386be0a0411b90af04850fde34686911d310f96219843b13bd09ae356814b051209ac1f28279179e1f54211876084f30d84072827887cb00447748691179d0f6e47c89fb07be244a1e7c3cf129e0f644fd43cf87ba1afa089c21d02250ee63f48c9e86630d747fc42f389e2046c4c186391c45046e4a98b748217042c08d8db70f0a28f444742b7849e223a14ed01b08064574814807303f61fba141c145153d09fe80d848f010909e61448c9283232f947b08ac9032109d6244824084c30d7c4d8421b85a2008a101c51910b107e6357856d1336145c3ea41f3859e0062020c0ab0082334a0e0c08302ad06b666a89d6833b045c10d418d85121ab420b8d81108a06720bece83066d05661f987bc829700741af8281179d04d621d8134822b175c1e7408585fe194203fc57d0d1a09d201bc0070001008e41e8022801f02245d282f31aed000631a8000800707640ea8107166500060e08001010a000c04486b90fa61e9c01b8217043e10cc21d800f082a436442182cd048a028c2f090dd091216ec26a8650801f1e9c87681c10002000c0448a4b001e075c20a90d9108608cc1eb87d5034e2b72007c0f9001d00de00081c1010a000c35c87d30f4e4444830811501f2043c219852b21da1f540078acb05a22b9c86c907116d2195c26d8fe71cbe104403385ff046a42e473f84ba801f02245258c210d01000e0e0800f010a00042ed8003002e103420980370baa10ec3184037881a105410f821d042e0ee40ac83e51dda123421d8e9e80070704007821f043a085c04280010bb610cc21d8067006e0adc20a840d0826000c286902300fe052c2e78d01031e1174416907f0966075a0a5c6390296217203fcf6d096a13cc7b2901b144e02a426a801d05ba1952001c15b0ae2000c14189de806f00040e0800f0d721f4c3d390ed010a10ec219821f042e043c0e58ef30a5614b43ea827f159640a4206841309221d3401b899b0f321aac0a54037959600dc7178b56801f07040008085022a176c0078eaf0a1a16b403f862f08663a54318818f053a0fd41fb817d051a268c2488f230aca32ec0e9417d8d0e2b2c2f887f280ff000404281c10b5a1ae43e987a70fa2003c2ed850d1d5e17742dd85bd00fe1aac0c7882d221a123c2598a27035a075429681fb18be158203fc2391d5e052c31c82c500fe07640e98e011da6065c62f865104ce196c46588bb0f1222ca03fc115021e14b431186cd00ce02640de8e9c801f07040008085022a003c03f8017026b10cc31841158242344a03fc085038200042ed82b704721ae43e8811503b2074c03f819720da05f42e78e011fae195c32d8e2f1ada200c0fd8675026a1a242948627031a3b4c3a6874b1156142209ac5cf1fae196c41681350e9a14243c4845107fe0a2a0bec1c1022a074c0ec8085056e1ae43e987a70bb61ac47008503105a331c0538dd6822b000415b8239001e02140e085db022e043c090901915960454295852d02fa123c8b4882c82fb2b2c0df85a70c4606b404c80a70406019c22f81cf0d9a09844e1829f05560abc0be860f1e0e1c8a0d6c1bd03aa3a747008278822b000415b8239010a0704090810f0faa2b2c29580378d621ae43e8882d215e123c46b874d0cb6142414583dd07b5)) (q (ReplayFast.packedGroup 6 0x87c5cd8159039a00ac63f90c900ba20148788573000e0d7401a821d021a432483183f305b631fc1d8802b190207340ac82d9043e2e6c816832500ba20140df8119082a1df40128dc918860c6c6d3405da03a0174271854f14ed01760df85570a96046402e829b0532217202ec03d0542270a01ecdcd1bee311c6d588ad1a8900d61ae802b076231fc003906305b20b6c8648c8107e600f420b8035012211e402e901d1fed017623c83250762105c5f081ef000e196c0b782270cee1fbc11184b902be0e1435286b50fa238ec02e81491b8e36946208de903da0c44156854117f10526135814909d109ae7fb85e91bc6128c62341498ba624642cb891680bb379c6f08c450d7a128c4c483e11239014e494811b1bcd00d601583b118fe418c16c90c900a6194401a8c23096e031402e405382de089c02e403d800e4324238803d069200ac1d8835d20c60b64864805305d2301c1ea84dd00ba11e415282a710b9014e19283b119020fcc6f982a7053611e41cf805317c900f601583b119020fcc2c8803d051e0e7c4c0858917c9014e01583b118fe014a048c007219211c2029c035079d00f62c8834900560ec463f906305b2432401a865102de017423c800708e100d634686870b122faa015c3b118fe418c8648c8107e60efc3278eed067200f4029802b082a024401a802b00a60ec464083f3029100d6003837905360a647fd826b064a11e46fb8dcd1a3e2ff424581ed07e202dc5f28749006a3c24666426b907e09ac3318df684d71aec3318dcc81230de46e58df51a8634740ef831f07d61d1478e8c691ace0a6c7fd8df3064a198a015c053007a32041ae83390762001c83182d921920fcc20b828b187240b401582211736122424a809108f224a46a18da9188a0bd44e9405399020d7419c90631dda193c1d8800707e60efc31d90cb04d63f24086805314860de46f88ded0a563722135cc810346069c83183b105b610541ea84930faa09ac14d838f02b109ae64081a720c60b6c1ae81a307aa124c3ea84d705b20d246cf864f219600f463f83f31ff60ec4003826b021a29dc521805284d70ec4031885c807b418c16d8c81007a069c6ad403d99020d7419c83b118fe001c83182d921920fcc2be8417007a0a2c61c902d052a0a4c233802b04422e6c24a8ac904d60c94238428ba0c6193c1ae82d919022f946728587092a0a2c1108b9a8afb0ec464083f3051e05260ac839f02922f9424a83d48a570c7c26683f10d76199a197c0850b1105661f9835d065e0562288c0eb1a2511c62958cde8327456462d8bcb068609740d081928127172421e82d301263a5423845078a0e16747b8450b8b92006c169851122ba142a2b7c34304ba183a289c2691a49132613482550fa912ee2db8bdc852f1a1c34782971cd50ff6349823701e6356a1fbc0bd05ea0cda1b9c04506e509b6119800704d90f3e289848a8777407c347916087573e642939098870f45642e4915d0806123c28982cd02de26ba196c7d30fa21e2c71d838680db02cc0364329a03a0cb41948d16865b407426b84251ff63e2c11980450b920a3422f881b09522e6440143299a3e11b45e984691a32033c2794317859a0c1a18acc6d17b2058c65642ef8092013c5fa429d9bde0de476982b1055a310c6d38d41061e0c52145c1f107fd05be26a8676821b043419283b1005621a405885711bde05bc76982b1055a2f2c76c81bf098d05be1d880b100560434192828b076205bc12e8e3882df0ec42b88bfb064a37bc7908869081605bc1778c86851715c46f784390bd200ca086c3b1016200ac16e857107620cf408642298c6e0436142805510f2172414e402b816200ac15082931ff60a641d88ed31796082c202810d0ade37bc58083250d7e253a086c3b11ff62f2c1058485079d00ae11480b107620a2c2b7812b17f606fc0868317064a0cb414d8295049a369c6a08a15005633242108d1b081a07446e48c43063732a43f1431787620a2402a8879219617241b4428b81620ec414583250ae210e418b428b81620ec42b88439050b046c1d5422981620ec418d856f17f6321c14283251bde0a6c14a8da70066350405c810110860a2c86588031b1e1cb411442858ade0a24142828107621b4c145887921961724098810d984a043218dc0b1076215c421c904300aa0c9418bc11900650c5633e8c688517169c6f688af051603fc45b8b11141a2c620b7c12b073e31bc0b780e5130d0bbe6b28379073e37246378cf70e4a20346c78d1b195e07c47bb4247848e220a16ec68907ed09f623c83da826f05fc2d38929026d09ae6e68dab17fa37646f98c47199a322418884c903da2b020c6c3791b9a364c644831719f505f66af84c91acd052e1bc8be317e62f1c3928be881630ec42b880b1037e05f41fd83f314ee17b435682890296063413e8ed307fa324c1b081d920a60484033826b06920ab476c427d8762346c16e8d6517f609f405b8343195e0f546c784b906290b760ee81db199231bc67b427d86f215f43df418d876235941f983f906f210246d3830f04f63c7439a818d1da6224c76c418d9aca369c1878bfb056a02e419b82e72132200469c417d87620632058c57107620de418d8ed318860ca41fc83fb07e630dc68d80b1077617b435682890296359413e82e70686369c187817c84fb) (ReplayFast.packedGroup 6 0x1b46b1809d0942128c6b08425157a126c2228d570c7617a48378d3480eb00e404a84a1094635842128075088614b463b4095812a01e61568d3480e700e40618c2f0196342c0668d5900da358c25e804f015a01cc6b0842500f2057c0c18c77038e083403ac16f00ea17a469a40798072030c61780690196342c0668d59015a0ab469a802f05ea03243728079102a1ca42508c77037e182a064c0ad093a1bb46ae830d1aae193433987930c0e180431b8e251f3501ce0618c2f019a35640368d63097a013c056809d094610641568d35005e025417a86e50fc21d8c18684811aae18ec423406d8192033c6178be303da3ebc0398d6b019e034c68580c9185e03546ac80ad0db21b6c36e86e703be35940fc8c77042201b42968e590846139c20780430c32184c2258543027501b65f18049004e01a46af817d08da14b4021849d00da35a46ae8d5701d634d404a8729094206fc0e18e8f214633b2075c0eb0bd2128413682e700f108465f180270422357c23680431ad213c4250809500f234d417382ed0bd209b46ab42119f2635920efc1df1ac9081e25084f083f31b6c37382f71029077e0f081df03ba359c6ae8cb90a96402a0f6c0cf17c6034c68581679aca32140af816718ee039429680071ae105261e58d568277242c6dc40739aca05246af84cb01aa356418980cf17c601240648c2f004e01a40698d0b015a026409d807310621b7477886f102be321450a8c7680e7034c68581e100e6359a09dc0d31a1604ec0f081dd1ace152c65c413b8292357c26580d51ab20c4c0678be300920324617802700d2034c68580ad013220c437686dd0e623bc4378815f190a04ec1fb8c770a8a15440a88d350a5a08dc6bd836f1ae105be2228cbb09421b4463b414981aa356418980cf17c60324617802700d2034c68580ad09ce35947c9854f1ace321426681e11de104ee6858be3190a059c7b98c76826b0874033413183521474814411f80fe005a08ec3090606020c10d411989f226ba089c2cf05b6005a085c07d118a44ea080c0f306cd03de05b8f8481d717a422040918d4e1a7c54e405d8dd60f7440a405589760154236846917b10156691846f17a9014e0128016808315ac53b402b800e00ac029810c805700ac12e83b1000e01040fc803280a700ac2e49159051a2f2c01f8b9904ba0adc1d880531b361f540428427086a10dc4ad80330451014e01583431dc2057c2e49159051a316c1668bcb04ba0ec4012837901b2051402984a1184a0e1c21c8bbd092212cc0dc856b0146377c08f8dd519ee33246f684b90aee106423f813b0e0a1d9a029c14506c2007c0158bcb007e0d0c12e82b707623a3c27885e10216014c07b828302da19bc103402b8b920ec4003802500aa04343578ab5005608e40488ff10a2e044c416402b8762001c02a810d067a2ad453f86af0b920094009802106be39241408243124201741c682d70a8a03ac3088d65053a136c015810080ab17241d8802502320cf41b4811d1f02094c1af8e4905ae04d402a821d11c5015625c8cdb0c5a0d7c72482d704a6089400e85c906d20eb40af83790262169c0de81490cb62fbc0b78053087215ac6f28d651a36377c67b80551bda02fc2d885771dce1cfc5aa40538b4e014a0a4c5a7203a09d472980538066014a098c2d7026216b209ac3d5063904c62ba82d71dda19dc0b78085091a12e42b5851f1baa379468d8ddf1bda128405f85b10832078423f8257042104761d8833d0b9200942de8369026205141fc85271986356c04641198b920ec401289a904c20cf40984113804a08e41d88007021a356c048c371006615cc142405d8faa28f4379402b80560d240558025073206f41ea83430762001c0968acb00ba437c348877d05021f9c20481d280bb417c26c824080570d0c1fd8153005500f631c8983191100ae1d88025187239ac6c08368804b31fc003906305b60fcc01a8025005604640868113196a10d44c1402b806a009464081a7037e00ac1d8835d18fe001c83182d905b60fcc02e8fc9082e04340e686af096e05bc6bd901d0c7200f202ec035004a0d74003906305b60fcc02e83850d5e10542cd877d0a221a4a02ec025006a0ec463f800720c60b6c1f9810d022632d409a84350c7208ea012cc81006a069c865835d00560ec463f819720c60b6c86483f3004a243420b805d0292024435286b50fa61e2c0f6829b22b6047432841ed8b4e16846f94091a1920d7483182db18fe0ec40158035219632040d383f3004a243420b83bf00ba18ec1c2902d02b20a6c6f78a430a962014048414986ba0fcc8318c8121920b6c16c8c7f076200ac01a90cb034e0094486841700ba05242e4901d010a05bc08d8de91bce0a6c494838502b105261ae83f320c6320486482db18fe0ec401580352196069c012890d00ba052449485a705e505261f983b1082e001c1ae90c9070a40b40ac908905360a3c5fe8d1f1a8a091c0b38def1912290c0218aca80bb13c419290b103b2010c56580850efa014a012cc81006a069c0df83b106ba31fc00383f3043a073408681590d5e009402e811994fe260a02ec4f1023208c408d8dc700ba310208cc29b023637a2012c4f1004902461bc829b1be637342958df680bb34fc8548da4804b0c941ae83b107e6001c01a821d021a40b483182d91902)))) (q (q (q (ReplayFast.packedGroup 6 0x3546b240d9881a357206acd63016a025463b802d000a03545f180d91ac2421c84540d981aa01e4739812881ab358c05a809518ee001401780391ed6011c685817b197203546af84bd01b2358421280e100f2037a070c1dd005a106c0b084a108f9037e6b180b50b62359c26c85a919da13ac025809518ee00b4002802f00ee1f5c0f2830b1dc6357206cc4bd009602d401680690946106403b841d0dd21b9437d87030d8e1d8c0818f33069e120429a85390b8a433206acf6b1a1600bc023817b197207746b1809518ee00147c980d51ace39cc2d88d610946106a06ac0b5012a31dc01680050a8e153c6b38cb90196036c38086e70df201dc08284a10a4200e47c44057884615ac2b8852900ae1a4a065c09518ee0014298854f21ce32e2004c02f001213cc0944079801201e46b18099895e01d203cc42509ca14c404a8c77005e04a46b280391d0a3dac0238569088630bc685817b09421b4465c86e90e063cca004c0d51ce614c42248425012a31dc002802f1ace002467680d90132128425784b30072358c6178067005a071405a82d500ee111c37488e10e06051c03c4009884a135c739802f01be39742ba800909e6358a004c531012a31dc002802f09ca12fc0658cb9001213b42d884eb01ba342c61781cd1fb9032e04a854f0196408c2f940df9ce614c422484d7084a025425084af0966358c61780b5097e037465c854f019603b4811803911c2111a06ec069012a31dc002802f01b607ac77f8bdb06161c045cd86e70da2342a04ccbe301aa39cc298809518ee00a40028ced01b2128425784b31ac6032c61780b51972071404c807681b339cc8258e5c81ab42dc6b2405d812a31dc0e3802d000a32e406d805d0a62035437d81050a42241206ac05d012a31dc01786e90da212847c68a351eb9017604a8c7701b6071c01680051e661c0438286f900ba040a069ccb901b6084a067c57721fd033625084a3088600fc61740cb8252153c6b240c989c2028a04ccfdb1bf902566b28099012a15aa04cc0991abe00bc6b28fe317c6032423580cc8193359429880991abe02545f180c91ac63d0c65c80cb1cc6342a065cbe3000a12d461784af1ac211b42618419015e0a8c25080cb08ae3ebc0ee86d908a61bfc3b187c1027e120407080e30d4e170432f87b081972f8c0578027000a1b8a064c09908d6357a063c02f1cc1026602180951e82108c22184a1018e33b40648099003a036407480e51972032c2e386e11209032e0f18423000a1124231846116fe3dec1c68d610a6202a425c8d671bfa15dc380870d0eca067c24183bf05ca435a064c09500863d04211802f0192041c3e78be301961e1c2f38d69121639fc268846f1ac5032e01781070f9e02540218f410196179415d40cb80863d04211890b0bd61834231854d1ac9032604a80431e82108c1bf87d51a7604b46b28095037e031c6768005005e3e4c7f181750302359c5f18cb91a1602dc06f80c9046a44e42b540c98dbe02dc0028f3d1a69031e04a80431e82039c21184430132073c4708fba8133001c09740958a5a359203ccdfd197101d60178e12800b359403a8d0b005e057c04a8d63018e01d4685881100ea342c04a8d631eca01d4685807917c631dc0b18cb903e2001404a8d6302be134c26780991fa2075c07681bd02b2317a063d147044500160af80cb012a358c06784b11ac2128403a8d0b0192073467681d118ee03740df815f02c632e46b280c7015a103420a8d671aba35642628577062202e400240cf812a03362788d6281973b4c5f140c9812a3b2c6b140ad83e202b2063c0751a16057c0f881e71ace02b679b854b01e20ffc2d3409d9cf611bc6b4409982b6001c0864095812a01d420a8d0a812b139403a8d0b02be00bc342804717c604a415a84230f0e3594294852d18ee058c65c806d0a9e39ec231407580ea2f8c03cc15f005e011a03ac059040a059a036c0ef0a9e3e5a017cd6500da358c04e802f00ea35a42378be3019a030c065803908463f7c7c98d59185e342c23085310a9e150c6b385b103c232e4025809506220c4c1868d5d1ad6355c3098fc1078e2c5403c409580da358c25f8069015a09dc3ca84a1094615d472e8d6080f30c4476b8d5c80eb00bc207802f00da358c056809d1ad6130403c8d670b56108c7ef875d0bda17ec30685310a9e32e402581eb00ea2f8c04a8d59018e03446178d0b190a01a42d880c918ee14b4021890b16be02640978d5d037e0c7c07b40c9838e1c5479940998132026c74a8a3d0801025604c809b066a0254617803f018a3a5451e8401082d02560368d631ad60c4c6b381eb00961304056806921f615243cb8d5d0cca18ec3c985331aad01d60368d63098202b406680c3019635646178d0b062601a4787807480f33e4c017c06d1ac602b40948d5f019a030c065804f097a11a46ac8c2f1a1635a403480750dca1b9c0178d6b06261bbc1e181db03ba359c039cced197205ec62a402f819a3564027806d1ac612f40658d0b018630bc03480750dca12746ae87630e5600e404a80731ace00bc6b08fe90aea1c82017c0cd1ab2032c68580c3185e01a424e8d5d084a03246ab802f00f101ce0658d0b03c201ca064c64d0f26160c85c8678805f00bc395806900da358c04e830d20de1f5c1e1863b19da359c2c2849e812b) (ReplayFast.packedGroup 6 0xf8c289405d90c23ca202dc2cb07ea0f4a027c1b300ae013c21a8d250992102c791830280af0fcc02784351a49013e13480871749012e612811e809310ac0008c250ded011e280832c800300bc5088a41000200d61928baa805f00bc01a804700b62902023c02f006a11e412e861f006b00bc01a8a41006610dc12e8ff1021e189437b403580020c9451b802f14061ae43e987d90fb61e9c3b5875f0f42116c529402f806a00bc21c8a4114a628dc0008025064a27e479480470fa21f6c5168e3b0f4239b482283d90cb608144a6843308763f0c573906101ce027a023c1310c2a10ec5654035805e011c529402f8c3e10ac5298049012600d4017404984de3ca452587d30f4e09bc21c90ed1481011e13786971496011c6688a40808f3094458402f806e2902016c21d011207541de8343229a4362006c6990121002604284d9220216941a380a3059a25fa002cd65001a108c017853108be139c6b18d6d0dae00b45f180091a16001403681791c320b7404e4005801a13746b3802d17c614c42738d63017635ac25c809518ee00a40238d6100de001465c81eb009235641898ef08093003426e8d67197207ac0168be3017635ac02480091a16011c6b0806f00961b748a484091ab9012e0168be30176025463b8029000a017a017c04b005e35940168be31ac602ec04a8c77005200340028f931ace3bbc065404b801a012c36b860d0c06015c6b2402f805e395c006404b805a2f8c00680091a16011c6b0809518ee00bc0258d6309a2139c0278cb901aa30bc0578d6501323aac6b384a1098a07ac06580dd0e0233b438680ce809f35a401680e917c5012e6b4802d08de2f8a016cd6500123dac685400d8012342c006804b005a05dc72a402d809600b40df80091a16003404a8c7717c600a46b28179229635ac02780df185e01742508077015a075c20686e51ace317c6ae874306f20fba02ec4f10095013e05780e0805b0024685800d03e200bc11181791ac90036006802d0a62359400480791a1500b6006805d012a31dc65c80db008e35846af84190986013c0048d0b00de01cc38087650dce3fa424085750c7601d46b3857719da02d40df81cd185e00b403b80b300f61b0c6ac82e7044a0b0c6ff8d56816b002468581ef036e00447328d6480eb357c0238d610832130c65c805d00ea115c03987010eca120431d80b50bda05fa05acd5f008e358420c84c31972017403a845700e61c043b284810b8218ec7f487070e92003404a8c7701b6013c0378d6b032a435c32f85f70cba35a41568d3500621b0c112822b016a33b40f185790f8e1cf406383e305660e0c54d40c79aba0f041f640b5809e011c6b0806f012a31dc06d841900621b0c11280091a1607d42618765090218ec7f48575005e023c6ae81e907da0efc6c481b9002204d2047c3cb187501ce65c809518ee0024685800500e501d604a8c770012342c00287570e0a01ce49280d8801b01cc04a8c7717c600a402e8cb901b6011c6b08d5f0832130c02780091a1601bc0028129229635ac0638d6703d6084c00687010e1208943b287590902115c31d90d70cbe3bfc05c80af1ab230bc17d8dfe80e732e46af80091a1614dc6b38f6d0251017602e82071ac50176272804b8012342c03a8d648013025463b8005005e01cc0f0805d1ac6002405f85b1185e012c2508fdd037e083c38c8703011e357c07780d2811f01cc0f0805d1ac616c400280bf001230bc017804b09423f740df820f0e321c0c01f808f0b2208140238d61012a31dc21180cd088a400c0e980b519723ccc29891590dad02d676e80ed1d2a0b2426485f0809701740048c2f01c6012c0248cb9016a2f8a071c07300ba358c2d880bf008e358426281e100de025463b800501c607247c240e380ba0024617803f00e6164404a802f0616038c65c80ef01ca35ac18980eb1ab103be02e8009185e04a405ac0b51da503962118f7b081e137c6b686ab0c26028c2a78553155a1a4c7dc814f01ea3a5411a836681c701740398d630b6202fc0f0809518ee00140728d5901d635ac07187030e32113a071c09518ee036c039800501c503ae18f840b1ab9039604a8c7701b601cc02e8d630b6202fc0238d61098a07840378005089a35ac27787730e06038e79982130a623c0c6af405d80ba011c6b08073098a0784037809518ee00140718be3005202dc0728ced03ee359407585751dba3bc4017830b014613546b5831f063205246ae40eb9f66357c0718be3012a31dc0238d610de21b643b182071fd103a62368d651f66357a072cbe3012a31dc0238d6105c201ca071c0b51ca9017602e80e1985e037e25a84f080e701cc6b240d5896a3e32039cd67008e3584037809518ee00147c98d5f009e130c20c80d51ac6002409480bf08d230bc0398d691da60ac4156817b1ab234d465c803101b6037c6ae86711ad60c4c39b83810d8a1aa422a853506a608b43d48f3a81bf011c6b0806f0f96127439840d5818e359a004c09518ee071c004407383b60774039409989ba13e203cc1870ae1011e6b2809518ee011c61780791ce6026400481c71a1601d67b58128808f00bc25990b11c02097403a80330236358a004c009012a31dc06a80db197200bc02380b582f63592004cbe3012a31dc6b180b5005a001402f86db0dce422c0048d6081ab)) (q (ReplayFast.packedGroup 6 0x10e01390f100861abc0288f53016f101c1d44051804e010c8788009008227dc05b83028023009c357850d0a5a158c38d842316fe143487889071b620042021c0b3004e1abc286815100863c4422287d5215e2da4003805081670ec421f802721e2172c4908151205a002405b825d0b9a018e159830280a300440934027804e0d841af868f00121abc286805100c61f5419584231e623b4c1a183b1082e1e4c1cd839107f20c0c3fa81ad0579018e028802706c20d7c357850d00c61f54211856307260e245c6406386be0d74013852d03b20024780824504ba0d741aa83db06ba0d5419288f31c7e1da2028c35f06ba00241b9402780120d741af8373147a0d7c1ae800910e210540138433064614ec1e44027881a10541af8871082608141ae80090a1a06fc10f80270a5e10cc21b842300a20e7c4fb8303060a05b46c0829513060632028c06705de13c412681bf06c20d7c1ae837905ce04cc1ca854b000a0e74513805100c61a140a5862d0166046c0cc80bb02d202f4051846b0972371467986cb1b1502f605d800506160ccc0bf85ed04f63c7439a846b066e368a059c3791b1a33d43928dc680c70bf471c402788261054126835f081a0d7400486af0a1a07447e38305228a27dc054839f0846009c2a58c4f1e7d009e286852d0ab90026013835f06c2018c64e8007004e1a3c1af83610012018c4ce86af0a1a194432b87d5065614b421190a102e6437c2b1812702a60e4c3f7807d11e21a3c328865705f213841ae8f3f1f8e105a031c0430013002412d806280f7194c42d865680c70024003843b004e0d7413e80238106055c022810b062e02aa004c02706c20d7c1ae868f0a1a00243ea8c9d0846194432b8f31059a00f4011810b1962289c17d805103a602cc2098807056901461b0835d0c7e25540de4023804e0d7c1b080090faa108c798868f193a19442198022807b3b4c0b280668047018c5d282271fb90026013868f06be0d8464e803d0faa0d74011805100f6194439084330a1a14bc2a58f511b020022028c05103ad00f6011802706c20d7c1ae868f0c5200f45138051993a0bf432b403d804e0d7c1b087d50866008c314901706ba1a3c00386af007a0e541c98389193a108c3288657059a0be432d8417040a3a047ca862d07b61ae43ed84ad0f42215434b879b14fa16e201ec02706be0d843ea86af0a1a108c2b34023804e0d841af850d0faa008c0fd842312a9008e013835f06c20d7434781b5037a008c11785850cae0bf43f7821f03b1009e01386af0a1a00f40a68a6b070a15a462c403d800e063c87885c9004e0094028803d02a20ec41a18ba5205a3b4c31c838a807b05443578d6f0762140c14a8983007a33345fe81630159014687885d50f0a1abc2868ad1007e2e92013c6af000e43c42eb85d5004e0d0c2868db715a204840284027a1e2063c07381510b9214c4173857b1306009c05b8379080e10346d58ccd1a3e33ec05e81410e0e1b3c19b830d0626364c3258df6816f102c14b4051837636e47a28126804f0ec481640118022001c095852d06a20ec413c4011803a007c6db8e8f1ebe0044028815f01ce05441bc8ba3076a15b46598ceb0302060c4f08d0717be179405b8efb1a8a009c615846f1d9634fa008c011003a0312028c3b5048a031c1b08151205a140c00f80110f0200743578fcb06ae13747c880510402285c05180d1057d031e1b08151205a091400f8cbb030627842f2840b071503162b085e70ef902d60f98016816707d406440af904e0f42056cead111900be443802f11fe03fc474409f9c1638842fc8d78813b0c044fb82b88133001c04240978a1e38042c74095949609bc86140738c7609bc04b8007111a025403987a71102230c01b90c3048a0f5c020889e812f001c03988810ade3b3c44640958d2e18ec1378b9680e70f6431d82e7000e01ca049c2450081024634e82f0811b0094105407b8a1e01ea043c3b3168902160008a5081031aac124407b803e049203cc25d008101de1928f2880eb1c2c5ef406387620a2471c405781521262020c34302d632048318c7f07e60ec41678417174a073406281ef00ea088c5a2808d00c611e413783b1168a31fc640856b00820d0402b82a10321018e0af816b02fe0b9c45f81371a8e36b46e781b306220cec5ff80630542010469d85ea80eb03140e681ef044605fc03a847909e2046c45f8dea80eb021c21c8ef90c72399415f4073911a0f7443b80170bdd01b682a90c680d7009401b405f8a1e409202ec0450bd5013e0ca8a7480973c8c18240499c5e3172017c0fd01f6276a000c04b1496294c00085c9009228b40178a11146e011c75e404b80960124017863b04de1ae43e987790fb61e843c58001116230940358a52809700bc51b8a11009228b4501809714a50126024804b000200cc12e88b080970124000803304ba012c510802f1b662842025c94d0092294c34b8001006628dc02585910fca13ec4c8861f07c6081412887ab0c61012e4a685151322405430f4049805e28dc024848f000216ec32d85c922ba2844529843d086a0ee4510851519560b1476f86ab0c3a1a4c8578100809309bc000802f1422012402588f714a63ca43e883e11c76253402b89e500ba288402781b114f1013e452804f00b610d482580a3068e16440408eb90612) (ReplayFast.packedGroup 6 0x2d6a00bc017014d02b60038a2d16c6029c2b78d968157085c60240a9928e005451440a7800e24ac1ef8a2c813f001c522409d850e028a04dc2650a4900f62ca803c812f01f4041833106ba3cb480f8afb034e2b2a047d1110061022e1d886108073036c01c4087979a000203bcc73073901b603683ea80eb10f4019406d8e9201b2037c3250d7100e601c838080db00e437a40698ae200242b9405594520f5c561405181fe2f5a026c3dd0be9012e12e84848063001c018402f805e321a021c2d30cd500f675985190f3a401201cc85f007200f4428803700ee218a01ec85f007200f47948862807b001c414885f085a09743e240398fa61edc01c885f10a2215c035883507ae026201cc0070fa61dac41487c500de01a41ef8813184a20e4253884880630024058402183522b2c0d28021085e125a014cafb004f0b4c1d24015800e00541f083dd11ed005601b801505ce014c60f8990802b00541f082e7006e001c1ee83d9004e014c0508db313d9009e4778db311d90056003803705ce005426380870762023200ac03705ce014c19286688027394451b400b802600540eb8089001200c40c98031002600540e98217000e009c355820503ae01f40448eaf0a1a14bc2828029001237e482c8e01012e108c21481551ec63c7c51a83a70c5a275c10a91610072002c03a836b000100e608d8b8300861c442df88ce8063004c00a841303a5009e009801503a6104c009801503ae02240048193002a143400981d7011237e42118eaf0a5e141401484f102b900560098505021e14b400a8acb006200f420981d5004e093c17e8c4f0cad009e009801500121414296810f159600c401e84131f861bf4026863d004e38cc321863918a100c600480310026048c2828015021e2b2c355803920aa17fc026403d8a5a29dc0048439032500e6004850d0d56063c0288366802b00c42968eaf0026141400a8123001200e42199055086e108c3558639114500e6004803100261434091810f0a0a1f5401c8db9215e0c8462d806c80731aac0bf80130a0a043c004852d0faa3abc01c855b1de63dcc7e191471f0e36fc12a803303422e2408d829f013d00e6355817f0026141408780090a5a1f5475780150072029c10b8e7f1f8607f47c38dbf04aa00cc1a181a1117e0a7c13940398026141408787d5007222744528089068e00fa01cc0310a5a002401c89391cfe044201cc6ab02fe14340098505021e002429687d51d5e0054298803d0aca396c2af80391cfd00f60bf80130a0a043c00487d50dfa3abc00a85311ce2398479f8039935e12e47c38dbf04aa00cc1a181a1117e046c14f84131a0a30446718e031afe34543e440318a5a043c009850500121bf4008850d1d5e141400a810f086e108c3ef868b0d5604e405786390aca134c366401591a6019c06181d480270d0c00980150396073c00480238096105a00ac013039e0d0c1828013039e0d0c00a81230396043c5d2803f0f0a0a4415482ab1e26008c0d182cb0062028c06b843309e100c600981cf174a043c3c282ab0552116429684331145008e004836705ca026c05280a909f206f416f8c0b0d99005600981cb039e043c0908acb002a104401f830506122b1c3c2899d059a0a4415482ab09e2035c78980ab037a029c1bd40158026043c0908acb039e3abc0048c5f0a1a00541828657060e235c19f833922aa157c68082370101005600981cb00123c8c5c640138a1a004c214843708660054003852f1d5e002401180311a0244b410a83cd208100c6011801308663abc286852f002a00a421184370012317c0df8639130600c410f81cd06860c047198c50806313c4171805504ce06646a98c0f19c200c421040299ed6019c06181d8804714340098429084610dc2128433002a001c2978eaf0012317c1a1802900463de4449913a80533abc62f8d011ec607ec896821503563c7c582402389e218e44c182e3004600dc2cf885d0fb60a443d080290332099c5b3808b15e100a670d8e0d181e36ec6708d7d00de130c01480b902c604f417588c703d63252011c4f10236303c670816311a1004e7578009011e02d41a18013088a0974278800718be0c24019803d039a046c056835b0629004e004808f016a0d0c003850d0026020c0118045087e00e40e081d90602081417280a9013a1ffc31685890b22166401b86b90fb61e8405b8c950b6a2a2205ac34320c21434297843b1cca0224047803f0faa06a40798c25011200fc86c821f082602d41728c350152046205ac009059a063c0b8408f834e023c21d808920c2267420a803e811f02d400d808e816b069c05d80831bf21f5426482cf016a102c18140bb8686069c3c28308816f2bd450f8b6a811f11146fc8023008a1d02028c237022900fe79a8308804f00842eb82d100f500463ea8e952155002600880b3004e0024357850d076e004412d8289004e1abc01f8151016e140a01fc0271c550046008803f01663e1c4384011807e15a40a6850d0a5e10ec008403f807e014414483b11a21010e08d8b75170616e43d185dc807f4104028802721e218142868d09008600240478e2b007e0acc35782af074100fe01f8308811f1abc0a88203011e0ea2028c0b3004e0024357850d00a210cc87885d9215e08f418184110816456a028c0b3004e0024357835921e1))) (q (q (ReplayFast.packedGroup 6 0x2c01b8343008202c410e819d022e3f247c381d3071e416402a8021166501561a1803100c63f2201ac037006a015403a8ae480ab01bc3e987b700d601ec02a8b250b7e432c00190bd0582418a02ac35d002a01bc3e9878b0f4e0c9480f805500b2065c02f8245000611dc2c085de80f7001c547406b800e2134192807500de1f4c3d38479048a430c003806b1782025203ac01500ea00dc03787d3064a024c87140458866011203ac07b006e01bc3e9807500021e9c1928015010224041eb807f21c5020603d803700de1f4c03a8001064a005434083d7122201fe5b9890e80f70f7c000407580ea01de01b832500de1f4c12290e280eb00541a1884300d6107c000c0070001005600a8037000e01d463f906680eb001c01b806f0fa601d400a89d50f6e293c58782c120c6419a03ac015000e2734035906680db18a40014021835200843ea4067835640543ba805900b61bf4060837480bf14248b0405983560b4c1e9881d09ea209a02bc089000602ac0d5805b0dfa3f0c051840d090e17f2022c43b059100b60168079163e00241df8b8304de2d9c03787db0f422cec34d884f06f22e145798a5508a240ac6c3831f0cc202fc693806c805b2df459280b316862e3c003808500de0d741ef83f3126e2e44633802c807301bc027400580ca013c0228005030e13fa002c017008a1ae43ec875f009e0a4c00282a500b201940af801f0bd211d42398def1a3e36ac25e818502f615ac1878c89199a14c401c4045808a007c02785e91bdd01160328017009e0914022805f0fa61f4439c873b07ba0f7c537834d184e015c07c813302f202441f18417132e3c9c491405786da03e40c5821d124501160328017009e091400f86b90ad61f4c3bc805701f2019c2f380450a4609c427e800300ee21742a3854f0a9a44e403a904b046e03cc040407789e212bc45285891eca43d203acf89114a16aa033c01f0bd2013a032c017009e007c04c82450efe09746a7805107ba2202023c0470005018607f8057864e2f5a026c25d009d005e027801f04ba178c00f806100ae013c00380650bd2336c21b8397021e01341d781a9002d01962b7801e80c3007c2b7805c80af10e400f404f80ae007c019804f184a017600388b080af015c001801f006610d403a8485009e3094216800704e2017202fcf2909561ad202ec0a10c622c5c1f18ba91325015e00f85c9090a3fec019804f184a10b4003807f091e45740c4823f00ae13f428a83c50d6a1f4c81d80a080af100c85c827e809f013c003801f0c3e142c215404f803e001c5d18a95085a1acc3e987b7010a187c1ef8c5b126e24d449e82c117ed00be1be8002805b0b1c00140239d7a2a4200fc023003e00dc4ff4023804600dc5e6801e8047007c01b8343004602240168843007e096c01783d7009e00dc5b3404f8112001c02784e5135e21f456a84251ebe043c2ac404f9d7a1f6c3d086971b2a361c2dc80030b22165c1028d770fee002c55c402f806e2e12011c037170a1a5c1a18037005e09bc4c18b6715e213ac6c38d950b222bcc001800b1c7a1aac825883d1642145408e821d077a08dc2328022805f00dc79487db0f422d9c5788cf115e6002c220401f806e001c520401d800600bc66d805700be00742e4805d193a0cba00ec05700be172402785891ff6162c1fe805d003a01dc41e8e8f003e0a3401586b110a613c442e82a50afe0422027c01d0b920a3402b8ffb009e14fc1498ab509ee2172027c5c900ba007c02b8e8f00c20074027905f044e19dc15e8067014a214c2d7404f8b26018402b805f0b9219442c285c90ca63fec747828d09e200ac032885d009e3b4c44981d5065224d4464820916d9019600f801d10a636dc35885af102e050c2aa4061892a170a02bc5c900ba3fec24785bb22ba08cc5a482ff203500be00191590b92015c017843700ba017c7fd8cdb1fe2019412f80610d560fa448583fd204609647c984f1043101867fd85c900ba015c017843707ce336c7f8806504be39cc03081af00f63adc200407b80ae00bc02f8ffb086e3fc403081af0b92017466d806504be0ff478a84951a020f5420b81870442027415e40619ff6172402e8057005e10dc1f38cdb1fe2019412f8e73092a096403d9115051e205c030407b84b213dc49885af102e07fc20b8e9b054a2362032c5c91d2a12a463987330949015e2e4805d1ff610d4247825f19b6352c5a4853c805f172402e8ffb00be411c2218f890a4e40747cc85890b1e097c1288c6b03f6092c7918e2f0d56186c57584f720da1b340038065186220bc0174055812e1d02026c437087218947f840178b9201ec84c80570755000e00380ad002e01545b18017015a001c001804d0151000e5b1803700de1f6c3d087d90ebe1f4c3b587a7064a001c5b280a7068602d451b8003048a210c1bb4003802e001c5b1803700de1f6c3d087d90ebe1f4c3b587a7064a02b45b280a7012a0ddc1a18007011e003c044821d00063f2205acb63006e01bc3e987a7064a3c2c1a18b63006e01bc3ed87a10fb21d7c3e9876b0f4e0c9400b8b65014e210c1eb8acf08b62a8200bc0ad000e2d8c05380b7002e0d0c05c80b5006e0fcc1d8804106ba3f2408686af1d4208c40ac40b9815a2d8c0358b5a802f02b40038b63002e01ac4d640b796c631fc01b80b5815a) (ReplayFast.packedGroup 5 0xec10e840d007e0f441b280451ae1001600d804f000a00bc26c80590d22013402583d1099200442058083061100be002804f00b61bf401680af102e1a441b28363166a327402c402d80a2014c051401b806a006c2f6802d001e17046128c5b17960b04038802f0c8e1eec010877122390016027805d000a000c218850500210176027805c806f00dc00740038b16000a02ec58d000501662c7800280ab125400140538b46000a028c5a50005013e0d58002809b146c001404b8a3a000a023c515000501063508506807315c41f240378b7e0b0485e4035a2b200c2000c001170500ce0008598806300045c4402f8002046a016c001117d00ae0008b468047000459c402180022bf200fc0011275007600089d2802f00045ba401580022e52009c0011651003e0008b8e8013000454c4005907a000a000c009000a00040038017076201e401283f320c602342028485073e094c0a283968013000400b8037000a00042908015004a00b2002c01500720024002802b00b9002600b8000800b000400b800f000a00040048343000e0054009801f07ae286c00e809e803f003c002800100120d0c003801515722b5c00eca5507c63f24479400f800a00c400040058096000600780050ade00d4002800f0042000407f8007003a15bc095801e8043003c002856f003a3b3c000400f803a00140008007002a0d0c017802110860914007826f0d721f4c0118061163d008e002802f000e008400e800f002a231c03988c08043005400e88c3004601bc3e88e3b0fa600cc3db802f002a0014020834506ba31fc0238b1d004236bc58d4041802a2b52011c02f002a007401187d30082230c58f80478ef2001400e8001000e03fc66290bf09fa019c0014041802a00e656a803387ae0002017c015003a001c095886d003f00740458064803b001400f856f04ba013401983b50746007c002804d0ade007400380790b650076002801f04ba00e43e987791d22007200fc007002a021c00083d7000a00541a183bd043a105c00f83f315a900760028001002a0f7c1eb8343077a007448f8aaf043a105c1f9801e803b00142b78034800b00146a78000800b001c45880530d3a000435b803706f2013c1228bd701f201441eb83dd04c6001c2e4802f0082001444f85ef10f6340c02340058fa61de4002837d0c5a0ef400e402f80a61a7435b800107ba0de401b89d50fa238ec3e98779009e098c129845d005d00161de800480a7017401b802b00020f744b140419b6a000201bc01f006e000400a805312e500de0008015190500d6026825d000e01044264021970a005601a8075002a176c003807708f2)) (q (ReplayFast.packedGroup 4 0x16fc005804f002a016c64086fd005a066c00183e30026017402c859109fa1a44026804b0f52004404d8085069a0022009c0030016013c37e8005104e1364036844080070034007800b009e00541e8869100b2000c01a84770b221914018400d8016013c16983bb07a60154013400b8016003400780130016005400b80191902002200cc02108f6165400280010b7e1a8c012868306961ed41e8879107c61fb477a40138016006a006c2d3203e0f4c34780288017005c0028001002a008c0038085001a003c2df802b0112002c1678019081600fa005c005000200540cb8023000e0214006800f0b7e00ac00585950012004c351834d005d002e0059111007100be2808ea7212500ae007859500121a8c1a68025804211ec7b880410a0200ac0058012801b008c00a85950346065c169802516c23d2423b865b201e1e443f686bd001a00bc01840258a1200a2011c005000200ec011878f0f72418c0128036804700ec0cb8015201e008c23b805f001d00ee01d802120c64444089806907c900ee00a8021007a004a011c47b201e3124604802300162c5a01ac05b0dfa00b40218059000631945e88649018213642e881d5104e12941e9868b224e0bec315829f082d00b6023802d000500be2e7804915f601f41a38304803702240038fc303ae) (ReplayFast.packedGroup 0 0xe021401983df07ba007c00e800b00ae0014000800d001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29453 : (runProg 6 (evenMask 217) (s29453,get4 s29453 0) p29453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h56 h64 h69 h84 h96 h98 h100 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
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
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s29453 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4014,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z751 71),Z5365,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1605 u127 127),Z6849,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2640,(R Z7787 u44 44),Z2640,Z2640⟩⟩,⟨⟨Z289,(R (R Z4781 u56 56) u120 120),Z289,Z289⟩,⟨(R u84 Z945 84),Z5482,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1894,Z7123,Z1894,Z1894⟩,(R u57 Z2946 57)⟩,⟨⟨Z459,Z4957,Z459,Z459⟩,⟨(R Z1123 u94 94),Z5753,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2089 57),Z7380,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3424⟩,⟨⟨Z585,Z5260,Z585,Z585⟩,⟨Z1361,(R Z5859 u127 127),Z1361,Z1361⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7627 u44 44),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4246 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u96 Z801 96),(R (R Z5387 u56 56) u120 120),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R Z1680 u34 34),(R Z6907 u28 28),(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨Z2660,(R Z7845 u44 44),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z328 71),(R Z4824 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1006 84),Z5534,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1924,(R Z7167 u44 44),Z1924,Z1924⟩,(R u57 Z3030 57)⟩,⟨⟨Z484,Z5017,Z484,Z484⟩,⟨(R u71 Z1158 71),(R Z5778 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,Z7454,Z2136,Z2136⟩,Z3498⟩,⟨⟨Z626,Z5279,Z626,Z626⟩,⟨Z1389,Z6733,Z1389,Z1389⟩,⟨Z2423,Z7686,Z2423,Z2423⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4594 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z856 65),(R (R Z5405 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u98 Z1759 98) u100 100),(R Z6996 u28 28),(R (R u98 Z1759 98) u100 100),(R (R u98 Z1759 98) u100 100)⟩,Z2735⟩,⟨⟨(R u7 Z344 7),Z4890,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1023,(R Z5559 u112 112),Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z7241,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z519,Z5194,Z519,Z519⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z5810 u127 127),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z2216,(R (R Z7527 u28 28) u44 44),Z2216,Z2216⟩,Z3591⟩,⟨⟨Z653,(R (R Z5297 u112 112) u127 127),Z653,Z653⟩,⟨(R u30 Z1450 30),Z6759,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u57 Z2518 57),(R Z7728 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3825⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z905 84),(R (R Z5428 u56 56) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1814 u100 100),Z7050,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2839⟩,⟨⟨(R u1 Z401 1),Z4933,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1073 u69 69),(R (R (R Z5584 u56 56) u120 120) u124 124),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u71 Z2023 71),Z7285,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3357⟩,⟨⟨Z547,Z5218,Z547,Z547⟩,⟨(R u121 Z1277 121),(R (R Z5832 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2238,(R Z7591 u28 28),Z2238,Z2238⟩,Z3658⟩,⟨⟨(R u7 Z714 7),(R Z5320 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z6802 u44 44),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2584 u34 34) u58 58),(R Z7756 u28 28),(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4038 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z771,Z5374,Z771,Z771⟩,⟨(R u96 Z1640 96),Z6866,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2645,Z7821,Z2645,Z2645⟩⟩,⟨⟨Z293,Z4793,Z293,Z293⟩,⟨(R u84 Z952 84),(R Z5488 u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1900,(R Z7135 u28 28),Z1900,Z1900⟩,(R u121 Z2956 121)⟩,⟨⟨Z469,Z4970,Z469,Z469⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5761 u112 112),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2097 57),Z7404,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3430⟩,⟨⟨Z591,(R Z5267 u127 127),Z591,Z591⟩,⟨Z1370,(R (R (R Z5866 u56 56) u120 120) u124 124),Z1370,Z1370⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7639 u44 44),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4303 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z817 1),Z5391,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z6939,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2664,(R Z7849 u44 44),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z332 71),(R Z4866 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1010 84),(R Z5541 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7192 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z3034 57)⟩,⟨⟨Z488,Z5025,Z488,Z488⟩,⟨(R u71 Z1169 71),(R (R (R Z5786 u56 56) u120 120) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u98 Z2164 98),Z7472,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3505⟩,⟨⟨Z632,(R Z5284 u127 127),Z632,Z632⟩,⟨Z1393,(R Z6738 u28 28),Z1393,Z1393⟩,⟨(R Z2449 u112 112),(R Z7694 u28 28),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4663 u56 56) u112 112) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z885 u20 20),(R Z5411 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R u98 Z1764 98) u100 100),Z7002,(R (R u98 Z1764 98) u100 100),(R (R u98 Z1764 98) u100 100)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u71 Z364 71),(R (R Z4895 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1050,(R Z5565 u127 127),Z1050,Z1050⟩,⟨(R u7 Z1995 7),(R (R Z7253 u28 28) u44 44),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3323⟩,⟨⟨Z525,(R Z5201 u112 112),Z525,Z525⟩,⟨(R u96 (R u84 Z1225 84) 96),(R (R (R Z5815 u56 56) u120 120) u127 127),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2221,Z7547,Z2221,Z2221⟩,Z3611⟩,⟨⟨(R u30 Z664 30),(R Z5302 u127 127),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1485,Z6772,Z1485,Z1485⟩,⟨(R u121 Z2538 121),(R (R Z7737 u28 28) u44 44),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4736,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z909,(R (R Z5461 u56 56) u120 120),Z909,Z909⟩,⟨(R u36 Z1824 36),(R Z7072 u28 28),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R Z2850 u56 56)⟩,⟨⟨(R u65 Z421 65),Z4937,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1077,(R Z5723 u124 124),Z1077,Z1077⟩,⟨(R u36 Z2035 36),Z7300,(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z3375⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5224,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1288,(R (R Z5841 u112 112) u124 124),Z1288,Z1288⟩,⟨Z2272,(R Z7595 u28 28),Z2272,Z2272⟩,Z3668⟩,⟨⟨(R u7 Z722 7),Z5329,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1572,(R Z6819 u28 28),Z1572,Z1572⟩,⟨(R u98 Z2602 98),(R Z7761 u28 28),(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4110 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z783 u32 32),(R (R Z5379 u56 56) u120 120),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6877,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2649,(R Z7828 u44 44),Z2649,Z2649⟩⟩,⟨⟨(R Z297 u69 69),(R Z4798 u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z998 84),(R Z5498 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1908,Z7153,Z1908,Z1908⟩,(R u121 Z2963 121)⟩,⟨⟨Z476,(R (R Z4976 u56 56) u120 120),Z476,Z476⟩,⟨(R u7 Z1137 7),(R Z5767 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),(R Z7434 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3446⟩,⟨⟨Z596,Z5271,Z596,Z596⟩,⟨Z1378,(R (R (R Z5870 u56 56) u120 120) u127 127),Z1378,Z1378⟩,⟨Z2401,(R Z7649 u28 28),Z2401,Z2401⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4342 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z840 65),(R Z5396 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),Z6964,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u36 Z2669 36)⟩,⟨⟨(R u7 Z336 7),(R Z4876 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1015 84),Z5547,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1954,Z7200,Z1954,Z1954⟩,(R (R Z3069 u124 124) u127 127)⟩,⟨⟨Z492,Z5043,Z492,Z492⟩,⟨(R u71 Z1175 71),(R (R Z5793 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2189,(R Z7484 u44 44),Z2189,Z2189⟩,Z3545⟩,⟨⟨Z641,Z5288,Z641,Z641⟩,⟨(R u96 (R u84 Z1425 84) 96),Z6746,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2463,Z7713,Z2463,Z2463⟩,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4683 u56 56) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z892 84),(R (R (R Z5415 u56 56) u120 120) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1770 36),Z7020,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4901 u56 56) u120 120) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1056,(R (R Z5570 u112 112) u124 124),Z1056,Z1056⟩,⟨(R u71 Z2010 71),Z7272,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3328⟩,⟨⟨Z535,(R Z5207 u127 127),Z535,Z535⟩,⟨(R u57 Z1248 57),(R (R (R Z5820 u56 56) u112 112) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2225,(R Z7557 u44 44),Z2225,Z2225⟩,Z3642⟩,⟨⟨Z689,(R Z5309 u127 127),Z689,Z689⟩,⟨(R (R Z1496 u94 94) u125 125),Z6782,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2547 121),(R Z7748 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3858⟩⟩,⟨⟨⟨Z247,(R Z4749 u124 124),Z247,Z247⟩,⟨Z928,(R Z5471 u124 124),Z928,Z928⟩,⟨(R (R u36 (R Z1839 u34 34) 36) u44 44),Z7080,(R (R u36 (R Z1839 u34 34) 36) u44 44),(R (R u36 (R Z1839 u34 34) 36) u44 44)⟩,(R (R Z2873 u120 120) u127 127)⟩,⟨⟨(R u65 Z428 65),(R Z4945 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u30 Z1084 30),(R (R Z5740 u56 56) u120 120),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z7346,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,Z3385⟩,⟨⟨Z574,(R Z5228 u112 112),Z574,Z574⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R (R Z5847 u56 56) u112 112) u120 120),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),Z7613,(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3677⟩,⟨⟨(R u71 Z736 71),(R Z5333 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1579,(R Z6835 u44 44),Z1579,Z1579⟩,⟨Z2620,(R (R Z7765 u28 28) u44 44),Z2620,Z2620⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4230,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z790 96),(R Z5383 u112 112),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u1 Z1672 1),Z6881,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2656,Z7834,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z320 71),(R Z4819 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1002 84),(R (R (R Z5506 u56 56) u120 120) u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1919 u69 69),Z7158,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u57 Z3020 57)⟩,⟨⟨Z480,(R Z5005 u112 112),Z480,Z480⟩,⟨(R u7 Z1145 7),(R (R Z5773 u112 112) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2125 121),(R Z7448 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3471⟩,⟨⟨Z609,(R Z5275 u124 124),Z609,Z609⟩,⟨Z1385,(R Z6721 u28 28),Z1385,Z1385⟩,⟨Z2409,Z7671,Z2409,Z2409⟩,Z3757⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4543 u56 56) u120 120),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u65 Z849 65),(R (R Z5401 u112 112) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 Z1755 98),(R Z6982 u28 28),(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R (R (R Z2713 u100 100) u120 120) u124 124)⟩,⟨⟨(R u7 Z340 7),(R Z4883 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1019 84),Z5553,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1977,(R Z7217 u28 28),Z1977,Z1977⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z503,(R Z5052 u124 124),Z503,Z503⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5800 u112 112) u124 124),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2209,(R Z7508 u44 44),Z2209,Z2209⟩,Z3564⟩,⟨⟨(R Z649 u69 69),(R Z5292 u112 112),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u96 Z1432 96),Z6751,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7723 u44 44),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3806⟩⟩,⟨⟨⟨Z141,(R Z4713 u124 124),Z141,Z141⟩,⟨(R u84 Z901 84),Z5421,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1802,(R Z7043 u28 28),Z1802,Z1802⟩,(R Z2771 u125 125)⟩,⟨⟨Z387,Z4923,Z387,Z387⟩,⟨Z1064,(R (R Z5578 u56 56) u120 120),Z1064,Z1064⟩,⟨(R u71 Z2018 71),Z7276,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3351⟩,⟨⟨Z543,Z5213,Z543,Z543⟩,⟨(R u121 Z1270 121),Z5824,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2234,(R Z7578 u28 28),Z2234,Z2234⟩,Z3651⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5313,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z6788,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2556,(R Z7752 u28 28),Z2556,Z2556⟩,Z3862⟩⟩,⟨⟨⟨Z270,Z4774,Z270,Z270⟩,⟨(R Z940 u20 20),Z5477,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1874,Z7100,Z1874,Z1874⟩,(R Z2877 u127 127)⟩,⟨⟨Z440,(R Z4950 u124 124),Z440,Z440⟩,⟨Z1103,(R (R Z5747 u56 56) u120 120),Z1103,Z1103⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z7359 u28 28),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3413⟩,⟨⟨Z579,(R (R Z5232 u56 56) u120 120),Z579,Z579⟩,⟨Z1341,(R (R (R Z5852 u112 112) u124 124) u127 127),Z1341,Z1341⟩,⟨Z2313,(R Z7623 u44 44),Z2313,Z2313⟩,Z3708⟩,⟨⟨(R u71 Z745 71),(R (R Z5337 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u96 Z1584 96),(R Z6843 u28 28),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2632,Z7776,Z2632,Z2632⟩,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4022 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z754,(R (R Z5370 u56 56) u120 120),Z754,Z754⟩,⟨(R u96 Z1637 96),(R Z6852 u44 44),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2642,Z7790,Z2642,Z2642⟩⟩,⟨⟨Z290,(R Z4782 u124 124),Z290,Z290⟩,⟨(R u84 Z947 84),(R (R Z5485 u56 56) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1895,(R Z7130 u28 28),Z1895,Z1895⟩,(R u57 Z2947 57)⟩,⟨⟨Z461,(R (R Z4963 u56 56) u120 120),Z461,Z461⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5754 u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2091 57),Z7381,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3425⟩,⟨⟨Z587,Z5264,Z587,Z587⟩,⟨(R Z1363 u28 28),(R (R (R Z5860 u56 56) u120 120) u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2332,(R Z7628 u44 44),Z2332,Z2332⟩,Z3718⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4283,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z806 u112 112),(R Z5388 u124 124),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z6910,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2661,Z7846,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4856 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1007 84),Z5537,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1928,(R Z7169 u44 44),Z1928,Z1928⟩,(R u57 Z3031 57)⟩,⟨⟨Z485,(R (R Z5018 u56 56) u120 120),Z485,Z485⟩,⟨(R u71 Z1161 71),(R (R Z5780 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),Z7469,(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58)⟩,Z3500⟩,⟨⟨Z628,Z5281,Z628,Z628⟩,⟨Z1390,Z6734,Z1390,Z1390⟩,⟨Z2438,(R Z7690 u28 28),Z2438,Z2438⟩,Z3763⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4638 u56 56) u120 120),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z859,(R Z5406 u124 124),Z859,Z859⟩,⟨(R (R u98 Z1760 98) u100 100),(R (R Z6997 u28 28) u44 44),(R (R u98 Z1760 98) u100 100),(R (R u98 Z1760 98) u100 100)⟩,Z2738⟩,⟨⟨(R u71 Z361 71),(R (R Z4891 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1030,Z5560,Z1030,Z1030⟩,⟨(R u7 Z1990 7),Z7243,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3319⟩,⟨⟨Z520,Z5197,Z520,Z520⟩,⟨(R u96 (R u84 Z1219 84) 96),(R (R Z5811 u56 56) u120 120),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2217,(R Z7528 u28 28),Z2217,Z2217⟩,Z3606⟩,⟨⟨Z654,Z5299,Z654,Z654⟩,⟨Z1461,(R Z6760 u44 44),Z1461,Z1461⟩,⟨(R u57 Z2524 57),(R Z7729 u44 44),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3830⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z906 84),(R Z5430 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1815 u100 100),Z7051,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2840⟩,⟨⟨(R u1 Z402 1),(R (R Z4934 u56 56) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1074 u69 69),(R (R (R Z5585 u56 56) u120 120) u127 127),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2024,Z7286,Z2024,Z2024⟩,Z3359⟩,⟨⟨Z548,(R (R Z5219 u56 56) u120 120),Z548,Z548⟩,⟨(R u121 Z1279 121),(R (R (R Z5835 u56 56) u120 120) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2239,(R Z7592 u28 28),Z2239,Z2239⟩,Z3661⟩,⟨⟨(R u7 Z716 7),Z5322,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,(R Z6808 u28 28),Z1553,Z1553⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),(R Z7757 u28 28),(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4042 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z776,(R Z5375 u112 112),Z776,Z776⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6872,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2646,(R Z7823 u44 44),Z2646,Z2646⟩⟩,⟨⟨(R Z294 u69 69),Z4794,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z958,(R (R (R Z5491 u56 56) u112 112) u120 120),Z958,Z958⟩,⟨Z1902,Z7138,Z1902,Z1902⟩,(R u121 Z2957 121)⟩,⟨⟨Z470,(R Z4972 u112 112),Z470,Z470⟩,⟨Z1129,Z5762,Z1129,Z1129⟩,⟨(R u57 Z2102 57),(R Z7413 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3437⟩,⟨⟨Z593,Z5268,Z593,Z593⟩,⟨Z1372,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1372,Z1372⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7645 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4306 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z819 1),Z5393,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1698 65),(R Z6949 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,(R Z7850 u44 44),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4868,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1011 84),Z5542,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),Z7195,(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,(R u121 Z3058 121)⟩,⟨⟨Z489,(R (R Z5033 u56 56) u120 120),Z489,Z489⟩,⟨(R u71 Z1171 71),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u98 Z2171 98),(R Z7479 u44 44),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3517⟩,⟨⟨Z635,(R Z5285 u112 112),Z635,Z635⟩,⟨(R u96 Z1421 96),Z6741,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z7695 u28 28),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4666 u112 112) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z887 u20 20),(R (R Z5412 u56 56) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1765,Z7017,Z1765,Z1765⟩,Z2758⟩,⟨⟨(R u71 Z365 71),(R Z4897 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1051,(R Z5566 u112 112),Z1051,Z1051⟩,⟨(R u7 Z1996 7),(R Z7254 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3324⟩,⟨⟨Z526,Z5203,Z526,Z526⟩,⟨Z1235,(R (R Z5816 u124 124) u127 127),Z1235,Z1235⟩,⟨Z2222,(R Z7548 u44 44),Z2222,Z2222⟩,Z3612⟩,⟨⟨Z679,(R (R Z5304 u56 56) u120 120),Z679,Z679⟩,⟨Z1487,Z6777,Z1487,Z1487⟩,⟨(R u121 Z2541 121),(R Z7738 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4737,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z910,Z5467,Z910,Z910⟩,⟨(R u36 Z1825 36),Z7075,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2863⟩,⟨⟨(R u65 Z422 65),Z4938,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u30 Z1078 30),(R Z5724 u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u36 Z2041 36),(R Z7310 u28 28),(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3376⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z5225,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u30 Z1305 30),(R (R Z5842 u112 112) u127 127),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z7596 u28 28),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3672⟩,⟨⟨(R u7 Z723 7),Z5330,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1574 u32 32),Z6822,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7762 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4111 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z784 u32 32),(R Z5380 u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z6878 u44 44),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2651,(R Z7829 u44 44),Z2651,Z2651⟩⟩,⟨⟨(R Z298 u69 69),Z4803,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z999 84),(R (R Z5500 u56 56) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1909,(R Z7154 u44 44),Z1909,Z1909⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z477,(R Z4977 u124 124),Z477,Z477⟩,⟨(R u7 Z1139 7),(R Z5768 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z7437,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3447⟩,⟨⟨Z597,Z5272,Z597,Z597⟩,⟨Z1379,(R (R Z5871 u124 124) u127 127),Z1379,Z1379⟩,⟨Z2402,(R Z7650 u28 28),Z2402,Z2402⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4358 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z843 65),(R Z5397 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u98 Z1743 98),Z6965,(R u98 Z1743 98),(R u98 Z1743 98)⟩,(R u36 Z2674 36)⟩,⟨⟨(R u7 Z337 7),Z4878,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1016 84),(R (R Z5548 u56 56) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u98 Z1957 98),(R Z7205 u28 28),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨Z493,(R (R Z5044 u56 56) u120 120),Z493,Z493⟩,⟨Z1177,(R Z5794 u124 124),Z1177,Z1177⟩,⟨Z2202,(R Z7485 u44 44),Z2202,Z2202⟩,Z3546⟩,⟨⟨Z644,(R (R Z5289 u56 56) u120 120),Z644,Z644⟩,⟨(R u96 Z1426 96),Z6747,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7714 u44 44),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4686 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z894 84),(R (R (R Z5416 u56 56) u120 120) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u36 Z1771 36),(R Z7027 u44 44),(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1058,(R (R Z5571 u112 112) u127 127),Z1058,Z1058⟩,⟨(R u71 Z2012 71),Z7273,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3337⟩,⟨⟨Z538,Z5208,Z538,Z538⟩,⟨(R u57 Z1250 57),(R (R Z5821 u112 112) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2230,Z7559,Z2230,Z2230⟩,Z3644⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z5310 u56 56) u120 120) u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6783 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2548 121),(R Z7749 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3859⟩⟩,⟨⟨⟨Z263,Z4768,Z263,Z263⟩,⟨Z932,(R Z5472 u127 127),Z932,Z932⟩,⟨(R (R u36 (R Z1842 u34 34) 36) u44 44),Z7088,(R (R u36 (R Z1842 u34 34) 36) u44 44),(R (R u36 (R Z1842 u34 34) 36) u44 44)⟩,(R Z2874 u120 120)⟩,⟨⟨(R u65 Z430 65),Z4946,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1087 30),(R Z5741 u124 124),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z7355 u28 28),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3386⟩,⟨⟨Z575,Z5229,Z575,Z575⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5848 u112 112) u124 124),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R Z7614 u44 44),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,Z3691⟩,⟨⟨(R u71 Z739 71),Z5334,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u96 Z1580 96),(R Z6839 u28 28),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2623,(R Z7766 u28 28),Z2623,Z2623⟩,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4241 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z795,Z5384,Z795,Z795⟩,⟨(R u1 Z1674 1),Z6883,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2657,Z7835,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z321 71),Z4820,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1003 84),(R (R (R Z5507 u56 56) u120 120) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1920 u69 69),(R Z7163 u44 44),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u57 Z3021 57)⟩,⟨⟨Z481,(R (R Z5009 u56 56) u120 120),Z481,Z481⟩,⟨(R u7 Z1146 7),Z5774,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),(R (R Z7449 u28 28) u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3472⟩,⟨⟨Z620,(R Z5276 u127 127),Z620,Z620⟩,⟨Z1386,Z6724,Z1386,Z1386⟩,⟨Z2411,Z7672,Z2411,Z2411⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4573,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z851 65),(R (R Z5402 u112 112) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u98 Z1756 98),Z6985,(R u98 Z1756 98),(R u98 Z1756 98)⟩,Z2719⟩,⟨⟨(R u7 Z341 7),(R Z4884 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1020 84),Z5555,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1981 7),Z7220,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3231⟩,⟨⟨Z514,(R (R (R Z5054 u56 56) u120 120) u124 124),Z514,Z514⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z5804 u56 56) u120 120),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R Z2210 u44 44),(R Z7518 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3572⟩,⟨⟨(R Z650 u69 69),(R Z5293 u112 112),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u84 Z1434 84),Z6753,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2507,Z7725,Z2507,Z2507⟩,Z3808⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4715 u124 124),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u84 Z902 84),(R Z5424 u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1803,Z7046,Z1803,Z1803⟩,Z2825⟩,⟨⟨(R u1 Z389 1),Z4927,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1067,(R Z5580 u127 127),Z1067,Z1067⟩,⟨(R u71 Z2019 71),Z7278,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3352⟩,⟨⟨Z544,Z5214,Z544,Z544⟩,⟨(R u121 Z1271 121),(R (R Z5825 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2235,Z7581,Z2235,Z2235⟩,Z3652⟩,⟨⟨(R u7 Z707 7),Z5317,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z6789 u44 44),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2560,(R Z7753 u28 28),Z2560,Z2560⟩,Z3863⟩⟩,⟨⟨⟨Z272,(R Z4777 u112 112),Z272,Z272⟩,⟨(R Z942 u20 20),(R (R Z5478 u56 56) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1879,Z7102,Z1879,Z1879⟩,(R u57 Z2939 57)⟩,⟨⟨Z452,(R Z4951 u127 127),Z452,Z452⟩,⟨Z1105,(R Z5749 u127 127),Z1105,Z1105⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z7360 u28 28),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3415⟩,⟨⟨Z581,(R Z5233 u124 124),Z581,Z581⟩,⟨Z1353,(R (R Z5854 u56 56) u120 120),Z1353,Z1353⟩,⟨(R (R Z2316 u46 46) u61 61),Z7624,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3710⟩,⟨⟨(R u71 Z746 71),(R Z5338 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u96 Z1585 96),(R (R Z6844 u28 28) u44 44),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2633,Z7777,Z2633,Z2633⟩,(R (R Z3963 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4026,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z758,(R Z5371 u124 124),Z758,Z758⟩,⟨(R u96 Z1638 96),Z6864,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2643,(R Z7791 u44 44),Z2643,Z2643⟩⟩,⟨⟨Z291,(R Z4783 u127 127),Z291,Z291⟩,⟨(R u84 Z948 84),(R Z5486 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1897,(R Z7132 u28 28),Z1897,Z1897⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z462,(R Z4965 u127 127),Z462,Z462⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5758 u56 56) u120 120),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2093 57),Z7391,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3427⟩,⟨⟨Z588,(R (R Z5265 u56 56) u120 120),Z588,Z588⟩,⟨(R Z1364 u28 28),(R (R (R Z5861 u56 56) u120 120) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2336,(R Z7629 u44 44),Z2336,Z2336⟩,Z3719⟩⟩,⟨⟨⟨Z35,(R (R Z4301 u56 56) u120 120),Z35,Z35⟩,⟨Z811,(R Z5389 u127 127),Z811,Z811⟩,⟨(R u98 (R u65 Z1692 65) 98),Z6912,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2662,Z7847,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z330 71),Z4862,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1008 84),Z5538,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R Z7178 u28 28),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,(R u57 Z3032 57)⟩,⟨⟨Z486,(R Z5019 u124 124),Z486,Z486⟩,⟨(R u71 Z1165 71),(R (R Z5783 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7470 u44 44),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3501⟩,⟨⟨Z629,(R (R Z5282 u56 56) u120 120),Z629,Z629⟩,⟨Z1391,Z6735,Z1391,Z1391⟩,⟨Z2440,(R Z7692 u28 28),Z2440,Z2440⟩,Z3775⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4654 u112 112),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z864,(R Z5407 u127 127),Z864,Z864⟩,⟨(R (R u98 Z1761 98) u100 100),(R Z6998 u28 28),(R (R u98 Z1761 98) u100 100),(R (R u98 Z1761 98) u100 100)⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u71 Z362 71),(R Z4892 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1044,(R (R Z5563 u56 56) u120 120),Z1044,Z1044⟩,⟨(R u7 Z1992 7),(R Z7250 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3320⟩,⟨⟨Z522,Z5198,Z522,Z522⟩,⟨(R u84 Z1220 84),(R Z5812 u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2219,(R Z7529 u28 28),Z2219,Z2219⟩,Z3609⟩,⟨⟨Z657,(R (R Z5300 u56 56) u120 120),Z657,Z657⟩,⟨(R Z1473 u61 61),Z6762,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u57 Z2525 57),(R Z7734 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3833⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4734,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z907,Z5455,Z907,Z907⟩,⟨(R Z1816 u100 100),Z7061,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R Z2848 u56 56)⟩,⟨⟨(R u65 Z415 65),(R Z4935 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1075 u69 69),(R (R Z5714 u56 56) u120 120),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2030,(R Z7287 u44 44),Z2030,Z2030⟩,Z3372⟩,⟨⟨Z551,(R Z5220 u124 124),Z551,Z551⟩,⟨(R u121 Z1280 121),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2240,(R (R Z7593 u28 28) u44 44),Z2240,Z2240⟩,Z3663⟩,⟨⟨(R u7 Z719 7),(R (R Z5324 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1566,Z6811,Z1566,Z1566⟩,⟨(R u98 Z2589 98),(R (R Z7759 u28 28) u44 44),(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4046 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z779 u32 32),Z5376,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z6874 u44 44),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2647,Z7825,Z2647,Z2647⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4796 u56 56) u120 120),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z969,(R (R Z5492 u112 112) u124 124),Z969,Z969⟩,⟨Z1903,Z7140,Z1903,Z1903⟩,(R u121 Z2961 121)⟩,⟨⟨Z472,Z4973,Z472,Z472⟩,⟨(R u7 Z1132 7),Z5764,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2112 121),Z7416,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3443⟩,⟨⟨Z594,Z5269,Z594,Z594⟩,⟨Z1373,(R (R Z5868 u124 124) u127 127),Z1373,Z1373⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7647 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4314,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z821 1),(R (R Z5394 u56 56) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1700 65),(R Z6955 u44 44),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2666⟩,⟨⟨Z334,(R Z4869 u112 112),Z334,Z334⟩,⟨(R u84 Z1012 84),(R Z5544 u112 112),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),Z7197,(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,(R u121 Z3059 121)⟩,⟨⟨Z490,(R Z5036 u112 112),Z490,Z490⟩,⟨(R u71 Z1172 71),(R Z5789 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u98 Z2177 98),Z7481,(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3519⟩,⟨⟨Z637,Z5286,Z637,Z637⟩,⟨(R u84 Z1422 84),Z6743,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7696 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4670 u112 112) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z888 u20 20),(R Z5413 u124 124),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u36 Z1767 36),(R Z7018 u44 44),(R u36 Z1767 36),(R u36 Z1767 36)⟩,Z2761⟩,⟨⟨(R u71 Z366 71),(R (R Z4898 u56 56) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1053,(R Z5568 u112 112),Z1053,Z1053⟩,⟨(R u7 Z1997 7),(R Z7255 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3325⟩,⟨⟨Z529,(R (R Z5205 u56 56) u120 120),Z529,Z529⟩,⟨(R u57 Z1239 57),(R Z5817 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2223,Z7549,Z2223,Z2223⟩,Z3613⟩,⟨⟨Z680,(R (R Z5307 u56 56) u120 120),Z680,Z680⟩,⟨Z1490,Z6779,Z1490,Z1490⟩,⟨(R u121 Z2542 121),(R Z7739 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4745,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z915,Z5469,Z915,Z915⟩,⟨(R u36 Z1828 36),Z7077,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2864⟩,⟨⟨(R u65 Z424 65),Z4942,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1079,(R (R Z5729 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u36 Z2048 36),(R Z7322 u28 28),(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3382⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5226,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5844 u56 56) u112 112) u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2291 u112 112) u124 124),Z7598,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3674⟩,⟨⟨(R u7 Z725 7),Z5331,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1577 u32 32),(R Z6829 u28 28),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2613,(R (R Z7763 u28 28) u44 44),Z2613,Z2613⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4210,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z785,(R Z5381 u127 127),Z785,Z785⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z6879 u44 44),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2652,Z7830,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z317 7),(R Z4811 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1000 84),(R Z5502 u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1911,Z7155,Z1911,Z1911⟩,Z3018⟩,⟨⟨Z478,(R Z4978 u127 127),Z478,Z478⟩,⟨(R u7 Z1141 7),(R Z5770 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2121 121),Z7439,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3469⟩,⟨⟨Z598,Z5273,Z598,Z598⟩,⟨Z1381,(R (R (R (R Z5872 u56 56) u120 120) u124 124) u127 127),Z1381,Z1381⟩,⟨Z2404,Z7667,Z2404,Z2404⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4411 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z845 65),(R Z5399 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1744 98),Z6975,(R u98 Z1744 98),(R u98 Z1744 98)⟩,(R u36 Z2680 36)⟩,⟨⟨(R u7 Z338 7),(R (R Z4880 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1017 84),Z5551,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u98 Z1963 98),Z7208,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z496,(R (R Z5048 u56 56) u120 120),Z496,Z496⟩,⟨Z1182,(R Z5796 u112 112),Z1182,Z1182⟩,⟨Z2204,(R Z7491 u28 28),Z2204,Z2204⟩,Z3547⟩,⟨⟨(R Z646 u69 69),(R Z5290 u124 124),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u84 Z1428 84),Z6749,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7715,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4698 u56 56) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,(R (R Z5417 u124 124) u127 127),Z897,Z897⟩,⟨(R u36 Z1773 36),(R Z7031 u44 44),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u71 Z370 71),Z4921,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1060,(R (R Z5574 u56 56) u120 120),Z1060,Z1060⟩,⟨(R u71 Z2013 71),(R Z7274 u44 44),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3339⟩,⟨⟨Z540,Z5211,Z540,Z540⟩,⟨(R u121 Z1265 121),(R (R Z5822 u112 112) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2232,(R Z7561 u44 44),Z2232,Z2232⟩,Z3645⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z5311 u56 56) u120 120) u127 127),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6786,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2550 121),(R (R Z7750 u28 28) u44 44),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3860⟩⟩,⟨⟨⟨Z268,Z4769,Z268,Z268⟩,⟨Z935,Z5473,Z935,Z935⟩,⟨(R (R u36 (R Z1844 u34 34) 36) u44 44),Z7090,(R (R u36 (R Z1844 u34 34) 36) u44 44),(R (R u36 (R Z1844 u34 34) 36) u44 44)⟩,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨(R u65 Z431 65),Z4948,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1088,(R Z5742 u127 127),Z1088,Z1088⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7357 u28 28),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3388⟩,⟨⟨Z576,Z5230,Z576,Z576⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R (R (R Z5850 u56 56) u112 112) u120 120) u124 124),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2295,Z7615,Z2295,Z2295⟩,Z3696⟩,⟨⟨(R u71 Z740 71),Z5335,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u96 Z1581 96),(R Z6841 u28 28),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2629,(R Z7767 u28 28),Z2629,Z2629⟩,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4242 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z796 96),Z5385,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u1 Z1675 1),Z6894,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2658,(R Z7843 u44 44),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z322 71),Z4822,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1004 84),(R (R Z5508 u124 124) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1922 u69 69),Z7165,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u57 Z3022 57)⟩,⟨⟨Z482,(R Z5011 u127 127),Z482,Z482⟩,⟨(R u7 Z1148 7),Z5775,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),(R Z7450 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3489⟩,⟨⟨Z621,Z5277,Z621,Z621⟩,⟨Z1387,(R Z6727 u44 44),Z1387,Z1387⟩,⟨Z2413,(R Z7678 u44 44),Z2413,Z2413⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4575,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z853 65),Z5403,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 Z1757 98),(R Z6988 u44 44),(R u98 Z1757 98),(R u98 Z1757 98)⟩,Z2731⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4886 u56 56) u112 112) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1021 84),(R Z5557 u124 124),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u7 Z1984 7),Z7222,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z515,(R (R (R Z5055 u56 56) u120 120) u127 127),Z515,Z515⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R Z5806 u127 127),(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R Z2212 u44 44),(R Z7524 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3574⟩,⟨⟨(R Z651 u69 69),(R (R (R Z5295 u56 56) u112 112) u120 120),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z6754 u28 28),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u57 Z2509 57),Z7726,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3823⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R (R Z4722 u56 56) u120 120) u124 124),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u84 Z903 84),Z5425,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1805,Z7048,Z1805,Z1805⟩,Z2836⟩,⟨⟨(R u1 Z392 1),Z4928,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1070 u69 69),(R (R Z5581 u56 56) u120 120),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2021 71),(R Z7283 u44 44),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3353⟩,⟨⟨Z545,(R Z5215 u112 112),Z545,Z545⟩,⟨(R u121 Z1274 121),(R Z5827 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2236,(R Z7588 u28 28),Z2236,Z2236⟩,Z3653⟩,⟨⟨(R u7 Z710 7),Z5318,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6791,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),(R Z7754 u28 28),(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,Z3864⟩⟩,⟨⟨⟨Z287,Z4778,Z287,Z287⟩,⟨Z943,(R Z5479 u124 124),Z943,Z943⟩,⟨Z1883,Z7113,Z1883,Z1883⟩,(R u57 Z2940 57)⟩,⟨⟨Z453,Z4952,Z453,Z453⟩,⟨Z1108,(R (R (R Z5750 u56 56) u120 120) u124 124),Z1108,Z1108⟩,⟨Z2083,Z7377,Z2083,Z2083⟩,Z3417⟩,⟨⟨Z583,(R Z5234 u127 127),Z583,Z583⟩,⟨Z1355,(R (R Z5857 u56 56) u120 120),Z1355,Z1355⟩,⟨(R (R Z2318 u46 46) u61 61),Z7625,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3712⟩,⟨⟨(R u71 Z748 71),(R Z5339 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1590,(R Z6846 u28 28),Z1590,Z1590⟩,⟨Z2635,(R Z7778 u44 44),Z2635,Z2635⟩,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4030,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z765,(R Z5372 u127 127),Z765,Z765⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z6865 u44 44),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2644,(R Z7793 u44 44),Z2644,Z2644⟩⟩,⟨⟨Z292,Z4784,Z292,Z292⟩,⟨(R u84 Z950 84),(R Z5487 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1899,(R (R Z7133 u28 28) u44 44),Z1899,Z1899⟩,(R u121 Z2955 121)⟩,⟨⟨Z467,Z4969,Z467,Z467⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5760 u127 127),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2095 57),(R Z7401 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3428⟩,⟨⟨Z590,(R Z5266 u124 124),Z590,Z590⟩,⟨Z1369,(R (R Z5863 u56 56) u120 120),Z1369,Z1369⟩,⟨Z2339,Z7636,Z2339,Z2339⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4302 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z814 1),(R Z5390 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z6925,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2663,Z7848,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4865 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1009 84),(R (R Z5539 u56 56) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z1946 u34 34) u46 46),Z7181,(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,(R u57 Z3033 57)⟩,⟨⟨Z487,Z5023,Z487,Z487⟩,⟨(R u71 Z1167 71),(R Z5784 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),Z7471,(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58)⟩,Z3503⟩,⟨⟨Z631,(R Z5283 u124 124),Z631,Z631⟩,⟨Z1392,Z6737,Z1392,Z1392⟩,⟨(R (R Z2448 u112 112) u127 127),(R (R Z7693 u28 28) u44 44),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3776⟩⟩,⟨⟨⟨Z88,(R (R (R Z4662 u56 56) u112 112) u120 120),Z88,Z88⟩,⟨Z882,(R (R Z5409 u56 56) u120 120),Z882,Z882⟩,⟨(R (R u98 Z1762 98) u100 100),(R Z6999 u28 28),(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u71 Z363 71),(R Z4893 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1046,(R Z5564 u124 124),Z1046,Z1046⟩,⟨(R u7 Z1993 7),(R Z7252 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3321⟩,⟨⟨Z523,Z5200,Z523,Z523⟩,⟨(R u96 Z1222 96),(R (R (R Z5814 u56 56) u120 120) u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2220,(R Z7530 u28 28),Z2220,Z2220⟩,Z3610⟩,⟨⟨Z663,(R Z5301 u124 124),Z663,Z663⟩,⟨Z1484,(R Z6769 u28 28),Z1484,Z1484⟩,⟨(R u121 Z2535 121),(R Z7736 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3835⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4735,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z908,Z5456,Z908,Z908⟩,⟨Z1817,Z7063,Z1817,Z1817⟩,(R Z2849 u56 56)⟩,⟨⟨(R u65 Z418 65),(R Z4936 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1076,(R (R Z5722 u56 56) u120 120),Z1076,Z1076⟩,⟨(R u36 Z2031 36),(R Z7289 u44 44),(R u36 Z2031 36),(R u36 Z2031 36)⟩,Z3373⟩,⟨⟨Z557,(R Z5221 u127 127),Z557,Z557⟩,⟨Z1282,(R (R (R Z5840 u56 56) u112 112) u120 120),Z1282,Z1282⟩,⟨Z2241,(R Z7594 u28 28),Z2241,Z2241⟩,Z3666⟩,⟨⟨(R u7 Z720 7),(R Z5326 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1571,(R Z6814 u44 44),Z1571,Z1571⟩,⟨(R u98 Z2596 98),(R Z7760 u28 28),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4109 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z780,Z5378,Z780,Z780⟩,⟨(R u96 Z1649 96),Z6876,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2648,(R Z7827 u44 44),Z2648,Z2648⟩⟩,⟨⟨(R Z296 u69 69),(R Z4797 u124 124),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z997 84),(R (R Z5496 u56 56) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1905,Z7152,Z1905,Z1905⟩,(R u121 Z2962 121)⟩,⟨⟨Z473,Z4975,Z473,Z473⟩,⟨(R u7 Z1135 7),(R (R Z5765 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),Z7427,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3445⟩,⟨⟨Z595,(R Z5270 u112 112),Z595,Z595⟩,⟨Z1375,(R (R (R Z5869 u56 56) u120 120) u124 124),Z1375,Z1375⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7648 u28 28) u44 44),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4334,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z823 1),(R Z5395 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),(R Z6961 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2668⟩,⟨⟨(R u7 Z335 7),(R Z4875 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1014 84),Z5545,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u98 Z1951 98),(R Z7198 u44 44),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u121 Z3060 121)⟩,⟨⟨Z491,(R (R (R Z5039 u56 56) u112 112) u120 120),Z491,Z491⟩,⟨(R u71 Z1174 71),Z5790,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7483 u44 44),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3521⟩,⟨⟨Z638,Z5287,Z638,Z638⟩,⟨Z1423,(R Z6744 u44 44),Z1423,Z1423⟩,⟨(R (R Z2452 u112 112) u127 127),Z7698,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4681 u56 56) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z891 84),(R Z5414 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1768 36),Z7019,(R u36 Z1768 36),(R u36 Z1768 36)⟩,Z2764⟩,⟨⟨(R u71 Z367 71),(R Z4899 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1054,(R (R (R Z5569 u56 56) u112 112) u120 120),Z1054,Z1054⟩,⟨(R u71 Z2007 71),Z7258,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3326⟩,⟨⟨Z532,(R Z5206 u124 124),Z532,Z532⟩,⟨(R u57 Z1244 57),(R Z5819 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2224,Z7550,Z2224,Z2224⟩,Z3627⟩,⟨⟨Z683,(R Z5308 u124 124),Z683,Z683⟩,⟨(R (R Z1495 u94 94) u125 125),Z6780,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2544 121),(R Z7740 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4748 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z917,(R (R Z5470 u56 56) u120 120),Z917,Z917⟩,⟨(R u36 Z1837 36),(R Z7078 u44 44),(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R (R Z2872 u120 120) u127 127)⟩,⟨⟨(R u65 Z427 65),Z4943,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1082,(R (R Z5736 u112 112) u124 124),Z1082,Z1082⟩,⟨(R Z2054 u56 56),Z7325,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3384⟩,⟨⟨Z573,Z5227,Z573,Z573⟩,⟨Z1322,(R (R Z5845 u112 112) u124 124),Z1322,Z1322⟩,⟨(R (R Z2292 u100 100) u124 124),Z7612,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3675⟩,⟨⟨(R u71 Z733 71),Z5332,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1578 u32 32),Z6832,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2619,(R (R Z7764 u28 28) u44 44),Z2619,Z2619⟩,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4226 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z787 96),Z5382,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z6880 u44 44),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2655,Z7832,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z319 71),Z4816,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1001 84),(R (R Z5503 u56 56) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1914,Z7156,Z1914,Z1914⟩,(R u57 Z3019 57)⟩,⟨⟨Z479,Z5003,Z479,Z479⟩,⟨(R u7 Z1143 7),(R (R (R Z5771 u56 56) u112 112) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2123 121),(R Z7446 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3470⟩,⟨⟨Z599,(R (R Z5274 u56 56) u120 120),Z599,Z599⟩,⟨Z1384,Z6716,Z1384,Z1384⟩,⟨Z2407,Z7668,Z2407,Z2407⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4542 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z847 65),(R (R (R Z5400 u56 56) u112 112) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1746 98),(R Z6978 u44 44),(R u98 Z1746 98),(R u98 Z1746 98)⟩,(R u84 Z2696 84)⟩,⟨⟨(R u7 Z339 7),(R Z4882 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1018 84),(R Z5552 u112 112),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7210,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z499,(R (R Z5051 u56 56) u120 120),Z499,Z499⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R (R Z5799 u56 56) u112 112) u120 120),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2207,Z7494,Z2207,Z2207⟩,Z3550⟩,⟨⟨(R Z647 u69 69),(R Z5291 u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z6750,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7716,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4711 u56 56) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z899,Z5420,Z899,Z899⟩,⟨Z1791,(R Z7032 u44 44),Z1791,Z1791⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z386,Z4922,Z386,Z386⟩,⟨Z1062,(R Z5576 u127 127),Z1062,Z1062⟩,⟨(R u71 Z2016 71),Z7275,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3341⟩,⟨⟨Z541,Z5212,Z541,Z541⟩,⟨(R u121 Z1268 121),Z5823,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2233,(R Z7568 u28 28),Z2233,Z2233⟩,Z3647⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5312 u124 124) u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z6787,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u121 Z2551 121),(R Z7751 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3861⟩⟩,⟨⟨⟨Z269,Z4770,Z269,Z269⟩,⟨(R Z938 u20 20),(R Z5474 u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1871,(R Z7097 u28 28),Z1871,Z1871⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨Z436,(R (R Z4949 u56 56) u120 120),Z436,Z436⟩,⟨(R u30 Z1090 30),(R (R Z5744 u56 56) u120 120),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R Z7358 u28 28) u44 44),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3390⟩,⟨⟨Z577,Z5231,Z577,Z577⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R (R (R Z5851 u56 56) u112 112) u120 120) u127 127),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2310,Z7616,Z2310,Z2310⟩,Z3707⟩,⟨⟨(R u71 Z742 71),Z5336,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u96 Z1582 96),(R Z6842 u28 28),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2630,(R Z7768 u28 28),Z2630,Z2630⟩,(R Z3947 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4243 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z798 96),Z5386,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u1 Z1678 1),Z6896,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2659,(R Z7844 u44 44),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4823 u56 56) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1005 84),Z5533,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1923 u69 69),Z7166,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u57 Z3029 57)⟩,⟨⟨Z483,Z5015,Z483,Z483⟩,⟨(R u7 Z1149 7),(R (R Z5776 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2131,(R Z7451 u28 28),Z2131,Z2131⟩,Z3491⟩,⟨⟨Z625,(R Z5278 u112 112),Z625,Z625⟩,⟨Z1388,Z6731,Z1388,Z1388⟩,⟨Z2415,Z7679,Z2415,Z2415⟩,Z3760⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4578 u56 56) u120 120),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u65 Z854 65),Z5404,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1758 98),(R Z6994 u28 28),(R u98 Z1758 98),(R u98 Z1758 98)⟩,Z2732⟩,⟨⟨(R u7 Z343 7),(R (R Z4888 u112 112) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1022 84),(R Z5558 u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u7 Z1986 7),Z7231,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z518,Z5193,Z518,Z518⟩,⟨(R u96 Z1210 96),(R (R Z5808 u56 56) u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2214 u44 44),(R Z7526 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3579⟩,⟨⟨Z652,(R (R Z5296 u112 112) u124 124),Z652,Z652⟩,⟨Z1447,Z6757,Z1447,Z1447⟩,⟨(R u57 Z2512 57),(R Z7727 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3824⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4723 u56 56) u120 120) u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z904 84),Z5427,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1813 u100 100),(R Z7049 u44 44),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2838⟩,⟨⟨(R u1 Z398 1),Z4931,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1072 u69 69),(R Z5582 u124 124),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2022 71),Z7284,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3355⟩,⟨⟨Z546,Z5216,Z546,Z546⟩,⟨(R u121 Z1276 121),(R (R Z5829 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2237,(R Z7590 u28 28),Z2237,Z2237⟩,Z3656⟩,⟨⟨(R u7 Z713 7),Z5319,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z6796 u28 28),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z7755 u28 28) u44 44),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3866⟩⟩,⟨⟨⟨Z288,Z4780,Z288,Z288⟩,⟨(R u84 Z944 84),(R Z5480 u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1893,Z7121,Z1893,Z1893⟩,(R u57 Z2945 57)⟩,⟨⟨Z456,Z4956,Z456,Z456⟩,⟨Z1114,(R (R Z5752 u124 124) u127 127),Z1114,Z1114⟩,⟨(R u57 Z2086 57),Z7378,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3422⟩,⟨⟨Z584,Z5258,Z584,Z584⟩,⟨Z1358,(R Z5858 u124 124),Z1358,Z1358⟩,⟨(R (R Z2319 u46 46) u61 61),Z7626,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3713⟩,⟨⟨(R u71 Z749 71),Z5363,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1591,(R Z6847 u28 28),Z1591,Z1591⟩,⟨Z2637,Z7780,Z2637,Z2637⟩,Z4006⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29453 ok29453)
