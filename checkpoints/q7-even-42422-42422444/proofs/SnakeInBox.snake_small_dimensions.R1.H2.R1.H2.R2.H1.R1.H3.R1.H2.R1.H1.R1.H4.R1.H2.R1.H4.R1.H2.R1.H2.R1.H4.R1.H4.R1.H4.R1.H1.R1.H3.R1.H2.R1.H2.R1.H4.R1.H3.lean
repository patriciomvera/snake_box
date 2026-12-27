import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s36299 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 6789095454835348815892) (lf 57349)) (node (lf 15235063971) (lf 1117015861950873696) (lf 7674737355146901635140) (lf 15235063971)) (node (lf 927851487757353094) (lf 123151745466412) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407143526567) (lf 8486511196778003169364) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 4899282953) (lf 9328492572) (lf 6789095455934860443670) (lf 4899282953)) (node (lf 1053937981793255562) (lf 7516667932) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 114912724082829) (lf 1117009263874179124) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 1144042956669190250) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 123151745122315) (lf 6272640667264605274138) (lf 5436219409)) (node (lf 93696104730988573316399126) (lf 139646432804904) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14698586323) (lf 8486484158687564480566) (lf 14698586323) (lf 14698586323)) (node (lf 3211529) (lf 6493992579054663139336) (lf 3211529) (lf 3211529))) (node (node (lf 3825475593) (lf 918844280247222279) (lf 7453277330577507614758) (lf 3825475593)) (node (lf 1450145) (lf 1035947767908483112) (lf 1450145) (lf 1450145)) (node (lf 140202833862815) (lf 8412670170690432434248) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178801) (lf 7453160222693544607756) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335429) (lf 3506533) (lf 7674566191972782178324) (lf 1335429)) (node (lf 11074289796) (lf 1117021359777448042) (lf 11074289796) (lf 11074289796)) (node (lf 110514274869385) (lf 1117019159478976556) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 1035947767908483158) (lf 1925227) (lf 1925227))) (node (node (lf 1663115) (lf 119852807454731) (lf 6493992586751244533782) (lf 1663115)) (node (lf 3154468903) (lf 1008922871206674460) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 1026943867054456884) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 5903624711100845686792) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 123154362794036) (lf 8191264180520473935898) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 900819985864507432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 981894675969933370) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162391) (lf 8191120055436793167880) (lf 3162391) (lf 3162391))) (node (node (lf 981871590588432522) (lf 112159246434380) (lf 7674755353052736733222) (lf 981871590588432522)) (node (lf 15235342531) (lf 128650377510952) (lf 15235342531) (lf 15235342531)) (node (lf 123710025113761) (lf 8486484168583169130568) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359035) (lf 7231844329804901122060) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 3309935) (lf 6789167512429386874900) (lf 4630585349)) (node (lf 100617059360931) (lf 123151745089564) (lf 100617059360931) (lf 100617059360931)) (node (lf 1646729) (lf 109955995090996) (lf 1646729) (lf 1646729)) (node (lf 1957999) (lf 136347495825494) (lf 1957999) (lf 1957999))) (node (node (lf 112159850864778) (lf 9060122664) (lf 7674638250666331865110) (lf 112159850864778)) (node (lf 1450033) (lf 1144034160575987740) (lf 1450033) (lf 1450033)) (node (lf 62127843434573) (lf 136347495825460) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826438225983) (lf 6124994647185017716744) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3557007381) (lf 900819990092513334) (lf 8781478929385495396384) (lf 3557007381)) (node (lf 8120639529) (lf 136347495383080) (lf 8120639529) (lf 8120639529)) (node (lf 136354475966664) (lf 123151745466426) (lf 136354475966664) (lf 136354475966664)) (node (lf 3473693) (lf 7453367386077380771848) (lf 3473693) (lf 3473693))) (node (node (lf 4228112407) (lf 116557293158484) (lf 8191264189316566958122) (lf 4228112407)) (node (lf 125907571876035) (lf 139646432870444) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772442819) (lf 1035937872975020104) (lf 15772442819) (lf 15772442819)) (node (lf 3162439) (lf 7453277316283856453644) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7231862348606289805445) (lf 3506553) (lf 8191210134026410508308) (lf 7231862348606289805445)) (node (lf 31338833158153) (lf 109955995041820) (lf 31338833158153) (lf 31338833158153)) (node (lf 129207314768067) (lf 109958679560244) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203773452495) (lf 9371972933313251541088) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1433735) (lf 123154631229480) (lf 7674737329858134196246) (lf 1433735)) (node (lf 100067571941522) (lf 136347495825436) (lf 100067571941522) (lf 100067571941522)) (node (lf 123709085556881) (lf 900819988549009462) (lf 123709085556881) (lf 123709085556881)) (node (lf 1729451534196801632) (lf 7305604282303086018568) (lf 1729451534196801632) (lf 1729451534196801632))) (node (node (lf 84023517546408279781031942) (lf 109960491499578) (lf 7305703376888051138596) (lf 84023517546408279781031942)) (node (lf 12819292335) (lf 1144026463994478632) (lf 12819292335) (lf 12819292335)) (node (lf 53332690034775) (lf 1117019159478976570) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309863) (lf 6493920523659648335884) (lf 3309863) (lf 3309863))) (node (node (lf 6509830173) (lf 139647037456470) (lf 7453340390867895566392) (lf 6509830173)) (node (lf 8412670172896167501956) (lf 1026930672914726956) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 65428391780391) (lf 9150593979034708475980) (lf 65428391780391) (lf 65428391780391)) (node (lf 3211601) (lf 6051207677487115059220) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548869) (lf 3539291) (lf 7453178241490100633620) (lf 548869)) (node (lf 12013887651) (lf 1144037459983581280) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177349128326) (lf 139646433148972) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143297191) (lf 9371954912317672259668) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 900799099506311300) (lf 100059182235659) (lf 8191048005539336503318) (lf 900799099506311300)) (node (lf 26941055131661) (lf 954873077803057180) (lf 26941055131661) (lf 26941055131661)) (node (lf 936861435992506508) (lf 125351037157428) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023635) (lf 5534653800828964536328) (lf 2023635) (lf 2023635))) (node (node (lf 14026940557) (lf 136347495268363) (lf 6789167515727921758234) (lf 14026940557)) (node (lf 105015777091751) (lf 112155286732840) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569875) (lf 1008906379606097974) (lf 14698569875) (lf 14698569875)) (node (lf 3178765) (lf 7453223270889304653832) (lf 3178765) (lf 3178765))) (node (node (lf 1261038684136964104) (lf 954873077803057163) (lf 7231952430489609371686) (lf 1261038684136964104)) (node (lf 4765294659) (lf 1144034160575987752) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926708908190) (lf 9150539933640156676168) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326257) (lf 6125012663782550487052) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1597575) (lf 3424615) (lf 6493992585651732906004) (lf 1597575)) (node (lf 125355399856260) (lf 136348770959472) (lf 125355399856260) (lf 125355399856260)) (node (lf 1646791) (lf 139646433361964) (lf 1646791) (lf 1646791)) (node (lf 1630363545429098538) (lf 1026943867054456918) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 42334217707533) (lf 123154631229468) (lf 8191093041535610290198) (lf 42334217707533)) (node (lf 7449468967) (lf 116555749425180) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 1117015860944044084) (lf 14027448523) (lf 14027448523)) (node (lf 16712130791) (lf 6493920521460625080328) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 128651921014836) (lf 6789140497428692369440) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 1008906378532012072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672326) (lf 1053952271081603130) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293463) (lf 7453277314084833198088) (lf 3293463) (lf 3293463))) (node (node (lf 18143888187405) (lf 1053954472319729740) (lf 7010591503803715354666) (lf 18143888187405)) (node (lf 1613893) (lf 1144050653250650152) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 9371927884122838220872) (lf 6913040483) (lf 6913040483)) (node (lf 3506491) (lf 7010501415318493364236) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 3359091) (lf 6789194534027151147028) (lf 2483200005)) (node (lf 1035923583015338118) (lf 136347495235612) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979639883) (lf 123151745237044) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856897103) (lf 9150593986731289870426) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 647179) (lf 100059182333963) (lf 7305739397988488773654) (lf 647179)) (node (lf 11215841098488869093392) (lf 1117015860944044060) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 44535388905489) (lf 981884780365168694) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203773386943) (lf 7010438362724686807048) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 46732801187861) (lf 100061329932299) (lf 7453376406470775062560) (lf 46732801187861)) (node (lf 34638576050203) (lf 109956934729768) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275482) (lf 1008926169741606970) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211553) (lf 7674737322161552801800) (lf 3211553) (lf 3211553))) (node (node (lf 10805829783) (lf 1117009265149542484) (lf 7453313364872084783152) (lf 10805829783)) (node (lf 117111747322053) (lf 1116992771199516716) (lf 117111747322053) (lf 117111747322053)) (node (lf 195719848542276) (lf 9150639012831959007304) (lf 195719848542276) (lf 195719848542276)) (node (lf 3293511) (lf 7674674273965792755724) (lf 3293511) (lf 3293511)))) (node (node (node (lf 319495) (lf 3416479) (lf 8191237155624174780436) (lf 319495)) (node (lf 1400875) (lf 125351036878876) (lf 1400875) (lf 1400875)) (node (lf 8634058123378647646346) (lf 1026932871938015284) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1076488969238724782) (lf 9150639026026098540640) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695919) (lf 9060614184) (lf 8781559988681230073878) (lf 1695919)) (node (lf 11363446580124630417428) (lf 100059182366760) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 941365585509941392) (lf 8043735279319965663286) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3227907) (lf 6051252706886319079432) (lf 3227907) (lf 3227907))) (node (node (lf 100065692762246) (lf 9328836666) (lf 7305739405685070168100) (lf 100065692762246)) (node (lf 17114325151) (lf 116555749425192) (lf 17114325151) (lf 17114325151)) (node (lf 53332690001951) (lf 1144050653250650170) (lf 53332690001951) (lf 53332690001951)) (node (lf 3457321) (lf 7305577262904345001996) (lf 3457321) (lf 3457321))) (node (node (lf 15100813457) (lf 1008926172627337306) (lf 7453367412465659838520) (lf 15100813457)) (node (lf 56629748359235) (lf 954875276826345516) (lf 56629748359235) (lf 56629748359235)) (node (lf 13208400242012121219110) (lf 9372062994310682837068) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342673) (lf 6789077440436839301140) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548875) (lf 3342687) (lf 6125039689778361270292) (lf 548875)) (node (lf 55528357404707) (lf 126452897808486) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535120453641) (lf 1144034160575987756) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504023753) (lf 9150621005030519259220) (lf 15504023753) (lf 15504023753))) (node (node (lf 1138699) (lf 109955994845191) (lf 6493974572352735019030) (lf 1138699)) (node (lf 1351106279510458380) (lf 1026930672914726940) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114362968211596) (lf 136347495612468) (lf 114362968211596) (lf 114362968211596)) (node (lf 1728691) (lf 6272523563778688778248) (lf 1728691) (lf 1728691))) (node (node (lf 11879587985) (lf 9060171828) (lf 7305739400187512029210) (lf 11879587985)) (node (lf 135802102669479) (lf 123151745187880) (lf 135802102669479) (lf 135802102669479)) (node (lf 186922681647124) (lf 9371981917422762115126) (lf 186922681647124) (lf 186922681647124)) (node (lf 3293453) (lf 6494001586253917896712) (lf 3293453) (lf 3293453))) (node (node (lf 50031738740763) (lf 981894678989979720) (lf 8191183122324250886182) (lf 50031738740763)) (node (lf 5570617411) (lf 123152819290152) (lf 5570617411) (lf 5570617411)) (node (lf 1144036915530023070) (lf 1026930672914841672) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3473717) (lf 7231817308207136849932) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335443) (lf 3441003) (lf 7674584206371291693076) (lf 1335443)) (node (lf 56628540153895) (lf 1144050654123114616) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399365) (lf 100061329932340) (lf 14027399365) (lf 14027399365)) (node (lf 131407411962027) (lf 1117015860944044118) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 42334217805837) (lf 9060614172) (lf 6494019608349008805910) (lf 42334217805837)) (node (lf 12819243183) (lf 123151745466396) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 1144039658134208564) (lf 13893198023) (lf 13893198023)) (node (lf 16577781943) (lf 7305577260705321746440) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 9329049652) (lf 7453232291282698944544) (lf 12013723795)) (node (lf 3825655861) (lf 100063074762792) (lf 3825655861) (lf 3825655861)) (node (lf 16711950549) (lf 954875276826345530) (lf 16711950549) (lf 16711950549)) (node (lf 3490073) (lf 7231952413996934955016) (lf 3490073) (lf 3490073))) (node (node (lf 1302559) (lf 1144026464867303500) (lf 8191183124523274141738) (lf 1302559)) (node (lf 55530505183301) (lf 112155286732844) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913024067) (lf 1008916275210747976) (lf 6913024067) (lf 6913024067)) (node (lf 3244351) (lf 7453232280287582666764) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074084997) (lf 3506547) (lf 8781442893991406600212) (lf 11074084997)) (node (lf 26940786663461) (lf 116553870049308) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385788735498) (lf 918844280247222324) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110620845065368920025317422) (lf 9150621008329054142554) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187975) (lf 109960491499560) (lf 8781478923887937257494) (lf 1187975)) (node (lf 11216124826914660876304) (lf 1144039658134208540) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 101553310987325458780586000) (lf 1116992771199549494) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140203706269886) (lf 7674521149379438624776) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 116558232961156) (lf 1008906381418037302) (lf 6494001601647080685604) (lf 116558232961156)) (node (lf 1414162721943142426) (lf 1035937872303685672) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245001371) (lf 1144034160575987770) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326241) (lf 8781559980984648679432) (lf 3326241) (lf 3326241))) (node (node (lf 12819095707) (lf 123154362794070) (lf 7453340386469849055280) (lf 12819095707)) (node (lf 117111747289221) (lf 123151745237036) (lf 117111747289221) (lf 117111747289221)) (node (lf 195719848296484) (lf 9372062992111659581512) (lf 195719848296484) (lf 195719848296484)) (node (lf 3162443) (lf 7453340366678639755276) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1368199) (lf 9060024331) (lf 7674755343157132083220) (lf 1368199)) (node (lf 58827831877675) (lf 136347495333916) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 1144026463994478644) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211025) (lf 9150621013826612281444) (lf 7584211025) (lf 7584211025))) (node (node (lf 2214731789) (lf 136348770959400) (lf 6272613645666841002010) (lf 2214731789)) (node (lf 34638441930791) (lf 116553870049320) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728595) (lf 9150539923744552026166) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 7010483398720960593928) (lf 3318163) (lf 3318163))) (node (node (lf 1543675913) (lf 123154631229498) (lf 8781478931584518651940) (lf 1543675913)) (node (lf 1564857) (lf 123151745466408) (lf 1564857) (lf 1564857)) (node (lf 69825364451407) (lf 8412634141893413404744) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244331) (lf 8781316788803793485836) (lf 3244331) (lf 3244331))) (node (node (lf 2885984291) (lf 1117012563684425818) (lf 7674737348549831868472) (lf 2885984291)) (node (lf 47834057990211) (lf 1117004865827602476) (lf 47834057990211) (lf 47834057990211)) (node (lf 15504007335) (lf 1117009263874195540) (lf 15504007335) (lf 15504007335)) (node (lf 3473749) (lf 7453160227091591118868) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 7010483405318030360596) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 1117019160754192486) (lf 55528894341157) (lf 55528894341157)) (node (lf 1477224663142137864) (lf 123152819290156) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16644882660) (lf 1144030862041284692) (lf 16644882660) (lf 16644882660))) (node (node (lf 614411) (lf 116553869918219) (lf 7453205264187376533526) (lf 614411)) (node (lf 3288719403) (lf 1144024264971190300) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 1035947767908483124) (lf 6376005711) (lf 6376005711)) (node (lf 8121147495) (lf 7453115184498247565320) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 116557561364532) (lf 7453340374375221149722) (lf 1204243)) (node (lf 105015642742935) (lf 7516618792) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916693) (lf 1144014369366868022) (lf 14295916693) (lf 14295916693)) (node (lf 3244303) (lf 7453232278088559411208) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897410068490) (lf 109960491827272) (lf 7305793449980110340134) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 1117018059967332392) (lf 14161584323) (lf 14161584323)) (node (lf 6510338081) (lf 1117002666804428872) (lf 6510338081) (lf 6510338081)) (node (lf 3408183) (lf 6125039685380314759180) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1089541) (lf 3162479) (lf 6789149498030877360148) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 109955994943516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490495625) (lf 1053942375476805684) (lf 13490495625) (lf 13490495625)) (node (lf 130857656139946) (lf 1117019159478976598) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 81000834017453136398098442) (lf 136347495137291) (lf 8191120063133374562326) (lf 81000834017453136398098442)) (node (lf 16040452267) (lf 139646433148956) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 1144040757645852724) (lf 16040714439) (lf 16040714439)) (node (lf 16712130745) (lf 8781316786604770230280) (lf 16712130745) (lf 16712130745))) (node (node (lf 7748434236364146507923) (lf 139647037456436) (lf 7231952427191074488352) (lf 7748434236364146507923)) (node (lf 8120639543) (lf 119852807700520) (lf 8120639543) (lf 8120639543)) (node (lf 15034122440) (lf 1026937269984591930) (lf 15034122440) (lf 15034122440)) (node (lf 3277083) (lf 8191183105831576469512) (lf 3277083) (lf 3277083))) (node (node (lf 6375612447) (lf 1008922874092453972) (lf 7453367404769078444074) (lf 6375612447)) (node (lf 55531042021381) (lf 123151745187884) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369789635) (lf 1026930673720262728) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 7231889365801174908940) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3408249) (lf 7674674278363839266836) (lf 13221601413)) (node (lf 26940786663433) (lf 136347495268380) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410282221763) (lf 1008916274136809524) (lf 120410282221763) (lf 120410282221763)) (node (lf 140203773485287) (lf 9372063002007264231514) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1302667) (lf 9328836648) (lf 7305793441184017317910) (lf 1302667)) (node (lf 3959857203) (lf 1144040757645852700) (lf 3959857203) (lf 3959857203)) (node (lf 114912858317001) (lf 8043681236124437119030) (lf 114912858317001) (lf 114912858317001)) (node (lf 1040481) (lf 6125012661583527231496) (lf 1040481) (lf 1040481))) (node (node (lf 3691175955) (lf 1116992772206690358) (lf 7674593222366639472676) (lf 3691175955)) (node (lf 11732412989545260630046) (lf 1144024264971190312) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122060489179290) (lf 1117015860944044090) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162407) (lf 5903624713299868942348) (lf 3162407) (lf 3162407))) (node (node (lf 14966841503) (lf 126450683002891) (lf 7453376415266868084784) (lf 14966841503)) (node (lf 7822338331541218279556) (lf 954873077803057196) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 125909249589412) (lf 1008918473160179788) (lf 125909249589412) (lf 125909249589412)) (node (lf 3342667) (lf 7674755338759085572108) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2751537157) (lf 123154631229447) (lf 5903651740395191353366) (lf 2751537157)) (node (lf 90068884478223274941366282) (lf 100063074762780) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495239061920104460) (lf 1026937269984591924) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974947) (lf 9150639029324633423974) (lf 974947) (lf 974947))) (node (node (lf 3288473609) (lf 116557561364524) (lf 7305631313796454940698) (lf 3288473609)) (node (lf 34638307581975) (lf 126450682658856) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839151171) (lf 1116992771199778870) (lf 5839151171) (lf 5839151171)) (node (lf 3514795) (lf 7674566185375712411656) (lf 3514795) (lf 3514795))) (node (node (lf 3825393673) (lf 9329049658) (lf 7453250308979743342630) (lf 3825393673)) (node (lf 12819308705) (lf 136347495612456) (lf 12819308705) (lf 12819308705)) (node (lf 105785658228184424395685918) (lf 9371864833728054919240) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3440941) (lf 6272568601973985820684) (lf 3440941) (lf 3440941))) (node (node (lf 6644129827) (lf 1035951066443415563) (lf 7453367415764194721854) (lf 6644129827)) (node (lf 98531217785703672605851654) (lf 1026937269984591916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 981901274516242516) (lf 16577781959) (lf 16577781959)) (node (lf 3408215) (lf 6051225691885624573972) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 90117) (lf 3440987) (lf 7010456383720266088468) (lf 90117)) (node (lf 11476983971) (lf 1117015862219309152) (lf 7674755370644922777670) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 125351037157420) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 127008828350631) (lf 8634085149367948017748) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 79791760605864921497911300) (lf 9060122652) (lf 7231817313704694988822) (lf 79791760605864921497911300)) (node (lf 128654538793098) (lf 136347495383068) (lf 128654538793098) (lf 128654538793098)) (node (lf 112713566560397) (lf 1144030862041055284) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 9372063010803357253738) (lf 679987) (lf 679987))) (node (node (lf 9731940489) (lf 123154631229484) (lf 6789149501329412243482) (lf 9731940489)) (node (lf 105015777091763) (lf 100059182432296) (lf 105015777091763) (lf 105015777091763)) (node (lf 14295916739) (lf 981884781841825846) (lf 14295916739) (lf 14295916739)) (node (lf 3227913) (lf 6789140484234552836104) (lf 3227913) (lf 3227913))) (node (node (lf 1261038684136980500) (lf 918844284475113544) (lf 7674638259462424887334) (lf 1261038684136980500)) (node (lf 12416589985) (lf 1053962166686400552) (lf 12416589985) (lf 12416589985)) (node (lf 140202699612367) (lf 8486457146985404858440) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211569) (lf 7674521151578461880332) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597573) (lf 3539301) (lf 8191075026037589147668) (lf 1597573)) (node (lf 15302172834) (lf 1144042957541720170) (lf 15302172834) (lf 15302172834)) (node (lf 14027399367) (lf 128650377510956) (lf 14027399367) (lf 14027399367)) (node (lf 61030076604459) (lf 119854284357718) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155085) (lf 119856096296988) (lf 6789140491931134230550) (lf 1155085)) (node (lf 4228243499) (lf 1026937269984591900) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 1035951066443415604) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 6051198663690790535176) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422740499) (lf 123154631229492) (lf 8781559990880253329434) (lf 3422740499)) (node (lf 9076653869361651925158) (lf 954863182198259752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65427317907527) (lf 1008916274136809530) (lf 65427317907527) (lf 65427317907527)) (node (lf 3211543) (lf 6789194527430081380360) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236565) (lf 112159514869836) (lf 8191264187117543702566) (lf 18143888236565)) (node (lf 14161633475) (lf 1117021358502264872) (lf 14161633475) (lf 14161633475)) (node (lf 15101206689) (lf 8634058121173113978952) (lf 15101206689) (lf 15101206689)) (node (lf 3391803) (lf 7305631306099873546252) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3342703) (lf 7453250299084138692628) (lf 1409392645)) (node (lf 127005338427555) (lf 125351036780572) (lf 127005338427555) (lf 127005338427555)) (node (lf 1663051) (lf 112155286782004) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 139646433362006) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112159649513604) (lf 3489988619) (lf 8191147084731138834454) (lf 112159649513604)) (node (lf 26941189365801) (lf 1026943867054456860) (lf 26941189365801) (lf 26941189365801)) (node (lf 62127843434569) (lf 139646433361972) (lf 62127843434569) (lf 62127843434569)) (node (lf 140204310388959) (lf 6272568599774962565128) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5704491029) (lf 954863185621057590) (lf 7453340377673756033056) (lf 5704491029)) (node (lf 16711622839) (lf 139646432919592) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 126450683002938) (lf 1794139) (lf 1794139)) (node (lf 3490077) (lf 7674728314962298044424) (lf 3490077) (lf 3490077))) (node (node (lf 6375596055) (lf 116557561593940) (lf 8781559999676346351658) (lf 6375596055)) (node (lf 117111747289283) (lf 900819985864507436) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772442787) (lf 9150620998433449492552) (lf 15772442787) (lf 15772442787)) (node (lf 3211591) (lf 7231952416195958210572) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 3539321) (lf 7305793440084505690132) (lf 1105927)) (node (lf 31339370061833) (lf 5771788316) (lf 31339370061833) (lf 31339370061833)) (node (lf 8043708269824413548682) (lf 1117002666804314164) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203773452463) (lf 1035951067114553440) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695879) (lf 125353654517800) (lf 8191246163922941165590) (lf 1695879)) (node (lf 31339638464533) (lf 139646433361948) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085524113) (lf 9371846809433940754486) (lf 123709085524113) (lf 123709085524113)) (node (lf 3162371) (lf 7453178234893030866952) (lf 3162371) (lf 3162371))) (node (node (lf 100615985488019) (lf 112159514787898) (lf 7453277329477995986980) (lf 100615985488019)) (node (lf 12819292319) (lf 981901273039798312) (lf 12819292319) (lf 12819292319)) (node (lf 69825498701915) (lf 1117021358502264890) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326247) (lf 6789068428839538032652) (lf 3326247) (lf 3326247))) (node (node (lf 53328528777233) (lf 139646433148939) (lf 7674701319752812838968) (lf 53328528777233)) (node (lf 1630279) (lf 109958679560236) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 9150621000632472748108) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 6124994653782087483412) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548871) (lf 3162463) (lf 7674539170375017906196) (lf 548871)) (node (lf 15235113123) (lf 1117018060974129252) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 1008926169741606956) (lf 1646665) (lf 1646665)) (node (lf 135805189808295) (lf 1026937270790029396) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 109960357789828) (lf 100064886702108) (lf 6051252714582900473878) (lf 109960357789828)) (node (lf 24741897609229) (lf 109956934729756) (lf 24741897609229) (lf 24741897609229)) (node (lf 936861435992506508) (lf 126450683002932) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023603) (lf 5682227753418909384712) (lf 2023603) (lf 2023603))) (node (node (lf 10805715081) (lf 136348770959404) (lf 7453250302382673575962) (lf 10805715081)) (node (lf 105015777091735) (lf 116553870114856) (lf 105015777091735) (lf 105015777091735)) (node (lf 981901281160872082) (lf 9150593966940080570422) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3195149) (lf 7674584199774221926408) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 954873081494143048) (lf 7305739406784581795878) (lf 1269787)) (node (lf 5033730115) (lf 1026943867054456872) (lf 5033730115) (lf 5033730115)) (node (lf 1144037465621479582) (lf 9371900862525073948744) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3375413) (lf 6272586616372495335436) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204363) (lf 3457383) (lf 6789140490831622602772) (lf 1204363)) (node (lf 15302172804) (lf 139647037456496) (lf 15302172804) (lf 15302172804)) (node (lf 13490512009) (lf 1144050653250650156) (lf 13490512009) (lf 13490512009)) (node (lf 1630363545428901930) (lf 1035951066443415638) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 24740957888517) (lf 125353654517788) (lf 6789149499130388987926) (lf 24740957888517)) (node (lf 7449600047) (lf 1117009263874179100) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 1144037459110920244) (lf 14027448519) (lf 14027448519)) (node (lf 16712130743) (lf 6789068426640514777096) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 128652189450292) (lf 7453223284083444187168) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 1026920777309929512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248672278) (lf 109958679560250) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326231) (lf 7674638242969750470664) (lf 3326231) (lf 3326231))) (node (node (lf 1279039888305635348) (lf 112159515082828) (lf 7305739408983605051434) (lf 1279039888305635348)) (node (lf 42336097181763) (lf 100059182432300) (lf 42336097181763) (lf 42336097181763)) (node (lf 7181475939) (lf 8412724213885960978504) (lf 7181475939) (lf 7181475939)) (node (lf 3522875) (lf 7453223273088327909388) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630814725) (lf 3391859) (lf 7305703368091958116372) (lf 4630814725)) (node (lf 1035927981061849222) (lf 139646432772124) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 7516667956) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574799) (lf 9371954915616207143002) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 647199) (lf 9328607272) (lf 7453313350578433622038) (lf 647199)) (node (lf 91882494582086001678942224) (lf 1144037459110920220) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192781) (lf 1008906378532044854) (lf 62128917192781) (lf 62128917192781)) (node (lf 140204243271902) (lf 7231799291609604079624) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10000416900) (lf 981884783653765174) (lf 7674737335355692335136) (lf 10000416900)) (node (lf 1414164371814629418) (lf 981894675969933352) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224209946) (lf 1035947767908483130) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244321) (lf 8191246156226359771144) (lf 3244321) (lf 3244321))) (node (node (lf 12819112095) (lf 1144030862913814612) (lf 7674674293757002055728) (lf 12819112095)) (node (lf 125907840344261) (lf 1144014369366392876) (lf 125907840344261) (lf 125907840344261)) (node (lf 195719848542244) (lf 9371999941716876279880) (lf 195719848542244) (lf 195719848542244)) (node (lf 3342663) (lf 8191183108030599725068) (lf 3342663) (lf 3342663)))) (node (node (node (lf 581639) (lf 3383707) (lf 7453376399873705295892) (lf 581639)) (node (lf 25841543503907) (lf 126450682724380) (lf 25841543503907) (lf 25841543503907)) (node (lf 8634058124478159274122) (lf 1053954470104891444) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1144045712696787118) (lf 1117015860944175200) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 7600842271574581133446) (lf 9329049640) (lf 8191291199919214952470) (lf 7600842271574581133446)) (node (lf 1387137825643986964) (lf 3892674600) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1008921229322190992) (lf 8265096208204882935862) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3252619) (lf 6125039683181291503624) (lf 3252619) (lf 3252619))) (node (node (lf 100066162565254) (lf 119852807700491) (lf 7453313358275015016484) (lf 100066162565254)) (node (lf 140200551833775) (lf 1117009263874179112) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825498701855) (lf 7822338331533634011208) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522857) (lf 7453151215494289850380) (lf 3522857) (lf 3522857))) (node (node (lf 123156108132496) (lf 1035947767908483083) (lf 7674728341350577111096) (lf 123156108132496)) (node (lf 47834058006599) (lf 981896874993221676) (lf 47834058006599) (lf 47834058006599)) (node (lf 13208400242012120989734) (lf 981901273039814740) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3375445) (lf 7010438369321756573716) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286739) (lf 3440993) (lf 6272613642368306118676) (lf 286739)) (node (lf 29140078370853) (lf 126451354222603) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120437257) (lf 1026943867054456876) (lf 44535120437257) (lf 44535120437257)) (node (lf 16711999689) (lf 1053958868554301524) (lf 16711999689) (lf 16711999689))) (node (node (lf 106507) (lf 109960223064092) (lf 6789122477532624715798) (lf 106507)) (node (lf 1351104630041640972) (lf 1053952271081603100) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695823) (lf 139646433148980) (lf 1695823) (lf 1695823)) (node (lf 135255098540210) (lf 6493884492663606050824) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14027071633) (lf 109960223064116) (lf 7453313352777456877594) (lf 14027071633)) (node (lf 135802102669463) (lf 125351036878888) (lf 135802102669463) (lf 135802102669463)) (node (lf 1531270608053633044) (lf 1053942375879884854) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326221) (lf 6789149491433807593480) (lf 3326221) (lf 3326221))) (node (node (lf 85231410240267290920763402) (lf 1008916276754251848) (lf 8781478932684030279718) (lf 85231410240267290920763402)) (node (lf 6644359235) (lf 1117015860944044072) (lf 6644359235) (lf 6644359235)) (node (lf 1843297) (lf 1035937872303800392) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 7305604284502109274124) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597587) (lf 3457387) (lf 8191093040436098662420) (lf 1597587)) (node (lf 56628540137507) (lf 2953117724) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912455598217) (lf 981884780365135924) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411765419) (lf 125351842578518) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 80999653353768227677749252) (lf 9329049628) (lf 6789167513528898502678) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 128649974693916) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 1053968763756265524) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 7453151213295266594824) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 136348502523956) (lf 7674593220167616217120) (lf 14161207443)) (node (lf 66524279136309) (lf 1116992771199516712) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711852233) (lf 1117004865827602490) (lf 16711852233) (lf 16711852233)) (node (lf 3522841) (lf 7305739390291907379208) (lf 3522841) (lf 3522841))) (node (node (lf 2214846491) (lf 116557292945492) (lf 8781478934883053535274) (lf 2214846491)) (node (lf 55531042054213) (lf 116553870114860) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913024035) (lf 9150593976835685220424) (lf 6913024035) (lf 6913024035)) (node (lf 3277119) (lf 8191102043237306908684) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221568645) (lf 3539315) (lf 7231952420594004721684) (lf 13221568645)) (node (lf 31338833174565) (lf 123151745122332) (lf 31338833174565) (lf 31338833174565)) (node (lf 113813212455107) (lf 954873077803057204) (lf 113813212455107) (lf 113813212455107)) (node (lf 110621361578709332567638062) (lf 9150639022727563657306) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1302673) (lf 116557561364520) (lf 7305766419586253045782) (lf 1302673)) (node (lf 11879694480) (lf 1053968763756265500) (lf 11879694480) (lf 11879694480)) (node (lf 101553901283135817486237712) (lf 7527172402059630149686) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1148553160883421374) (lf 8191029983444245594120) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 116558232961156) (lf 1053942377691824182) (lf 6789149506826970382372) (lf 116558232961156)) (node (lf 1564735) (lf 1053952271081603112) (lf 1564735) (lf 1564735)) (node (lf 120410684874907) (lf 1026943867054456890) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178789) (lf 8191291192222633558024) (lf 3178789) (lf 3178789))) (node (node (lf 14966579355) (lf 123151745466379) (lf 7305793455477668479024) (lf 14966579355)) (node (lf 125907840311429) (lf 125351036928044) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789637) (lf 8043735291414593568844) (lf 15369789637) (lf 15369789637)) (node (lf 3195211) (lf 7453367388276404027404) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1630343) (lf 9060122635) (lf 8191264177221939052564) (lf 1630343)) (node (lf 58827831894059) (lf 139646432870428) (lf 58827831894059) (lf 58827831894059)) (node (lf 42336231399437) (lf 116554004594740) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210993) (lf 1117018059967430756) (lf 7584210993) (lf 7584210993))) (node (node (lf 3288473613) (lf 139647037456424) (lf 6789122479731647971354) (lf 3288473613)) (node (lf 34638441930775) (lf 5771722792) (lf 34638441930775) (lf 34638441930775)) (node (lf 5839167571) (lf 981884780365398070) (lf 5839167571) (lf 5839167571)) (node (lf 3326211) (lf 7231844327605877866504) (lf 3326211) (lf 3326211))) (node (node (lf 3825393685) (lf 126450682773515) (lf 7453340379872779288612) (lf 3825393685)) (node (lf 1564849) (lf 126450683002920) (lf 1564849) (lf 1564849)) (node (lf 69825364418639) (lf 8633995070778330677320) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260715) (lf 5682272791614206427148) (lf 3260715) (lf 3260715))) (node (node (lf 2886000675) (lf 1144034161448697946) (lf 8191246182614638837816) (lf 2886000675)) (node (lf 56630151012419) (lf 1144026463994478636) (lf 56630151012419) (lf 56630151012419)) (node (lf 16577847527) (lf 1144030862041071700) (lf 16577847527) (lf 16577847527)) (node (lf 3490133) (lf 7674521155976508391444) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1106053) (lf 3391845) (lf 7231844334202947633172) (lf 1106053)) (node (lf 55528357404677) (lf 1144040757645852683) (lf 55528357404677) (lf 55528357404677)) (node (lf 114912455614661) (lf 1117015860944044076) (lf 114912455614661) (lf 114912455614661)) (node (lf 15436906696) (lf 9372062998708729348180) (lf 15436906696) (lf 15436906696))) (node (node (lf 1155211) (lf 116557561364508) (lf 7674566193072293806102) (lf 1155211)) (node (lf 3288719399) (lf 954875276826345500) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 119854284357684) (lf 7449747535) (lf 7449747535)) (node (lf 8121147479) (lf 7674476113383164837896) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 9060401204) (lf 7674728324857902694426) (lf 1543675923)) (node (lf 135802505322663) (lf 136347495333928) (lf 135802505322663) (lf 135802505322663)) (node (lf 14295802005) (lf 918844280247222330) (lf 14295802005) (lf 14295802005)) (node (lf 3260687) (lf 7674593206973476683784) (lf 3260687) (lf 3260687))) (node (node (lf 86871821664394) (lf 1117002667811340360) (lf 7674728331454972461094) (lf 86871821664394)) (node (lf 15235326147) (lf 1144039658134208552) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457250336) (lf 1144024264971305032) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424567) (lf 6272613637970259607564) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3244399) (lf 7453232284685629177876) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 116553870016540) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712329) (lf 100063074762804) (lf 1712329) (lf 1712329)) (node (lf 130857655943338) (lf 1144040757645852758) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 112709673787525) (lf 136348770959388) (lf 6789194535126662774806) (lf 112709673787525)) (node (lf 12819226791) (lf 1008926169741606940) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 128650377510964) (lf 16040845519) (lf 16040845519)) (node (lf 2039993) (lf 5682272789415183171592) (lf 2039993) (lf 2039993))) (node (node (lf 1220629) (lf 100064618299446) (lf 7453313356075991760928) (lf 1220629)) (node (lf 3825639465) (lf 123151745237032) (lf 3825639465) (lf 3825639465)) (node (lf 16644833492) (lf 116555749425210) (lf 16644833492) (lf 16644833492)) (node (lf 3293467) (lf 8781478916191355863048) (lf 3293467) (lf 3293467))) (node (node (lf 2080595991) (lf 1026937272601968724) (lf 7674728333653995716650) (lf 2080595991)) (node (lf 97926090784102505085681668) (lf 128649974415404) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789603) (lf 9150611991234194735176) (lf 15369789603) (lf 15369789603)) (node (lf 3178821) (lf 7453250294686092181516) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 3424633) (lf 8191183112428646236180) (lf 11074183301)) (node (lf 31338833174537) (lf 139646432804892) (lf 31338833174537) (lf 31338833174537)) (node (lf 129206375243971) (lf 1026930672914726964) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411994831) (lf 8634103170363527299168) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1433739) (lf 119856096297000) (lf 7453367393773962166294) (lf 1433739)) (node (lf 3959873587) (lf 128650377510940) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573325) (lf 8265042165009354391606) (lf 123709085573325) (lf 123709085573325)) (node (lf 991345) (lf 6272586614173472079880) (lf 991345) (lf 991345))) (node (node (lf 3691241495) (lf 1116992772475125814) (lf 6789167521225479897124) (lf 3691241495)) (node (lf 11732696719070832476190) (lf 1008918473160097832) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 120410617757850) (lf 1144037459110920250) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211559) (lf 6051198665889813790732) (lf 3211559) (lf 3211559))) (node (node (lf 1318945) (lf 128652189450326) (lf 7674737344151785357360) (lf 1318945)) (node (lf 8412634141899923931268) (lf 109956934729772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 1117004865827684428) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 8781559983183671934988) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4899020805) (lf 2684583947) (lf 6051225692985136201750) (lf 4899020805)) (node (lf 90068884532267570048622602) (lf 1116992771199516700) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1495237412451287052) (lf 1035944469373550644) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974931) (lf 1117019159479058534) (lf 974931) (lf 974931))) (node (node (lf 5435957257) (lf 9060401196) (lf 7453205266386399789082) (lf 5435957257)) (node (lf 65424633159703) (lf 128649974349864) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151123) (lf 1144014369366655030) (lf 5839151123) (lf 5839151123)) (node (lf 3547567) (lf 8191075019440519381000) (lf 3547567) (lf 3547567))) (node (node (lf 2214764553) (lf 136348502523962) (lf 8191120071929467584550) (lf 2214764553)) (node (lf 12819243169) (lf 139646433148968) (lf 12819243169) (lf 12819243169)) (node (lf 123710025195727) (lf 954873077937373256) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457325) (lf 6493929530858903093260) (lf 3457325) (lf 3457325))) (node (node (lf 11208532131) (lf 123154362925152) (lf 7453376422963449479230) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 116555749425196) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16577781927) (lf 9150566961834990714964) (lf 16577781927) (lf 16577781927)) (node (lf 3424599) (lf 6125012668180596998164) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 7231817312605183361044) (lf 155653)) (node (lf 12013854883) (lf 1144037459715145824) (lf 8191264204709729747014) (lf 12013854883)) (node (lf 1035937878814244998) (lf 7516897324) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135805726941383) (lf 1008922872280514644) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 79174032212100) (lf 3489890315) (lf 7453178242589612261398) (lf 79174032212100)) (node (lf 128654337392778) (lf 139646432919580) (lf 128654337392778) (lf 128654337392778)) (node (lf 114912724033677) (lf 119852807929908) (lf 114912724033677) (lf 114912724033677)) (node (lf 1666396739890462770) (lf 1144050653250650224) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10805715085) (lf 9329049644) (lf 7453232287984164061210) (lf 10805715085)) (node (lf 101717107957927) (lf 3892740136) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916691) (lf 9150566945342316298294) (lf 14295916691) (lf 14295916691)) (node (lf 3293449) (lf 7231862342004387381256) (lf 3293449) (lf 3293449))) (node (node (lf 1261038683465875464) (lf 954873077803057159) (lf 8191147093527231856678) (lf 1261038683465875464)) (node (lf 104465954111648) (lf 119854284357672) (lf 104465954111648) (lf 104465954111648)) (node (lf 140202699612319) (lf 8634031099575349706824) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244337) (lf 8191029985643268849676) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1204359) (lf 3359079) (lf 6125057704176870785044) (lf 1204359)) (node (lf 125355399856260) (lf 136348502524016) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027399367) (lf 1117021358502264876) (lf 14027399367) (lf 14027399367)) (node (lf 58830516477995) (lf 1117012562409111638) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 24740957921293) (lf 123154362794012) (lf 7305649325995941199894) (lf 24740957921293)) (node (lf 7449468971) (lf 1035944469373550620) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 1053965465221333044) (lf 7449731143) (lf 7449731143)) (node (lf 7986667575) (lf 6124985639985762959368) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570224147) (lf 125353654517812) (lf 6125057710773940551712) (lf 5570224147)) (node (lf 9076653869361651925142) (lf 100061329932328) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641372183) (lf 1026930672914726970) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 7231916385199915925512) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236557) (lf 981896878281670732) (lf 6789194546121779052586) (lf 18143888236557)) (node (lf 15235375299) (lf 136347495825448) (lf 15235375299) (lf 15235375299)) (node (lf 123709957996704) (lf 981894677446475848) (lf 123709957996704) (lf 123709957996704)) (node (lf 3440955) (lf 7453205258689818394636) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483134469) (lf 3457393) (lf 7674611227969055965204) (lf 2483134469)) (node (lf 127005875298467) (lf 128649974317084) (lf 127005875298467) (lf 127005875298467)) (node (lf 50033081294923) (lf 116553870164020) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574827) (lf 1144050653250650198) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 253969) (lf 9328558120) (lf 8781442895090918227990) (lf 253969)) (node (lf 62125695688745) (lf 1053965465221333020) (lf 62125695688745) (lf 62125695688745)) (node (lf 53331750395977) (lf 1144050653250650164) (lf 53331750395977) (lf 53331750395977)) (node (lf 140204310388927) (lf 6493929528659879837704) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5704425477) (lf 954863185889493046) (lf 7453367399271520305184) (lf 5704425477)) (node (lf 16644513974) (lf 918844280247222312) (lf 16644513974) (lf 16644513974)) (node (lf 52232909840411) (lf 7516897338) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522845) (lf 8191237149027105013768) (lf 3522845) (lf 3522845))) (node (node (lf 6375858207) (lf 1117009264881107028) (lf 7231952435987167510576) (lf 6375858207)) (node (lf 125907840311491) (lf 1026920777309929516) (lf 125907840311491) (lf 125907840311491)) (node (lf 8634112179769926238370) (lf 9371981927318366765128) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227975) (lf 7305739392490930634764) (lf 3227975) (lf 3227975)))) (node (node (node (lf 73735) (lf 3187075) (lf 7453367392674450538516) (lf 73735)) (node (lf 10920724719606218145828) (lf 119852807651356) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8634004080183119200394) (lf 1144024264971190324) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1144045712696983758) (lf 9150621011627589025888) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1433759) (lf 126453166161960) (lf 7674755344256643710998) (lf 1433759)) (node (lf 1387139475112869924) (lf 1144050653250650140) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1008921229322191048) (lf 9150503894947532996662) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3187075) (lf 7674539163777948139528) (lf 3187075) (lf 3187075))) (node (node (lf 819742003734659206) (lf 116553870163979) (lf 8191147092427720228900) (lf 819742003734659206)) (node (lf 17114325175) (lf 1008922871206674472) (lf 17114325175) (lf 17114325175)) (node (lf 53332690001999) (lf 136347495825466) (lf 53332690001999) (lf 53332690001999)) (node (lf 3408169) (lf 7010429357724455305228) (lf 3408169) (lf 3408169))) (node (node (lf 10625756950164884652048) (lf 139647305891926) (lf 8191210153817619808312) (lf 10625756950164884652048)) (node (lf 43435608825923) (lf 1117002666804314156) (lf 43435608825923) (lf 43435608825923)) (node (lf 65427854647335) (lf 9371981929517390020684) (lf 65427854647335) (lf 65427854647335)) (node (lf 3260753) (lf 6272568606372032331796) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 155659) (lf 3277151) (lf 8191048004439824875540) (lf 155659)) (node (lf 8338730055520019054755) (lf 1117018059967332363) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453701) (lf 119854284357676) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870067985174806694) (lf 9150611997831264501844) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 109960827576454) (lf 3892543499) (lf 6125039690877872898070) (lf 109960827576454)) (node (lf 26941055082509) (lf 981894675969933340) (lf 26941055082509) (lf 26941055082509)) (node (lf 114362968260748) (lf 128649974693940) (lf 114362968260748) (lf 114362968260748)) (node (lf 1859795) (lf 5903588682303826657288) (lf 1859795) (lf 1859795))) (node (node (lf 11879456905) (lf 100064618266676) (lf 7453277323980437848090) (lf 11879456905)) (node (lf 135802505339063) (lf 5771788328) (lf 135802505339063) (lf 135802505339063)) (node (lf 1744981) (lf 9150611981338590085174) (lf 1744981) (lf 1744981)) (node (lf 3244301) (lf 8191093033839028895752) (lf 3244301) (lf 3244301))) (node (node (lf 32437539397651) (lf 109960223178824) (lf 7453313359374526644262) (lf 32437539397651)) (node (lf 6644342851) (lf 1035951066443415592) (lf 6644342851) (lf 6644342851)) (node (lf 9371954918371161129118) (lf 981894675970048072) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3391797) (lf 6789095450437302304780) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335435) (lf 3359083) (lf 7305649324896429572116) (lf 1335435)) (node (lf 1368103) (lf 139646433361931) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 900819985864507444) (lf 13490512009) (lf 13490512009)) (node (lf 1630361895557480490) (lf 1053965465221333078) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 42333143932933) (lf 126450682527755) (lf 7305658333195195957270) (lf 42333143932933)) (node (lf 11879702699) (lf 1144030862041055260) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 125351842578484) (lf 14966989007) (lf 14966989007)) (node (lf 17114783975) (lf 7010429355525432049672) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161191059) (lf 7516618759) (lf 6494001599448057430048) (lf 14161191059)) (node (lf 1515577) (lf 1035927976698888232) (lf 1515577) (lf 1515577)) (node (lf 12618104419007622332438) (lf 1117002666804314170) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3408153) (lf 8781442887394336833544) (lf 3408153) (lf 3408153))) (node (node (lf 1279038238836817932) (lf 1117004865827602443) (lf 7453313361573549899818) (lf 1279038238836817932)) (node (lf 55530505150531) (lf 3892740140) (lf 55530505150531) (lf 55530505150531)) (node (lf 6778806339) (lf 8486511190180933402696) (lf 6778806339) (lf 6778806339)) (node (lf 3162431) (lf 6789149493632830849036) (lf 3162431) (lf 3162431)))) (node (node (node (lf 9463472261) (lf 3424627) (lf 7453277320681902964756) (lf 9463472261)) (node (lf 1035927981531652230) (lf 3490021404) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291179273090748661770) (lf 136347495383092) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324327) (lf 1026940569324912730) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81605370723245044590002182) (lf 109960223064104) (lf 7674674279463350894614) (lf 81605370723245044590002182)) (node (lf 11216124826914795126800) (lf 125351842578460) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62128917192777) (lf 1053942375476838454) (lf 62128917192777) (lf 62128917192777)) (node (lf 140204243271870) (lf 7305586267904576503816) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 116558232961156) (lf 1008906381149601846) (lf 7674755349754201849888) (lf 116558232961156)) (node (lf 1414164371814629402) (lf 1008916274136809512) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558295504352788506) (lf 119854284357690) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277089) (lf 7674755336560062316552) (lf 3277089) (lf 3277089))) (node (node (lf 14966595743) (lf 119855827861590) (lf 8191183127821809025072) (lf 14966595743)) (node (lf 125908377215173) (lf 109955995090988) (lf 125908377215173) (lf 125908377215173)) (node (lf 1603336999258325028) (lf 1117002666804641864) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408201) (lf 8781478918390379118604) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1122439) (lf 3178881) (lf 7674737328758622568468) (lf 1122439)) (node (lf 32438747504683) (lf 128649974415388) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679437) (lf 112157702848564) (lf 1679437) (lf 1679437)) (node (lf 1144045712428351662) (lf 1144037459111051360) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1187857) (lf 136348502523944) (lf 6051252716781923729434) (lf 1187857)) (node (lf 1387139475112755220) (lf 109955994976296) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1008921229322158224) (lf 8634031089679745056822) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3260675) (lf 6493974564656153624584) (lf 3260675) (lf 3260675))) (node (node (lf 819742003734659206) (lf 119856096297018) (lf 7674674287159932289060) (lf 819742003734659206)) (node (lf 140200551833759) (lf 1144030862041055272) (lf 140200551833759) (lf 140200551833759)) (node (lf 52232909938767) (lf 918844280918343752) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162411) (lf 7674512144379207122956) (lf 3162411) (lf 3162411))) (node (node (lf 1335331) (lf 1053962168901124186) (lf 8191237175415384080440) (lf 1335331)) (node (lf 56630151028807) (lf 1008918473160097836) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911075) (lf 1035944469373567060) (lf 16040911075) (lf 16040911075)) (node (lf 3391829) (lf 7231799298206673846292) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548883) (lf 3490145) (lf 6493974571253223391252) (lf 548883)) (node (lf 55528357437477) (lf 1117019160485757030) (lf 55528357437477) (lf 55528357437477)) (node (lf 1477220814650114056) (lf 1035951066443415596) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16711983305) (lf 9150639019429028773972) (lf 16711983305) (lf 16711983305))) (node (node (lf 221195) (lf 109960491499548) (lf 7231844335302459260950) (lf 221195)) (node (lf 1351106279510409228) (lf 109958679560220) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436465227) (lf 1008926169741606964) (lf 5436465227) (lf 5436465227)) (node (lf 2023543) (lf 6789032397843495747592) (lf 2023543) (lf 2023543))) (node (node (lf 14027202705) (lf 116557292929076) (lf 7674674281662374150170) (lf 14027202705)) (node (lf 105015642841255) (lf 126450682724392) (lf 105015642841255) (lf 105015642841255)) (node (lf 186922681532436) (lf 9150639002936354357302) (lf 186922681532436) (lf 186922681532436)) (node (lf 3162383) (lf 7231871349203642138632) (lf 3162383) (lf 3162383))) (node (node (lf 85232590831888008332066826) (lf 1008916277022687304) (lf 7453340380972290916390) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 1144037459110920232) (lf 13356277955) (lf 13356277955)) (node (lf 6510338129) (lf 1053952271081717832) (lf 6510338129) (lf 6510338129)) (node (lf 3522869) (lf 7453178237092054122508) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597603) (lf 3506539) (lf 8781388850795878055956) (lf 1597603)) (node (lf 56628540203047) (lf 3489988636) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646789) (lf 1008906378532012084) (lf 1646789) (lf 1646789)) (node (lf 129207851638955) (lf 1117018059967332438) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81000833945388945089052676) (lf 136347495137287) (lf 7010528442413815775254) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 7516897308) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 126451354222644) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161144) (lf 7674512142180183867400) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 12013756563) (lf 136347495333899) (lf 7453250305681208459296) (lf 12013756563)) (node (lf 3825655849) (lf 1144014369366392872) (lf 3825655849) (lf 3825655849)) (node (lf 16711950537) (lf 981901273039798330) (lf 16711950537) (lf 16711950537)) (node (lf 3162395) (lf 7453313342881852227592) (lf 3162395) (lf 3162395))) (node (node (lf 2214846487) (lf 116557561380948) (lf 7453340383171314171946) (lf 2214846487)) (node (lf 55531042086981) (lf 5771788332) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023779) (lf 9371954905720602493000) (lf 15504023779) (lf 15504023779)) (node (lf 3309887) (lf 6789167508031340363788) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 7305739396888977145876) (lf 10000375941)) (node (lf 22542605918217) (lf 125351036813340) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416455883) (lf 109956934729780) (lf 120410416455883) (lf 120410416455883)) (node (lf 110621361578709332299202606) (lf 1117012562409291866) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1433745) (lf 9060401192) (lf 7453340372176197894166) (lf 1433745)) (node (lf 1466419) (lf 126451354222620) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461298487312) (lf 7822320307239519846454) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1040505) (lf 5903651732698609958920) (lf 1040505) (lf 1040505))) (node (node (lf 14228299908) (lf 100064618741814) (lf 7305658340891777351716) (lf 14228299908)) (node (lf 69823216705591) (lf 109958679560232) (lf 69823216705591) (lf 69823216705591)) (node (lf 122060489244874) (lf 1035951066443415610) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195173) (lf 5534689831825006821388) (lf 3195173) (lf 3195173))) (node (node (lf 12819095703) (lf 123154631229526) (lf 7453367408067613327408) (lf 12819095703)) (node (lf 125908377182341) (lf 7516667948) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789605) (lf 954875278705459276) (lf 15369789605) (lf 15369789605)) (node (lf 3244363) (lf 7674728317161321299980) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 9060401163) (lf 8781559987581718446100) (lf 1122313)) (node (lf 58827831861283) (lf 900819985864507420) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535388872717) (lf 981901273039798324) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856716849) (lf 1144039658134306916) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957261) (lf 100064886702124) (lf 7010483408616565243930) (lf 5435957261)) (node (lf 31339772698647) (lf 119852807585832) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107603027) (lf 1053942375477067830) (lf 6107603027) (lf 6107603027)) (node (lf 3350935) (lf 7305631303900850290696) (lf 3350935) (lf 3350935))) (node (node (lf 2214780937) (lf 128652189450298) (lf 6789167522324991524902) (lf 2214780937)) (node (lf 1564833) (lf 128649974693928) (lf 1564833) (lf 1564833)) (node (lf 105784551419033653416149022) (lf 918844282663174216) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309867) (lf 5903633720499123699724) (lf 3309867) (lf 3309867))) (node (node (lf 3422871587) (lf 1026943869403299936) (lf 7674755362948341383224) (lf 3422871587)) (node (lf 56630687883331) (lf 981901273039798316) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040911047) (lf 8412697198885266473044) (lf 16040911047) (lf 16040911047)) (node (lf 3539285) (lf 8191029990041315360788) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138821) (lf 3424613) (lf 7305631310497920057364) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 128652189499498) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512069) (lf 1117018059967332396) (lf 13490512069) (lf 13490512069)) (node (lf 16644882632) (lf 1008926169741606998) (lf 16644882632) (lf 16644882632))) (node (node (lf 1269899) (lf 5771591691) (lf 8191075027137100775446) (lf 1269899)) (node (lf 4228259887) (lf 1117004865827602460) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 1117012562409111604) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 5534689829625983565832) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 5771788299) (lf 7453376403172240179226) (lf 1812111379)) (node (lf 135802505322647) (lf 139646432870440) (lf 135802505322647) (lf 135802505322647)) (node (lf 117112082825364) (lf 954873077803057210) (lf 117112082825364) (lf 117112082825364)) (node (lf 3293455) (lf 6494019600652427411464) (lf 3293455) (lf 3293455))) (node (node (lf 119857371897994) (lf 1144024265575612488) (lf 7453376409769309945894) (lf 119857371897994)) (node (lf 13624729795) (lf 126451354222632) (lf 13624729795) (lf 13624729795)) (node (lf 15101321425) (lf 8265123239698251857992) (lf 15101321425) (lf 15101321425)) (node (lf 3506487) (lf 6789122472035066576908) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409359877) (lf 3260783) (lf 7674593213570546450452) (lf 1409359877)) (node (lf 88859811120685952419553286) (lf 5771690012) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399305) (lf 1116992771199516724) (lf 14027399305) (lf 14027399305)) (node (lf 129207784521898) (lf 128650377510998) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 79174300680324) (lf 139647037456412) (lf 7305703369191469744150) (lf 79174300680324)) (node (lf 16040452263) (lf 119854284357660) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 1117021358502264884) (lf 1712209) (lf 1712209)) (node (lf 2089087) (lf 5903633718300100444168) (lf 2089087) (lf 2089087))) (node (node (lf 3556941843) (lf 100059450884107) (lf 7674674284960909033504) (lf 3556941843)) (node (lf 66524279119913) (lf 128649974464552) (lf 66524279119913) (lf 66524279119913)) (node (lf 16644735176) (lf 1117009263874179130) (lf 16644735176) (lf 16644735176)) (node (lf 3375389) (lf 7453340364479616499720) (lf 3375389) (lf 3375389))) (node (node (lf 4228112411) (lf 1035944469373550603) (lf 7453376411968333201450) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 7516618796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772475619) (lf 9371972920119112007752) (lf 15772475619) (lf 15772475619)) (node (lf 3227973) (lf 7674611223571009454092) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 8781478922788425629716) (lf 13221666949)) (node (lf 31339370061861) (lf 100059182432284) (lf 31339370061861) (lf 31339370061861)) (node (lf 129207314784459) (lf 1035937872303685684) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203773485263) (lf 1026943867859796064) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1695883) (lf 123154362794024) (lf 7674728322658879438870) (lf 1695883)) (node (lf 12282388643) (lf 1117021358502264860) (lf 12282388643) (lf 12282388643)) (node (lf 123709085556937) (lf 8412616117599299239990) (lf 123709085556937) (lf 123709085556937)) (node (lf 991329) (lf 6789095448238279049224) (lf 991329) (lf 991329))) (node (node (lf 5838725143) (lf 1144014369970962486) (lf 7453250307880231714852) (lf 5838725143)) (node (lf 11732696719070564040734) (lf 112157702848552) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 999919527894007962) (lf 1117018059967332410) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227943) (lf 6124985642184786214924) (lf 3227943) (lf 3227943))) (node (node (lf 2214846493) (lf 9060614230) (lf 8781541988576371720240) (lf 2214846493)) (node (lf 8412670170696942895236) (lf 981894675969933356) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808365607) (lf 1144026463994560588) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490125) (lf 5682272796012252938260) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2751602697) (lf 9328459804) (lf 6125012669280108625942) (lf 2751602697)) (node (lf 90068884532267569981440010) (lf 123151745237020) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1495239061920055308) (lf 1053958868151468084) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 974899) (lf 9372063008604333998182) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 9328836652) (lf 6789140494130157486106) (lf 3288604689)) (node (lf 93696104730989123407855638) (lf 7516553256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6107586627) (lf 8265123229802647207990) (lf 6107586627) (lf 6107586627)) (node (lf 3383707) (lf 6125057697579801018376) (lf 3383707) (lf 3383707))) (node (node (lf 3825475605) (lf 136347495383051) (lf 6789194543922755797030) (lf 3825475605)) (node (lf 1515697) (lf 1008926169741606952) (lf 1515697) (lf 1515697)) (node (lf 140202833862875) (lf 8043735289215570313288) (lf 140202833862875) (lf 140202833862875)) (node (lf 3506477) (lf 7231799293808627335180) (lf 3506477) (lf 3506477))) (node (node (lf 11476967587) (lf 123152819290123) (lf 7674755366246876266558) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 1117009263874179116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 9371927890719907987540) (lf 15503777959) (lf 15503777959)) (node (lf 3490135) (lf 6272586620770541846548) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 7305604288900155785236) (lf 286725)) (node (lf 15235080355) (lf 1144037459110920203) (lf 8191291228506517274698) (lf 15235080355)) (node (lf 1035941177416278150) (lf 136347495612460) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 135805726941351) (lf 9150593983432754987092) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 900799099506311300) (lf 9328558108) (lf 7674539171474529533974) (lf 900799099506311300)) (node (lf 26941055131685) (lf 918844280247222300) (lf 26941055131685) (lf 26941055131685)) (node (lf 114362968260804) (lf 123151745466420) (lf 114362968260804) (lf 114362968260804)) (node (lf 2023651) (lf 5460866824533992112136) (lf 2023651) (lf 2023651))) (node (node (lf 11879456909) (lf 136347495268359) (lf 8191102050933888303130) (lf 11879456909)) (node (lf 101717107957911) (lf 109955995041832) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569923) (lf 9371927874227233570870) (lf 14698569923) (lf 14698569923)) (node (lf 3326217) (lf 7305649318299359805448) (lf 3326217) (lf 3326217))) (node (node (lf 1261038684136980488) (lf 954873081225707592) (lf 7010591501604692099110) (lf 1261038684136980488)) (node (lf 1597507) (lf 1117012562409111592) (lf 1597507) (lf 1597507)) (node (lf 1144037465621479630) (lf 954873079682203720) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3309873) (lf 6051225687487578062860) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335431) (lf 3408231) (lf 6272631656766815633428) (lf 1335431)) (node (lf 125355399856260) (lf 136347495825419) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912455614601) (lf 136347495825452) (lf 114912455614601) (lf 114912455614601)) (node (lf 1630363545429098570) (lf 1144034160575987798) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 42333143965709) (lf 123151744991243) (lf 7453223278585886048278) (lf 42333143965709)) (node (lf 4228243495) (lf 1053958868151468060) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 123152819290164) (lf 7449862223) (lf 7449862223)) (node (lf 17114800375) (lf 6272559592575707807752) (lf 17114800375) (lf 17114800375))) (node (node (lf 10134659219) (lf 126450682724363) (lf 6493992592248802672672) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 981884780365135912) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 1035937872303685690) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277079) (lf 7305703361494888349704) (lf 3277079) (lf 3277079))) (node (node (lf 15944730714125) (lf 1008918476045942860) (lf 7453277332776530870314) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 139646433361960) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 9150566955237920948296) (lf 1859683) (lf 1859683)) (node (lf 3473723) (lf 6789140486433576091660) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 8781415872393642328084) (lf 4630618117)) (node (lf 819750800901554310) (lf 7516520476) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979623499) (lf 119852807700532) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574823) (lf 1008926170815397978) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 647185) (lf 100064618266664) (lf 7231952421693516349462) (lf 647185)) (node (lf 62125695672361) (lf 123152819290140) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843418185) (lf 900819985864540214) (lf 62127843418185) (lf 62127843418185)) (node (lf 140204310257855) (lf 6789077433839769534472) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 5704687637) (lf 100064618528822) (lf 7674728328156437577760) (lf 5704687637)) (node (lf 34638576115755) (lf 954873077803057192) (lf 34638576115755) (lf 34638576115755)) (node (lf 1558297154224275530) (lf 136347495612474) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178785) (lf 7453376393276635529224) (lf 3178785) (lf 3178785))) (node (node (lf 10805829787) (lf 1117009263874179083) (lf 7305739412282139934768) (lf 10805829787)) (node (lf 125908377182403) (lf 100063074762796) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 1053952271484534856) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 7453313345080875483148) (lf 3260743) (lf 3260743)))) (node (node (node (lf 188423) (lf 3219847) (lf 7674728321559367811092) (lf 188423)) (node (lf 10920724719606218129416) (lf 123151745187868) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8634058124478226456714) (lf 954875276826345524) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1144045712696983726) (lf 1053965465624068192) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1695903) (lf 128652189450280) (lf 8191264178321450680342) (lf 1695903)) (node (lf 1387139475112869908) (lf 3490021416) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 8265082710607389065360) (lf 9371864823832450269238) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3195139) (lf 8191047997842755108872) (lf 3195139) (lf 3195139))) (node (node (lf 86871553228934) (lf 116557561364538) (lf 7231952429390097743908) (lf 86871553228934)) (node (lf 17114325167) (lf 1026937269984591912) (lf 17114325167) (lf 17114325167)) (node (lf 69825498701911) (lf 139646433361978) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424553) (lf 7231790286609372577804) (lf 3424553) (lf 3424553))) (node (node (lf 15100813471) (lf 1008926169741606923) (lf 7305793459875714990136) (lf 15100813471)) (node (lf 47833655337027) (lf 1144024264971190316) (lf 47833655337027) (lf 47833655337027)) (node (lf 13208400242012121219142) (lf 1117004865827897420) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3293521) (lf 6493929535256949604372) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 286731) (lf 3318163) (lf 6051252713483388846100) (lf 286731)) (node (lf 1351717) (lf 1117018061242564708) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 1117012562409111596) (lf 40136939708425) (lf 40136939708425)) (node (lf 16711999717) (lf 9371972926716181774420) (lf 16711999717) (lf 16711999717))) (node (node (lf 109960827576452) (lf 9328607260) (lf 6272613643467817746454) (lf 109960827576452)) (node (lf 1351106279510458404) (lf 1008916274136809500) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 112713499443340) (lf 7516897332) (lf 112713499443340) (lf 112713499443340)) (node (lf 1859763) (lf 6051162634893771505672) (lf 1859763) (lf 1859763))) (node (node (lf 14026940553) (lf 100059182432267) (lf 7231952423892539605018) (lf 14026940553)) (node (lf 101717107859607) (lf 119852807651368) (lf 101717107859607) (lf 101717107859607)) (node (lf 186922681647172) (lf 9150620988537844842550) (lf 186922681647172) (lf 186922681647172)) (node (lf 3260685) (lf 6272640657369000624136) (lf 3260685) (lf 3260685))) (node (node (lf 50031738724379) (lf 109960491614280) (lf 7674674288259443916838) (lf 50031738724379)) (node (lf 5033746499) (lf 1053965465221333032) (lf 5033746499) (lf 5033746499)) (node (lf 1144037465621381278) (lf 1008916274136924232) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3424565) (lf 7010456379322219577356) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3391851) (lf 7453223277486374420500) (lf 1597579)) (node (lf 56627600613411) (lf 1144050653854679160) (lf 56627600613411) (lf 56627600613411)) (node (lf 14027399365) (lf 954863182198259764) (lf 14027399365) (lf 14027399365)) (node (lf 131407411962059) (lf 123152819290198) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 42334217674757) (lf 128652189450268) (lf 7453232285785140805654) (lf 42334217674757)) (node (lf 11879702695) (lf 119852807929884) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 1117018059967332404) (lf 16040730831) (lf 16040730831)) (node (lf 17114783927) (lf 7231790284410349322248) (lf 17114783927) (lf 17114783927))) (node (node (lf 10403111059) (lf 7516618763) (lf 6789149504627947126816) (lf 10403111059)) (node (lf 31339772813353) (lf 1053942375476805672) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101239497) (lf 1144024264971190330) (lf 15101239497) (lf 15101239497)) (node (lf 3424537) (lf 7010591485112017682440) (lf 3424537) (lf 3424537))) (node (node (lf 1279039888305586188) (lf 1117004867103031372) (lf 7674674290458467172394) (lf 1279039888305586188)) (node (lf 46734412161093) (lf 109955995041836) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181492323) (lf 8634085142770878251080) (lf 7181492323) (lf 7181492323)) (node (lf 3211583) (lf 7231871351402665394188) (lf 3211583) (lf 3211583)))) (node (node (node (lf 10000343173) (lf 3473779) (lf 7674638249566820237332) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 112155286667292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385855918090) (lf 139646432919604) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438291535) (lf 9150612001129799385178) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187979) (lf 109955994943499) (lf 8191183113528157863958) (lf 1187979)) (node (lf 11216124826914795094032) (lf 1117018059967332380) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843385361) (lf 100063074795574) (lf 62127843385361) (lf 62127843385361)) (node (lf 140204243140798) (lf 7453160220494521352200) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14228299922) (lf 1008906378532012043) (lf 8191264183819008819232) (lf 14228299922)) (node (lf 1414164371814563866) (lf 1026930672914726952) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610245066955) (lf 1117012562409111610) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293473) (lf 8191264170624869285896) (lf 3293473) (lf 3293473))) (node (node (lf 10671579287) (lf 119856096297046) (lf 8781478938181588418608) (lf 10671579287)) (node (lf 125908377247941) (lf 112155286781996) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603336999258325028) (lf 1144024264971518024) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457353) (lf 7231979437793722482700) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1237127) (lf 9059926027) (lf 8191246162823429537812) (lf 1237127)) (node (lf 32438613270563) (lf 7516618780) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535388921925) (lf 1117004865827602484) (lf 44535388921925) (lf 44535388921925)) (node (lf 9372022478413690945710) (lf 9372063005305799114848) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1140957193) (lf 136347495235595) (lf 6125039693076896153626) (lf 1140957193)) (node (lf 1499191) (lf 112155286667304) (lf 1499191) (lf 1499191)) (node (lf 1008921229187940496) (lf 954863184077553718) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3293443) (lf 6789122469836043321352) (lf 3293443) (lf 3293443))) (node (node (lf 2214780949) (lf 123154362794042) (lf 8191183121224739258404) (lf 2214780949)) (node (lf 1144019320927797406) (lf 119852807929896) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 69825364451415) (lf 8043699260418551283784) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 8191020978444014092300) (lf 3195179) (lf 3195179))) (node (node (lf 2617548835) (lf 119856096477274) (lf 7453376419664914595896) (lf 2617548835)) (node (lf 56630687899719) (lf 112157702848556) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007367) (lf 116555749441620) (lf 15504007367) (lf 15504007367)) (node (lf 3424597) (lf 7305586274501646270484) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548899) (lf 3514795) (lf 6789122476433113088020) (lf 548899)) (node (lf 55528894308389) (lf 1117019159478976523) (lf 55528894308389) (lf 55528894308389)) (node (lf 1477224663142154248) (lf 1053965465221333036) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 136354878750920) (lf 1117009263874408532) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 352267) (lf 116557292929052) (lf 7305631311597431685142) (lf 352267)) (node (lf 1433647) (lf 1117002666804314140) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 1026940568519524404) (lf 5436465223) (lf 5436465223)) (node (lf 8523817079) (lf 7231754255613330292744) (lf 8523817079) (lf 8523817079))) (node (node (lf 7674638256168252833928) (lf 116553870114827) (lf 8191183115727181119514) (lf 7674638256168252833928)) (node (lf 105015642841239) (lf 128649974415400) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295916741) (lf 1116992771199991862) (lf 14295916741) (lf 14295916741)) (node (lf 3211535) (lf 7305658325498614562824) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897477251082) (lf 109960223391816) (lf 8191210143922015158310) (lf 85232590957989897477251082)) (node (lf 13624713411) (lf 125351842578472) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 109958679674952) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359031) (lf 6051252709085342334988) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3539307) (lf 6494001592850987663380) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 100059182333980) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490495625) (lf 1026920777309929524) (lf 13490495625) (lf 13490495625)) (node (lf 130857656139978) (lf 126451354222678) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 81000834017446539126980612) (lf 136348502523932) (lf 7453250300183650320406) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 136347495612444) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 1117019159478976564) (lf 14966972615) (lf 14966972615)) (node (lf 2040055) (lf 8191020976244990836744) (lf 2040055) (lf 2040055))) (node (node (lf 14161240211) (lf 136348770959412) (lf 7453277327278972731424) (lf 14161240211)) (node (lf 66524279136297) (lf 109955995090984) (lf 66524279136297) (lf 66524279136297)) (node (lf 136354475966664) (lf 1008922871206674490) (lf 136354475966664) (lf 136354475966664)) (node (lf 3195163) (lf 7674674271766769500168) (lf 3195163) (lf 3195163))) (node (node (lf 4228128799) (lf 981901276328181844) (lf 8781505956480817807402) (lf 4228128799)) (node (lf 55530505150469) (lf 119852807651372) (lf 55530505150469) (lf 55530505150469)) (node (lf 15772459235) (lf 8634103157169387765832) (lf 15772459235) (lf 15772459235)) (node (lf 3350935) (lf 7010528436916257636364) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3375481) (lf 7453313349478921994260) (lf 11074117765)) (node (lf 31339370061863) (lf 7516553244) (lf 31339370061863) (lf 31339370061863)) (node (lf 129206509478091) (lf 981894675969933364) (lf 129206509478091) (lf 129206509478091)) (node (lf 110621361574202983892762670) (lf 1144034160576168026) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1695889) (lf 5771689995) (lf 8191210135125922136086) (lf 1695889)) (node (lf 3691421747) (lf 1117019159478976540) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461298454544) (lf 900819986804178998) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1040497) (lf 6051225685288554807304) (lf 1040497) (lf 1040497))) (node (node (lf 1237015) (lf 100064887177270) (lf 7453232293481722200100) (lf 1237015)) (node (lf 69823216705583) (lf 1117002666804314152) (lf 69823216705583) (lf 69823216705583)) (node (lf 122060489244826) (lf 123152819290170) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227941) (lf 5682263784414951669772) (lf 3227941) (lf 3227941))) (node (node (lf 14966579351) (lf 126452897726550) (lf 7674728336952530599984) (lf 14966579351)) (node (lf 8412670172896167502018) (lf 136347495383084) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 9150539935839179931724) (lf 15369543845) (lf 15369543845)) (node (lf 3260747) (lf 7674737324360576057356) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1140924421) (lf 119856096296967) (lf 8191291198819703324692) (lf 1140924421)) (node (lf 90067113590792198824411146) (lf 954863182198259740) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495239061920104516) (lf 1008922871206674484) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1657386792661942320) (lf 9372063007504822370404) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 2214731785) (lf 3892674571) (lf 7231844337501482516506) (lf 2214731785)) (node (lf 30239992635415) (lf 123151745122344) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107619411) (lf 100063075024950) (lf 6107619411) (lf 6107619411)) (node (lf 3482023) (lf 7453205256490795139080) (lf 3482023) (lf 3482023))) (node (node (lf 3825475607) (lf 7516667915) (lf 7010528451209908797478) (lf 3825475607)) (node (lf 12819308721) (lf 7516897320) (lf 12819308721) (lf 12819308721)) (node (lf 105785658228184424664121374) (lf 9150503904843137646664) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3375405) (lf 6051207673089068548108) (lf 3375405) (lf 3375405))) (node (node (lf 6644097059) (lf 1035951068658057312) (lf 8191291218610912624696) (lf 6644097059)) (node (lf 98530627489893313900199942) (lf 1008922871206674476) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 8486484175180238897236) (lf 16040911015) (lf 16040911015)) (node (lf 3359063) (lf 8781325800401094754324) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 7453205263087864905748) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 1117021358502264843) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 1144039658134208556) (lf 13490512069) (lf 13490512069)) (node (lf 16644866248) (lf 1026940568519524438) (lf 16644866248) (lf 16644866248))) (node (node (lf 1400971) (lf 9328836636) (lf 6272631657866327261206) (lf 1400971)) (node (lf 7449485359) (lf 981901273039798300) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 1144034160575987764) (lf 6375989323) (lf 6375989323)) (node (lf 8523800663) (lf 5682263782215928414216) (lf 8523800663) (lf 8523800663))) (node (node (lf 5570207763) (lf 119852807651339) (lf 7674755346455666966554) (lf 5570207763)) (node (lf 135801968320663) (lf 100059450884136) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641470535) (lf 109956934729786) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326223) (lf 7453250292487068925960) (lf 3326223) (lf 3326223))) (node (node (lf 119857170497674) (lf 954875280517398604) (lf 7674737338654227218470) (lf 119857170497674)) (node (lf 14161600707) (lf 1117019159478976552) (lf 14161600707) (lf 14161600707)) (node (lf 15101321377) (lf 8412697192288196706376) (lf 15101321377) (lf 15101321377)) (node (lf 3522871) (lf 7010483400919983849484) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 6494019607249497178132) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 119852807553052) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399305) (lf 1144014369366392884) (lf 14027399305) (lf 14027399305)) (node (lf 1071985919098699946) (lf 1117021358502264918) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 918813498284261508) (lf 139647305891868) (lf 7453277321781414592534) (lf 918813498284261508)) (node (lf 16040583343) (lf 1117012562409111580) (lf 16040583343) (lf 16040583343)) (node (lf 44535523156041) (lf 1144042956669141044) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523604031) (lf 6051207670890045292552) (lf 8523604031) (lf 8523604031))) (node (node (lf 5704425491) (lf 100064886734902) (lf 8191183119025716002848) (lf 5704425491)) (node (lf 8120639541) (lf 7516667944) (lf 8120639541) (lf 8120639541)) (node (lf 16644833480) (lf 1144030862041055290) (lf 16644833480) (lf 16644833480)) (node (lf 3440925) (lf 7674701293364533772296) (lf 3440925) (lf 3440925))) (node (node (lf 6375596059) (lf 1053958870366240852) (lf 7674755355251759988778) (lf 6375596059)) (node (lf 117111478853827) (lf 136347495333932) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007331) (lf 8634112164368642523208) (lf 15504007331) (lf 15504007331)) (node (lf 3342661) (lf 6789194529629104635916) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221798021) (lf 3473785) (lf 7453340371076686266388) (lf 13221798021)) (node (lf 26940786647049) (lf 3892740124) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314800843) (lf 1053952271081603124) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203773485231) (lf 9150612004428334268512) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1302663) (lf 123151745089547) (lf 7453376400973216923670) (lf 1302663)) (node (lf 12282388627) (lf 1144042956669141020) (lf 12282388627) (lf 12282388627)) (node (lf 114912724066449) (lf 8486403093894271664182) (lf 114912724066449) (lf 114912724066449)) (node (lf 925793) (lf 7010456377123196321800) (lf 925793) (lf 925793))) (node (node (lf 5838921751) (lf 109960223064122) (lf 6789194542823244169252) (lf 5838921751)) (node (lf 96114251522628260181950494) (lf 1117004865827602472) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1826911) (lf 1144039658134208570) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 6272559594774731063308) (lf 3260711) (lf 3260711))) (node (node (lf 2214830097) (lf 136348502523990) (lf 7674755358550294872112) (lf 2214830097)) (node (lf 8412670172895966150788) (lf 1008916274136809516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 56631493189671) (lf 8412724216084984234060) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178833) (lf 5903633724897170210836) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4899086345) (lf 2953019403) (lf 6272586621870053474326) (lf 4899086345)) (node (lf 95668988559498) (lf 125351036928028) (lf 95668988559498) (lf 95668988559498)) (node (lf 114912724082885) (lf 116555749425204) (lf 114912724082885) (lf 114912724082885)) (node (lf 811091) (lf 1117021358502314090) (lf 811091) (lf 811091))) (node (node (lf 5436088337) (lf 119856096297004) (lf 7453223280784909303834) (lf 5436088337)) (node (lf 93696104703966975552176150) (lf 136347495268392) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6107586579) (lf 8412697182392592056374) (lf 6107586579) (lf 6107586579)) (node (lf 3178761) (lf 6272631650169745866760) (lf 3178761) (lf 3178761))) (node (node (lf 3825377289) (lf 136348770959418) (lf 7305703377987562766374) (lf 3825377289)) (node (lf 1515681) (lf 1026940568519524392) (lf 1515681) (lf 1515681)) (node (lf 140202833862863) (lf 8265096218100487585864) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522861) (lf 7305586270103599759372) (lf 3522861) (lf 3522861))) (node (node (lf 12013838499) (lf 123154631360608) (lf 8191264200311683235902) (lf 12013838499)) (node (lf 127007486189767) (lf 119852807929900) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526599) (lf 8412724220483030745172) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359067) (lf 6493947549655459119124) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p36299 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b4c05b5389885a022293bc165003e49da047c053011d4e1e20893858cea134a9c1c5f704914e0604b92b8a6ff1f0437f46f580ca026437a9358a6bb01949ae535380e210949a9537d88da13a29bdc84b104d4de606687d30e2d4dde1c7934aa56f4adc066537585424a529b9c40b09d94dc63e187d390ce1f4a9b7c09f055a03aa233c0a108cd1c5603280cd0e2a219437f8083000e4cf29b6c11103d52e862ca8576973b041c9b5446b814211aa326cb9d174219345d3536b80e20abc0755369882613429b1c1bd012a4d8a9b3c0d726cb03a4169536382424d8617c92b8a6ab4d54235535f807602da9aec259059e491c94a5359892a01941c79358a6b701949acc41107f11c6638c80cca6af1f7c2695355805203aa38cc71925d6020a9a9c5fd080d4d462d184ec8e3f1c7c06645418a3615029a7c0d3269b0394169534b8c46114290fc597243d1bae03286eaa6931c54066533da53208e2434d33d0199212e434884b0d094d1e02d814aa68b0d241ac5343a5d61e129a0c59709ad4ade95b823ca67f1b041ae533d8e361ece41f87b2a553006406692a90dcd4cee4078774a67301bc0eb81668f7b21543de5337824e4a6a3e5c7b70f954cd63da9333901e1cea998d27d26054b4e96980cca65f015c996c1fd04414cae38b80cca5570d2406692ab0325487e06684d7243e1c52958c1fb25614ca636a8e74a64f4bac3864277869209da992c4f70ac21522991c09704ed1e8e43487a2a64320fc3b9531f80da4c760279276a48b01b4922531b8fd21edc389531981664c5e3ba880f0e214c5604d810725c11bc637887e8a6272a9c63e814314d92a9e0a08147154d4c461578246a61f1e443b4c8470ed14a3e94781e4a61b1aec1a24e8381a6037c95f480190d22002740ce811d05216e42e885aa6171c74066530990d21e8c1a647ed90d21fb2983c2d905cd4c1616c834ca48b043495f476d8eda491416452dd83e64b7494a4e818db63a02981c2d905c94c060e8836ea5ff041495952fd895e03aa97dc4bb0b194ad608192b4a51b034c06c928ca5f3063c974529b80de075494d52e985b24ba297bc0cd25521dba97ac8650ed94bce0289252a5e301b4087843f01194bbe0f985e3047d4bb642a875ca5d72154381525180da013c92852b980ce033495c8160a5d30b94103834c8f4321ac3d052e781ce0dba972c76f25820b2a385c8670e154b8e94882caa5431a149508818a5c3015c05e52df812e01a40f992c925bb09e496dc75b25b3219c3b752b7a56e1d7296bc06925914b560d981a5019a02d4969c71510ca1c2295ac09b009a02f256cc64515b11bd63e586f1819a1bd438f46e58eb21d8437286f10dfe1f2495a47c58e320332375c0cd0e2a1c6437286eb0dfe1f1495ad2b501054b461c480cd07f21c64967c8550f894b363b0880f0f914b2e2598590a59307cc11c52c7871e14941fe52c580a2489a961c0b305921c2c960c8670f054afe0278084a57b013c04352bb814212a4075472590aa1c9295cc725256f215438c47878de21e1a95ac00907f14ace04d928c8e43219439052b1857601c41848246a55f20fc39c52a3a5461d62956c8650eb11cde43387368f8321943e052ab8e6e4aa64338716a51f03349478746833b02740ce52a782060212952c12702c91c9e393883f0ebd4a8e43286fea54321ac424422b813e08aa91bc0a1246d4a7e3788760a53b0134042482f90d220ba94dc30b02c94a663b080cd0de21c72115c2b70505088e111802104554a5e21b9286834302740d0529583e608da0d0c12f03414a4e1649291819a1e04947c8650e294a3602a80bca517034c944c0d506dd4a1e036808aa50b2bf436b8b00908b01c415d81fb04911bde37b8844a507008c01a8220a503014c2194c2b98561b5c613527782160212614c09d03411e7e36a86db18511bee37d879e840f49dc3d04205840a081c349527f831e06aa93ec8590f1b21a43c6527b8d420fbc2945279a47600da3cbc86b0f2d49de435878aa4eb13d4288527382be0bf2426c84d0d091ffe39f87ef90ba1fba398c6a70d991be637c87308dfb1bf43ff8546a4e30d34937c807102e1ea2936c86b0ffd49ae3f587f790d61fda934c14105cd499e17392658e7e1e3e42e878ea4c713dc2a445c5806200cc2e25261856e09fa92fc2b5050149761e7848689df117424344e589ca035c277525b89e6143a92cc01f00660f6292bc1fd04fd4956036810d0109494e03692518882022a927c12b029548661ce9218a49b0284258839d08d5492e093814aa493052c0188226a48f1d64922c8650f011eb643287aca487035c07381ea810f01b408580868f8f1f1c920c83f0e4d48fe201923d8bde17e4349523b83fe0804349523980e612c42005237896611aa91ac6bb0a8148ce25d80eaa46307342c4522f821607240f5522d821648ae0368084a453042c910480b90ca202a913c06d087e02222d0c5a1244b12b4276522380da0434044522180da10e4044521f90ca1f7a90ec2b30cd9486605084b108c5162e05083972431106e255807308360e5420145878b16039c2c3521b839a1684256858c886701b40878433010d486623f84a908c5485e25584270801485615c8282a427080c13f5211888e18aa40dc8691035483e223854ca41b140c2828036a4171584904c4f70a8d) (ReplayFast.packedGroup 6 0x485c7dd81a5010a3a0e01c805122ba094414692c2810b01bc042812701173a0c0b240859f7644d407e910b012a01a48218043010a022c087842d087246fc8de91b9092e11d496a44278932128c8df842723793f6e034829d00de025c0f9841b242e3f6c7ca90fb01e60a240db82790ede219c38b8783019a4a5412890ff00a202140459319821e10b488f849722394b060798289034a4b027edc29d03e64b7c0378fdb04a205940698e83010a4a9c0288739023a40ba96fc119024e1ce4953d2a7034a068c7b552a79f4a069c80f4fdb853a025c0f9834904fa1dbc43387af0f061c5c3b888550eba06f4034806f0472176c9538289050e3e947d580fd059e0144066835b0c8e021424986bd276e3f6a953c29d012e0d2413e876f10ce1e0c94a8fa501e64b040d392a7009e407a960c097069209f43ba880f0e221ce400280b2a52b0a7494a52a79f4a069c925901ea52b03f4164476d8eda09e239cc097037a0d2439c8192a4ef0a748bc9105012e06f41a4841b226203f490b8fb10512069413d8775101e1c4439d93b8a42f013403792a68ec34b043b7441b80de072493b43f3a63209ea1d5c3ab083646548e89119236a4354034829b012a06ec0f983f3228603f495a8fd10512069413c876f0eea219c40787170e2203340598039008e10ce8fc806d011610cc21091fd092e47ea1f9c1f3024206ec04a829b00d24e6c7e880f3051209e43b788670e2e03341f98759a73245ca1f9c29b012a07cc14482790eea203c388877110aa1ba4079806904a2011496f80b30032069c1f9905f23f610b495e441b883644348c091a7217e1c7604a81bd06920a9c0f982f92689106e14e92b5083601a494a910b216e3eec04a81bd02420be407983f122ba01449cc91350983025403680850116043c21b842b237e46e48de8475008e125c96a43f181e601a403681ef04a20a3402282370ec21d6440788650e3a1bbc38887290f02033400c80b702c20b2c1c383f1098246f490b91bea52b0a7404b81f3252a42147c081bd069203cc144827d0ede1dd4433880f0f061c4439d931d213206949dcc0b3000a064a98ec28901e64e64853825105914a560f9809700d20a740e082f9252a4c747ca90fb01e60a2413c87710ede2154433875d0e2e1ebc0b7823f019a0d7480485db0926193c35e804f224648ac9dbc0d50cd94a5617c81f3012e01a414e931d1f2a0a2413c877110aa1d7494a8251245a014487f531d85f207040f98097053a0d249a2441b853a01b48bc9105215e3ec404b81bd06920484144827b0eea203c39d8193034a069c898931d20750eae1d5841b1e7a43540ba817122864bfc82f53b5806a00cc114925d02a54ece04a93b888370eac20d8f19266a42ba970c097013609f40f892e122ad21a62b692b902c215c439487b506bd15b62b7856d10d20d7a99ac17502e244c4999d2ff2075106e1d5809b00d20a9c20d82f9210a42fc76790b7012a06f412c80f9069207cc13e87710ede2154433875d0e2e1e0c3d78239019a176c24982cf06b60b2432586bd050e43a4853866d00ae035405e532180aa052a20dc41b1dc642140ba90fb02e24bfc804441b854e02540de93b5234e42dc78f817504b244d49db841aa5bb07342cf81ea87570eac990854325ba4ccc8c091791e3244147d8829d012e0d2403280f9037a00ec144827b0ede1dd4433880f0e2e1e0c3d78711019a4d7c05981a522624cd48d1829d06b60b3435e84c12436468299ac0f900ca0a74066857106b54cce17c93b321094b761d592dd075602540de9333230245e47d8829d06920a2499a827a881301cc2045333854e06f404a9333276b0d240f9934584fa4cd63b788670f5e4d12999d0b71e3e05d40bc913508370dfc8d643aba32a474488c91b51e7a43547e88069053602540f9825901f206ec090803b051209e496f87710ede1dd42ed885510ce203c37487030e2e1e0c38880190106033416580b707560f9426191f923f6106c8fe5321a76a4c8496ed1051dc644347ca910b00d20a9c12c809305124b72990d3b5266602540de9321037a02541539335234e42fc1a481f302424ee60cc87398e7209f299ac2a7266a09643d893b902ea0dfc89a5335837a025478f8ecf06924d14090933503314ee61538069012a42dc7c08349252a0a2496d827aa76b4ed488282f921094ed604a81bd27664c868c09179215e3ec414e834902420a240cc827b0e734c8439c53b3812a0a9c17c90bf1d9e42dc7c0825901f20d240f982890eda09f29d5c11309d14cce9d593b5275a4ccc78c90af02f246323dac80f0f694cce99993b3276f1ec485b81791e3d1ec61538069037a4d143d89294a6670a9c03481bd012a46b486593b10692048494a819926661d829d9c25727654ed679e90d502f247823d8c75d10aa1ec29d9c25b1e514ec68e482591e694ebe34486cea75b4eb485782f323194eb617c82f121954eae771911302f242125ffc56717fd1f663db87d88e6b219439a53a9812603cc146804501654e9e04e81d3271d4e9615e938380e24e0a9d1c1c901d54e860fd8224a53b043494e52f7a5ee09f290ac09f24294e7e036805101114e7614680f325251c6e38d80cca7370134916539980a248b29cbc05124a94e560269254a727045425580eaa7231b6c72b538f822a4e3625680eaa717)) (q (ReplayFast.packedGroup 6 0x46f624985db08160fb420391bc87cb4bfc821803d01f2096414d8069046e1d6c94f87052616124c04186e708160e1c1f291ff880246f28fdc27b05364ad4034808505de025c0f992c526223cf488c914304b203e40ba81b302f6488c86a905f0eb64a7c96c930b04f20a1c8b9812700aa026c99c91ff094647ec9a4818123c14d26093806f06260c1c0a885190d2648ec1d08036a62307cc14d82ef262209647718349268348a499ec27d25b21eba988c1f305360bbc911875b25b209f413c8349050e3b8c87d90ff02f605d48049085024e015c0a552c583e60a6c177810526223cf412c92230eb64b6413c8287258a45ca988c2ef2622094412c93359e124c8602b931ca62304140f9829b24461d6c96c827d04f20d2414392c521fd4b86128825925ab3c24962c05701150ca608e873886430c84345832886b34b341fc427b810a0bbc882919522f246041a482a306b23ec4144827b0ee61ecc9144359a20a46540de917905460d2404282ef01364ad478c9335215e01bc96a913106b205ec3d7903b25b20154093827d03da07c401b915725c2030c08492c4a5df06048c652d5a20a06f41a4810505464b84963c7730f660d62434c1c510d11db614c876ca58b008c9da52c381264b0a95fc09327394ade049938aa52b01a499e526180d24ada92fc0f125a948fe039923ea4af04049c346f5893a1bd2927c29b26b91b9603586e48e730a8c39c4277812e09da924c0fb26d148e624c934090db0a74167486b81324d2a433c09926ed2196153936290bb01ac9774855893e4b1a429c05b249121460399388909b01cc9c94847892e4d6a421c09326bd210602d8220810701940414193812a064a11bc069046d02de04980b684f3025c13c4195812a06520ccc09503310fe603583f88167024c059444d813211321fbc06b07ed0ff603583fc87f701ac1fd4197812a065a11dc069047508fe034823e847301a411c423d80d208f20b0c06702c1112e04c844a889f026422740b5812602d205cc093017109f604b827c88a30264228427b812e09ea41fc06f257d20e642e884c9053217441447fb90ba1fea3cdc85d0f351d9e42e87668e5f2174397481d90ba2072374c8550dd11d5e42a8756902f21949a446e390ca1b8a3e8c86510711ee643287d08f571ee43d547958f721e523bfc7b90efd1dae3dc876a8e8b1ee43a247338f721cca40ac8171029201e40b88068ffb205c3fe47f3902e1fca3eec8170fb91d0e40b87429067211c419482b908e20aa3edc8470fb51f3e42387ce903f211c40f46f390d61bca416c86b1059209643588248f6f1edc42148118f6e20423f4c7b70fd11efe3db87be901f203c420480d907e20323a6c83f0e991b9e43386e68eab219c3aa46e190da1b82342c8530d09213e42886849093213c34246f390921a1200cc6f300311bbe37780188ddb1bb400c46e98dd20062373c6e700311b8e3718018a4530d240de82a306b1488e0349374a42f06cc9db521389564d4a7edc07126211dd604f925e8edf027c930476180b6493a38bc09f24ad168608985a088c7028423140c38136030a123c071048d1196050846488d30284234424f80e2093a125c071049509260388248849b01c4126427f813e09fa140c09f05010a0e04f82828867027c9094285813e0a12201c073080505b6037816c811b01b404640bf813602fa060c09b0181059e0378166811301b4044419b813a066a0cfc09d033d10160398404880f01cc203440180e610021f9c39d24710eae028922282d3043c96240cd80a648a205ec2bf25f902161d58085232a474488c91b500d20a6c04a81f30eba450c0d980fd017a3f4414481a504f21dbc3ba8867101e1c5c38880cd016600e401d804708663cf205ec75d2286485c79e817b251a417a042c3ab010a02f40b4910d2302469c7e08095037a0a9c1a481f304fa1dd4407873b1fb649dc9dc4169853a1d740b491051dc63e5488590fb04b2024c14481f304f21d8494a416987e605a49908f1e874f16e41d34169853a01bc0f992df02d14b0614e8ef725823a621f9c095053a45e478c91311f620d2407c81a500760a241f953bd86ba1b5c16753bb85121db29a2c1c9254b01bc95240bd875602f48869181234e02540de8349054e07cc13e8775101e1cec9a293b9a26e4edc946904ca76f025408e81a3032502f604283ab017a3c7c3ae9321a26a05ec9469042a593170401b528d824e1dee03781688ebb07240b5c06f02d51c0e14986498f220596423877a817b02141d593b7277202f477190fb02f640240939320817b01bc32480bd024e4a340b24649853a025c0f9834904fa1dbc43387170ee221543ae87030dd206f4034811d0e72068c77b80f904b200f406692c90032020c24985db070e0fa42058403229102f614e809703e60d2413e876f10ce1ebc3c187170ee221543ae81bd00d201bc75980f904b2033496482cf06b6124c2ed86490d7a41d433680d501ca02f40b253b980de3c64898817b2076049c0b453b787564d160e4806f02ca007c98ec105011502f600f808b813602f2042c3ab00de02148869181234e02540de8349054e07cc13e8775101e1cec90b8fc11fb649dc89b81a50e720474045904ca4ef01bc0e481649fb7025408c81270326069c826408587560a7493b8fdb2216025420d913501fa) (q (ReplayFast.packedGroup 6 0x4ad497084c2a76f48ec11244c3a56a02149d884c3258b3b8c0bd9009266e05d484244c3a7624e2c04292d5036603f40f98069276a4cdc0ba90e509864b1485344c38532025c143803f04f24b943b892d925d64cac2618082a76b05ec0ba93891fe10026041800907ed4ec6042933527570de487d538ba23a44129afc52502c14d5e40b9356a6670afc33652d5a5de447404292d526be034c06b810302123d3402a80fd036607cc0348299012e4e2c985933b04f20a1c999538b8932126c7a78f510d9216442ad812d0a32054a9afc085223a4bbc95992d4a6674b1478452c38926126424b849b1e9e3d1c7a881d900e64b0a329c80f0ca54b5696a80d302063acc960c16f25823b3a96ac1f305324ccc13c8287256a4b52999c1f305321dc4976823705de4ad4759816f270e3b3a977d11d03e60a64042933504a2095c12c92ef26be3e9477b912b22760a24079805104f24cec38886b926654d7e12b81f326be4c7c1bc93b0a6ef0e54204535f85320de47e39057051203cc0d3804323f14bbe12c92ef06f2095c9cd93b0a66b44740f98097266a03e49bb935f26ee4cd488e80852716072c0f993ab06f23f1c0bc93491f014e2e88e81f3266a02149d5937706f24e2a9d5c0f90532025c9dd538b9ed605fc7e35377a66a44740f98299010a4ddc9c5901f273a44ec98682ef24461d6c96c8279050e4b14895539da716407c0bc9099272707549a4538b82e205fc84c913b27130c2c9c3c1d502d545261c49148a6ef4cd4042837925fe03e49bb817f07364c848b5537781f20e6c990902ea6bb4bac041535b89720e542015335a23a07cc04b8085266a4d6c7d2828901e61db29add35b020203cc74c8fd906f205a49ae53758f960fe29aecfc71f560b3498f8f6aa6b707cc04b935b26ba3a6299ad33525dd4da69a08770a66b021495a92ff1d660de479a82cd26694d8e1c483f8a6bf3e949aec2890ed94cce7d292a72666407a9adc10b248207cc04b839b0eda0a247d55333808602ca977d2b51ded4b9614c92e504f1080611082010c794b1e3ef84d0a5870afc07548538ffa213a35cc8530ec2052c2ea812d0d260c3435c8344a23b4474898808525863c64977817b20764cdc0ba90aea58b01540aa814b0116030c018810924ba08a2961d11d22624ad47d881a5053244c407e8fb1051247ec9799156a3f701140f891f981664c5c13c439b812e0a1c1cd511d8532021488e8fb1051203cc8fc91fb1e32098c1bc918ca3f7042c98f903b034e010c059870925ea09e40f8924122ad47e67d881cb23f2455c8fd903b27323c640bf8171231a42bc960c30b02d547ee1bc918d263e3c640e58179269242ba8fcc0f30512025c1cdc1f10ed90e661cd83990d2547460df8816a23b4ad478c911d266605fc8c6511d86f20212171c7970f150b3614c8287009209ee0f882e304f208743ab8770810b0214177827b059a4742377d2c704f9192e027922a87cb069c19442cd87ca09ec37782cd0c953a0e979915c8c973eec89a910b034a1eb48ae864b1e3e05d40bd935b216d192e7dd91350c96442a3d6c29b04a21d660798045051a4b0a325c1a5053602540798e8300d21302166c6ef04f60a6c1f28069010a0bbc04b81f30eb21dc43b992d926764bb43d98783046e08fc12882590bb61eb488c90fb1f2a43fc77180f1036e0a240b4835d059a4c2c88f86bd0c96124c24b91230cda447406a842d273d1eb613d808505de07cc14d83e50eb21dc4976823704b2094499d87110ee61ecc37787ad25823cf23d6c7ad01e60a24914914322e6069402880b3250e011c21c91f88f5b48a47e8475984f247ec1448f948ddf09ec3ac86ef04a209648ae93991e3d1bbe042827b0eb2442c1f28fbb0dde03cc8da81bd012a0a6c03482ef23fe3c7c01d87ad0eb64a7c956870b0e0a4c2c3c0808309260b3c9ae840b098602d48df846d258a044c27347ada36a3eec3778f1f0f5a46b414d82ef046e07b40f7915d02fe2104821535d8392069c8219349824e059a3d6c03b01e606f404a829b00d21eb43ad929f0e161c1498580830926102c9a4915d26ba02d423684bf275646fa9a4c0f3255a1e0414d828d05911eb614d82ef0f5a08f28dec429080d1eb6177803b01e606f404a829b00d24d2401d80f3053606f48de86ff0e0a1eb43c393bca37b46f4041535d834e4d6e9a99042a3ff042c8ff915d2483014491551ff81e60a6c0f7828d046e4ab43c082c88ddf46d40de809505de42dc090935d1e3e096417780f3053606f404a812126ba3c7c0b8904300764d6c03482370ebe4a7c92087052616058424980830dde102c1f5838723fd4d7614d939907e245723acc27b05360f9404282ef03e61d647ca828904f21dc4976823704a2096487f93991dc51d660f9829b23f61dc43b992ed0f6608dc128825924521d6479e5353824e4d1a9a0d2ed244547ee13e827906920a247e843e584f602141f282ef23a3474488691a706920a8c0f9934087cb4ad413d808523f6442c8da8f1f012a06f41f2913502f6410c1778175216e049c02a80f904b20a6c034933923824d4c11b935b83da07bc420915ca6a74a7c9858499237e4d2e084808a87cb46d40de809505de4bfc821811d07ca07b40f7915d00ae08829a4c7c525d6020c20585db26231aec30e52c58b3e168c8e08499237d) (ReplayFast.packedGroup 6 0x3ec424c8f4f0e3a3b3c794c12726711ce617c922886533bdc759934502fa40ec194464b9e320a84042864b248a3f42325c10d0c964e5c15081f31f824e5c036929d254e1ce41bb8f28a05f0a840f993689fa34e5c87d900921fe4e547ca81a923f13f0695a92a71f8247e4817912b02fa45aa7e0cf6b1f8e05f47d243f19e320a840f980851fa23f041f84fd982420be443493b287e30fc47ec8ee2a0770ddc79a4fd987060dec37743f187e240241c1911302e642142d1922e9fa3021478c82a103e63f447e0d31f1f823b8a377cf35054207cc79e8349037a0bc43774fc186f63cf41a4933d1f813f460428f1903e601a41f28fd11dc6044496e8f4f06f606fc24c8fb11e793f460428f1907060a849cb8fd12012444c13dd0ff04a609ec95a8f949fa3021478c83f187064e5c95a837b054247849c48fd91fa20fc48b94fd983e6460412991a69e533f448fc91728e731ce48d3811d23f23daa1f2c1f31e9a447c838939b06f63f641f291fc9e3302148828f291e3201949d69131030203dc0bd8175231a40ec8578127266e4ce48ca91a322ae124c24c84a323424674211877b08020c1e183831307430e841cf8692a2af44c40d98fb1002607c49559157262a47229d6c38101094bde1c18084a557025c15192aa9f63025c151834925ed3ca6042810d0c9602149cb915703e20434882903b023a3ca4898817d02de068c8c690af0e7244dc8ca4f29810a4e5c8ab903b220a07c495a8fb107ca3ca2951d2a304714eae1cc83d8a74712ac2015399887e02329c5c423080d4d4e9a980f101fe3f629a9cfa501ea45328f0d35320be3f448f0827b22e54d4e0f9834926a64602194cf3d06523aca9c4d02f04a6415a9b4c34926a70bc49b4827ca68b3acc0d18ef6a66b4bb411b5333a54608da98cc1a7034a410c98f9134a5df20fc82152c5896e102295ec499102d48ce015816ca44f1b7c51451df80de075407551d58062052a8e4d2a723923e040d29098a3934d4c7d581a5225546068c08fc6a34f3eac1f2902ea3030f9482b51638cba1b2a89bd29b223b007c915510d85660b4a85fc06f274541360de81b322851ec617887b09f830e0c91482ef268a4eb2794c37b23293a0e15881d9271d130e0ec84c2885f19b433585bd0c790b361c483f684f7010c13d4085810a10bc166910d23923f04794818102f205fc89b90bf1d0641327e0d1c923023f0412991629f8347248c08fc101da447489b817d01fe41348ef804f244d447607691a705424ad48ea4fc1a302469c15092b51f82447489b81a523f2458e9799162a23b4604150911ca3ff1edc3b140bd83aa01bc05e51fb82ce00cc20051d59f8203d48ef928123aa011c21f92bd01124134028916304f70a2c13d511da45a013c028904d22c60fc60d391f8859b10bc042911d059a46b41f88f1f030205e40bf9135216e410c741c1cb26910fc68d683f1226a05f40bb9043272642da3d6c1d502cd0fc68d6825722164ad47dd83f103761eb21f8cfbb235a095c88583f10f5b42dc8ff82ef268a410c0d387ad273245721f8c0950536048417a83f11d051db695a8fba886f12ec21b44c3857e48ca260c5b70c790b3688e842f012e07cc166828901e613043b69112898344740f9829b059a0a2413c933b01e6025c034842f25de06cc0d293b12616130401c804709861db612b876c89873cd48f4928123ea125c8f78421250d0b3688e842f09863e548898257059a4cd407e8181073647ea166c25725fe40240bf82cd23f73b8c97990fe898710bc04292ef09863f1c0bb817d1f024e4c7b544c3a5de10bc04292b5098605ec0c0817520ae4e4c86551d9896e1002261cf3502ee05f476793931d6510de3649332885f0214261842f234e0de489b8437258a3ca221bcfc123020a848869137034a03c48fc9163012a01a4028922b250e043c8ef8437085647548ec804708ea125c92f51f9851647ea260c03b01de47e2217c4c3010a4474034829b271603f4217910b1f2a025c0f9828904f24b642609009266e42140da932b263205d477153198536442c7ca81f309824024027922b26324a1a260c0fd0352010c9d5442f885e13040bd817520864cdc85b52c385b20d2a260c29b03e6130401d93b0898305ec7b5933702ea3e02217c0fd053601a42178fbb1e3e4b0c85b929b003e1302961c16f2086013c260525188ea02d2217d251007210bc92993ba885f494401c81f30366025407e81db053601a40b793891d323acc14481a5008e09e47a092d92676146c995871102a202e4015803308da0f64217811725863d329c4c03924a549460f9829b27623a6492893891f01494614d81f3276205bc9288f6aa7773a647678043266e3aca9dac10f24554ec607e81a527570a248fc538b810a4eac04292ef06f244d288ed105223a45e2261c085256a130c7948379258a44da970c035044d4b562558400a58b05ec0ba904d266e42fa960c5d70d731aec30f44c3a56a02142618f1f0d72410c99b90b725fe05d489a46b986f205ec89a44c3a56a02149c584c304a209647848ee300ae4bbc35c8eb302de4e2476744c3a56a02149d892c5098604249d8808525aa4acc9da44c3a7164ad404292e101a60414261825104b23c2477b805725821ae475953b9806a0f6a004c8170e3e1bfc3e58008a66b4cd487d52e1a716)))) (q (q (ReplayFast.packedGroup 6 0x3aa89dc4b9080d44d625584e8a2630ab438b512b8db61b546e751238b56173a890c47108de3d9a88fc113020a3db288cc54508951c3e957870f0169444e04f82b701d5442e08d81211ead441602f8036a1ff1ac434950fb853207c41438278a1d319d416750e7839e04bc0b650df896e101a40ec4b1103943561388645236d432e2d485caa16f13cc2884825904a20620aac1290335053e0aa801f029d42be15c8716a14f0424275481d873a100a1f0c5c9103a20c21ebc3d700460f8250dc109017d284e3ca82e4869f0d3c50d86d7142542163f6881b0b9219fc28750758a02147281dc3cf0a39407e1e785d89fa3081c9834a178b6e18da4fcc45d0aa927ae2b1854a93b3200c3f78510937b0f2c2484927875217221a7c34f10121eac04a8097203d22b625e81db0b490d3e4ec89eb142640ec4de8fd113f215f404a8093142e1b3c1a787a9124e22b43a1904d829206b281dca13142e3f444fc857d0a02155c2aa86cf0d96074415f84b50cd218bc349902f826a066a4ecc0950132153427b89d892e71e8439e434f812a025c1a9834f12e5407e4b9892720130b641a84fd18dbe284a7ddc1fd05013eae04c80971f49285e35386db142d3e962d5862c9f2b13d42a64f51856e4c0278cc0690f924b3c94f87c5001e08e241fc0990942205a3e3c09b020a03aa3b8c01f04411db61ca841d08011c769bd85e88e23016405f435f86920d7a377c46708d60e5c248464f87f24dfc041464b839a044c9c6460580ce149442a87c702c117862de86368bbb073c2b8c12f033510f6086842f80a64882213c5d7086a0f6a1f8c12907cb071c0cd432981ea011c23a80b684f7066c0ce81370aa9021614381f125c901de042807722f209ec78f8381226a06041be91ac84f7442c086827b226a0ca48d6817702fa4bbc85b4329a72e4574086806d012a01a4922929d208648ac0468fbb02de012400f8053216e4a6c99c91b9087a10ac8da8605237e0a9c23a925e84f70c1c8df827b01ea1db2183c10d273109ee88591bf021a01b404a8069273648b47dd837b003a00e40299319011a46d48dc82a7037a11d405a8709102e124c213849b2382470c0e6857080ef021478c83f101da09ec07b80fb00ee03bc1c090fb229a3e941838fd1227605e47a890992726450a183c2a103e601a495990fb0bc2407c183837722850c1e08e8097069209f43b886e90116007c02c83072292451213dc3f1010a09ec1948ee321f601b4078929d1f290ca613d83f11e3202141f2832901da491477b80f125663a62194c1f3065203b49cc43e584f60fc478c8085085e0f9432585dd1ded192e076883e8bbb03fc7a643e5a6a607cc95a832884f709ec1f2931f1dc50f962ee827ba5ee3c64150808507ca3b8c8049113272e09ea1f2d2f707e203b478c808507ca0dec9cc86ee87cb02141bd83f1010a3c641f280f525ee0a8437793970c9e192c7d5825323c1193e78c92f7256a1bba217c3f1010a10bc0ed80ff26a64e547a6442f87e210bc77b92b526a510be21785dd9e3202141c1837b0bb910be1f88085085e0fc478c808507ca03d41c1837b0dde4e5c32790d52196429c129902e8c9f4ad47b581730c9747d407a8fc68bbb4c7c377442f9dee4e549a943f19e3202141f893ad085e43ec0bd8175201242142ee911f209a4d22183c4230ef60c1c96a45dd8302444c0bd900902ea421499b9119036e049c99c9121054207cc03480970932165c985871b2676203c406827d068e177489182b30c9e4d22217d3ad07e23c64042864b022a1c740428f1907e24eb4325842f20761c44826c0e510a53f6621d931090a704541694711a6921c42426d23b10811c468268115054207cc034885306923ec413e849326761c447ec817521ce129c25190e921be0acc4268423013613a47c0846d0076069405a4fd986920a840f98069012e42647ec914ea0774eb40428f1907e2192c08a84ad0b3a10ec27648698b864b22325c64b215e40ec0ea8868a077192c2179349207521a683a8868a15f06049ce503ba076060483ac17506ee432a81dd09902f221a61bb913a8c9710bc9a7864a8c9f034c16946058c0a126425192028c0b481c24b92048bff17fc30286928c974d2482682a103e601a404b885306923ec4327864b024205d417c93b310d2453a327c853209a193a7e0c6bd0b21214e8a1817521a9193e15081f300d20d247d8827d09261dcc95787b324520d6c17c86bd213216442a18199032e156c08c81a50a02053402a8f80885f0a840f98069085d15c615980ea885f3f442f08377209a3f041a48fb110a609f407281d70ee61ecc1ad85710d7a124c217864e9fa33f440bf817b22753f4680f818120ad15c608e817b276615c48a74fc1a0be05ec8a14853869209f43b987b324520bbc0b6801f25be041c04545e18bc242640bd8ff08bc305c40ba901e8bbb071436086570bc617742f085770af213dc429852c9ea3096c817464fa0be41d483981bd094e3ec2325d0e50932439a1f8cf1903e602141f8864b1dc63bdc1948fc1022a193c377871d85620b4a327cee31fa23f0408a82a1036607cc03483491f621c7413e8ecf0ee21dcc09392ed0f660b4c07282b302da3d44177823f0c9e0d7a7e0cf4d1f823cf481d8f3502ee4e4c767503b9e9a3f047e8c3771e793f060d981f300d2) (ReplayFast.packedGroup 6 0x48b413792330912227a137c26f11521b7c459426f812209bc100448981ba036404e89cf0b12240a137d30d11ea48b404d802f003a23f44da8879131e12244d180b1075e0f647be8fc305ea3eba057c0a1013a157c2ac809104024c3491680af139e23d4050809d013e01dc06c80cf005600742a2826f03d605342b288871101159604e809b272a481c8e482f526a63f72137c0d9019e007404e853313aa227c0f5808903c2252c87982f521dd02be06c80cf013e02744e788fd13aa227c0f58271031e078487840ab8136027405489a51306151475d90870826420a054c0a91f0611bc7be40a988e211cc86e409184024c3491680dd01b60364016809d0152162404886a90d4e093c1b780ab099202bc1aa91e1031e22fa057d1e521ae0bd48cb40ab815627a42b389f2815715842b78a08814b00ac00e814b2031024606e80d901521624100930d245a033c017801d013a02bc2998401011207ac4a2815f129602444548561114502460df80a10136024404f818f031a23fc43b89e90aca07848478f752132425c136826f014a02ac1c792a89297420483c81811d7525160af90cf213a060476940afa61a23d406e80d901521624100922d013a02bc44d89b9136e1584481c18f0993445c84482f5220d02be916930d040202a4264887911ea037406c858912a6240c4a288a913d215bc37080ae928b158497749038d4a0b6c91680db019e026c04f8903129625148bd828905a646124a5c4f3019e028404f809d0a56422485c87f904e20a2442590f52186169c886863e928b036c06c80cf013e0bd417c91b123ca0a241b791cd221a1b2a481cfcb1f0a0bd47d948f581b6222e01682468993037406c858905b60274481888111f223fc0c784f50ac2445c2a4908905e649c2054c201261a48b4050809d246615642ad855f09e24c0424480dd019e028404d802f003a027c43c84e707b202a444d89b9133e262c05884c51f7a3f5413883b1137502a624484c90dbe02a243cc0db005600740168615048e08940a68919268a409481582f51fc11226050809b0dc210ec21a84888dc3037406780a10136470a264d2c9115102be4ca887901ba033c050809b012200bc00e809f013a269c27383d901620ebc7c88fd51f723df47e981bb092a1324263826d102e1b82054c9ab01ba033c04d8091005e007404f809d0802139c1ec8999075e131488d90dd237648047ea81bb0242019c136826f07ce0fac05780a9255108064a8895312b623d4986922d129614c44a2888b031e23d4067802b003a02741008535029a02240a18e9f02f23f724a5c88b01ba0364050802b003a027c04e894b246647e42ac855b0d1a46540a6863d1445254e4d886db12ad0806050809b003a027c04e91091f1a09c41458953040243f24d8d30d26fe26c499b9233273a1b6c4e180a10136007404f809d13de24c450e818f066608047c6828b21f9270e36d809f013a270a9cec6db013e027413889c392620ccc884818f13dd26c69bf9337138627fc36a930d245a028404e89b123f215642ad89e52733157c278926a93631b549d6939d13e626c40c79398a75b1b6c04f809d245e27bc50e818f04e2442419b88eaa73b1b6c06d80a10136027c016809d135627bc058818f1f164e54138824f143a4e6e32c863aa733036c04d802d013a02c49cc49c38db6270a9ccc247272948be050809f0982026c017801d245d43561aa90d4a72b3e347b982f51f11213e42793938fe6143a4ddc9bf098226ea9c4d017200206947b1537f8db62412917c48f091a13741ee50199f3640641a4922ea6f7172c9b8c81f0f2149a616b9268a0f70b5c17348878142027c04e8887098222bc138907f1ffa05bc8784887910e0074016809d045222ac10c8ff921da05bc83d5369a01e06947ad522f813602749179018a6a706a483c5345a68a084c10c88e2a68b231410a8924a67b08548dc4a239f3609c451151f9814202742be85589447036c06c80a1013a27b42ac857d06de288c80c4f9b813e47e47cd81a5034e404a7cdd1f90136027c7af81a31f354cde36d88b2a1eb43d4457531f8fe64c6643086b4a603240c36f8904a5ef111c31352ef8dbe27ba972c4470a8d25464a886df12ad48ce050809d24652466972814302822462972c887028e226a96fc425080549ce3529272a5932754935c6a502be050c295926b0a214aae2d58271088e18b2953c511253b0b9c922c7950fe948ce280855aa45f481c17c8fdd20f206a47b9522d81b248ca913c55f0d9d48862f68692a40f026c04e90ef1ff606a47c4520584e20d4431488330f4d480e9138a02a3fb085486551f98136027c04e8f8b21e206a47fe4a2392a60d5451151e193e60d544a551b98b56172a8dbc0db019e0b4a87ac18f13d9406604d809d1f3f3e7c87a49ff8dba1b6c4ff4f9fa36e40640d38f9ea1eb46e487a51c9813602748798f8d035240028e1c4ed0919470617182fca37f1b6c4bc51b9a00606a47c751b7834606947b251b5856a080c12451ad855e46828d3c20904161a4a8d1c09705324c2a8d0c1fb0491467624e838f07fa4dc422851958b3e163a8c0c06903de1b8a8bcc4a1071e178c1fe51738132127c40b516b854e07143e2515d81e603f4746515784aa07bc10e514f83a2066a8a6c111039603aa8a4c5570b1545160889143839a)) (q (ReplayFast.packedGroup 6 0x37c299858f138638f4037806d0822103479c8ed31e8a05cc28d8eb691271aec463807300de275c4e888930822104c466817f02f23fbc28d90d8919b01cc03790c923ce05c428d90549127275c29986bb128226340af88cd1326037c068806f03d6224c0f0909293a3275c29989d113262504508898c93a3275c35d88c713a213344ee89551423057c29986bb118e01bc0368ec7066a35124e8c94d13a22374037806d02be0cd476349d79ee614e430989d70dbe28444744f7d93261b7c4cb415982b605649544f738d7601c4037802500363dcc7be817f02f205347f14f7d80e201bc012801b215605c40a890389ee701c4036806f004a006c7898ec102e6054475248cd92820cd44664e3d80e601bc03691f31e9605e48714d45919a13344744a1192aa08c45084cf780e601c40368f1722aa097c8bf4aa3842e28c604890ca94474d0c1654a1385ae085c2d490cb0d464a824ebc94d13ee08c446e49c993ae251c11888d4918f038c06f88c70b1e2722504c9f11412284c7558a2182ee3a72509c06f00da05f4507c16f1d8d282603789f100da3af475081731ddd27ce012801b029927c64f8818102ea05ec7f449f193e2405c0bc8fde93e305c40bf909293df08fc393816093db3b440b78eb493d305fc0b890cc93cb05d489f49cb81be03440f549c980da272c03786bb134a27224edc17102ea408a4eac06f00da3b4c4ea8efa9397231c07180df0b1e272a4eac16f1d6d273e79c90cf02e2416a4e5c06f00da1aec21d89c9a3ee43ac0bc8f529387267436c8992937f1e3417349bb82ea05ec7f948c78d76231a4dcc147136f4c1c4dac7930fe642da4d4d245260d231e038806f00da26d421d89ab219a463c79b89a3118e09644d491ca936b26ac4da49a9870226a24dac0e301c20344038806f00da13b4866918f1e6e268c463825905a6472a463c8d502be231a4d8c25904aa457a4d5c9a3118326ac1988335118126ae463833b121926a6037806d1352433479b8175227926a6037806d13523b440bb8ef8935306040bc909a934f006c0138226934b038c06884ec934701c403783650641267e0a390b693331104046499585364a52372c6e50471263e0e78166931707bc4c1c2a9047123f6268935d0fc5013602688fc92ff014c94b49718f7a1f524b6c4b9080525a62de863e92cf17f48d0495b8906255e1cb846292a704740d3819492a31abc366494b840a091a4a2c545033124fe0dd812102c1242e03381c32615240e1d2869291ff0a8411f48fd8206022247cc3d500b61762455c1e9115523d625a862f074a119245fc833100922be416878a8cf71a6434d869d0d2a19ec33c86dd0db622bc41a88071c5e33dc440855f0afa388c2a48ab5031e351245dc18b069922be67b8e3706ca1b3432086591c7a18a460282711a8922ae27085a490c71e5443186b4912f225c0a081471545225e534814318f1220e4558883028e225a455c14302822452454c06f02ce00ac07548a380e2092401680ea91371ab436545cf809e4a1a174c3b30a2a1fc43fa881f0f2a173c34082e8912b0ecc447c5ab0b91221e33d867d254d220635783650d9d21e610b82e90f221e4c40f87f30b9619fc28848778b6e130485786368fbb1174247466b88ee1f7441045658c8a0f862d583e10c4d13262d58819105a189a244c6430b5e189a179c059018509be7899189081e462a100c5ab0b960246509882280ef01dc04891bf12fd02969518082812301dc04889710dbe25e2048c93f245a0284015801d013a223c4b4853112ce0534279814302be49ac7ee8ff10abe15142ac896c80ef48b4100809104de01dc47e8881014200ac00e809d0a62053447c84f30286057c9358fdd1fe2157c2a2855911fd01de986922d00ee227c05288af04e2033c015801d013e14c429a814d0112057c7f290b302fe3b0a052c89f019e0284017802b003a027c26088ab0a6214d444d814d112a02241ee815f07663fb4765817f218d01de98688f5245a02942a1818f013a026c9ca80b10056007404f85310a6a05342b285a30b3e132403b80ab1352268c138815f20fd02ae050809b091901de067801d01120284017809f013a1884260922f00ee0f744d1815f0155029698688f5245a02941798271091214c4917922d013600ac00e814d0cd6273c4db89a50162050c0af8f548cd748b406d80d9014202748fc855906de167c80c4489814202744f689db246615642ad9399137d02961aa8531014a028404e91f90ab2156c4f29399139502961a988f523c21a9c052859f0d9d0bce47a82db245a036c06c809f06961e943f782f306de47e44e78531136e0f7e0a190b685e745dc85a82f5235109be048820112a64c3491680dd01b6036404f890b117609bc51482f313e248cc8fc922f06de28c433590d514410bce48588bb01b6027c016809d031e0bcc5108271221241fc17a824722010bce050809b013e1304246863d09ba16f430b426fa45a036c06c80a10136027c016809d135e02c41378271144213041ef89f1031e4e547c68f73049e0bcc2de8f8f0c7e19641b743df941e26bc06d80d9013600bc00e923323f227241ef836f14620ed41aa8fce84df48b406d80d90136027c04e8fb51f163de40c782f313e23edc8fc836e8123254c0489202815f08542e84091815e024498688f50402) (q (ReplayFast.packedGroup 6 0x104c17b80730a4241b2378c28d016d0e4e17b812300e6148483142f7810210442078015024601bc17b90dd0a4a235217bc2f7081e048c03785a30a423fb40ba901a85ef10442078123081614844d29066824727cc35d840b0052006c09183d90a36005417b80e301a201bc1c9841109d23fcc29289df0db627721c9c40b003600a4091806d07b2146c17b801500de3a7429289a10816038c068806d09d227742638eb482470e4c09141f580de01b40dc81c31d79048e00a82f713e6048c0fa8eb90a4a0ea435d86f108321f3c42f8f5313bd1bc64f9801505ee048c0fa8eb90a4a070c251807106fa1bc485c8485090640f4827907101320e3c84350b99eda168c85ac1751eb11bc62368eb903861aec1be86f10b4603bc01d81c3081601c4031861f0bae42d4040817520220fb480750b582ea4052378c6f1209d3ae6236806f1fe612142d18f551fbe06e475c837d1fcd3ae6037806d1d3a03bc01d80711fc6018c00d802704b20fb40fb8fe083eb048c17b840b002a01bc0fa8525134a3fca0fac123002a0bdc25189f3081601c403781f5134a3fcc81e81c31d723db42419071071e0df48278099210f0a6c12c80f900c61f1403d92cf210e0ff4009823325713ae620589a508da1bc41be904e8de303bc01d8071207a018c00d802704b20fb481881f78bae08920fac06d134a3ad2091c01505ee128c4f9840b00de01b42088e9d0a4a42d41e781230b2648d2091c06d1d72175c75181f700de3a740e1846d00c607d409184cf8de213520fac4cf03e93ae604980991d0e120c75941f580da01c475281ef03ee01bc74e81c300c61f1438f92ed102215e475c9295047e094417c81f49d731af407180e100da176c323866d1d7142d64f990b38d76423e205861e85ef27cc1c9807300da3ac40378fef06fe0bda7dcc7f50f2a0bb24f9cfb9211e27ca7dccfb90816038c06884ed0b46233284cc5452001423e7dc840b0a36423c80b90938b462692847c06f1fd201b40ba8eaa9f7301cc0368fb90a3641de7559055082241627dccfb9072641627dccfb900da10444f98eaa9f7301cc1c990549ea71ad436a86db0cf628aa7a4c0e101a20b4a74dc1f32529282e10c82ed13c34dc42e849db85424b5a4adc2c104b233da3c1c7550f0521d614692e287db0a6c0f7828d07d921be068801b01150fb695b80b707da1c349768238902709444ca472f81c201b4013827f0e5e3a3c1438e908e5f0a241468efe8bcb196436645419e9a11cc74d45278c660a0200ac0150a43009400d814a8727146c4f942fb81a24dca025c6db13f5005617d801500e601b4758804b07250bee00a807300da3ac4837806f1fde167c17bc1752039005600a804b08160bdc4d2840f08220bec83343938102237217dc2fb20620e462eb89a685f701c481e825511b90bde00a841100de0bdc83b8ff50b46276a17bc06f0b3a167c4dd9020824b175c751412381fe040475083831d5100560368eb708160054449853e802b01b40388ea500de3a7475580e300c6167c75081b50b3a3ad44e18497081a03fc35d801507de1484293812303ee04940498099012a3a1c7598e9f0aa2256a0fbc06d00e23a94153829b03eb3ab41bb8ea8824b06d4985929f0249048e0368eab0d7601c475281ef03ee048c751881910ae175c2e686b5141504960af823e824707dc0fa86f2802b01b40388ea500de3a74031887513be0bdc17d82a705f21f1495c92cf002a048c09283fd0bca177c39742fb80da150475c42f78bc60aa43e292cf07fa00541c9839125720bec17b872f8d6a1bcc42b45419d5a1b5436489e0809701b42c98f451f72012c75a80c988162692025c5931f723d14025806d00e6164c20589a51e91012e0258fb91e8a102c07180d100da009c27688411e15012e7dc8f450096166c409872f0311012e20580e301a23ee4276806d1e8a3d4c79b840b112615047a18389009621bc064837d1e55422630f861d0b6a1762064c06f00da3b440da80711e3607bc12880fd0192421a437c1e110dd421e14d806326164a7c0ac8236819301c40368f1b053601bc76880df00c6009406483ed093a08e47a6875b0dce048477290838aa230a27dccf450816224c0378fb90a82420c2079087134a05d486e50879126150407180df01a213b40f59146a107038c06f80d100e6420c27681eb2295420e07180d100e601bc276817521c141fe0138840a0331f4c3ad4fd58db228ba7dec78d05d93ee67a2840b01c603440398fb909da41b27dccf450816103c4d290671f723ef44d390309f7b01c481e82551f793ee6038903d1126175c81882551f713f4e0da90ee9f9f431c0ba91389f97103c8f54fbd91263ee636e88ec9f4746ac14491c69f273e4c87c81a71f453e4e0d481a31f253ede341867d0a513ece039806f212e05c480e4faf88ba18da7a2c4cd11263d127c7d379089514de28b85369f170e3c2254f8581be00946144f839d163a8474381a51d3d3a2e7458e8d034e3b52745c1a903463a2a7b9c2190ba13d1636e8a249d5f28247994e3d802e001c3274d458b521722508c41321b12826208841323cd224e012801b0d76224c0a889d7939623324e8c06f00da3cc40b98eca938701cc4e184110826418a4e1c07300da3ac42068eae919b01bc0368a08918f1b7c51548938d76224c4d188c701c6) (ReplayFast.packedGroup 6 0x204e3488326902304240604775896a0ae431986688dcb38f4372475983e623fa0a9c05b02a519163228dc50c86372a322c6470c8a36fa3aac1ef054e08da397c5d703fa0892333c5010aad19960e981548b1b0e5496a43ed871611bc22543e98bea25b21f3c2030ee90e46085899885f712cc2a8858c85ef170422d863683eb07d417b8a4d042e295217bc213042a29a20faca331486086451a411f8cca03a4333411b8d0e1a3410280c9855e092205fc059011501fe1c4849708ea011c19492b70e1a057496783f6809304344cc4029811a4a1c06b80230801009e2f18982802b0124014807f0816038c06880150752103c2768ea4802b01244e5806f00da00a403f80150816038c07080d100e2018c01380c91d823af405f8ecb02363b4427382f708da11fc7448ecf008612741c783930e121ee4225844d0a8618847c28ebb24be0a841408ec2823701b4014806f023621bc744411b802a06a440840c9939601bc09d84110192046a024c02900fe0054024811f0b3a168c0fa817b00de037c012909d037e066c83c41f5881e00f42ce85a300de01c4031817b212a423484e82f71e92128c7ba9091012603bc12c829b26561c2c3aa8391211607bc14689c30282087208fc06f00da00a443787591d1201bc0368029009201fc2d1859d1da607d42518ebd002a010c07881a9023d061e2a28ece823f01b403780711d82018c7a48ec505364cac38589c313423afa05fc0e100de01b4013809704fe3b0a024c02907d201bc036807f017e01241c88ebe809301bc014806d07d23b4417d807f0d7600541be8ec50202125c0388ec100c601240f7825111da21c446a829b07de0f9c34d899504721ad43ad885710c21b9c3fb86f9023e061c0dc852a87d301fc014806f05f6005409d841106fe046e4dd909a817f01bc752840f08224372014c01502e202fc00a811b05f601fc09d816f07da1aec205853d0a3a1404014837f0e5d00a6071806d0052168c2ce8efb06fa149477689cd1f0a3b542a28ef708c61204746915d07d10fb635d840b0a7d02fe05f816f002902fe17d80bf00fe00541f6801502e2102c17d92c121261aec05f83a900e201b420c8f1b1e161f3c42f83831ea63cac12888ec8ea713d428743ed8816046c09d80e301a201b40b88ef905ee3d247468eed22ba13b41f4c06d00e23bac14d80930b3a27540e184a30a4a4ae417c83711de102fe00a816f017d087e0f78812817f087c03f82fb002a0dfc20880d100da006c74680bf082201b41f4804907223ba21f4c06d08223a342418ef7071e02640388eeb08161aec1be8eed0536040424b811b00c6187c2eb8ee903de094437381590eb608da10fc07f082212f4205801502360bec036804301ea220c1f4821f0a620dfc77b847107da497430f43ed80da01c4775840b00c600a400d83db0bae3ba41f68eb8843f102c014801b0d76087c25e925d211d0fa600a82fb11060fa41e790b287d3102c45e8029002a01fc17d80430236006c10fc3db0b8e024c208807100da272c77585d706fa3ba477681ef05360944146821f0ea64ab48c083e9047122f617d837f002a01fc17d88830a6200a4071895b08c601fc208806d002a028c25e85a50aa215f474588b70daa22f24adc41100da01c4775888301ea010c031846d079e0df477689a71dd20fb60f7829b04a21bc41f6870d02b64cd247dc59d114b150c2c447598126025c070806d004e21bc13f8e908eaf4c8c99d91a285f7005409d88cd00da01fc205806f05f63b1c208909313d10bee00a817105f601b400a813b119a01fc20589d1081a424c79b42fb8eae01b400a8171081604ec46690931e6e0e44781807f092e01c4789859f1e7221bc0e18e9507023c8c12882fa8eaf005409d89d685ef006c2428a1a80ff0bdc00a806f00e601fc0b890c880ff102c4ad801505ee22941c1807300de424c96088fb02e201fc87090bd214a0de4869875710de3dfa3abc06f00e601c40b890ad007a03440318093051a1d640a092dd22ae438c3ab849922d51d6614d875893870a34059495b85ee0054452895b02e201cc0378a1121c1256e2059092914b0054452813b1f660bda452c01502f60bda408c811114923ee4ad807319ee09548b048118b2e3d121c9c1a901e202d217bc06d00e600540378ecd1e6605bc1bf8ef482471a3428e401581c60054068840b09da0bdc091807300da0e4c7998f31081a3cda397c07300da14867798ef9081a3bd217dc09300c60a6c079872f2525005617b8123002a01cc03682fb102223ec2908eb091f701b44e185a311f63ae61be8eec91f701b403789c30b463af42928ea120fe21bc39788fa938714844e1481185f60bdc091807300da3ccc7988eef081a168c79b42fb85f6164c17b8123002a102c039806d03720e4c7998f31094610341c48f3710223ae44378e949d731c4c07180d100da018c012809301e2011c38f82a709d23cbc23680b5034a453c76e481180da01cc799806f1d8e149425180e301c21f2c40883fd0af2176c2f186bd0cda3cea1c9c12307253a96037806d1d9627ce2068ed0938701b44e18eb487270e4c4d0c01b004e08821c9c40b0d76422217dc2f700e201b4012801b02963a9217bc2f707260bec2d189a100e601bc29089a582ea3fba4d0c073004a006c0a5901c85f7038c17d83938726))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4aa12cc4d04e232f2427c2d9109d508616e9424a83f5084a0f542585be00da273c4ad09cd508e15e824893cb3ce44f290cea843097c1288f12a83f45f44d88f22a83b1aaca0c541b825604b4349541985be0c8aa0bc2d905ae332a7a2c1f31e8950565c982311cc9504e283846488a712343778453246d43766cb86d71b3527864f082e4a1b34374765841121b1504633d86b4a81f1a5c34d8e42a81b1a5c34e8d18a81714bca04c6b30c3d501e36d8cbaa80b308410c8cb6a807086410b8afea8030e5420253ff8a5e187a4cdc01513354ff627a84f31c454fee42c86b495e3085c57853f98dae31929fbc6d71905423e321908e89ab4c6c26a53f5903e17426e8cdd10dae37329f9c7d30fc14fc69ef8c64a7df035c2c853ed89ea13dc6f853eb89c2136c07548bf917e483a92bd257067230da8aec6df1ce5448e10c915d22454fa619d8b92812302442e553e787861472970c05f25c20f6a3ddc55f0f754f961638266a7c74c6c2684753a1d61d4a73ac7b90e111d5e14c87569cc3398436c86df1ce94eb69d6878a9603086458053e19bfa4f7e16b8331232d1bf637e8818a7bb020413342e9828e0ba28bbd177216d4d56050935495eb085c57a53db8dd212843ea844a96032c045e05177a2ee1fc29ecc5630ace388a5ffc56317fd4f5e2d58628a7ab0a4c9e9c64905d94f4610c8200a79f0cd461653cd8f1a1cb29e5c5af0d46190c9e4c2310bd14c9639884bb1ea51fee0af86a509ee158499287fb0a554f1e2598588a1eb12d4481846a89b3136487a53c5806a142a9e1c51321d6223a8d8c21923614f0687585d09c97392c36b8e468cef0b1c33b53bf81ae163a9dec6410abe46129ddc0e90572162436853b382661dea9d8c6ad0d994eb69368548a3030b5c1099180a73b157c9ccc3531ea5465e0a39196a72b051c1765393896611929bfc3af24b54cde99b8ca8a66b1b7499a47bb8c821b2a371c6e30f760ef2376d2af0dd94de627a920ea6e7008401a83d8a1ff16d487f535d858e0a3a688c4b30b1d244e00a89128d331a5c34e86991a214d4e0b38320a68b1b744995343896612d48c253378dbe330299ac6db194d4c8e2d786430c514c0634e869b18614bbe9778c9f0ac2324a977c5670ac63212971c4bb24614b5e06b8588a26b44d424752c9891e4a9e08484eca5470e5c23252a184260b9294ed23b04411fee3fd8802812319f40484fb382823eca94bc1e1035549c60589250a2f708648bd526f8d020baa935c0330046052a933c6b10b7e1a4a92fc0810311495e199833d16552bd610c8af4a4a30b5c0a0833124ce06b2927d37b05d948e6280923580be016c28e495b92b60992916cdff17ee47f45b2507fa0fe0a02903c21316cd480e1d9889527262082900c4f31c4947961da83b31ae547860a38510a0ff16ec83f5181865e0b92842c3b5210930261da91810fe2143a5e5cbcb02be30228e6c21f1eb9455e8ab88209603085c58051c98d560d0c19151c3876a17222f3c8311052179a8dfc2d70d461bca8ddc015130d46c616b82e4a3571ac419351a98b564dea8cbd29d133d46560af87f50e66060a8c2c6a70d9545de2d59176a303207c447517f80ae030a481c3a3120545ee10b8af6a2ef207c2e5447b816211ea8b5c79505d545863448556a2bb4dc417551578fe614528a6c78d1f65452e10b90caa28f12a4232513f876a496a4b9c97313d144e625484eca26f1aa4306513588d612a42484a1b814200dc0a58a1aa22f0f2488b511b945627ec2b389dca22f052c28e5109a4de0d42883c18f2011386e70d86df0db6381a70dce050dba385a70cce190dae1b5470b4e199c321b6c70d4e099c121b5c36c8e049c13386436f8e089cdf441c73786d70daa39aa737d1071cda1b6c73751078db21b7c36e8e84a203440465386d71955440636c86df198543e6019802302a143d626f80eaa1e30e942354207840e4b0a875c7f31041438e356860c8343073c0d050d7841e176286ac8590f1a1fb417390d38d061442861c11309d942f62d589caa0bb417433a9058a173085c5d150a582024d5a849d0cb1aa9424680482072605423e1f785e6a10f20e4418862ca0ff07f42ec50798766496a81ec3cb0bb13ece199907a9d033a0436b86d51cfd3ec67d886d70db628ba7d8ca2b0daa28927c2c1c701d53dfe36a86db19853dd67ba86d70db63312730ce610dae39727baccc30daa33027a9c6a70d9d3d2636f8e1291fb03ec47e442780be109a7a2c1bd1f613cbe085808c9def04048744605838618121afc2a306bd3bc624d92568deb03ec37a4ed581f2493a378c0450de126c612d89b093570cb44d54945837e2512760c0f524a13ae608a91349d4b0ac48a64e8d89e649aa745c1cd232909de15182769c7b03fc91c486d81fa21b2435c4a110d5219e24e886690bb0a9442e485580d621526e5c05f0e5d0fb624a83ec85f7074c17d4dbf83a6420a1c9c043072533de0e4816694ab043489b484381de210a08dc5f10235290e15b871688670ad42194a1b872e1472508c5e30dc927a604a80972011275e06a80d7050200d423249d5896e1db24e8c219052527360fd82469397085c2e549c38132025c339862a934f1b7c49749a186ca25424c1c2af0499256e40d876491ff00c400f8226917b07ec125486f88c61302430c0f90dc9) (ReplayFast.packedGroup 6 0x14bc298859d17960f3c23f85551d5a34b45f28c631b764e149c682d904320dc46e88a310d9e1ab46e14ead8db6365c5f18d2b18c236e46d293850d364c1c16c8219224613dc3c590911b8e1bcc13485a70c792f2e5e586db1aea02c45f14de581a6039c2744ddd89524a8a5e5cbe5016235da479d0a70a3614bc29888f30352076c2d289d5034a03c40498bcb28d6074c2ee819d0a8615440ee938d1af20df41b88eb11d6a3acc7548ead00d6125c1c78471053a3e3a5f3c4111fdd2f2e0d481a518c634b45f29385271a4c1c1be878b0f424024144934491e7429c0d481db0a36145c298852f0b4a27540d286d517963a7c0c088f2979706a405181db03a617740ce819b289e154400f8033026a12341ed8be720023ac475a8e9d1d662f2c23890ff1bba0fbc6f25001835235e64dd841113492f9e5f380b11af123ce0d481a501e2028c04981db200e402c800806b092e0df41b88fff1f3e0a740db871b0f6623cc1ae4fd5803e3f52a35d0072016104474f543785b60d329c6d385144217748005385865a060451085dd1d3d4dd613f8ea6a6bf074c0cd53459ffe177411a529383ae05aa948c17d144108d611a8ec51d513f767ee81751d3d28860ed89f11442283a913c319061e0e12853c0530a5e4a1a7ebc49b094a3f5a821c29f25223bda673cf611eb60e6c7af4bcb979602c4673815f1bb93f7e822847120853f5601983da9b7f00d401982e107312d4653c86db14f528be0b781771ec5288e04b8299050e4a4a50ac299059d1efe3df8712940b080c15a8246940305ac3bd80d3003e02224fdc4b1073a10224fbc011002e4a524fac11b235a17624e4c4a70cad26fe22e855a936715f42ab499d857a09324c9c147137d26460a4907a812319e4048498781f2288c041495f892a134a114c05f0451253634685570ab60e949c949478966118a2b9c5730e35246e1b18384922b017ca1b44818902429a488cb5116a6190c5aa486185362182486c10127091c660328718918f081412548838bfa4dda439c10f00da07649c647cd813e0ad407546ed893a0e3c1fb45eb823a06cc0ca420b850609fc1058636871b04bc6df42fd83864d7a11ac17b02ea3f9a0a2c5b70c7104fe11885ea81bf1fb43e64063918e26ac025806301be1b744ef40df80c6246c00a898d118e251c29989b3028e00544c680710d76184c4d189c92071018e48686a5118e037c0258063046a224c2af85690ac21b3c1a9815f05fa21cc4898533122a13cc488894d05b61e6442587a30fda42dc92d8145028604fc1c6834d069606540fc86ec85fb057c06f88930abe1b3c1a9804b0ac21a9400a82d705fa1e643c687a30fda267c4418987132214042ab818b260a257a441c533110641ea4b7c9b520f508d6025823526892536367835312220b6c17e494386a6489a45bc0f9010508d6486823502be22da486c90d0abe224c025823512771b7c512490d802a231c440890d128224ec4a685331372250a4a6c04b0dba25624a3c025003614cc0a848c78096231c36c804a81bf012c36e80de927318cc2324019a6ea0062490c1e11fbd2356279852881bf012c06f89331236224c35385671271037e06f86b70a75037e02588d5002a037c44986a70a6626342b3899c81bf235407180df00e201bc4ef8947129a42ac490858f0d5e057c4ac494d928e23b4025894d12b2268c7ea494d846228543568fd4928f012c1a286af1fa923ce1778344916f012c06f80d100de009400d88b7029607ac0f081411fbd23564a6804b12de264c3558947065e23542b388f2932728bc2b389de92df224c7ea494d8d4e1abc4ac832f11d9251e4a3856712b908d636e804a846708d41198158924301cc038918b0a4a464246ec68f0d0e0c9a070c2d90de5012e46e89fb01c2248400a89930c26012a490c33b1241038636d8a008097281407180e10cda012c50088930abe25bc4408335129925be4fb804b140200544c989210c2a27d42d482171396208c3ca930312dd28164fd804b1402224c2af91850dae2812a34c1230bb1182630494229def0a7c77b435f837a0d7a378c0f30de13ae62128eb8a8cf049c67b407f80ce01fa0acc06702b14b362f19179259a08f2689c69b0d6933b64319306999b344c2988ced19ea2cbc6669467067630e2a33c9b91871519692c814ca8c71a9c36582bf1ea5518635686630d99517e27b818f0a9151760a49306a8b716042d252fd82264bf2a2cd27f24ca4c1aa2bc1e928a151562be86d09a27345436d8d128fff13d40a185110ffe49faa29c2b3228951461b4836701d5513e2be85a4a89b18e4219860c82731a2434581389d8b05ec0b78ec48c0f181c349544b80ba0542147c271051d283e4f88eef141e3aaa457c8af0c5151261e78490a88f2c2c58383af161151161e391a58a0614727dad1a522b60a347da5437814250daa21c4ad0b1d51061568282a87f0ab413f543d84e20d2aa1dc053250d3b060238ec0a86b1b54a1a5439866a0cec61e477180621dc2a1bc397006d50d619f834116395096a128bbe87470e8c2315433864e1eb419153ef81a64fba8edc2bb04913446688855aa3af0afc3374f2b9e56475c20791daa8634e4c2ad5201a7da48046fd542f8d625084349541f905a18a24d8d41f1e0626c48a9542d84260992a15c213260550a619394278266)) (q (ReplayFast.packedGroup 6 0x12ec25985e08f07125c24d91dc843b03e414c81f1007e0a1c12f82c90f060872508c59703c9269603280f905321c6a4b8d1851d061cc24a9c38b089a25c41de46fd97a62eb410b8aea8b9313d42d583b50b92111c37e48f386aa0b6c1a5444591e611140d390f2825b04a4096855691e706a422248b58352068c7c44891894a2842445c0ef0105202e0db80ff0e3d1d4608f866909761b3a3a7c4ab080d1d2ea2886ce8e8f1a0c29646e983ae4a4c2c8836112a117ae2f581a703463e822f5cf91035243da2bac5751ed112fe25f8f5c8af3008c0444575a03a069480344bf9ff6069480844459f3a068c7c643eb97322c6c10c8afe86af084c10a8cae86270c4c61b821317890c4e10b821517550c3644580ea8173146c05c426b8ee2052a11ac24d04920c4410241938daa1b6c5714187a836052a09ed1a704fd02e605c817d01e2429c47980430b2605bc0c98531012604f42ce89d5030e17749499339006208d40d981e50e921d3c3a387370e161ed42f580b50a8611b4429826b1e6e11c479a426b85de024c185830f061a3d3479f844504d50c3604984711e8e3cf424b826ba45209ac40b835d0daa22d2135c297054e09fc78742359dc23b74772806b092e0c2c1878edf1db206dc153928e830f05f40ed85931da2283c0c381b706e23b220c3c04301e207943a487370e1602d423684711d9e12cc4ab85430aa2254c75d413d8a2e14bc05c817d01e2429c47980430b2605bc0c981db012616942c6813d1da63b3450781b900d6128c0f287490e8e1cdc385880b102e02cc0c38ebb04d609b4764829d046909b60e8827a84d706e42c5837d0a863b142bb829d05121af47648ec31ea20c345e541879da6062c2f59149030d04f629781db0b4a163428b80b902fa03c485388f30086164c0c980930bba452409e81b303ca1d243a387370e1617ac90b80b5016609b4189806b102e09ac79a85451e710c4e7a585451e8d09b62228f4f09463d1a135c29704da09ac79085451e3d09ae13f8031234e0c4c3bd413d81e2429c2ee80b902fa064c02188f30126164c7738ee11dba3b8c0dc806b071e07943a587490e8e1c2c8b980b3052e04f437481ed04d609fc76d413d8bba046409e877b2536220476f8a5f06ae29ca0c9c17b0171049634d833d0d6a49f495040b983b603c485388f30b2615d42d2852f0a6227542bc80b90076064c0f287490e1602d40ed85a513aa00ec0c980f10b2607943a4870b0166020409284bf20da0fac51e4193836606d4a3585dd17ce3fca092c46d00ca076c2d289d501e2024c2c981e50e921d1c39b8817052e35e42ee933928d600c408c819304fe06541368fdf0a86214a05cd0a711e6076c2ba852f0a6215e42d2859301721d4474e40b99d6a2754758849700d603c404985dd267251ac018801f006604640d981e50e921d1c39b870b102e064c44880b9016611b4022812507b5224614b826d26e91d4685388f30a5e164c07881b503ca1d24385815714421ae42eb837d1d464ea4754457983b616944ea855f01e2024c2c9889115162a5c2bc8eb51d62125c4d28e9d144206d40f287470ea2205c3f48a3909ae0b1411ac37d046926964ea8eb1092e03c42ee93391d3e04640d981e50e921d4439b87e9032a13442a1846d08e23acc429c4b312ad15e634d81db02ea060436a8a99289e2a3427b852b0ffa4c622bac8f30aea14bc2988a970db62a522bac0f1214e23cc2c98abf0bba14c428b859d134a3ab40f285750e8e3a7475b880b094614942bc86d5156d15d64d2806b0bba03c404981e50e8e214c0ba8ff5094615d47c7881690a701ac2ee80f101260fac51188171f1e149442990609f1f214c7f549a58bba102c2c689a51d612afe205858d01e2429c47985931fba06cc0f2874710163e3c2ce866720de14c42c5906b093e2afa7c7c0f111e6164c8538fdd036607943a3880b1f1e16742c986671d6e14c42c584a3157e3aca7c7cfe501e223cc2c990a71fba06cc0f287471016102c2ce86670a62162c0ba8f8f03663fd47f884a3157d3f9647990a71fba167403580f111e6164c0d981e50e8e024c33385310b163f948309073093a214c40b4fe580d603c40d981e50e8e024c2518fe5102d3f9e10193829fcb162c07881b303ca1d1c405885320be2afe2a28abf0daa15da429c297053a0a9c151885306fa40dc219903e90a7076c42983849fbb102c2c680f10126164c74f900700ca167480681b9094607943a388171fba3e3c80182a705463fec2198ffc9f1f01bc0ea938702ce0c2c18c8317063a0d84015801f006650a49f585d307b53ab60dc81b51fe9288e2ee80f102ea0744032819d0aaa11fc1cb8ddd06e6109c7f38fe104be4afc5118eac8aeb07442ee806501e2024c0ba8ff5033a150c2aa857508fe377440683730e363f9c14c8ead853e3f943198ff691e7146c85388f3034a06a41b8938c9b87150c61442298bae08a25e5d1a70edd23ce28d88f303520694853938c91e7370c85388f31796146c205858d1d5a145c2988f8f21653e7e2f886929f1f0f3c2e9840b1bca09ec0cd84a91bba00c409a84e90d26035413f81450be61872756c1a5081606a405181db201a3a7c7cf90070372128c03280811d5a0df47ff92bf25823fe2756c29d06fa3ffa6e1c59d11e52f2e28d88f30352069485383a90a2e) (q (ReplayFast.packedGroup 6 0x4ae49768013047d27be006800f13dd491e33a8101052e0aec15b8f5d1ebe410c8308f5b13b6491c3e852f7812e07cc10f89951eb609649cf8e86927f08fc393893ea14b19d485252bf850e097c57652a39eaa4a6e18c8f64a51f04c4a135277886e3dc2918c10d24433a1c90fc1112169485e0ba906ca3ff149483651dd8932487a8e6c4251ed947060ba8e86a2f7188414051498bb619b2891c06d021a03aa882c309063228bc7aa50ff882216747b650f7836e0a7440b50f3812e0a8c3e250ed892e125424d8f691ed63dc4859c5f513f541ce131811b1ec13b861cc91049c7b404407f806b092a02640248f611fce38f485387c49c7b12541c792cf07f2176c37680ff00d602647f390731ede06e42cb8525102e1c6c7aa87df101a38f477085dd0cea035406b8f571ee219b42a286bd0aed41ce83990a7836a06cc7aa85dd1ead41ce7f3806b0132125407f932b0fa6205c24a809908824bcc7ad90a11ed241cc2c9897f011a3d9c06980d7114a0fb2850d0df0bb617f48e65073892a1f7c4bf8f67224210342684fe7852e0a6414d829f1ebe3d747f38f70a02310347b38053202141c614d849700d6040406b84bb096a3dbc7b5809907223d640dc8597102e1f7c770840d085e3d9a770c49709a210bc8904aa5907601ac7b0810104be00fc04186ff255a2a947ae829b03de403411b8f7105de12ec25a8f6f1ed645cc405c1c3037e202c7aa4aa590763d84080825f007e020c38387e90e0a1e1c37f87c1092641c42ed82cb1ee212ec25a8f6f1ed6026437685251eaa3b842ee83191eae3d940de8aa485973d8412f8101053e19d48da82cb050e3d7a838c49302024d647b584b51ee219d4801d00309ad41be085911f1d0e20ec12f803f142941b60b68f5490e7128c4398f6ea0d701247b0506787123d9a50ac0fb010520ee208840d1d0e03347b347d1850e09441654789a0863d740fd81010fa21f7c3db878910764b3c40784a500d6104426b90030bb646d48d08f5f0576468c7b281c11eaa2854125830f1ec528561318a14a0071044252884726b20fec8018f6b0ad202147b74421871e0e2c7b48f670842023a74dc0971d35418612882591eb63a1c82fd04302d23db2821d00d206f4bcc743501188164a1a806c10105520964805c4111121377623f8ddc90e7127424b8f6b1eda0284439500788fe3d9a429c65108da18842324239838a06f47b785511ead0296001800f0149021624b823910761f4496787df07f224341c38017071211b40428f66847306c414f86750202125c32886550c421af411c83f9259e1f8c48684d708da164c9c982fb00663d5c0de81bb1eca3d5418c816c84730e1c91b85511eae06f40d98f6506ea3d62042c4b301420a7c33a849710a64e4c2a886211eae109c0de81b303763d6c7b28f591eaa02147ae85e304a219448ff8238810b01bc0d8867502020aec18c80eb14aa042c7b18e8704c602145028f5ea0070e247b38011070e0a7c33a8101092e01ac38f930b26ae1fa43db933b08da135c80186510bb6178c7ae84271eb643ec8da8f5ea00711b41c78f6b070e18849c985951edd295652a8f5924ee04bc7ab81bd1faf0de47b24a558366202e8738f5688373fac205843d1ece10b421f8f691fae178c1c48359087a3d9c0868097055201a42f1885d094a0e24177841b1eb20cd47b18a551eca0234205843f07f2202c7b650018bc60e2425283fc9fff3f449824ffb8be648827bdc41f07d13dde222938897672ecc14582871ef52ece7bb8289214129465d98a51028e29325d9c14102862eca7e7cfcf030205e484a4ff7a242419a7f8cff120e211cc7b64ff188ea11bc7b54aa5853a1c624afc46f12be188c3f087d30899257e237895e94d72a940a38a6a94e7051c0a18a7293b313d44ec854693e327c450792911d4205cc75e4fef821a023a7f5c10d01193f96010803507b93f7e2d792f69f37063c902497989ea050c28848b3916625e47cd4fdd89ba27fa113c01d005a089a7d1c55f11013e861458289205125a6050809f12d13e761478271283e1dda23ec0b108f93e66352815f23813e5e2d78f9389ee46fa7c8d3691ff13e3e7cb90ed034e403a7c6c0dd01b248cc29885889f1350ac324828e9e3b069c7cc4e939f463f122bacf930ae93a4604d809f143b3a4450e8e8f050e3a4a50ec28905163c02405c7cb101505660dd8121071e127429285450c0a21548ce87c30e6e1f4c4a28195089609cc13a80a7015a05624bcc905143a09c44bc4e919d223bfc1468f1c9ea300d401982e082470f3c091901e9e9f00cc2838f4d8ab64d7c2aa4565892212341d484430ac93d2e04f80a109813d1e8da811b0c71342636e86db1a113cfe36a8cc29e7b1b6c1a08b189e431544918423b83de095411d4f1f9622328410a8bb89e1f45ec609821317153b9e34082e49dcb361c36d8d888e2312143884e07959205247034db38dbe36ca771caab028e29c2770c16d0062093a76fc14914813b6e08090429db30b64767c27106a13b262de86389d8b1a8c9e44ec3a61e50b275dc5bd1d67196431c4ead842e0cbc16b8200862b183475683150d253ab615d894a9d3f0c8c19381d52852059a6bcc55b0cca15525e2c20517892f4e01093b8978b0aec18a8246957f01540614a5f8cb2268251ec4bb28a5288e32c91849443) (ReplayFast.packedGroup 6 0x1ac9c186010b7a3dc41f384a51ebe0d2459e9073a6161ed49144b3d87ce3d7c00f80250056073c07680fb01d648ac7b684a91d0e3dac83986231679180e303813102660c7c34980310c060922305c6030c161a4a8bdd17b08a1507e0e7816aa70700c412451059d0e0e445178f588c0f00c412342aba91a0a5c0188247291a181c7b882ab1eca0c641848f551ec644140bc941ea02310448088e868c0f523414b8031270518063008606a91b3d741538f6505423d7c018876ea9171b143188692a9131b2c3438636a90f0ddc7b05485838a29541858f64a907073c0b3548182ce3d52a3ec03528f710a420251dd83724772a3bc42525a924fe15485250bc624faa37cf5d0bee46d2a29c49b05561f129cfcf65036e4b461c18f58916f096445b46b98bb61ae2960c1791ea946f62ed8441262105a612881691eb5469620692d0a14f0dec1bb8f5903023d8a850c2af05a5419e0378f5502f23d8c1c190b48d73178c8da8f5c8c13043c046457987223d6407e90a721424bcc7ad443fa53e1d620e7d1bd039e10fc7b690671ed2039c2098f6726ee17d48d28f70839f10fc7b681cf09323dbc0eb81cd1eaa3d648e0843f1eda073c24a8f6b20ce3da4215c42b07e5073e21f8f6d01f615e40e78e870d7210fc7b680fb20ce3da43048f5d0362034c215939f1fd63d6c10f8f608d73419c7b480e701323dac1ce842b0801073e35c8f59258202547ab81cf20d54b063048f5d28a6419c7b491a51ee217d421f8f6d01f615e43048f5d03621c5412d8f6308524c4235cc43f1eda03ec2bc86091eba06c41c881c9038e072c7438f551eae3d9404a82a70e2a05e412c946f1ec503ee07d80ff283d15e62ed90671ed21ae4743842d20ce3da407380d30af2100a35cc5db20ce3da421f8f6d0c123d7403481b101ce51dc9608403103a0e1c1ca8f6b1ece026489080410f8a1c643de825b077a3d8c2e386b8a8ef18247ae9453854e51ea960d067221710a47b45067887e3db43048f5d00d206c407380e5092e51f47aa81d5039e075c0e48f651eae3dbc7ac82a7012a165c07f87c50e36205c96787b30fbe51dc743841109a24b048858f7120ce176c33686bd086a3d9c0208ff10e321dd41189452a21751dc88552c18c123d74a3e8f5503aa3d9415381b1039e3d5c04a843f1eda07247ac80ff00d251dc7438411092e1f1496792c10bc652047b852c18dca0fe412a825b07123d6c7b192c11ecd5206a3e8f5503aa075c07380e50bb619b47a9861ca8ff1034166547da8fa3d640ba91bca8fb10fc7b684970c123d741c881c7039a072c7438f571ede3d9407d852510c951c6251947d1ed110fea388e87087e034c0465471a8e251eea3d8f64a8fb129c24f8f711ed60e741f45471a8fa3d540e48f5901ee073c7ab809503ae3dbc3048f5d054e01a40d880e701a6060421d8f6309da1aec2c994711ed2128c38d88170e9a1ecc406878106fa3d8412c886d03ca1b5c1ad818f0aed51f607380d302ea10ec9a8d3511eb151ee0e581d520d63d62a16c0fd01f2507e7ac83911d0d182630491bda8ee3a1a304c60903923d640728181237a3d8a304d4770c114d5e2fe82488c1318247b8910ba34a3a1a304d42d01a6008491586091d0e41ae0ba8f548c1307ec1018f5f0c123d640e381cb1eae3d941a4941f1ebe3d6c7b0828715d518263048f5501a603948858e872456008402882471eb60c3c7b1825d20d5442e3048f5503923d6407291a503023dc47b19357061e2732304c0e528f60bbca3b8e87234a05d40408f711eb24d5c0e381cd03f646848858f6f0c12176c7b482fd0a4a128c39587cb07f551ee06980e5048e00840fd922b1d0e46949ab8f70a8f3074c367547781a62662a16c0e527054d5e7ad825f283e3d828d2d1a5285a3d628d2c0e502ea06047aa8f63234a3d748dec30f26ad4696073947502ea3d540c08f630d7651c47b480f7036201940ea8f650556073c7ab80950e362034985880f0f8a4b3c0eb8f6f0d8246f44e48621234a102c833c43520ce0fe28d2cf6f1eae06c4073853f0a7a164c33385770a8a3dac2358397234951c6214876d080214f4a35c39f0a3946f62ed85e3237a3da2a16d47500ca07240e381cd03963d547ab8f6f1eca05e4a358f631eba50b4a3882ab0d8202540d880e70e3e21943db85250caa3da42ed91bca8eb129424d84a11ed23db47b5947388460fcaa35c1751eb205e47b1806728d651c607c946f87063d82a36c52507f551ae0e58f65055607347b786c1094e071c7ab80950362039438d871f0f661edca1686550bb609348da82ef28a70d7c7af542d81ce034c1c18f610cea3db4a13c43b26a1507e069910ca79300447af83fd0bb646d29dcca05012e3d7a9d4c2ef048d4e3607d8718a713447c85a5385a4563a1a9bac4b908114da60ea816c83ef00e401f80411eb63d9c0fd81f6a6af091c018877aa17f044485f51a3892a0e2c22650078bb64c647b682b51ebe0abc7b082bd1ee2019c14b80e901aa468c879880f259e4d1432b86231ed617f47b483fb07fa102c1c4900709d14d1607480e50d7a1b047b7859d0b1d4c6615a8f5f012e0abc7b082bd1ee2019c14b80e901ca040424d86750e3e4cac3db87370ca2195431186bd0d823dac7b785910a8615447ab910b260b0d240cc40138382019c17c89ef0f8a)))) (q (q (ReplayFast.packedGroup 6 0x156c37440bd826604c401980bd0aba0c2c7b880f9005600940e780bd01d603b40638f65063e3d740978f570556178c252831d1eb206cc337431d81da0e4488f883b11223a1a185c31d017a19b40e781310266031c7b287d706163dac2ed85ff0ee63da2185c62f06161a4a3ebc31d017a031c7b2813302623fec8eb477381f200ac01281cf017a03ac07680c71eca0c7c7ae812f1eae0aac24e866f03663d641c8911f10761b94743466f812a498417793868c0f0bbc1b7431d81f200ac01281cf017a03ac07680c71eca0c7c7ae8069025e3d5c04a813302620aac01980310d8a1b243498f6f037e0c747b5849f0a8a1c7c3ec860705023d7c74d85db0cd1181e31085bd167903e605e8133026200cc07c855d9ed21086214923e81f300ac0e780bd018e3d9418f8f5d01f23dc48308f61224619ba07cc033025e04c409980bd005600940e780eb063e3d747fd860701da031c7b280691eae0254155830b0d2619b43648f6f037e1c7c3ec80f91ed60c76317883c86171b1418e836e81f30e3c2a284510c4219a205ec0c71eca0c7c7ae8069025e3d5c04a82ab0056035c24980f9061615742108f690ee63dc405e84bb096a3db47b78f6b037e151480891730e361f7c406859509ae1b5c2bb47739ebe41847b0841b0cdf3a1c12d860186ee3d8a210c55d063e3d7407c830b1ebe124c06b80c71eca01a40978f57012a0aac25b84b109723dbc7b58f71037e151438f87d910d61084743825b04b2521c7b1455d863e3d7407c830b1ebe04bc7ab81330cde3da425b84b109723dbc2ae8f6b1ee206fc2a286230c022e0a337c7731eda0c7c7ae80f906163d7c24980c71eca01a40978f57012a0aac0e7866f1ee212ec25a8f6f1ed606fc2a2871b2616203494f922305de0dbc35e8ba08cdf07cc249812f1eae0aac00f80270bc61d8c74d87cb037e19bc7b7838f09663daa3b9c0f906163d7c24980d7018e3d9418f8f5d025e3d5c155802b095602f42568f691ee23dbc2f181bf1d3503e60638f650ee63a1c07c80f71ec20dec7ac477381f63db41c88f5901fa0c1c7b0430b8926031c7b2831f1eba04bc7ab82ab0ee606fc0d98f6f1eb212ec25b84ad07223dc47b48f6d1d0e178c41d86e504b63d8c1858a548ee7124c0638f65063e3d74034812f1eae0254155801f26161f1438f929f259e1f640f18f710ee612c42548f691eda178c33780170712009c7b390611ec210f48538e868cdf124c06b83f9108e19ba3b9c12f1eae02541558493063e3d74034871f0fb2078c0188601050119be743840b011118067b58f710926025415580690e3e1f643e292cf2616203c3108a170c0215147b784b7095a3da47b685e3071e19441fc84c7089918062498033003e1144227838f071611b47b48f67083e0f6a0f1c493006212e425d84b51ed23dbc7b58545071e45ea063c31f1eba01a40978f57012a0aac08c8031037a031c1128601255e19bc24984b9097612d438f8f691ede3dac3ec8545128a0e3c1a481e308a119be063813302623fec30092af018e08940978f57037a0c7c7ae81330262046401980310c0e27243378f6b0fae0a0491b8f5f0a864c12337c033018e27249ba8f69044a04bc7ab8095055606f418f8f5d00d204c409986070e3e1f6430087b300620e3c3b982810cde3d7c35e834906b51dce03481cf0c4211442a18d5f0d2618c43b94d5f8d8616424e4c0c7044a04bc7ab8095055606f418f8f5d00d200cc09881330c0e1c7c3ec8601255e04640188f6f13923dac2a2894506923d7c1408621167b11441c7875e93933d5c3eb883d8aae11aa3ebc0690c4218cc3b9cf451ebd181e3038f6f09461d7e9ba8f688c0f4dd47b48773093a3daa300c0c7044a04bc7ab81bd063e3d740348095026604c4155871b0c02125c24a8f691ed617fc4fd4601806604c409980c7025e3d5c0de809505560c7c7ae8069044a1c6c0158025039e124c07586071ede1d7c0188f6d271e043c7b08e8704b218047b4849d1ed61dcc2ed89db0a4e3d7a3b9c6690cda18bc36186928c0f12642518f690c0317fc8e6896c844b009401581cf01da03ec07584af1ed9031e0978f57037a0c7c7ae82ab023200940158031039e3dc411280ed01f603ac7b684ab095a12a47b48f6f1ed6178c3608545018e20f43eb89c910ce078e31082811ebd031e07d8f6d095a3dbc2548f6b0a8a031c957880d032a15dc2c981e324863d62112cf71044a04bc7ab8095055606f418f8f5d00d2136438f87d92616203c94f80330c023dbc30385e31ed227ec20294771ed6107c7b6854507da3d9a303c6c1063e3d741558031039e272431082811ebe1d64301c2ef02d5180626c8033258a3da4949831f1eba178c034812f1eae025415581bd26164a7c1778759047e49847af81ef20c23d6c8988f6089b312942508f6913f63daa112c1cf044a1ac40b542258bb63dc40978f57037a0d4c18f8f5d00d20254099813105560464019801f00621a4c2de85b505023d7c0f983490c0209dc13e86231ed6136438d8e9b255e066411285431eb648dc10a8f6f0da61b046af44d98066009401581cf0926126c25284651eda3da426c92d48c03025415581190ee64b64957932b0332129425085431ed249347b5431f825e3d5c04a813302620aac30382ef063e0c6418786931eca3d8c0de86031ed2) (ReplayFast.packedGroup 6 0x125c4398198804f009c7b881e31eca1b2426c8f61017a073c3038095018e3d7403e8f55037613647b0942d0836176c10f8f5b0556498412c903683c713647b080c71eba01f47aa82f903c513660138f7100fa3d54012802b039e0acc11284d908a3009c7b8807d1eaa06ec04a823b1ed2019c1558493096a12ec257871f1ed63dbc7b687cb071e149480883f6883701f47aa841b018e3d7417c8f6505ea0dc47b1441b9ec202f411d8f6900fa3d54012802b039e078c7b2841b0926125c439819901d5106e7b081e31eca50b40138f7100fa3d540dd809504763da4155811925721494185c4371edd078e05e942d004e3dc40638f5d00fa3d540dd809504763da403382ab004a00ac01881cf06164cac98588650cae1f4c3da85251ebe3dbc0f1828101d618843198f6b071e11442a193ef0d7a0d72185c23b1ed201f47aa80250056073c249849701d60c267b6810f0333447c20d40bda85a009c7b880c71eba01f47aa81bb04763da408c8033039e03a415f82b91eca3d7c17c8349017a195c0cc84a3093a125c2a18f6f1ed63db4235865f0b3a4bea013c0c71eba01f47aa81bb012a08ec7b482ab0bc6129401386051ec250b418583091d0e0be438a8f648c0b009c074823b1ed2031c7ae807d1eaa06ec08c81cf055a0ac47af8f6503e60d2417c893f10ba0c247b7875b01f61cdc7b688fb0331009e11d8f69018e3d742f1807d1eaa009ca1681390c0a3d82013c23b1ed212940638f5d0bc601f47aa81bb012a019c155930b0e3e4a7c3e583090dd23d848308027002e057c1fe46e980fa3d540638f5d0612181617a8f6308130be41bb8f64861308ec7b484a500fa3d540dd82ab012a019c38f87cb26164a7c0638f5d0bc6498411f9061002e07bc7b083f91eb6102c04083ab1d0d04e611d8f6900fa3d5408c80250056073c07680fb01d63db425684a91ede18147b540c7806204e4063942d01923d82063c139061200c420482b505763d7c7b280c70cad102609c9382861308ec7b4807d1eaa009401581cf0926129424b8f711eda0af497e80eb021e106a09cc03102720aec12383090811108636493ee88133d8c03e8f5502f244121ffc37b13e104e603e818b027200c41ff80fb285a3db47b08fdb060e0b7c19284211d0d0ffe03e8f550bb63d942fb8f710be20ffc033823b1ed212940dd82ab012a4c2c3da84090062195c13f8f5e8caf01f47aa809503760aac0339072881306ec15a93191ebe3db49a2835e87ff08ec7b48f71094a01f47aa81bb012a019c1558119006600c40e782ef06b63d84a168247140a4cac98580e91ebe1cdc40783490332150c31c846b1ed6188c4a286571f823dba11dc4091eba01f47aa823b05ea3d8c17c8f650dd20ffa38dc37921691c5615882b71ec23d7ca1682591d3510262fe84088dd310b400f92868cdf126c2fa8f708c173d948898f5e8c0701f47aa80250056073c74181151eca4dac17c8f5c881300cc204823b05de01f47aa801f006203a406b824f1eba0be417a8f651ec610a404483ff86f2106a11dc03328f6180c25b8f6f00fa3d5424981c309563db407d82ab09623dac04c806726164a7c06b801f0bb60ffc0448e8702f23d8c2fe86bb1eba14f43ac823b0a0a3d7c7ad8dcb0a39180e0198429080115762ae80828bff096445b855d800e08da273c7270eb1136607591232441106e85a8e8686b70abc01893a881f34ae4063c2ef049502f639d87b50e7101f6019807d1ee203e43af80bd00fa3dc415e8f5d018e0ae47af801f01aa0acc7b0831d24460bbca0f431d84b24e12063c0bd00fa3dc415e8f5d00d204bc7ab82bf1eca0ae47af834903e60acc7b0942d018e03a404a82ab023200cc3ad92ed25b21cdc3e2827d03321274310831c81f301f47b8813302623fea03ec0c7017a04bc7ab8095026604c415580f91ec20ac415682af1eca3d7c7ae835b0eb601f42ed89db0eb2106c1788e871ec6136491e8f6889b33d7403484a52656108607b92d080fb0d6c3ad80bd01f23d841578f5d00d204bc7ab82ad1ebe07cc06380950556136499584211ed2009c20d807d1d0d108605e80f91ec20abc7ae8069018e04bc7ab809505560d6c26c932b01f63db4074803325bd0d6e0978f57017a03e47b082b11eca0ab47af8349055e3d740f980c701d20aac08c803325b21cdc13e81990c42188c18ec54308d63daa07cc0bd01d204cc098803301f23d7418e8f690c16102218ec119025e3d5c05e80f91eba0aec7b282b51ebe0d24063942d012a0aac18e8e8700ca129438d92af0332150c3d98031026204cc21082c109ce0d6c76d86bd0d823db41c2921b1edd139e187941e8843098c7b1830f04960c7e2fd8f9e863b02f406a911c81f302f406a801f01f209648308e8710a23da2185d42d0bc6087c82f8f5a81f300cc07c849b094a3db4a3b8f6881f301a4a1680c7017a04bc7ab8095026604c41558033003e4c2c3c3929f01f23d941858e8707223d644368675276a3db2185c0c7025e3d5c04a82ab017a03a401981cf06163da42f1860324c10c2e20484010bb6102c38a40f981d20adc7af81f3004e1572063c0bd01d203540978f57026604c41558033004a00ac06281bf036606f47b78f591eca130c1c88ea505763dc47438f611eba09642108f6911224034205840f21fe3db47b384e708fe)) (q (ReplayFast.packedGroup 6 0x11ac231862f0d261b0c90d82fb1eb2137430491c0802701f47aa80250056073c0638f6f00f2004c7b884bb01d60c2400b80c51eb1005e11d8f6901f23d7441d802b004a004c7b880c71ede28f47b0816107223a1c43085db00fa3d541558067002e01e409c84510012070421b8f6482c3004c7b880f91eba031c7b78025005603147ac8391147a3a1c12c8f60818b01f47aa801f02ea106a009c07d1eaa007c0628f6100263d640ba92551d0d004e03c80c71ede03147b0801700fa3d5407c8f5d02720aac11d8f690bc6004c26c40c584763da407c8f5d0bc6031c7b780790272005c03e8f55055600940159061017a06d47ac83910c963a1c8068f6c80f3005c07c8f5d04763da403e8f55055601e406281ef1ee2178c0098f6505620adc7b08f5f20c2491c4ed8f6d0ec61f2c8bc90011ed6162c7b340c581d2005c07c8f5d018e3dbc11d8f6900fa3d5408c80c501f650b47b68f610c060acc15681611ee23d7c39485e3087d07be00b80f91eba01f47aa82ab02320afc15c8f651ebe070417c938080f3005c07c8f5d018e3dbc0138f5700fa3d5415581190aa23dac04c807903de3dc415f8f6503824d820f7c079004e3d5c0638f6f0aa23dac2a1801701f23d7411d8f6900fa3d5415585e3002646747b28623056e3d7a03cc0e9002e031c7b7807d1eaa046406280fb285a3db47b0860305660ab40b08f711ebe1c8c3e9835a802f03e47ae80c71ede08ec7b481cf002e03eca1681391eda3d84074859d0c060acc15685891ee23d7c2f1875920320d6a00bc23b1ed201f47aa80f91eba031c7b780250056005c0da81c11eb23d941c882351d0e3dc403c864b1eda40341bd8f6080f303a41b38e8a802f03e47ae823b1ed201e47b2801705620adc15f8f611ebe3dc404b81f30bc641844ca4017802e114418d8f70802f01f47aa80f91eba005c17a8f6300f23d9411d8f69018e3dbc117823d290e087c12c81ee847b03e47ae82ab00623a6c3b78f5e845f176c2f19276802f01e47b280c71ede08f418e8f7108a212ec3649149002d01e611d8f6900fa3d5407c8f5d00ce0aac17c823d063a3dc422887c526564bac976801707de0fd403c87550aba07be81b8f5a80f303e47ae807d1eaa019c08c801f045e1b9c03c841a802f01f47aa82ab00ce1f1497692cf01f23d7411d8f6924c208fc00b81ef07f23d6c0409036863b08f407c8f5d018e3dbc0138f5704763da403e8f5500ce0aac01285e306361f1493092cf25da418411f8f61002e07bc9d383f91eb63db420893971d0d0c6e11d8f6901f23d742f18641018e3dbc0138f570066009401581cf012e02641a78f5f1ed612cc2a8846b01d64fbc31a90e2847b03e47ae80c71ede009c7ab823b1ed200cc0e780e9047a025c04c8f5f1ed60ae42a8846b1ee2164431a85e321c60d3a11ec31b1ec2035407c8f5d00fa3d5403382ab003e1f14976823d1ee20ae47af831d244508f611d8f690556178c830823c863703e47ae823b1ed201f47aa806705560acc1568f711ebe178c04b92990eb103e618d80f9018e3dbc15a8f5f057a3dc404b82ab055e3d84a16807d1eaa019c15d8f6503821c7c3ec835b26161ed407481cf06ba401a07cc0c71ede0c6c15a8f5f057a3dc404b82ab055e3d84a16807d1eaa019c15d8f6503821c7c3ec835b26161ed407481190062073c07c835d8382164435e815f06b90d6e0138f5704763da42a1855110ce3daa18dc0271eae04dc019801f004a00ac0188247049217c4a17423589761b24745422589663c8209cc0250056073c07680fb01d612b47b640c78062031c7ae822505764ea40638f5d044a0aec03e8f55038608ec7b48525004e3d5c09b81350556046401882fd0e561f2c09c92b9012e02640088f5f1ed60ff42ed83e7049e18d418d8692827300c409c4225818e3d740188f65044a08d4a168f61055e04e609c85db049108d67b2823504763da408c807d1eaa089417e872b0f961c940638f5d038614940138f57026a019c1558031257243cc0088f5f07fa0ad42ed8451049e3dc419286af0d82278a11ac23b1ed2046403e8f55044a0bf439587cb0e4a031c7ae81c30a4a019c1558235257243cc9e44235804e3d5c09b942d1ec20abc11a85db027108960638f5d06b63d84a1682ef00fa3d540e1823b1ed21494018824b200e091a063c07d1eaa031c17c84e71ec9031e0638f6104763da41128f710bc6102403e8f55038614941558119027227bc95c44e7818e3d8403e8f5505ea1802204c23b1ed201f47aa8119055a0ac47af8f6505f2139c17e4225818e3d8403e8f55038608ec7b4852505560464159822508a24ae420482f90a4f3d6426cc37b1ec91146018809701323d7c2938f6a8813031c7b082b3044a01f47aa81c304763da429282ab02324ae42048a2e818f007c063841ba4a63a1a0f1c5e320c202f2063d42d00fa3d540e1823b1ed21494155803104b202f42f18f71018e025c04c8f5f1ed6066615c8526818f01f47aa82ab038605e47b1823b1ed2149408c92b902ea0be47eb8f58817b3c644fb83fc804f08ec7b4807d1eaa019c15580950376031c7ae84d91ec2106ca1685db004e3dbc29284a30e3e1f2ca3683fd0816005c1c492951ece0964a1d8e86804f078c7b2802b09b23d8405e8025039e50b422880eb00fa08ec7b48f55004e) (q (ReplayFast.packedGroup 6 0x17ec2f88f71053e19d410f81f704be098c7ad8f630f124ac44e6830f0caa19447b283051eaa1884360869303823dbc37a8f6b0966153c9aa41f7860e3a1c0fb83e6843f19d424b83071d0e1044a1686ff0e0e1f043f4900283db08f47b480fb05820c1c74381cf23423d6c01f825f07ce1c143c382cb049207b445140fb9ec2087c07d8f5d055e08f62fe823c81f70c347b68f61043e01cc0e783ff01f6126c24a8f711ed60acc05080ea81f70ddc1c18f5f0542025c1838e8706fa096c7b1830d1eda03ec7b0834f00ca1f14976875905de4c321fac3f51ec90dde1838e8706fa096c7b18f6106ee4e7a1ffd3651ec10df61c1837d1ec60c347b680fb1ec2087c039834f060e3a1c03281cf1ebe025c15089db25da4a7c20483ff01d6124c25b930b1ede52144858f5487ff3d7c05088e507fe3daa204cf5f012e03ec1838e8700ca0acc1588f711eca4e7ca2943ff8bde17d431f8f710c46239a1c1c4091ec10df61838e870026073c0bc9480861b3d840e7821f09560c3415785fd1145087e10f830d9eba0b4c1568f5f05623d941838e870026073c1be8f630336096c3d88f56843f087c00b8f7126ca0c1c0e78071055e228c186936b26de25a404e80a11ebe3d5c7b5862312ea0d247b2837706320ffa154c43108fe13a210fd3651ed20d3c0e78f6d05523dac10f8f5f013e4dbc9b58f5d00de3d541838e8707061bd41538f6506ee0dec4664383836a0704293421f9ed20d3c1838e871eda0aa47b593590f924a7c10f8f5d05421d644ed83830dea0bbc12d8f55054b29547b1421f84d23da41a783071d0e3db41548f6b26b21f0c3e99365039e046c10f936b0c7e3dc404e82a50c46219c7ab86f5032225d2154c2a91ed9106e17783f585f241b2154d365039e02849b58f5d1ed20c1c74382a91ee20acc83380ea8707125c1838e87082203ec03282a10dca096c7b183771eca4e7c17c90f325da1d62154c497060e3a1c07d80650026073c15483f504b63d8c1c183771eb23d940db84091ebe43cc976885d05de485a204c2ad05a50fd61838e8701f6402a1f3c41114290d7690b8f5886b7188c25e84a10082104c7f889530b8e186a1a7d0a11eba176c88682d31ee203a415882ad0bc63d7c7b493771ece10a430e861b0806207439884c1070e3dac1a78f6d091e3ae21a7c4a1060e3a1c07d84130c8a257a18dc20504910c1e1838f7106363da421683e900464a1a18dc3071ee201247b08fe725e23db407d83911eb203147aa81b500ce125c2208a2f28764bcc7b38f5b081a0c6c3e292cf237a0c7218dc097119e3d7c128946e860f01247b0834f1ed24bc47b683071eba418418d434f885a0d3c04c835a869f10b49788f6d093601247b0834f0af23dba1a7d2f11eda03ec24d80c51eaa019c0248f611fce0e447ac81b5085a19d42cb84cf069e0d6e1f98f6a869f4bc47b6943b22410d1e99c8f6e80a30144943431d892e10349b1430788820e447ac8e3d1ed6125c024808d12fe4a1c1838f6101aa035c7b3802100461f24967829f0cea1034124880f0fc624342ed885286373da433a829f07223d6424b80fb06363d7482185e31eb6262c3b192ed0f6e1e14328886d0fa218847b2822b1ebd0c6e2208ef70f0a4b3c183c497011a25fc94380d51ece008420683890492176c1fc42fb9ed2035c7ae83071eb60bec7b8900d13323a1a183c29b00d603ec24980d70026073c8218f71096a12ec7b58f6f01320e3c80883072616205c3e2929f0dfe4b3c1fb91ff05de15749208e86860f070c0628f5485f70a6c16084b51ed612ec7b79011013203ec24980e9039e41c4743803f154a1c640dc8f5883db3dc425a8f6b09763dbc808838f013207b403580fb0926004c0e7822d03f6080c7ad8f5f05320a1c155930b0f8a1d5c99d92cf21f60fdc1fc862523fe148c28f85250e3a3d541a3929a8557202c11fc1c3038a4a8a11ed47d26ad08ee07d82bb056a0af47b28f5f1ee2070404b9452845f004c0e7811103df3d6490b816983023d8c187906a82c346847ad413984b20a6ca1680650bb602943378816817b16dc2ec4069807e0a7ca16889101063d7437f807125ea073c14f90fb11223d7c3e68f5c802f005c0878e8702723d6400981cf02ea520200bc4af039e07bc0b08f61053605a403481391eb250b42578013039e10ec35d84ed0c3a16742ed85f51ede3da400b81b9017a1494a404169895e073c10f8f5d04b205a474341ef843e3d7209cc113095e509a034c43b02c212f4034911f021e3d8c09c8e8680d301a47b140f9872a3dea034c4af09da13a47b0942d039e16742d18f6f1eb2005c0dc822f1eba01a412b81ef0bb608ec07c82bf05723d947af82f1268243ca07cc66901f203aa11dc06d00de4b04743422f839e087e15e85f7114507bea1681cf25ee06047af8e87013e0ae403680ea82c312bc08a83071d0e10ec276837d1ec6168c09cc1811eb103e67a5922f0a62185a062c013290501e61c784a10f820fe42f18f5d0bb601ac3dc92f50132004c0e780791ebe219c3118543018a3d84157824903da09f41a480c798523d5a062c013039e50b440b807d8382520203cc38f09421f0435c83f8804f06e48b9401789463da42129470802700cc03e8f5504763da40138f57026a04dc0098493094a128c24e84971ee23dbc7b58f6d0aa2) (ReplayFast.packedGroup 6 0x12dc7b791730f02005c7b684b921d23dc2063c0171eda01a40048f6901f600e47ae829b060e3a1c12c942d00ca025c74d87c50bb64bac0418f67072a02144b68edb1ee102161838e8701f600e47ae8259002e3db497580831ece002420e8f68810701042098a14802f005c0048f69095601cc1838e8701f600e47ae8259039e021409c80cb22263d7c04187d525da01f49114083810a00247b484ab018e176c201838701063dac7b881cf00e604e406591131ebe188c034937d0899031e0418f6b1ee200247b484ab039e01cc04281390196444c7af862300723d740f9806901f60a6c1838e8704b2004c4ed875b25b21f4c13e84e908da113c2a18191018d04e60418f6b013200247b484ab00d201cc07d80391eba0a6c1838e8704b250b40e7815b1d3604e4305415b80123da404285db0e9d04e603480fb00723d7414d83071d0e0964a168013039e106c93040cb9eca07140db8f6f0b423d62042c00903dd020e00494731ed101a60628f55092600247b483071d0e01a47b784991eda108c0ba935080d351d47b880091ed227547b380691eda108c03cc5f5227501a61838e870082032c0048f6901f600e47ae8259092a104c50a8f6b0dfe04e44fd40098026073c00480cb00f1002600981cf00120bbc8368083001201a47b280391eba06d417a8f5906f23d8a03ec2ef0026073c0ad906c8013020c0048f6d060e3a1c07d942d00723d7414d825900fa005c7b886e5081e3d9c04292cd1ed612a415440858026073c0ae94808107004c0e7807982ce01e203ec5e300f901e60048f6d00f201f600b8f7080f30c1c74380fb00723d747aa80091eda0a6c12c942d112212940f1840b0a4a3dbc2ce922480130f8c07d80391eba0a6c1838e8704b250b40e7900d05f6104424b8f710dca176c03c8f5f013e0ae4075806f1eaa01f4438800780ca1f1438c800925da001c0af823680fb07040418f6480f300e47ae83071d0e03ec12c829b092e50b420886e50bb640347b883e305f6004c03c8f65057e01f40418f5523be02747ab81bf068d020e0e1830a80fb00e47ae81f3012e125c1838e87082203ec14d8259285a019400981cf0f8a0024976823702be520203cc0391eba07cc04b8497060e3a1c07d829b04b250b40328013039e01e43e292ed083608da03cc013039e01f2034c1c11eaa00e47ae82ef05e20a9201cc0fb285a0c1c743806500d20a5c15e82b505763dc47af8f65012e01e47b6849b0cea05a47b4841101063d6c0fd87890072176c32a86510d82188c7b78f6b045202148d28f6680730c1c74380fb285a01a414b82bd1ee20ad47af80791eda05a47b4841101063d6c01c81611ece01040f6826326223d8a0f6c30703da3a1a0b4c03900f23db403482b51ebe0af47b880e9060e3a1c44185fd1ece20741ad8f6a807301a415e8f7101f601e47b682b51ebe0a5c06d942d060e3a1c20580831eb605a488583071d0e00e40f6c3e70e0a1e1c77b403983f601c41838e87002600e402080371ece0f049d0416981f610a47b481ed1ece0c1c74380fb04c63d8ca168069052e0af47b882b51ebe0aec20580831eb601e47b6849b01d201941c481f7117a05a418783111eb23d5411d92cf07ee14947b786cd1d1507de1838e8700ca004c0e785db108e059c967823b1ea901e621d807883df10947b44083807e097c14380830e0a1e1c164407980f2484c7b4407980d20ad47af809705763d9415e8f71052e03eca1683071d0e0194252807903de3dac6ee839708fe162c310814507b608e402f930b1eb64cec87d41ef80d20ad47af82bd1ee2188c03c80fb285a0b040f6816119cd07b61838e8704be3d6c0b0c1fb045101e60b08069057a3dc415d8f65052e03eca1683071d0e3d9c020840f03da3dac03c86ff0106098c7ec8f6283db0c1c7438f67081e058403482b51ebe03ec0f688bd257e3d6a0f6c3071d0e3d9c207804100d20af47b884a5056a3d7c04b82bb1eca0a5c07d81691eb207b41318f630d76168c29f41eda85a0c1c7438719047e08e47b789a12435058603482bd1ee2129415a8f5f012e0aec7b2829701d203eca1683071d0e176c2f8824303da3dac1548f6700820e2420781610c9d07b67b88f5f012e0c1c74384430c460e3c31f816116a6103c7b382291eb60a1c57d41618bb61294a1683071d0e019400981cf04be3d6c1148f67081e0fe496781670f8a07047aa406980e203eca1683071d0e01940e781ed1eda4aec7b5809902c23da4034849d071e097c13180171eb63d8c7b891a125622734187830506220a7c2ed85f11eca3d5434981c10f8a4b3c1fc88550816103c7b78f6721fe1aec29b416183da3db403881cf095603ac01785fd084a4e8a034c1ed1eda01c407d83071d0e073c0b08f6f095a1f340758f5f002e3dc431181ef081601a47ad91a112d2239a0f7c4ad060e3a1c27690ff11a105860f68f6d01f6004c0e781610816005c7b881f7053e0e3c24e8099285a0c1c74380650026073c3e2930b259e1ed40f7885507fa3d548ff831905de4cfc7b241ef853e50b404c83071d0e019438f87d9107e1e0400981cf03de0a7c2d182cf0c861394236844c82c3127404c81ed1eda03eca1683071d0e005c7b8829f05561bac38c85db007e05820fbc23f038641b20f6c0fb060e3a1c0e7823d1ed2125c0f685db0bee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x91410645278aba30e4a038cbd14da149c1a1859d0b3e14c42a98c7d029e050c4f892b512fe000c2488bbb016231aa2aecc8d14da501c65e85270abe3a342ae413f8d4a0fbc09f457985b649ca2a9d407197a154c2aec53118f9154e29381d702d632342798a6d0a4e075ca038cbd0abe32ec0b3853502860b7c099851118be1fac3fb86d724f632fc6598ffb134114de2da901e8a4f32ec29386d7197d149e494892b280e32f429a85311ea6518c62f8c7d191a149c29b855318d60da49f54553a6fe0ebc3f887cf0832020458b4537a80e32f42918f528a4f501c65e8f53097a148e1ba85a48a3f1e5c3f544e982921452273c3d707ba016424644d98b964dc420444c3a3663f3414491ce8973450486881751e75129625784ec894316142ac855503a21a24369449384f61562228c58322c5113e32c85e0887f18f431b82b90cd90c1628d830485fb0bf45d98f7888631dc40a944258462057c17f441d82be09f220dc05d0a365192204c2d905d50ffe99c8f5287fb0c9419382bb06350fd689790ab02ea3c4a1f1c2bb049d0f0622388bf0c4d0e8616d884a8707011c1dd87bf01690df693785ca86ef086440d878d1dce172a1aec07b0d1a26fa1adc6d5174d0d3e36d83478dae2ea218cc6b31cdd0c4621d84e4861f16a43508684861b0b644f040698b6e01ec05e87dd03fa015c034430b8bee26720f7c6ad0afe198436541d3896607ba0cfc19b033e074c2aa43099e8611c47a043078152436a182c05d21f20f7217ec0a31766427c14690b085f7028c1448fb485ef0e8420042f194d6050c0a08c7a859f041406042cb8d5a1b3a164cea71d520a1c75142bf8952118a15ac49f22310aae1389322855304a461442a58252071c614427d82820cc40c193cd20f5090e19d8c9e847f085c927423d806a09fc14282b905ed089610b822505d908ee2e1807a847308e411d8eed04aa44b211dc25f04a23baa11cd1271dd2096489240f1808e03c40d2870f032908de1e8851c845f09a41a54225a6e2173210fc217040107de248848d03df0e5c23541ed8286051c53341e383c6050c0a38a6e83c72aa40a08c7e83b3076454f814118e907660a1814714c9073e05084b32285071657081411981069e26e8490832306447f990cd02fe3b420c8c1911d6a05e482c419182e605c479b41698ac2390a0b0ce4727b2395a0adc1d3278d04e64f28139213a05e477d4139830205dc769411fa486163a07dc6890d220c92065c2d904323b6413889d1034e0baa063c14913521452062c27111e5029616b919680fb07642c7407b88ba18f2034c08b01aa0424277828080731a3c3438322802f190c2d78f9c802712640e28816801f053c507400d81fe4af2004c11f0cda12d431e4003818a3d541838e87216a000c00481111fce3d82001c00321da01f2001c003060e3a1c0628f5502f21c6c7b14003818a3d5400483071d0e029400183071d0e003412f825900723d6c0fd8f5c801b002407683071d0e01940628f551eca070400687c525da205c37f800301ae005c7b3800f1eba0be493085ff00fa176c03d83e726ee3da2007c003018a3d547b281c1060e3a1c032800901da003440b86ff002e3d9c06a8013039e485c7ac89cd00d23d6a006c0031eca03147aa800901aa034400980970132003c7af8f6b001a3d6c0fe89151ece00e400b86ff255a031c4e68f5c818f0be411b4039801203541838e8704b2091c7ae401780120c1c7438013039e020c88f835c801b000c0628f551eca0c1c743825f001a3d7417c88c8801b4ee4001c0c51eaa3d9400483071d0e000c7ae801700723d9c9c48013012e3d7c10180991ed6002406889151eb602547ab800d05de03147aa80d7060e12f40638f61022e01a437f87210eda3da417e8f6f0b3e0892034c00901ae01a2063c0c51eaa48c40044039818a3d5400483071d0e00e4052d21f1ec100e600b80951eae02647b580971ebe03147aa8009060e3a1c9c480390f82080c00480d5236a4d5c0524039860e3a1c209800901ae1bfc3ef808304c646d47b185f70be21ac41828f710d2624342a9846d0745005e0628f550382002407680d5060e3a1c03288170f8a1bfc967807d002e00e47b08f670106097c7ad8967234202967b485db063901f60628f550612002201cc0c51eaa07041838e8700ca002407688170dfe035c06880cf002612f400b8f61022e05e47b18305062200e47ad8069a0de220c7b4403983f63b8200bc009060e08bc743400385de03147aa8f650382002407680d7060e3a1c0ba8f59223e04447b08259002e3d9c3b68f690822001c001800f266622da00bc0410106104c38c86ff001e4ab411b40098026073c0048f6900d2005c25b8f6f0386520200bc069002e3db40048f6900e600e47ae80fb060e3a1c0e780c51eaa07040dd81c31eca3d5c7b79113013a130c7af8f710cea01f476a4085872a1002034c0171eda01a40048f6900e603ec01c8f5d05360c1c7438259285a004c0e780c71ebe02147b380410826020c38c86ff0132003c9568f6b046e12c4177911307e9021603480091ed203ec01c8f5d05360c1c7438259285a01941ca80850f8a02647b580cb0bb6029420583f2819700247b480991ed612c49bb408580123da40428401060e3a1c03280fb285a00e47ae829b00123da42588f6b04b2) (ReplayFast.packedGroup 6 0x1cc44d08353286e3372335d379100a20cc223862b04e22f822e4c18f152116566948d251a3a34841f0c3b5088e17249de83e08777165477282b70c2e1ab41dd866b1b4a371c22383b50f7519ae27382b707760ed44498447111e0f84338866a91271b6c6e447bb8b921eec1f042b7856e224c227861a91d300c49e245998b3234aa466c18f016206b2449c689074621cc8b143a58dbe367215bc2b72432187c9a18463074a224c30d48c18432052426c48938d4e1a4c32c9137178a1cc2434c6df1afd0ade15b939b0c350ade15b88690d4e1cc48d3865f04fd21a615b86170bcb1ab42f245998db634b22cacd770db635d2273c6db1b4d0eee6dd86db1b710ade15b827f04160824a45430987aa23e428e42f581860bcc02a851c84ef030c1798057017909b627384ee84af1174136855883e3174c3494151802a21a2071c57d0d95034635682cb0d960d4c320834b0d0218a2059c65911350116022828b03e202cc98b8276814b4a3c0b3407386123a5a038c4cd032101be207919a80db16bc847406387120eea025d12922de165c8b640259dde3ce42cb8f368037050c3d84015802a018c00d80251199006e025801a80c71acc039404b8096018c29a80a480c7012c00d8015065a268c4aa85351271012e00a832d1f6223b44d186db12a9009601286df009614d400d4025802a0cd4474401b802a0cb407180d100e201bc00d804b0dba1b7c36c84ed144a28ac44989a30abe16642ca89551ea600941bd909b05ea44ca012c01b00961b7c00a832d0db228ac4d189550dba2894449859501c60344276807100de23a4012918305ea4302012c07100da098c12b401b802a0cb400d86b30db6018a00dc015065a01c4037806d004a006c46088ed122624cc190853102a20dd44f8493392a62572489c9ab002923b600a832d1f62268c4ac48cd866a23b2460c2ef11820052458c0b1052901ce36d8015065a018e7d888e913460cdc4aa4015802a018c49986db132e018c49980730dba14bc025407380c624cc7d8867b0db627744e088b1263e0f7a031c06300e5029602588930dbe446a039c93b014a46ec00a898d01a201cc03780250036054448988cd028e4b744af40a5927600541a18063131a46ec4a080a5122524ee29980150a623df2499c99b126614bc49d493393be271449989b912f524ee49d804a824304844b449758a86118a4b4c5430329259e321852692bf3fa482a852520b5018e29a8062925724ac8b449538dae255212bc2571e35253612b8f00928b3af42079096927f05dc77949398dbe012a495c5e322e116c62de865921c515762d8855c8197206441187a10efe1e540654929896a1b2a48ac6db0dba2e42486c6370c7a0ae409e48fb8dbe3592479c2db05b230d2473c6bb22bd239694993871ea5233e2388842917f3c3c78f41a383463e4245ecabb156215bc56548b7813a3e120d1cf8f0352068c7c34853a5de214c64a489189363b6a044c0cf0111222e3bf828e91070a1c7d348758d960dba439c54f09660e8a013c597004d21c636e8e5c8c47188c31746558d3619523d7c49508e2134498d80b68a0f46e440f885f2821135e906851c86bf39dc36b8e72860f06f41af83490f5e1cdc0cb42a18d2614242838036815302a41838f8108ea439213cc49b0cea135a0a9c153289617620f9c1f3054209e2436c86d036606ec846486d9fa641f2191c43304560c8a435c4b51271219e04a91d0804f125407f8027258d2196214861a90c31044430485d822a443242ac0d301ce13b2429ccab0ade321a428c5630ac2366a41fd3310d6920ee99c832a90272c0458e880f842a085c5e0480ba07e411c33a90448fb32b9436b8ae08faf390436b8e448fa3126c85247cd9f42000a3e5c57b0ab11f263668a3d0d9d1f0e866816f22791efe04b82990f891ede08a84ec8f6b086451847b3a61e099a3d8c3b522ae470a3c4c48d017e121a3c2c4f7031e0f023c0c4bd289d1dce357857d0d9d1d8e1b594608ebf0bdc306475b8d1a14042818eb308d51d5e1e5861c8e73078419d87388eab07843ff473ba60e1e4c3a181e124fd1ce60a09307279a497a38fc0f50e3d1cae1d480bc8e530f2c05e472794e62ab40a08c828e4b00ac0a5430d842e0c32391cc4f150a052469f471f88e21c7a390c1410286311238fc495256d1c764d492748e373b8c0a1814119011c5634783fc8e230b6410f470f809a50ec375d2f109211ba62ec80bd12991b9e69d86e59502052462542a7883e1762151c2a7054645d2371c8f50aa910263ca84088da71454360d24508111ae692282ea8d2f074481746858dba1b6c717466f82624da2294c4f70ade14a232bc6df1bcd195634e869719f51946196929088b311647a7464f812e269231ac49b121918060728600893b12747c5462f88de468a252c1150949189624b947e8c17026c5ce46078076222a240c4a909011816084871080ff103403f460385be50a2300c367277517fe16e9266872b0e54a3545fb9b1a36a42b38d9c8b1b0fcc2c6848c82b715440ad45cd80b649e224fc49f08de165c1f693f3249116ce02c839709060f6a079c0f310e9168615c86331f75164634488128b173abc8f842bb89ba0f2c243424d857609322aec5a90b661b8a293c527194a1b7c65d43e988520fa22a9c6bb2279047e0e6811e841b)) (q (ReplayFast.packedGroup 6 0x16924afd1b5284618e22ddc5bb049200e24aec5170d25222e357836d111503ee07d831a92b3199c259895292ab082c31d49538a0235e24a0caf5161d24ee06993be92731404349435986b21e021b5c36b01d524ce25582f6922719eca0748ed910212ec4d048718dba2b1a416c82d260d201636d93288cc7198c33080ea8ffb1b6c4384327824e0c9a1bec4f302920df23fdc4770d251f1e39f885b0d6906ae0d580b903591a6e10a82b68ccb17ec2b1856f1b1d178600c8dd1003244aa0eec1dd0bc113660c7925087c309c41f04453a34e0a12065c5ab0196172a224c271210d107616b8a3087c3111c27b818f221215321e0c86305d9063634d814119d9006626c818d152a00646d88c611b2e0b8e0f0841c831b187c26c801907c211240c6833108a506361e082db05de0b8c1a987311ea64a4c36f8c591b1e06340a0926902be3fa43c8866502ca09f48408bdf034a0d244e8418d98b2063432c87fc85c71b7c62c8d8f24d20b8c2bc43e180320f822cac18f0ff513662ca8db9152a33846308141134234ac5f1821909b216ac2d48dc70cb237022cac01908920f842ca89a10f8e1b7c6918bdf0282086426c85ab0b5220146d74019803214c430f48c1a60e13dc416c18f27591d463a886cc9033206441693d68f6337942d2454186f61ec2054cb550dbe2d32039c0a900e605e4460854108e211bc7e14541a3d211d47e3407380e6150423784751d3123067e491f508e647aa45dc33b279d22de85d90a304be3b1a449c36500ee1ae2447c5810cd21b42445c5810d9d1f263e48b0690d31b3c97186cc909f2d5436d8b56900b19646d647fd9b5a2a8c5a647c984322bb23afc68d0d221d7a3e3cc590dbe318226bc1070181005600a84d68f77005445b42a1802a0a822e6c0150b991ec600a87c8839f00540e7479d802a4aea3c0c015285d1d2e00a874a8df700544b846b9802a5142335c01528ad192e00a92fc8b5b005451e4599802a4faa23bc0152841114600a8a1a876f00548a243b5802a1f1a1d6c0150c9503ae00a80ea806f005401b4359802a4832187d06320d214947f64301905e209a0fcc57d13f1077e2be89b3282615620eec3f30c1900660ee853d003207e46c381df10d107e60ee80190a7a1a9c2cc81df03f236e454a8be30602371c2d588c118c10c0622e8451089e365c1878dc109e631841d485a90d42213a0fcc1dd0a7a00640ef859903f21b7c180430f88ba4b24277430197be2a3c1808daf0b56230462c430188ba113c6d68c590b5223020fcc53d03ba00640ef8448831b0d0c0c641dfa3f21ae20c6c66b19b5006629c83d70a7a1a9c2cc81dd0afa1b3c440938706a6077c4c489851b0235ac6bd8cd515121aec00c8335168d006635282db02be15f486790c724e60eb41db87990f3a1bec3d187fd0f7650dc1a5852d07420c3c0c681f9094600620efc6a70afa1b3c1a98881100a0ed46b681df19a613cc0af86a5150e3a340a190b70fd61e5c3d087f70de649cc180834b0a5a16a42d6833513b6128c1ac43b58afa0ed454581430f6216ac2d48d951446364a1dac3b50d4e15f43678369227e1fc43ed8493002a1a9c2be86cf23f2110c9a1847728ae1e02402cd9119ba13cc16d8a91028614443f5879724e60cd45a747cb8dbe363a3ddc4f10d0622ec4d947559b663732360d08527f519c600a86ad03de1d2a2ccc5991a3a34944b081dd1a5619c468d83c10d730054353857d1ea622ac1b4874b268609ec3e5467187820ed42be8d1f09e6496c3f8881f1a8a349c5118c091a51172627a814706fb1ae48f0434d8b7a51320eec1dd1a3a36046298d7d17b2086416c8d7b09ee2a240c7814105d61e2c3ca87a1061e3b641a68d831b0a0d4c2f241dd83ba36e46958be318c20b640a3821905d61e4c3f9899f1b2d07761be85c903ba315c5ee82d9028e08641758791103e05948658da1169642f44e5935d1b46169c1ddc2691d6507760ee861f06fa172433883bb07c21d544bc814318b22f7c3fa82d9043245aa229c6df18b10eee00a86a7029e0eec1b2888113424c942c0859f0b3a0e1405582b3009203ac4f88107014a186c2de8452877713d436083bb028e0cc438e43bb94c231541dd939d1d191b065e18c2d0432051c36091e08ce3187c1be85c9065a19c41b887310cb2186a338c67113722f6c5458d951692032c85e467194c22ebc583852718aa050c10a91768cd731645a68ead1b5d17266cf8c5b09ea051c548818f23c21c743f5833124da33747d185488b2b1b7c66d44498dbe36aa1becd251a422f3427a8c410432051c8f087f10fea207c3ca837c87c31b7c54743c18dbe348a15bc2b723710eee0c782db069a1e943f789788773016498e42b79116208a0efc2d918a1077615b83bb1ade346c6b989811ad635c430d8b45150e13d40a193c30772063c2d592750ffe1fc43f587f503be077440f883324da1e843a285cb0a9a15240d682150892157c95b827301a10eee15b85c9077635f46d185ab00362a321ddc5c9056e0eec2ca866b0b560f84544818f078213dc6bd43c18782483c32088090e6226843d58353286e3352335c5c9056e0eec2ca8d8523ca13d43358a930286144c3f887eb103e49b43d091c30a921a042af9399069919ae0c78a928b930adc1dd85951b3e36046db85c926f220243d5866b0c82) (q (ReplayFast.packedGroup 6 0x273452348b7963230ec647815f116d399616c8cce9c7b50ec717c5cf28d1256693589589bdf41ec17390d319dd374663f927519352b8e36a8dd115c6346442c8149229937a616b83331bae0b9a6eec14f03c6000a6ebd27d2821374636a86b51a320ccc6614dbda05e32ca6ddd1a7179650fc1c24db7886a02f26dac45d1f5e10fc33684af0f112f1e5de8a571f662f1a1a8d00906a20b6c61d46c18d66187200dc01b0cf21b026d9c0811d2922b62af88ac8f3b4ad43ce4daba846368e47482048dd725fc375436d8d5e03941b687509b3f19640a24d9d9e963602375d2b50dd5346e07384648187030c060801f1a35365606992d683e74b6c0f94d918bca18626c7ca4916be02c457f4d8d8d5a18620eec5bd03b935ce2db86ad0cb235ca40cc819237136161e290889b03197c32e80ea9aff0d9ca304301888e0c026bdc3511f2a09a46bcc4430981279628086e313c935ce3068be78c222f9a6b8c6db1aad0c062448301279535be37987eb07bd35b673286df1cf528ae36d8e6291f723ec6ac49e193c228aa6b5c7570bb1357e60380b11bb5351648a83371a1134fe3ab80bc8caf195c6f04d29858e0ada447c0e501ce0da44474c5f8c021c5a58bcf2b18be2c5a31bc63d0c6e197c38b49ef8d5e0c9499c86ce93db2ff46eb80b1155526ee4dd89ec849f093c1f189ee9a4b485411586cc9a43072c3674d1f887616923d8d29302d607243d84d1b81a6066a0e8c19d03a251e2250c4a10925344689a80552696022c24380d721e10f9e01f83e699f71f3481349478d86251c31b45e98b5217a2673c18f0a9907e62be81f904ae4eba671c81d26b618da17ec2fd02e228723cec491091e2154087879c99bb44e42474945928a42522e0c6d702c1116e41285ca847b170411e845a8cdb035406b866c97c318f45f08636997700cc65d4cd38bee18e265fcf2d218a05e48e74cbd84fe2fa265dc4611e99116e22d863c996734442ab4ca5a6ce1eda63ecc7d1eed0be686691e305f2463a635cc6b04c2096c8ac4c8d96622ca636f8b288a432bb42904c7d9f06096c25f4c6b9e16094c78d4c518db62bf2615c79f185517ae52386db149115d62ba8f83081e17ac0018c51034a40124b6c81d12da285a62fc4130822474a62bcff11fee4192628d01b081e4072627c03307b907562da81d4896f12dc2d24c458dbe345a61cc3f32276285a5f5ca05061605124f9cbeb1e2524fe2eb92e08a4314844f9893e96c30bf40bc8a1c93e705dc4f98ecc90a321446714b4f96b61b645b04b4d969a2d3a614cbc307090ce636d83388e331b5c6f740efa71a1c640778fc898130d6c1a3c34717492fae8c58411231d2fa6004863897cf0fcc2fa8a1697c30ae413f4bdda2d210448b64665a38e47142078f2280df01bc3324bd98db61b747334bcf979a0e122fcc5f905ed2f0e06a8bc2979b29ac42a928909d92f0e07281ea97832e9436f8b92977704445d9d34d03d52e8661386df1835293e5e78beb149e1ffc5f44b9d84c6098412d9150969f3c1c785840d1e09214636b8ce08ccb2d3c78d41599d7e3b5c7838f091d1e3bfc0ac8f0c8bf719942fd88511b692e0e33789f082d305a45a9c6d70dbe36d2264c4c923712d3e78a840d1e2d2d3612d806f80de104c208919880df01bc8cf403d807a00ec0014b3d96aa1b5c5ac4b179e4a10347934aed82f22bb486c493f927e4362576c413081e438256cc17f02f22f9a565c4b701092a1e36b8de88b17162c5438fcb1e6d2ad61e784e482d329b46d8416182d20582556d0df22764612552d38725261b3a549cb5f088e2e1a548c08103091a6e163869a951f0ecc8ab8894951b190c56c41619c5e39b42b7816095171b7c0b4d3d902d20582543ca09081a3cc2536c6d91b9d29ae07492e694cf026c050848a89d7044c2754a55856619a251ec3b3278241e2517ce7f0dbe39a220cd2432185037e2638081075e050c20c80df0a2928ae09183cf288a44d402b808b01ae0424235925c83bf222c357857d01c6124c25a846503be2896019819a9437116423b49a9935241d2508c01918c9283e2d390d693ef083c14949ef857a1b32289c67f0a2527963568985930a1a4a4f0c3cf20e9277e28094310ccd19f6172867d0d6927760a1814714c11a7e00c8d8a84f3040413c45298d3e14a24dac0ff1369276e8958dd0930b1a2c4c249cd866249a24e4c1d10339271600c8dbc8cdf0c5c33749c18a064f9a3e8c29f0fa1056604c815880ff03d403f42fb85820bea07ec0fd21ed00360dc800c936b06e4508406d8d4201b23afc6890ebd25664a9846501ce05544ac49858d2226144d940f3812603ca4d5c5990b4926a61e4853e8e8f057c3a39272934b2aa485b8ab493470b6c767433986720d0459848718db621c24cdc149216d266625684af10e922d616b8cce877f0f242484037829600dc1df8014897f12fc45a8f1d21dd11262d784470891265e16d9204932b13d4972498d867e0ce4581498b80b600da224c2db08911b8e34386e2930b15f44c249898cf650324c2c6970d9d26060a7800292f751740a489b492f348dc36546e38d1a15f437180e292e30514260865d08c525a6357883b110116ee1e3896887fb3ee44cf435b8db60d6a0eac6870d1e1a341fe812702ce03940ea85ba82c7058c05249698b6a0f541ac49618702) (ReplayFast.packedGroup 6 0x2b66819817f1e1917ee19685fb15da01cc50e8bf317fe2fb2496c4e50bf624b40b049c18b0e13941968521827214842fd492f925e25624c6d26b138125ee4d0836511da1d4452a8c288b1323b42c4888092ab047c4bd4951a83a4d4a22ac57b08aa124a497c68d11ba1774659492d865a06442668ad9098e28745f6492999ee0c9245bc6ab0d1a1a4474f40cb8432032a44dc057269516361f9858d091d20fe1a08b1090370d943b947dd85ba00c4357820510c11b2e5ac8b6d147a2dea22bc45712a919868d58127286518a696587888c1b1c9c36b81e28b572d541d98b688a0f2c045d344fb83ce246a27cc341067e2c62277c245286509b622e826c89bf10a430643a1a69e0e121a8c1cf12510c662c186611135086e9b3921c8037088c00d421186720242100c4ef0fba137c95940918db6024410888b504024f4457e4211945e02447bf86db06324c042d5846d125e2ef4647892d18965044283827105b6216410d8211109620bc27c84fb09ee18a49ed8fa486334c045d586b510b22c0c40d933c812302441a88319116e086436e883e86a34cd4048c3510122263436d8bd514ae063460240918f3e0ddc04893fa86a3149c5178f7f03f24c04a0888590f46200436d8951189630ec6478c9b09ee063c1d0854d06a2169c365409184320242584cbfb10c6295a517c5c7145d2c0636c8b9094ff1d0c0d64a4d8ace2aba45ac2d9116928be11189a492a31b6c53746cb888609a431e436b91161abc6c086cb12a215fc1b54a25842a0a4a4c2c5010dc626124f2cd4920ea34da250c58308be128241fc6db1aae19ec6a2883e934b006c4b4c33f1e7916fe5ec8a2e84b3140465d41b384b206ca106c5bf04191d1e352874681ff03fc8ee486186ca25a20d9c49710c103c60d980f092f7071c33347b1944a451a264d1610d95080610b8ead1cca080200dcb0112f6006c4d084c9266a245410b86db0dba30646ab82d927a228c45ec86591cc51326580801b134219041b2897b0ee613244f28b0112f6006c1b289a10c821dcc4d284c98d6604946c884c88f0b063c62544c98a4e16ac3d884c903ea08545848b0d161e1e1458244c9903213241388c43088e311a3d8cbb1149a2ed45db87851759006e00d9335122a1b6c36e8d090f62306200dc97b1602006c4d289e5931a31424d2cb0112f6085c36d867b131a20fc5ea498d86ee2164a08401b94fe2c044d286ad0d6625ec64a8215003627944c681d10db6312c537818f068a43f200dc6db18da29bc00d8c7e992b1b6c5de4bef85ae0b6458f441d8432107253fc6db163125ee09287fd024a2fbca058a7f0db62b34719897b1c152fbe36d8cac94ff29fc4318d3896032fbc36a8f7f16021e7c1bb88590db6325441187952606359a64ac5cb0cf21ad25f7c125100922ce1798811059e2afc060907511652f1e10b8bbc95bf2c046324a799ea2240a4d2c12513231acc30c495d8db6078a3d7c0f50f5d080e10182408e2b0f541e3847712b9135e27980e086db02f421a86c083bf1a3438a412589ae04941b28990824b04944d283cd0c22077c53c84d713222204476836d06b616224d2c1250c22077c53c84d71322268447686b314aa19a45e18385065a1b6c36e88711c36218c653499183be0c62372c64715bd077e092852f03be049453c84d70c224d9c52a89a11551077e092814f14f2135c55483650d5e22040ef855f0b3e0e14196861128221d4442c80d50f461fb440086db0182078c6ee89911ba226943e686e501622f1a4acc5011b7a24e2092c6c10b6a049453c84d70d66510410691b712b22fba611d41b02a527d62ec89f5007127fe0e4832091674fbc2d241259166135c36085b5024a1ac453c8d25041a2fbc35989ff12b316ec84448b389ae049444083651166167c1c248b38d661b045f781252112135c2da86b114f2349410683d50b7600ac0a58a7906fe1b6c459435b92b241d2092c6b30daa1b6c7ba879f06b6390c6b382d902492aa6359943515512fbe359853c841b0b74106439ba8324ce4190424184822fa2080c101073529e605e8a7907aa0f1c1e685b71e96135c359861d0a2e1e02571c6b315531b6c7ba8e1903c61b9253cc0bd0d6610d429e49958dae2c724c8cc2317de2fec4ca8c0c931b1b6c64d488799361b7c64a44d789ae26341a084d690c70524372c88721aa1ad226bc4d70db61b946778c3b14f205244c486b510b21e343f68dee8dcb135c36d8ae30dca2da463f8dd51552384c5fd91810162084c3c88165052609c469d46e58d3a135c36d886318da1b9463086b5075e21643f681e30a291b9636d886315c6149c34e86b510b21fb43088cb50b5e323c27990b707421b92431c6db1a621a7443189909a6329bc52387b114ad2b8e05e843515c5333e0588ddc978f374c698910715352b8e05e86b30c3a2b8c36a86db1a122f1c68c4ae38d66187426b8beb0d3a35cc36d86b31c322b8c7ba4bc783de1964356844f01c6255a45bc6dd0db630623d8c69d116d135e26b8d450f62135c35986dd0db639bc33d8d09194e306445bc86323011ec648a84d78a5e0ce436d86b30f62135c7f58989116e0d144318bc7199e29bc6368c61016236ca45bcb19148e05045988b191bd20d6a3d8c6db13121acc35a834510b238f43c68bc70f6222dc7338ccfa30250ac6674e679662)))) (q (q (ReplayFast.packedGroup 6 0x1982121c33b126d089e93281ae83a32b740a48e1480e738440a48ad6805f095c1138243005e01cc4b485c704462efc10a830f0d5e206c64e814f189a29c438d81d1031e3fe2187c02f1eea095e19d824380e600bc4b4822716d62e9458d8aff04320d3c40d8b870a0e2d02113c02f00e6171c9ff4073805e25a403981390dbe05ce19d8cc082730cec6544073805e25a45e0402f80e60cb42988535005e171c30d8159048601cc0b9802e80e701cc00e8139005e171c11380cf2456036c06c802d065a14e4309824912a20dcc12d413980e603649198589027100be03980cf003a48ac06e80d9013600bc015809d0b8e095c0b385350a62236443e814f1232234420083dd11a615d41d9859f061d095e03988e10dbe23aa039c32d00e614d42e3861b02b2114420485310487090c2e3825703ea0cec5318a3d14c1095e121832d0676095c17a8c61147a323a12bc1430b8e116412b8527151e14845d78d29188111669fc80df16b1090e234824284db41e4586425788b2095c2ce826c8a43085c10a8bae8a0f0b642e4440980e611440b9c32d0a6a171c30d853102b205cc17a81e304864ff428887f1103e17442e583b30d0236942e48c6084870cec63f41738b8e11a436b824314e6204c93a81730fea34bc2048a1088d31b5c19d8c8288a301cc19685350b8e186c298815908a20bd458c8b69167e16ac0f186d282b3222c0ac44518dae204c3654325867631b209cc139062b2e5428342f585ea2f1c57e42f5842a086458c41b392822bd410a8bb682ff50cc42291a1064a03940b3417da1d6267a0bbccdd09c905ce1d98a3d0ba21d4c713410182ee3ba40bc908a81f71aac07d832080e70cb40398bbb009204042e382230d564d3c0b9817d029e05fc0d9861312f617143068fe1201e05d475141b382fa14e20bfc14f0b8e22fc0fa821504c207845288ea082fb05cc039934f0b8e0cb4299861b02b204e20b9c073269e0cb45dd80490202171c355817d029e14e4309817282fb4d3c9b385c700921aac19685330c361edc0ac858f0bf611440ce817d06c20b4c083865b24d60c149a484010a4105f619686ab0b8e14cc30d81590bf61edc02489510bfa17c430580a5160207dc18289c082b326841b285f712a101ce0ac810100e6053c196891b0d56171c29c8613088205ce2e289f080e7171c1968159070a0d9448d82230d5614cc30d85fb00e62a2c0b9825b13fe17dc2fe85f1244e0c5428c865082e7161c2e79287003e059c19d885302e501ce196815912360404355838506ca171c299861b0bf60674111822b041a0d842288073256a05fc0be80d72566022c576801f02cd05f60be80ea82ff0bd455f868d160105f608492b50bb6171c111898d017610042358359090e17c418281b302fa05fc77440738b8e088c03985cf0346291c36b8a4a80e7171c111832d0cb649ac1829349226a0c44234807316c22bba32dc5870b8e088c4fc45fb925e17c44ac4467829e24b4141c0030f9a0a3481f415997860cb40ac861304c70dd44f74163a052098c75141598a720cb40ac83751299056635581010b8e186c2f885f71342255408f85fd0bb6490c8618bc305060e44111878902c62a2c46e81f708ce0f9467b865b02b20c1413185fb22c92a2e2e388bf0db2203a0b1d24321861aac2e3861b0be217dc4d089550f1217f45e1828307222a2c0b18cf68f134c741678105004611ac3c44a8b83ee171c1968b4f08ce196c182807292ab25544ac49ff9dd2098c893425d84ba098475449f983462b645208a4b0ac628fa4f7c6ab125209244a6c9ff12a124a601882dd1251096e4f7894c8303449412d8ee882ef05dc0c08ebe929b2e744a68efc93df097412982611e2104e619d91008203040452f810102724d3c9b686ab065a27bc21988b71b7527be35585bd269e0cb4309853912b24d9c2c780a526da012465285c713f207742fa8aed060a14820d9d0291d4640b481881b3204924b652884ef82fe287209cc1010b7a0cb430988dd0d5604e416e84ee82730cb408086130a7216f446e86ab13de0d8c3b780a512b227e445b81388cb7171c2c38223125a2b64228c5c7117e1b7c88086d906762e9a0b0d26b072904e62c3876f0a7216f42e38223065a0dd431c863d0cb6114401184630e1e04e4545816110a60cec5cac6df0dae2e52545cf0d02f242a209cc5870b8e22fc545813893f316f466949ef8b7a0e145e18cf704fe334c19048dd8062007c01983590a710406196810113420d940a89423040750741ff832082a300c416e89ee8203171c30d8533029e10d4220832d04460404010801f00c205449b3934f243a50fc305816711ba18e20a8c6ab176250cc34782028203171c30d8533029e11041968101269e4db40a8823982ce27c20a8d367243a0cb4018943f06e618e47a3803882030cb4080815104071aac11c82dd040650ca11ccbb1197a03944fc4101865a171c30d8031176214cc306832d283a0dd4018876f0a66053c220843b0c42171c11181011d4606048074101844622fc0fa81e10472408480a810120252ec612491db18512eb60a08a589757063c64e4b6d9ad21b5c6b24b5998da1b5c63849f986c2254212bc45d13f2156434486910bba095c192417396b205f40b9909c96b33fd40bb90228b8b02942e2816696030294576c32d13e1) (ReplayFast.packedGroup 6 0x1e4c28088330e864a5c0d7818b0162156c6ba8443137e371c1388fa50c5a1b644e285af0c1e3702259d42b17c5128e25184a58a62361a251cc61005e0b648cb805f98aa365c2598cd700be0d0c251405f9b2e129486e84b319ae1b6c6cc805f0f9512ce6cb8bdb096612942b18d928aeb050439d45639692148616382311d86460227dc271115e4c1a277c2c7092912de7648a0503b912ce5a4802f065e335a252cd970dae366c00c860f09471b6c6cc449584263e22234c60f0031119e0f7888b0ec603aa044c01d0111116663293031a5d09861a28b5716662c6c6c7833104c110f69d98556886f096c4d843ff84c616c21eecbf9240e31e21dcc5210f910d8e79a8f390a8a3b721b0c3cd0179094612a82511e6610f48e3434f87e61d3ca008486848346d4120895e868f12542379248868323a491d433f839607347a943278dae2dea192cf530e6216046c042f79b721b5c4e242f18b3e0f942ab42cf85ee24cc25b42c98cb20772158c01f189d0abe1588730849b09344ce8730854308c40af8fe2850f408477c8171213509867e28e9508223f22121d0551d56103c8294239a0ba41220fbc4a50df5077e935814b08ee0c9a0c9cfcf02ea103c86441738d5e0d941cd888080c3048c092401580c2005208dc1930fb103768c584a3232100fe82c9053081a4152017c03f005e037430781730682090a06ec03f019e007491580dd01b2036c451802d023605cc169822104b505ce462833f11e1046e01f802b003a05cc0a580dd01b2033c06d88a3065a22a42c8809d0142156c19083650a62077c067801d2456036c01682d30442046a0efc0cf003a48ac46588db10fa234c32887fe82e70cb401f80dd01b2033c06d88a9019e007491580d90056052c0f589f0805f00bc01f89250676238a02bc0572269058e34381de82b305cc5d24139a3b6508c39841178ac6293206fc3dd1699032635785d30e2900fe01f832d018500fea1a832d007e030e4d0836511021abc0a893a5073500fe01f8575068e1b5c0b9403f8272037c196860f007e017e29886ab1116206c4d083651b56254201fc1390a62053c29a80df0c1e0cb401f805f0186045c2988535065a032429885350c1e0cb427d811b0d5625fc94385d9003e059c0ef40c380be04e4298814f0a6a037c307832d0186045e130877100a20d8c11c40c3807e04e4298853501be0cb406180c9a69e0dcc30789f512a24dcc06440c3807e037c02f81390a62053c29a860f065a13ec1c2836101864bc44089285022e08ac233860d19f5045e2db834f0179030e0a785a5086e4a143068117018601344bf87cd017a41fc0fb4117818203ac3e684b3142e082c0fb40c3822e4fbc17980c30dd1017e01f81390a6a037c3078531065a1aac0ed81e707220b3c2cf85a30702017c08d92830ee217542eb8159080a33dc1f283750d220b7407d89510aae257ca1180e90dde058c0f18a510e4e0bc41638647197d058e0a78c57149e0c941639051162e191208dc14f0c1a058a02fc5a30b3e0b3c1c881e70a62053c29a860f065a1aac02f92830ee217542eb8159080a33dc1f283750d220b7494280fb12a2155c4af80e9057a46d4377860d03ee000c62b8289162e2d1202fc2cf0722183c196837512a246d494284ef077100fe09c8531029e14d406f860f065a1aac02f811b09f60e1438783610b3216942e2857b01d6045c05d8a1b02b200fc306862882b31dc40bf411ba69e1aac1b983ff055e046c05280fa807f0cb409c80df00be11b4298814f0a6a183c2c984fb070a1c3c1b085990b4a437c2e28437250a11a4115860d059207dc150803f050e0562150d02d206240d4208891083ef202c326904682b3413c8258783082223f202fc6ab0b460dd40ac89290442017c990849082b3168c0f3860f0d560dd40ac895113de24a424891b5284603a41e984090ba6051415081f687730e440a7860f0d560cb41ba8951236a05643e68467204d05661dc931d0bb2007c67b81de81bf00bc2e480df0c26116206fc5c9005e116409c802f065a14c40ac860b0b56180c19d8cad18b631a406f8a688c1704e401785310446225c0a7802f065a056430186b10c1618a49a7804907fe046c32dc0a513e118a638781628c170e442cf85a312c2058a301cb970bf71b5c5cd45c98272186c017853508b117169f786288b572d9c19d8c788b1f437c4fd8405073e1552283ca871bcd11a62db8db484071b5c65841398406141c09c42038dba04e6101813904061b7c2348ba48aeb2ea419d8cc488b311645cc4507867e20fa25fd315070904e609c8b9288d3080c0b9430f8a020c3a22cc33b195d0c3e91c929c83f707ec4af42598d5600c44af8602849314042db893904b20c2423b420384920cb418789a106ca17dc101430f8492183c18743ff86e64d3c4a842638b7a10cc669424984c6092411186150bae175419685390d5609844228e9f116e1d8428e4261870a4d3c8d689508347068c12984be8303060412982611dd50f76129806e869f4dcc65e425d95a20d3c658416384ba058a124c32d07ba0d944d086ab12f6197c07d83ff00620924a0c43dd865a0f74187445192fe27c2204c3c507a611da1eec6150a720f74a3481d50bb10f762e983dc84c70cb413143dd8d561c52131cbc304c50d3e0a48e0e861f00bc73042578d62)) (q (ReplayFast.packedGroup 6 0x11b492686f10726454c81c812d03fa262a161c62b231a0b0c8be8111225e18ee31d817b20710b0e1ce84d5053e0a64033919322ea1f8c43592eb08da181c16188428c7701d4069863c8c57044c8c7849901a618ec3f087d30e1618ac8be8107022204347d6912f08e20e4c81c863da6920fd2315c113231e0a7414f9187232618ac1f685430a8a2724881463b89aa044c8c780ed09a211c42378fad2312041c8be829f0c790006089918f232213540008fad0206041c0828f1322fa18ec13c80672326463407c8347231118ee78980650226463c24c80ed0fbe182e433864507e9019e26a8113231e09e485991928003044c8c791910932135407680d70126000485580670386205c30540018226463c8c8849901da035c06a80cf000244bc08590bf1e2645f4032863b10ce19162ee91028c7b03e48c9463b89aa044c8c780ed0fbe134413c8475232618ae07c918888573c4c01d917d0226463c24c84d501aa11c43d788fd051210dc005c71722e900060498113231e464424c84d501aa18ac3dc800d00ca00040058f13021a45f4215918d08e21ebc226828d051218848a98fbb22e910ae032842b1e2518ae26a8113231e03b406b860b8fbe134423a860a8c0740e42e5918c89ab180c20580790c06035c8c984d50c171db48c444d58c164644089918f093603b42098f13021a040c085917d1f5a44bc33a84750baa165c26a460b8226463c24d8603081603b406b80d313aa0fcc8c4918d0802104c04c846f0066008c7898087021a040c0b3912f22fa3eb485585d5053e019c0da92d28c07102c089918f13e6462c206943b23110f6e1cb886b08ca0f6c8ba86210bae43ec8a945d58de24bcc8a945cb834a440c09490828b4f16848ba45138b8e0062089c10f1e26044c89784d981a61362284c3f502f63ca481c44d987ea05ec9a49038896744bc78983f502f64a9481c435d805e084492b432b858e085419a8231044f256c8fe41ab80663f5483a8462818b28ec0a08b0a80f705044e681e1044d01ce6b6807b1a1e32dc16b80c51ce250140d58e79065601cc259432b818a14bc30b41ab984201ec6878cb71ac206ac1958e508357308456b8cb700f6343c0d58de3016213646b041ab9ac20314738940500f6343c65b82d715ae14241ae8e51031e144c30181aa8a27050456b41ab85d61e2c3c9926d0e8615340d681ab0886028c2474509818a39c4a02807b1a1e32dc16b8e1100e60bac3c987f31cf61b5c73e81f924ea394211dc7f30a2503160628e5115ae01ec6878cb7184235840c78509047639e471c807b1a1e32dc198864484770314728807b1a1e32dc56b8c211ac2063c4d1823b0f4914269388de2818b03141aecd61196e308403d8d0f065738e456b8331139a1e2c3c987970fe615e41ef83551c2239f428081f91366378c0c59270818b32dc56b8c2100f6343c73c8d6104e20cac71c835d13c2254c19889cd08861e443c588330f2e1e843158579018a19041a994551cf90d76708807b1a1e32dc9ef8e388657308456b8de3016201ec6878cb705ae39ec36b8e7d0afa38e41989251232e062c3338e1084771e3c8c08b9e80f72b5c65b8141005e358403d8cb7184235b473d8ad71bc602c498387930dae1d0c73e81ad06ca1dcc0c78e5080f7358465b82d90c1639c42ea8ad7005e5014981878b0f4201ec134843321220d2c0c5818f06a6394422e89bf0ab21a243488509107501ee2ea8d61005e169c728823b06ba01ec22e818b0bba1a3c343863b25d20d4ca11832a8b4f358401793030f1649b42ea8ad7031e4ba42d3863d0886152c2af86bf110239f22d3c02f1ac24c0c3c8881f0c1639c42d385ca8c8b2b5c32283a9079e031c708464595ae02f4034820f1ca24c0c0c784f70f164244936862984d235e42a6460b8baa30845cf8ad71ac200bc50c8cb7042650ac3c587a10c1609a48da90912586062c0c78e5100d211744df84090ab21a2428483531075182e5cf802f184232dca15878b24da16dc260807b088639440c7854d0c0713dc71c45d5973e358473c8c21196e00bc2778e7a8b6300bc58e8331166911ce2d884728b9311fc272853107ad17162e28a610286314a2e2c9dd02822a222d8c33506622c32239c02f164a00bc19d8c3087170e2c23982b51cea02d217ec51b28950a0e17e828319f516ae01091d487d7150c2c3435787d616ac1ab9403177d16ae5cc8357183915ee3598d850249158e36d84a2894b00bc25293cf160d1296017833b06622c82251ca9518c212942518dcd0daa373c6eb84a3094a37342b189a5041e050417645638b62158c6dc857b06a612942518dcd0daa373c33d85ab13c234ac09d8cec8b57128c2f2861c8af7158c6dc84a50b5616dc2d883cf203e01a4107857b1b4916c625284a30b6237322d5c4a5094637342d585b190c6361a2d5cdc70ac636e425289e102762f8c695859184e2081e10393068af74be469545638946171c2f044b3a3520baa251c4a318c11296017833119c1128e69584b31b9e0b642b184a319c2017c198835524e61e644c984a48ac736c453684b39a5612cc2b18ce0896700643078dc116aa31843518231065e0b64259878b0f2e0bfc0af805e89670cc42594563952a00bc2b18d87028631844db805e8ac731842518db1005e2f8c54a81e1028251649838da50f22) (q (ReplayFast.packedGroup 6 0x1d848a940278226463c23a84d5012601943e8919300021a2c069868f014a42ac01d807f0e3e462c859918c801b034c06a80d7076a3eb4089918f08ea033c1db917d02163c4c00688430e121ee42cf8d9502b6150c013400d80021a2c34880d505120032013c3ed2319003609e9174801742ac4bf80011e2605c481c800982560bf2002c2a922050006000800d2316014c7d68009001646242208113231e11d4086917d09aa00148c986350fc21c2c2ea400580d6044c8c7849708ea009c8c380050841009e085912f021a45f404980fd0e121752002c0470226463c23a838909aa150c01391030aa246341f687d50f7a001428983bc804f044c8c78475021644bc26a80ed034a03c41c18119023a143481c804f0299002e4bf8008800b042c8978113231e125c26a80ed01a624ec9f785930a8613443f087370fa61c2c096849d072600148c690390aa2172c794910310da0652004c0531f5a044c8c7800d2316000426a80d701aa033c789812f225e0edc00480830016009c8c4400b841e033c06b80d5225e0edc8be8113231e00ec26a838900161c3438992cf0f7a1fa4312831d077a18d435085e9104a432a005c0cf01ae03541db917d10860a240054083a2fa454c04193270de1009e21a85d700323a2a004c0cf01ae000406a800d2316014c097912f076e3eb4089918f08da11c423a918d23120e5c00492eb084e020a004c00100a63eb4089918f08ea462406780d701aa04bc89783b722fa13543f180090996009a004c46d00a63eb4089918f000211c48c6887309aa035413c919311ea05b47fd86930d860022097c1db002104b607680d3072602d424e860280a7000408181050021009e21a84a2802344bc2848f12801b000406b84290bf2437a000c0d7000200348c5842900f2101c3af923c801b034c06a80d70226463c8c88597225e0ed47d6810b1e2600ec088917d09aa00348c6801108da132c23a80532312464c1cb829f004e261c2138436804f463c23a918922fa0a3414491531b9645d2008c00d231a034c06a80d70226463c2cb912f076a3eb4049810b1e260194088917d09321354008828d0512454c8ba85a11f76464c310829f0cea1f44778856b0ca61f9a008c0d301aa035c089918f0b2e44bc1da8fad02163c4c01d8065022245f424c84d501da210c3868713259e4bac3f486070106134c16292b70ad218941fd91890bb6175c21a861a801b044c8c78597225e04448be80d301aa035c1da8fad02163c4c24c84d5071e11c400688cf0e1a1c2496787b90dda1584225400d8226463c23884d501da0354146828922a645d47dd8621089a1f543dc92eb0fbe181c16384d280034644000918b00223eb4006912f02160444013842b2319009e0858f13007604448be80270226463c24c84d501da014c26888fd0fc210dc38588430512169a029c11122fa024c0358113231e126407680d701a611b423a816d231245d41cb829908ca188402992d926764cac48581bf215615c48814053872e43ec2139152801b009c049806b0226463c24c84d501da035c0dc812d001a4cac3ef812f25b21344789846d08e211d4086918d231245f4029843907b504b60138113231e126426a812f1e2604348be829922ea04b43f187e1259e1f4c3858347231a0e3c23886ed056a112c29291030a86068485543478226463c06a863302da1bc47dd915282db11b423a886b072e4622096c4d50226463c07684d108da11c4096918c825f01d40ed84d881ff0bf48c44027a326009c31d40678a86255a013c09300d6044c8c7849909aa03b414f82790fbe205c00988670386461c88190ab025e453a008c001231601ac8c884d50226463c083810522fa44bc008918d0132009c8c9829f0cea03fa013d18d071e0414897810722fa040c789806b0226463c8c884d50c82009c0339188804f1264020834708de23f43f187e1004e097c3de87d305320ef440c862e80cf4634082912f0372041c8be81031e26044c8c784d501ae0354033917505321bd42ed866d0cd2130421a801880cf01648c68105225e041c8be81031e26044c8c780670e5e020e789843707ce454a033c38f013201ac089918f0932135406b80d301aa1bfc3e080fd26b20fdc8c385db0a4a19b433490ab0d8a18c40524011820a44bc0dc810722fa01ac089918f0932135407680110dfe1c1c97587c10fd21efc04184d104f245d41c3846d10d6464a008c105225e06e4083917d00d6044c8c7849909aa03b403384d104f211b48c9812d22ea0a643df8011259e020a096c86b0eea17cc4814011820e45f403580ed01ae00441c4932b23124b6402c843507b5020e26a8113231e041c8be82792326126407684d108da23d4082912f0372040c78980d701a60fdc42385250bb642ac3ba866d22ea1af4327880d0aee150c1d184630d2600cc357816c80cf0414081806b0226463c24c80ed0fbe182c083917d053e0a648c991750c66275c083917d053245d414f919302063c4c0898083231d0006089918f23220004315918d073a04b47d68103020e3c4c8be829f0532019c8c991750fc621ac9758083890616848c48437010504b68c880010c56463409687130fd2019c31dd17d02220434161d12f0c763c4a096d191000218ac8c6839d019e0b0c789810d021645f4897829f0532464c8ba886b0c66) (ReplayFast.packedGroup 6 0x212c3fb8fb70a52157c4408cc280bb24c402a8cad04221b7465385bd06b2091429786b10d660b247ba4055991e0f3c02a8069193613dc05e8a6f122613e435a88591002016e43b8c4b0886339a02ac05509f2013a02ac91309f21f1c64d89e102760f3c537898d226a028c3c281ac809f1b54661804f195a0244029c81b2669013e36a8cc3177a0f3c03490751896254c293941104e2110c36e8859194e1e8c417857d0c5a03442d78cb4808f13cc3f688010a1e151c1d48443090d01162da8d9f069a2884219813d0e2e0a9c3af404182922b0a01ccbf71c362d940228343008234dc0178e05058e31dc16c92a104261e44704881f0ed205944d0836514be099c13282950cbe2a847008075045a028c07d922d007250742ee8cf702a631f2022cceb0082381463b8e0916ca0cbc8c082130a421e4470081650b7a0eec9ae4043866a0002020ce1b1c063814020802f1a6e31dc2778b64808333ac63b8e031c0a2d9419791810a421e44700881f217a183c6ff403ba1ce4a4c21e4027883e5002009c7811295004616c8f9a801b150c235400b84322bc2002c4bb01d50006005918f0876001489780010016463c2d1885503d5002e006800b000a44bc0f392b51e264bfc98e9039003e05c40b390aa801b002c95a8005225e00040f581c92156002c789817125fe40e2005c00b000a0e04897400b8002002c8c4842f1e2645f47d684bd001a19d48c980f9231627cc21a8011215605c481c841b060a11b42eb8082802310d4002912f000207240f5801120721714298816b19ee187c30e8031005616ea008c12705f900360059189086a00040059189085e3c4c006808109450036002912f00024b748c88499001646242178f1300ca45f47d680f5012612f400689f301f2464c14f80110b26004c07984cf22a611b449f4013837e070c88185dd215500460f581b11121003601d80f5142a28e438287070f0e1fa426980b105a1002e000800b0816104c0468f1280173eb423a83a9097a0014897800b002200341bd8026801b0014897837b230e0034789806508ea03d4049800100821f843ef87d305a60a5c15682b3102e004c8ba9193038206f48c886232156440c1c6918c808349242c98bb2804f461c04e809f0142440c8ba848b0692258a008c00b1e263eb48be80270f7a002c789917d1f5a0044013c4750e1a1f543f188430de218d41449153232645d40fe85a105720a048c68621234500468be8f1308ea011c0498005225e4b3c9758607086e097c008903900b6009c020918b28ce0194855842900861f4403c91928087057402f4041a072018c286814c804f40e403280330232049c09490ab220606ec3e8919307d2462c1c4849707f218941de86a10aba116c2f44011800a44bc0b890ab0022462c214802719ee00cc099923d080900461c483bd0b8e23fc67b400d893612648c985ad232100160028f1300171104000808c800b076c03a817b07ea40e4093801123220014005877b02ce177412b80e722064ddc4fd8407231246342118545093e463a005c07503b600448c8817b20720fd409380f72316002c881814f0a1a146c333918904de01041c4814b24d601547d681a507160e0c23a918d08da0afc8c7400b80ea076c0bd903907ea049c4c7400580ea076c008919102f640e41fa812701ee1a44345868f000a3eb401d804305de0c5c16e918705fa46240278045231603740068645232206e407b81a50015003607280a48017461c8c88065001a09fc8ba82a30015011609381670bba036488181a5071646341ce89fb07e6173426f9153033201148ba404f824e0bf48c48075081609bc209918f24d64b52021c07503b605ec81c928d07e9003607f91870126019400082cd259e1f1414e82d322f9001603a81db02f6001481c400b869202542b68349012a065c18392af0ae5001602a924b07e9000606780d300021a2c029912f000a3eb40818f1302f612cc81c805503bd0016005919100a644bc089918f0b2e126426a80ed008613443f2874d136a003481c8053225e013c06981a50009010e089918f08ea01748c4400d8226463c005919100a644bc2cb849909aa03b402181a9001a462402e93e3016901760278113231e035c236847112ae4632029c0532072042c789800102e2009c8554053809e002c8c88001054a440c0df805300ba07fc110405d81a6035406b83b51f5a024c0858f13007604448be8113231e002c8c8849909aa03b421b91530c0e03bc1468701053e0a64385919322ea233c05b816d2319014e088917d01a6035406b83b51f5a042c78984d50226463c02d805d086e454c8c48607051a4c9c194404f8016000434885570002034c8174027826233da006c47527c63b02005c027001a44bc00080d302063eb400581a5205e440a005c00b2312044c8c781031f5a11d4086917d00020034897805309aa3b0438487130e6a1fa431a9193009e19bc34b842121560484881404f821a00341c2400b801a013c789810d00020e14337800a80a706dc0da91870cde42aa027c075004f0b0c006c0010d1e1a2c069810b1e2600348c480a5215605c42cf90390a3610d429c400d801a440c06980d501ae0ed47d68113231e11d4049810b1e26019406783b722fa0004347868b09aa02948558171037640e43e89193046a461c14e8027051a))))) (q (q (q (ReplayFast.packedGroup 6 0x26844768d2514aa3ed2095cb11194e149c99a8ca91772190c65180ad8c1e328434d80b6814f111c0c794591ffe4c1c0db87910f161e4c419926d0f421d0c907854b201206b433f84fd09fe09cc13a80ad014e189c25392a8824f16dc01183d512e202f438b863701d2118a090cba10dbe342c99b8e6f065e14840398ba1266e23ec16c93e902420d4c1b28d0b024e1e649398e30824f4cdc47d82d90f1a1e8c8d8943d0696397c2df82691b3d048699b93e91cd62e8447d86ad0d9a19642df84ef172504768c08ba481e71b7c05b40e58db6011a060c2c704261ecc95040b79ae2356405b80c11ae2356462480b70a662cec3098039042e424c0be8d40818318546a940438462010a05bcc49016e039406080391a46355c59d8bd1058e020413387650f1a4e5462440e598922cec1098bd081c71aec82c40c181c603940798d490c1e312405b8d23167602046a080e51aaa03041f78343023a3ccc55690df1ab615bc79c411d92fe014471740f3989202dc6918b3b01023504286854301e635542c780c107de0d0c799897f0b9e2792079c60f01cb31246a98d231aae02dc5e8821906ee1d9459d808127c9038e0718d5681831aec06040e38db63562060c0e3016e3504665815f282e1a942998d2314fa27340a0827d0f161e4c06081db0f2e1be4946851b24d60bfc0c28fcf032608b420992d505f1038ea0b80b7199635041a992730f321e344e68a7c8183332c6a0815f1fd24a4c8738f5320b6199c6ad856f1a9102de01783311995022e35d89f0810f357c55b403ba3f215f4043803b03ce19ac03f81e9092603ac7a986cf0da2197c34489b307e20f9400f80330116119405b80c1137a1862060c53d13c2185a05bc5a30077021c2be944f0076461407184c90da21a241b488930aaa066c0aa88ab09c600c4079876f028a06ac29e403ba89e0304271857d115602dc440803b0a7a26143628345070900ee2be8881289e030401d810f0a623d4c0a7837113e103062be808711263d4c05b80e5070902de42e944e810f15f40738087289e12a424940878632039c06b80e90afa220422a8493018212a425a84b126860d44368868905e20de41bd8031003e0f8c08e80870ee2269405b411d8a5e11043b889a5023310dc6c7806a8227259c66040ff81fe14cc2978ba1266e1b7c5d282131cde05647208ae1038a078417182ed1a2e1e4c4408743102a157c0d7859b014602c425e83bf1bcd03fe299852f023239245c985330a5e4cdc07f8d0b05ae0cc471886a502be39bc08e87910f16207c3cb811305fe19fc11889cb1cbe1844039411da66e0cc408e40ff8a5e14cc0178b9301fe1e4408ec11d1ab103fe299852f17262b240b2802f1cd64cdc5d08213058e356424a88b10b7e03fc32b41198a5e14cc737810d1c6213dc08c8d0b005e22045c9855f1ab204743c5926d0a92063c564411da66e0b649508ba0823314cc297810d1c6213dc99b8e6f06620b5c089878b139a2b22089c6a502be1e5c3fb86f305fe49cc295852d06a6157c2ef82cb00e5043636f8e410ac213dc99b810d1a2e00bc6b28ae1038a20b2086c2e315c1040e71a8a1316f103fe2978533079208044d440fda03e049207cc17302a2508a07ac6a70a7903ce3d8827a81e31a24348850502fd03be75b85251d390396440834481bb16e42ec40d1a5064cb443740bb8bae162a05bc43704c1027e1898b0315d20864595409190262e6c60f82131961020e05888b1035a1d0c3be407f83d2079c6bf81ef01d501d60178c3f067616c2035c71b130101a60178339287200bc19c8b1b06622cca032c143028230ba031c02f11762c8202ac6d7191d014e6188c3f0ade30ca027c8030f4a35ea023c0471efe018c02780458cb235fc05986ad0089013e031804706da312c0298c9b14de063c27c804700c616dc7bf804f18fe18dc2218f9500aa200a031c4f90a4e312c0298c9b00c630ec537818f00aa1e944d18bbc80ab216c02a40639efe312c0278c7f00a6326c27a88810abe015442c88010a92063c537405d8e520492029c04700a604945de8c6d009e29bc8bf8cce80a74cd402986b303f23dd2029cc4b00a630ec16d869d1e7e312c293804f18fe24c45de82710dba329c2be88ab0ce232d444785af191e124c2798443210d014e027802f00a62b8a023ccad00b6323c0278c7f1a2621643f6913f18da084435993351eea41e4440881b0946157c64d84dd008d0156a088f3e809f4cd479f805d005e015464d8501009e1b8c4d987730d5e50440c583531272312c42c82d5261101760278055193630ec4c486d519861b8c2be852f191e318427c86b510be215c41587970fee01741a992730e8e0b541f789390d5a32d202ec6d10596190465a813f1631015635980551ee9016e017821080ab013c4d28a6f191e13dc5178cad00aa200c42d84f928210156636805b0a4e1e14907404f80aa32b4108804f0a4e1b5466189a1177a312c320827105ea2062027c04f131a0172027c6dd194e24c402a8cad0422244c647802f009e326c1e8852f00c61ad465a88591002019405d84671e7d0196498848f0922110c270920908ce15bc661406380aa32b42d48211005e013c64d8c8f09ee244c031405d80aa32b4108802f009e326c36e8ca7191e13dc489805d196a16a4297806398c20fbc35a885910ae) (ReplayFast.packedGroup 6 0x2c4c03287f90a56157c03a87f1103e22542938a23132901d6031833100a601a400b8531161614d40548071162a183c1368b1280cb018c198805300d2005c2988b0b00ca2c32038c063066201a400b8053161a14c458584f30a6a02a4352815f07de14b43fc80658fda0f7c51a4063805e014c0648b2900a601940318069005e14c459186b708162cb4592860f09e603245959203165e12dc36b86591669018e034806500a600bc03186131659019603480650a62027a032c0710bb60194029802f00ea018c58f8bef16462c941be822707de0f7c279820f0fe21fac3e787f701c214b42d785a902f22cbc595872b0829027e029802f191901d60a7806900a600bc0a98535165101c6029802f146d0196029802f1605014e017833b066a014c22092b51e5e4a1c028808d0b9e008400f80d501a6091c0cd81a314b9014e196809f00a627c419a833b00d200bc4728c3b0dae01d2029c335005e0cec034805300c614d40cb8c3a80a7027c19a833b00d200bc0408053248601c2029c40b14ba14c42cf875d186230bc0328eb707be03bc3f88eb10f9e01e420a91850766014c61b860f0b1d01c6017875d0676005c2058335005e0cb486180711875027e034802f0b56053c28d809f0a6214cc5e1924302962104123816104b6329406f409f805e4a3429985cf0b5614c44208101013e0984054409f805e0cec19a801714ba027c0f0860f04960602130c02f251a14cc2e7853108e6146c646815f0662005c51a8b0503c216544a28b0f07e6254a0dfc1bf002d097e4dd8286819b03340c8425797563132129c2110ff90946172813e842b225c5288215018907365d68bbe800b07340024245885a00a20ddc8bd0ace06ea120c8bf03c207d211dcc5d1b064f7c66f42358c2a1c3a119c2d70d4a1092116c2e327be00e2113c6a10d4a2cb2112c6df16f9086e5058a3280cb019453b814714b9070610b81c082db05b458e420584620cbc0004091917e1b640484201858e22c20ffce3b0dae38da0feccb90dae32d20fdc7191be5015602a8c9283f31b6400b416182c210020efc58b0031070e359941110b21e3417686db027d07061098c02837f4c1c05b41bd931a34420ddc561158106de1818344836b1604690945a83630acc15741ab96e62c9446b823283531cb40c241a5866a08c435d8000834342547798171203506660408b7c832f1b7c00b41958292064e10b82ed044a08ec3c9417f8dbe00e2062c0c50286051c51a417d912e0ec41d98a9b0282319a0b6c6d70191056e36f80c982fa0324523815302762c6405d8b91005e0d0c59f93070f261be43a18815029e07840958575031214cc28d818b170a128c4a9866707e6157c504859a82a7056c58c80bb172205b45ae8153174a14cc5bb84a309ca131452382e302822cc4017834320b105b605d816d02fa056c0bf834304460f3c30780f181e214720bfc15b02fa00bc58c8123172e0d0c17a902b0282291a0becb3116ee2c6405d8b9105c6291a0b6c9151749056e5b48a47167e2ddc58c8149216e26dc3fa802f0f2a27345984153817624520a6c32f0a4104c60738130829700bc45d413f808e3302099c687128d04c60748998825b052427a818f105a250c7ff40bb81760322095c141252d03265238ba5122613e458c814119da2cfa05dc0bb166200bc2988b69167e2c644dc8b768177291c58c8b77139a1e4c3f983df0a622da2054cb3d015228e4427803b169612942988b4702862c1c38e8b36815b1b5c251406fa82a342a00bc0c9015a005c03785b70d0e1a3458888c70176186a064c0ad002e01bc2e1868f194e4cd465486d7195604e41b291c880df2c44056801700de316405d91b50192267431c40c9817608b465380ad19462ee41639335195200bc30a8ca1117e089a05dd335195202ec0568ca3019230d401786150002110421488bf044610dc49581730435032605d80ad0086328a05dcca7015a328c99a8ca917720d0c61a832b0c2a3282037d33519521aec00b806f025622fc05e80ad266a32a449180bb17d646d44af82410d56130410288810192153c47440bb817600040178335186902ee00b806f025622fc056840b017a338c651825304a20fbc643406f881602b4651801704464a0c4b681fb025a32941d5813100de08c461a802f017504c6205812d07563294056801704464a0c4b68ca3266a32a41a18c35046201be2eb806e825b102c5dc8ca7058e02b46519335195204b41a18c3500a208c40408f10825b102c056801704464a0c4b68bb9194e0b1c651812d186a08c419a917c825b00bc2eb92f30cc904ae2058ca7015a2ee41638017266a32a4098812d0c3604ac5f54131881602b400b8ca5026604c4017861b017a338c7f7812e8263102c65280ad002e260c0988fef017a186a099c40b015a328c99a8ca9068630d44c18feb0462020477e4131881602b465180170c361764671812f005e31ac61a823122aa104477e412f97ba3c0a096cbb9194e0b1c0568ca3266a32a48a88231186a04ae017834322bd02b699a8ca9002e44043078ca716222ee41638223117e19643988a5f186a0cd41b988e6802f005c99a8ca91772329c58880ad0a4d005e99a8ca902562ee46538b11058e149c65185af016e09c41558017106220dc10788290efe3b141488c350146440401786ab0686)) (q (ReplayFast.packedGroup 6 0x45e0dd88bd022e2ae2143c6a109ad0a0e4dc8038846330f41188b1a84ff13dc0d441f383e61d6213ec6b7061e14e20ffc27d04fe07fa13ec27d00e509fe0298c8b04fe38ac01d85311c4237b40a3871d1a8509fe36f8e3684fb1b6c71b4205849a1aec1024279850609d65738ae914662bcc1718af684e7140c1d3418791f2061a119c23301ca080442c878d005e09d4092820f04e509d6072823304ea09e436d8b6904262fea13cc5b504ea083c2ec83d3075218442bd80e5040221643f6802f10c616d4287925b09e2227c3c0427584660394017820110b21e34139d30305da1b6c373423381ca16d407e820110b21e34107802f05da4c0c36d814115010896028943b0bb1080636d802f12261ad2053c14d16d501c603880a6800f01c4003407d89761b2403e41b3816e1b7447d41a98f4249b40c7862920110696109820082031aec2c540df81be096c0808c970c1e2c3c64c80f9186609340d241018a62037c0808df5028e037c70f825b00a603cc2058b7f04e6020467f82d702be06a2080c25b00a603cc205860f155a040407c840b19d22c9c6808cf3028e02041f786bb20aa173c799410181e6102c12d8aad00a61a9c1778aa5049a06cc35d810083670b5c352815f0366051c27989930e5a1fe40c2852d01020fbc5c041b396c637dc11883ef215906360d98225031906a64c981a8844b340c64d85311c464f7c6fc418d9c8e2e146a68c9b031a03ca0d9c0df1c9a096c30780f881bf08942e3823304f2037c13c81b301e60ecc2e888230ed609d45db82c700a64f7213ccb63161e09d607981b300a60ba2119c22501e6326c6fc8c0d07663dcc41087f309d22af2112c233044a14c40cb422584ea08cc298822484eb14c411982170b8e09d4079808100a609e435d822322da4bc4781427981e6133467e82d70182302a13ac0f304b6171c20582738d4e0d0c44083651342186c2fb839a84c3297c30d423381e6326c2988e47170a35340c6c739157903ce12d826101e639542518c9b0c2614cc71181511bf2014c4dc899f0a3e08ca079cc9b01e63534711818d157903ce01783331a05017602e80f3024a1a3c34385b9057643d44bc426184b6098402184e70db6303c5c380ef1a9e50ac3c987f30dbe3924712899f0a5e37ea130c0430db63272021c04304c209be29a819684c30984021853500a61b7c01c8e1d137202da119ccc9167208cc6a5415186ca0d0c309815084db4f7c67e426599d22a7c1168dea82a31a9c367815102720e6a021c0190c1e010c07cc36513420d0c07c40438d76336405480190c1e3684126804284c314cc29883a484b7327c1308d072722396412d8da90a664f847134261993e4e4472c825b1b5200bc2998d511bfa26e4713425b9712014c64f80811cae354416c80c11821092e7da82fb0516457a113ce5315ba358ca2f8e3e83db35ac30c41a394f6292452c814d15c1060672a8d05170e05346074179916a09420adcc4500dd054e021815f163609f4524414b8dba28aa095ccf9192208145bc41019c4233cc5b78205190903ce81e812481df2e1c0178d05065e3272070c02f19a231341978b4081bf31d46fa8d3501be00bc1978ce881bf0b6410b86db1bf6037c6be808101822fd206fc613146237da04fce770076397a04ccc6f14e202c45df40978db604fc48983c0812b00ec4ed4071812e026403886d5012a50445164099805e01c404c83370666230a04cc8c900e200bc19e890e812f21643d1809500e21acc4bb89e9027d025636d80708127084c381407b8fde0f7a03ac1ed007101c603880750a6201ec48b805311320504077896480f701ec442807b00a6051c077888c80f701ec39f878f0fde024c0a485110d06014c173409387be247203dc0950126037a03ac8b900ea287c513890900f6271c49a80950126025c826874102ca20cc4e1829080f722e44848075143e01ec50680950132024c04b893512fa3b643d381650fb620cc0708293141e18b203dc075143e24247d588370efe23bc0498097144901d649a88b912120254049809712fa27a43d387a902ca1f6c3a189d1209a28344e380e113ee02f2038c07500e2027c4d38099012a03cc2a5855f241627ac04989e3110201ec44e40f3812a20243a287ab025627a444640ef9fa227a204fc91f012a25ac4f487a90e8604ac450407580e2025404c89e713a613dc00b854d101202dc3d589e880e301d4038407b80f62522038c09f01e601c40778017140e253c47989e906aa1e944e9879b00a649ca038c02f012a025c0778017212201c448040ef8dbe027e51686d913f901d604a809300ea027c49a897d13d21e9c3d481650fb61d0c45c904d035a271c09d9075121203861d480990126025c4e88a0d08f60f3c4d6409f813e269a06fc1430359027e06f80e101de027c080814f00a6025c49e8721068605cc21990408203140449e89a1068605cc3ee93a4813f037c0708095013d03be070809300f5038644689e905b21e943c7887b25424604017888881bf21fc04a88f7013f25cc09540759202005c4538093012e01c4029814127a901c610988de80b71b74108805b002e08641bb8859005e1ad433e867926f5019682490bb02e23c8a031c01d0e49014e029815b00c60cc40348053002e2c340af86a50a6a14c40548b0b09e601c458a860f0192) (q (ReplayFast.packedGroup 6 0x2cbc67a821707f9013e7a480388023197422b4005800a0044030805d00761a9c13592010d4e1ab4039804f195e16a464886af187a1a545388c4d05b635ba027c03b0d4e327464886af187a29c4626825705b601ec027400580361a9c356861d002201946db805d00d60044032803b000a051452192830265001636180051a3d01ae032801100ba1a1c07a83cb207a069c990932f1a3e1b0c31c406580ca1a9c03086af00d501b63fb879705ae3e4c0af82ff0bbe14b2035c05313724f7c66840658d4e017401d92010d5a01cc357810319f10046353801b1b1a1a9c3568073002239fc2d786a700ba00ec09f86ad00e648043578d17237e1e2c08e8c2680231a9c008806500d62efc02e86a70076480435680730d5e2f242d7869505ae212c42488271066122422182bb180e01b45f2406b8d4e3092032c6a700ca38fc02e80610d5e33349ef852680cb1a9c02e803b24021ab403986af0d2a019461e8c9d18de0c0458d40658b5e00ec03282d710962124413883327962a4c2444065807634140358ce48023017435386ad00e61abc0088c3d0226149c2d7803b14e2095c4cb8c4c8023017401d86a70d5a01cc3578065199a341432186a70d5a01cc2d786af14f60044668406b8c8616bc7ef883110720b64668406585ae017401d86a724021ab4039869500ca38fc2d7884910660aac6a34065a7be018635386af0d5a006c0398c8119e2385c0538bfc80bb006c353805d027e065c02ec6a70d5a01cc357805d00c2342c5c9814d1835018636f805d8d4e385c35381591c8226e46b2402d9b46093a00ec02d003a167c353800500ba0dd43a8405d867e03540f5401d803a00b61ba8f52803b35fc353801d00ae091c01683ad00ba1b3430783790c2617f41c8846917a6014c2c5405d803a0c2c02bc5f71341007600e834306ca0c84a0e9338803b167c1ba80530e624c9427586bb067e0074331810b0d4e0014309860f0bea00642c58dbf00ad0076353802d003a00ac7c6930d05c2184c30793ab0bea0e440ef40578b3e365429c89df06b63f541f24005800a1ab432c83750d99002607f853a800f3ed412588831f7d001600380050c31001e002800702a20982003c6bb067e002403b8d81021603b432f864b0d4e15044ce865d076a001430d8865086a2a942058533000e088c21b4007829e0314029819100ca3fa4755905520a6000424b829b007a0e24003815d0355011e0a780c9018a014c11c400580ae0014004c3750e610016023800500ae0cfc7a586a70a82197c32e83b50b6e08941ba837f0a72029407c886917d609f428089390bb210dc09e800904f1015e30e80058036001406a810b0222041402b89a1028a2fac30a83450e2e0d8408c40578c2a014c002810501a6011c7a5801b00ae1b0c02e8589049201ac4f68099010e26e447d405d808e006c0298beb068a00040398231034601bc5f5812b05c6056a02bc01b00e6014c4408beb068a04ac000806f0462068c1718d1702422cca002c0471e96006c02b865d0cbe367435c87bb000a0cfc03488810d9e01cc5f583450d12000403782310aae04340c04057808e015c25088930da216140f54057942e051430081cf06ea1b42023cf4b03b6006c35e803b03d20dac5f58047081618540798073068a01a4095800102a608c453d814128b23342023c1e91e960dac1ba83250511006e0dd801b012e034402b806100ba07b41458969282221643c686db008e02ec45a92a11611017600d85b50376025c068805700c21acc145805d0c39018607e8061079e06f202bc0d10036025c3b88057268e278202bd28301a2006c04b814b03760d0411083d300ad034600d80970d660114068802f0402268442c865f1a7e1e3410787712342094443040d180360344022836c812f006c04b812501a3083c4b48252812f006c092820f0d6600bc04b801b04660d944768125029606ec06d8751024e034206dc9a111020d9406d82bd25061dc441d8691246a11da0a5c01b02960494107868904d6175c28e813b12d2070a135c01b02961acc0348125041e1acc04bc95d012d052e00d814b0d5a1a1c359826b0eae1acc2ec9321034e1872135c6af0296006c03b86ad0d0e1acc13582970bb218740d38345097d05e635a88590f1a1b6c3598178852f1ab400d83cb0d8109ae1b383690d8e26aa0a5c01b0d5a052c0dd836d2506317c4b887710d121acc29d853f246a445a0a5c6af1a8a06ec35686af0d2a1ad442b86b30dba1b6c99a85bf1a12052c3428f971c8d04ce09986d080b722fc00b9303016d006e4c8940900360d94108805b0a5e0d7414c405b852e006e165801b0b021b7436d87fd00b63062128c2d50db6094200dd40906ba006c1358fdd015509ae35686cd0596198c1ae940903763654297941110b21b6c023826b03c60bd47de42998db609ae566804710c6382a129c6b32822216436d878d02f106fe0f78d7f0d5a13842cc85810e9506ee0df803b04a606fc1ae801b00761acc10088590f1a09ac0dd89a884d700ec1358200837704ec0dd429786ca094a0bcc179008d0a2e4b4941104d72164135887085132fac30e86ad059109ae3f686b30d0a386c4cd933483db1acc11981ec837f06fc359803b0a7506fe01d826b024a048c09d8053037e5042135d2390bae09ac83a41bf90b21e340ddc6dd037d) (ReplayFast.packedGroup 6 0x155c02f40978a02017a04ac0090c3901ae004861e8037006c3598095001201ac04b401b8036039440240fda0ea017a072c01b01ca1e7a07dc55500bd0396108802f040221641bb80e481f3199c02f40f38a2e1e041a240eb803a3a2a06fd01f02461aec0ea40db875e006204fc09f06bd03460048616813f2b3c71a86bd22ba027c02f84f71aba063c65782d900d205047ff882d05ce0d4c2af878b0d9e0b2c440869500e601b468640c5828646541ef40ab81fe14fa045ce1700363862044c05306190206040801880c3039c32d4047a3da47a42a2910e807f14d400c80c5015600fc06f853101e614d48ec90f90b0215fc8fd808b007f03cc2bf85810a6a022401f81b1224500fe29a804d0156011c06280190a621aec979824501a2014c04692870b9e001c06a8021007e0a0405e821500c1034635d85350156031400c853100a6173c528803e8117167c04540ab81e614d4298804724b24ce42cf897f01a1011e062804701aa036c05f848d01b6011c06a80c5015603cc01d81d306ce0c9206dc0c50a6a0064243849107e6013406f4047818a02ac07985810afe03ac06d86bb01e615fc0628535003214c411186eb01f2437c3b683f300f2122c083804681f3088c029814f025e085483b40db81f203cc298859f0a6a174c06d822501a103e607980c50a6a0064248860f256a437c06f40f580fe186a079c6a70d9e031429140ef886622dc5e540c58a62053c2ce91850a6214d435d807901de006402992f110ba199412181e3018a0b1c52840ef8d4e16742d186bb230a12bc36785310a6a4a0407780f307b2138444940f380a61aec2ce86a70d9e168c298801f0f5a003a077d2810d4e2e0c1cc40ed95f2190c57d40df80a6040206dc6a711ca222c05240d180a61aec00740478d7617f421b8046818300ec02f40098a6614bc737801b001102ee6488141156d02b69a481670a0a147204bc09712d2006c107865502f102a62c684ab254d029e5f38c38812f502409289690d66006c04a81230a6e04ec34c86b510b21e3436a86db1eea41ec68c409580362aa2043d235276d01ee38b8be880ef0f1c1ea847680df131c00c40658766006202fc06500be01ba032c077012a053c03d8065068600bc02b825b0b0e021c2e0905a812b01dc03280570b0e14cc00c8343005e025408b8abb157a28fc266808123ee182479c409580ca015c299801900f601dc72586df1a9a1ce40644057868605cc02b80f880f7221c03bc0650a6a00642988343005e01dc0a7808103b201ea043c141028e2a7a03dceab048a25fc978803e80ef2dbc5878b6313722ce2037ce55181e327436b80f31a9e0b640328c9d005e021c5c3406580de01dc03d8065012a393c6828c9d181e01a416b841d23624f44039878b1ca61ab43d086590d9a0d4c6a7822f1d750256032807b193a341416b806f181e03bc5c3818100e6184400c80878102030203dc6db00df019472a805f8036017a032c065003201bc298807b14ca30cc63a8c8503b20f7c0af80530fea2c3c3998a9080f701ec711808700f64f7c681408780de14c40328019153e33a40ec805302be27343c9809516c501ee03786d701bd01de36b825a80df019400c807b00ee021c03740958df22a42043c6df031901ee0328019190a33cc70e8aaf139a07840a080530f261be492f8b6e80ef1b64032801900df005c55d8cfd0282014c4e6815f0f261be40cc818480cb14cc29a806504ca102c079806f00ed0196205806501e501de36c8e1c80df1b6413640658a6a07e202fc6d504b5016e61180028087257438d402d8dca2b6a00cc0ad008600b400c806500be01ea00cc0650c1e006402d80950085017e021802f00b6164c016805f010e37140a3803b1b421c74693405f8086019402f8531015200bc307801905ee1a7c10b8147047e1a041be8a9880b701940168c5d015a183c508404382d2128c01680430dbe36b2021c46900c900b603285db09461b7c0168b53002e02a4021820519b5010e032805b094600b45a980a90dbe005c25285db068626844408365016e2f7c2778daf0b6e197c12c933901f500b603284a30dae12942ed853100be00b407c8d2f18ca26e46c5402d80ca017c29884a30dae01dc032805f0a62129425185db0d4e00ec552802d008617140a780a9054230b466a8a75025a331a02dc2f700ca01bc36c805b175e005c298805f18a602a48fe88210fe60f7c530405b85ee01bc36c84a501520ee48a588230f2a0bb4981814700ca016c2988d1c80df12940548a1105ee00648a588230f2a01ba04ac0650a62017c6c58d2f00a626e2043c0651b5a14c46c1407b8a6208ec02f40779b164fc4428406f95be1162035c2330c3901962b184a518c62a5c0358d8913b601940028da7025a34b2035c5e100ca01ac2db8d2d18c62a5c2528da700de407c10793030f1606a427b805e80df34b45f28a9718c612942518d77015250ac32481a480d7318c6968be5094a128c6e484ef109d019604a875480c3053c8b3817d2055017611183dd00a6006c706814f112e1aec815404f80a6013c2e3805d003201841d9852700ca2914553819280cb149c0ca80c880c30ecc29386df158a06545c7405d80ba013c00d80530a4e074471f90b907f90176027852700a64c4c0a8805d00c225bc559406185ae08b443c8b7480bb)))) (q (q (ReplayFast.packedGroup 6 0x164829416f84a24e4c0724129849e121a092c129033e346c0aa411380a60bb203bc07703e1040e1918209050903468f58f3704ca47c2059c2d905ca42443c8818b031e059404b829304a202c4127819880ff01fc06089a10056073c09184f70d4a02cc0398449007606140c780b103521cf40d640b380564ec40228353007605642c8407f88da0b644d0802b0182027c30c82190d5a4ec40f782eb06a61e443c588330f424aac1a5803b04d209ac9cd40118b8e04fc0858f7500fe004401d869b02050046004823d002210041ff80d080ff05cc2e381df04420014060802b0c3206fc6bf807f036a26ac0dd855f24ea1fac936817124c500c611080310abe02cc00286cf06a605e2059c0310abe042c0dd811301660252089c009027e00ec09280730d42095c08982ab0b5e179a092c0090a6e040c10782c702dd00c60858221027e00c4039861103de049429b810301ba083c163840107fe00ec0b7c28f0ef202043b3823a824b088401880730d5a03040b981f902de110c22782051a4a16d435680c103be06fc01581b5020e308c0ce818f1ff900c60858221018204fc09281f9006200ec1558835100e15240b8c18f020d00c6060817303f2001411e85b702de110c5f0890d0062094a0b7c0c10a8e200c3f7802b0a2104962ed80948243025c2ff86b10b7a0c24486824906b1045e35787fa822306c40cc8111035608fc09940f5824205a2079c0a104a1037694180dc81870a0c8fa402d805a2b4a05dc1bd0dbe073a047cf7506aa1b5c16d8c2b181205647cc91808107023c0d58103021604fc1638082811f0bb43c9808f14fd02e60c2812b1182073a04dc181025e2304086408f985602c410840599d56099482a402b8056010c01f860c809b45a4781826122d900ae015804d00b2169405c84e109b6026c0478893074102e602680590b4a14bc29881c51bca0494047c04d00b2169409d852f005622040b5860913e10166298813b0a5e00ac0e281e7011e02b42d180b900b201bc7978190817304ec047851d0d1a168c05c901f2642512205cc531011e07142d18a67024a14bc07a408f83ce07a4298804d027614bc01581c5011e02e4440816b0b46145c0c8806f00b240ec30f40b983d20134297808f03ce14c409d802b038a045c28b85a3017602e407c80fb0bba064403780592076120c127809f0aca00ea02cc059035502ee2988069139e3ce48fb816b02ce098416f91f3247a187202cc141032501362988059005614bc298813b01760714949859f13e250ec0288feb28d2013205dc0c300570dfc01540b9817615bc08b402b805614c41a28881013714c402cc125038900ae298852f00b24ce494981d7006200ac056861f0b76187202cc13b0b3a14bc02c851d0d121a44167809b04be02e40d0825b04ce3bd205cc17b02de3b2c1338ecc813714bc09d80590a620144a34861e80b314bca1d813b0a5e2b2c2ce825f0a6204ec29781c5017601bc02c809b02e23bd412b80730c3e145c2da903b07aa07b4079409b9d7a098484b40598a6204ec05d852f02f605bc05c8ecd1d12095c04d805900e607342da80f2839b14c49ff40f3a88a03ca026c531013e073409d80bb00d20e141a9812501820da41b2819d02d614bc4f8804d1eee041c08e8b5106ee1e642bc41258dae045e0928141022d0a267e491cb051a45b2141d1f70a8a445209ac0fb04a204d49af4281879a2ad213ecde502cd09ce25688a48497093c5f0825101f600c49af41799eea22040bc817d00d20304083818f286e1e943cd85790375091e32e824b048e5222136c1ef089e09ae53c89748033105c00c4267881a0062132c40f00310986208801884b7104c00c4259899a006212bc3ef0031094e2a1850a833b150c0ce405f8ab2017a128c55b00bd093e22e805e8497117c02f424988c2017a123c58300bd087e029821e815702ac29d424580a61c42008c0e90021090e0298494847f014c277423b80a6099a11cc4ab271508ce1e382728463014ca15405d80ba383a009c0130635003e029800e845f014c551422d87620062113c30508a108961418ab08037006c703409f8036027a055c01b015502ee00d80ba8133006c04c40e1803603820e6c01b0399068e00d81a282b3006c0ac412180360482110c01b266d044e00d811280e7006c039421580360d5a108c01b0a0d081600d94248403006c5b641c5803607120fcc01b27d907b600d89ae83bf006c49b41d98036241a0eac01b1405074e00d8a2883a3006c6f841cf803639020e1c01b1a8d06f600d8e308377006c64841b180362fc20d5c01b18dd069e00d8dda8333006c6f34195803637820c9c01b1539063600d8ac8830b006c5704181803629620bec01b189905e600d8c3c82e7006c640416980362e4a0aec01b184d056e00d8c1a82a7006c735414b8036342a0a2c01b1d09050e00d8e448267006c699412f80362f5a095c01b1ac9049e00d8d3c824b006c66241238036345a08ec01b1505046600d8b40822f006c572411180362d7a086c01b180d042e00d8bbe820f006c538410380362c6a080c01b156d01b600d8aaa80773a042df801b0a4e2b7401d805f020201a40a082ed0f1649b471f84f71ac6089c0c7855f25d222041a98d1505961a9403680728203006c2938ba30426309207fc01b0fad03761e280dc81cb) (q (ReplayFast.packedGroup 6 0x1428c80130d6e14cc298861b09ca213406f401ba5921392008c011008d0056307800480230d8c1328172801302740794005800a004400d8015001200c435685b5030e2782018c06b0009002600d800500120044022861e8037001401880971cde004401a80430076012c35885ff08a605740e9813f02560324026824304e214bc2dd82c10036020407e80a31082173c50e4043802216f401a80050062025c737802b009600bc358869302ba074c09f812b0192048412588b3030a084c1118043010602cc7d38349036e3ea2025c035028a073c095808f024500d67ba8011006a00ec2de80050062025c737802b0496014c6158c090236012c10840358c4230ac60480350401013604f80c9048a04aa018cc2b00d23dd407f8e6f0056302410981130f221da401881450ade02e2018c213000a00241638030808705740cc80b1030900c6040823a80230254002c0051eea001400a817d0062004404f4005800a010c100404b84264f4c0d24043800a01a402182d90dae38648cb81428087022c09581cf027e05644dc4035807608fc7ba40058086030401a8069000a070c0e8812d0201010e01a80ba806f16dc1254035806a386c01a8069137206ca01ac015006a14f426e85a50abe03040fc8069008600dc036882d024d00de00a84dd018201a44cf89d9232e1fc42218681103e0aec2438927013d00d629e81db002a01a402180351372267c3fa87450f2a04740d782ed0146085426e89bc806b0304034806d28b2049a00dc0930461005600a85930155005600a819902a6030401a813f05b2073c27b815d030a02c40c783e100fe00ac0d6803b0cb21cf40d48618802b014c00a803b006a006c00b815b047e05a200dc03500760304015801b04e200dc0d58107013223343a0816510660a443399210806f00d4138802b01824c1c103879106a620cc1558073276219049088110803700ac0608035021606c40ec8071030100560348035006e0b64026815b002a027c3da807314be03d200ac037009a07540ad85b7008a01cc02d801b002a025c184811700c1006e0ad8195031a02c400d804a80b700dc02681bd006e01340ca803509ee016c0c64061829605340b4405b82b606a43bb81a502d1013601a80c100564c1c3c8878b0f26059437b926d0e860134039861900b6268444086410abe018404d88cd0bd6040416382130cee4824238829480b7030401a80610346016c0d484f7021901860c9827f034d016e01580c1119a068a026c02b01821ab432c81ef0bca16f452f8353040e09a4135863e806f005c06080370c321ab452f826c806f00ac06081ab021600d408380990096063c0d687410fb614bc01b404b800a16dc13b805a806f01bc23e8479075208b42218447013e00ec26080bd215e285a01ac133025e05f408c8213025603840d9802b05da1e440b281a50239005604b85b7061200d40198249046600dc05340138c1e184c354853100a61aec00f801310aa32941118419070a02a400a9225288609cc03e810913420ffc6928097000e068421b8274802b14c430980130622329435d86a90c1e007c1118419070a215402980150a36145c2e4848503422f2c13d8437000e3ddc51940158a62004c1888613194a1aec354860f003e10644c6838510aa012c06a80d70212123c00a928b10ea288c69285ed001a1d6c349869701f1005635d85310c26004c1888ca50d52183c00f82230832012c084848f01ae26341c283530dc2215402985db05de03bc003820d002a04ec28c8155034220f400084370c4207cc575820715cd012e42a80ad02ee4acc4f84013809a184c307801f00261aec02980210a62490c0b04013809a012c309860f003e1aec02985310d52146c28b8bc303d6490c96e80d90396071c0e4816101ca06440bc83970b66003403385bd046e088c1c08013027a04d2026c0790a36012c309860f003e1aec35480bf009a17bc030876c809b088c02982270bba3ddc0fa804c80f3184c307801f0d76014c354802100f217f42f7805300420774042806102c1021601083f3090e146493591d9024a01240b7404b8c26183c00f86bb00a6035c025851b02c20082025c0d30c26183c00f86bb00a61aa4061804b010a089c052816702d617c4a0e40858d52184c02986bb0c1e007c061804b0a2e035409e8087070203440428f3701c646bc8b691cb03ea050410e4085820a14c435d83810a2e1aa406a813d0c1e021c06b8613010a034c067801f00a6067409a85f1063e098c009902f07a203ac0b84135886e0c8413c40d181ae021428b80d300660f0c1cb8399033603ac0c581348187034c309860f003e1aec02986a90096145c06180e301a2059c0c841a1978a0c7a068c0531e6e14c447f916d179609040fa91af227a05041bd821d2395030e30980530d76183c00f804b01a200cc061819d81ae184c042851701a6183c00f86bb00a614c435485dd014a05ac2de8057127605c6072883d02f10346029804b01a6059c061c375044d012e06b8021072a1002024c0c3008e096c1b1402182e2034200fc6bb00a614c430492b51e5e173c046897f00920144943838501a6035c010801f033614743b78f77012e001c52981f5114a012a0c5c0c302f30d8c1308173a3e644442a291ee815302a4272417182e23cc413091e682e3099c12d8f3280b3) (ReplayFast.packedGroup 6 0x1c8c00e817e801b0014006800500a6183c00a8213042e004400a8c0313721bf2008c0090dae0172006c0530c2600240a7902b00a20082003c0090056004a001c02b002a002476f8038800300042d1841880030024000802b0b3a053c02992f1000e016400185dd001d000e004814f00a600ac9788eab0c0a00f4001901701ee167482d81b90b263ddc0ba81e51fd21d2438580b508da496413e4007a0b60fcc96a905700660e7c0cf909901f5000600b8035000a139400086e108fe121442a8017005e1aac00887b7070a003430785d3081210fc349822b000e04dc0cd400d870a00241588fe503361dbc0064011800a139400086ab005e11fc242885501d212b4257820b04f63294003c017001200342eb85d3000e308c7bb802c801b005c00482b11fca512c1148f77000e00b2000c4e50002043c27680e90f39000665280050002183c00b8385044602a45e6802f01220062000c0010956207400d4001800a004400b80010d56010a000c01110aa139400b861b091e05dc25480d5022a19b41c280dd06de00bc0188103001a00042ec868d02c61774a2180e480030e1400b800908621dc44228059033600042228024806316dc03d80bc804b0094016c03114ad009674984c3005a178c5468ad48023215400b84810212006c91284ab04f6017c008802f14d632941c24019a2d2459c1328f02802f009400280170012184c02981510c2a11040a781e3049a03241118eab0002095481540178dbe001401f80b700a6005c00c402181023aaa00ec0650111006600a80090449005e002801900a6005401f8009016e0b6401c814928ba1e4c3f9851109e6005c309801d045e07fa00ec005007e18547144017800a00fc0048039002a052402980b728ba1e4c3f9851109e613c406386a7025a005c00e80db006e376200ec005007e002401c86a7002a04b406383a900ca036c6ef8129049e091c00d4019800a00fc00480b7002a00e4520814900a651743c987f30a2213cc5b84017800a00fc00480b7002a00e400b80190c1e00745298c17182a014c2d7945d0f160a1c600401d800a00fc00480b7002a005c00c860f0d4e349416c8039003a2b145c7821306fa38b200ec005007e002405b8015007209c400e8ac7019205240298213208210c48ad401d800a00fc11f8b8d1482190c2d7814900a613ea00cc0151cba304c72d823f1715005e002801505b2002401f804f043e2bdc138821901960adc40c8673158d005600280210a6a44040028019004200543538151003a2a9401d8c3b02be00140108535002e00240a781e3124229ba00cc0050032008201dc00504de008600286bb0012053c29c802b00a60084829803b01023aac01492f1008b4154133905880770054004944680430014004814f0a7200ac029801528760f5c755860f01022c54a008b0d04ae415200cc535032e323a00ac0050042005430a800500a614d400b8009191231e453486d903c232c40628151186d0056002802100320054656803b000a0064010860f040500660028021001200646398c7918f6095c0228c830db2005c0158235029e0d3c58580811d610116002800918fe00ee01f819680330064012c005001200fc29c401982da0154029808103fa001400485390056053c010825700320f7c5348235069e3ac200cc2570d4200ac3f887eb0fea1f3c3fb87330032235445681888043001400480210a6a005c0298025191e31fc53786d903c2330c062815118750096002826f004300140048539007e0084012806527ed00960048539000a00ac01f800927ee145436b87f1163a203c9fa4021801214e40158c8f18fe032403290b70fe2207c0578bbc803f3aac130905480271b7c03a4009800a1aec002801f00120bcc1e785330026186a004c0090027004c0024009800a007c00485330a620a0430d4009800a007c28b853300a650ec35b8013004e186c2e983c707aa1a4c0108477013a02840048f8d03150086002801f0a66014ca1d8013004a186c2eb83cf0d6e146c28b8531118e00ec21b802116b62bdc037828880770014299801f28761adc009861b0ba6146c01d4025800a14cc00f943b00261adc28d8517004a0324463861b0ba6175c21b803ba69e0e0432d4025800a004c3558533003e50ec28b861b019200942e983c707aa175c040869308ee46dc7484025800a1aac30d890500ed0086002825901c600843ae92931402154c0bd802480631b5c52d4021800a038c06687c2803f00142998021003e001401092f30a6638ba010c005006203f400986bb0a6614c4029803b07d6011401083f3080e101407380331b860122022c0050a6214cc20c80050d7600c4009804501e2001429980310026011a022c0050a66004c01d8031008a011ea34861a808b001429986bb0a62226c021cca5070a4a2c0bb403b800a14cc029803100261adc35d8531155a015c0108aa5083227c2018c00500261adc35d85330a6249ac2d580630a321014018803b00a6015c09c861b00424a340218841070a02f421b8367179604c433480c9112612e4084800701d9010e0fb800480770014299801324d6101435d8531007500c60028531006214cc009926b080a1aec01dc05308320082018c0050a66004c93584050d7614c40298021006200d66528bce8063001435d853300a6004c93584050042))) (q (ReplayFast.packedGroup 3 0xc0a78053002214d400b8e088017002400b81fb002a051c00280130c2a002c0298009029e005411181c12055004e00580530012053c001853900560046010800da8764bc4046928720a6416406b802304ce100c82a400b8192005c1934003800a000c06480530c2600240a781e301023aaca1d92f10052011482940038dbe001400a800d0c26000c008801700a6002c03280130435002e0068003002200140298009029e183c00a8223001640aa009c01500ca031c36b8b4280230014006860f002e17ea006c0050c1e005c004800d0022097436c802b002a0024020803880230014004800d0056184c00b80150dae) (q (ReplayFast.packedGroup 2 0x6400f400f800a14d418a400b800a002c0298009029e000c00b8015002613cc00885350a2226e43fa8733001e060c05b81e1150a1b5c540400f800a014c004814f0036415400180110a6a002c00b81570a4a416c08f8441001d006e0018009029e014c21480108033009c11c905304b64162009c0050012) (ReplayFast.packedGroup 1 0x50d760024000800703c5000600580530012005c0a78003001e00340008eab20b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36299 : (runProg 6 (evenMask 217) (s36299,get4 s36299 0) p36299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [2, 4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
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
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h94 h96 h107 h108 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s36299 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,Z7058,(R u1 Z3 1)⟩,⟨(R u65 Z847 65),Z4666,Z7798,(R u65 Z847 65)⟩,⟨(R Z1813 u107 107),(R (R Z5278 u86 86) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2652,Z5769,Z2652,Z2652⟩⟩,⟨⟨(R u12 Z161 12),(R (R Z4056 u78 78) u86 86),Z7178,(R u12 Z161 12)⟩,⟨(R Z1072 u86 86),(R (R (R Z4976 u78 78) u93 93) u120 120),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1954,(R Z5380 u90 90),Z1954,Z1954⟩,⟨(R u57 Z2946 57),(R Z5870 u120 120),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4227 u86 86),Z7320,(R u7 Z344 7)⟩,⟨Z1367,(R (R Z5072 u84 84) u86 86),Z1367,Z1367⟩,⟨(R u121 Z2115 121),Z5483,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3352,Z6795,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z563 12),Z4469,Z7582,(R u12 Z563 12)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5167 u84 84),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2437,Z5666,Z2437,Z2437⟩,⟨Z3545,Z6911,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3782,Z7077,(R u65 Z22 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z4716,(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1848,(R Z5305 u86 86),Z1848,Z1848⟩,⟨Z2719,(R Z5791 u107 107),Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4091 u78 78),Z7204,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5014 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),(R Z5397 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),Z6733,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4286 u90 90),Z7385,(R u1 Z398 1)⟩,⟨Z1388,(R Z5090 u84 84),Z1388,Z1388⟩,⟨Z2204,(R Z5524 u93 93),Z2204,Z2204⟩,⟨Z3422,Z6826,Z3422,Z3422⟩⟩,⟨⟨(R Z651 u93 93),(R Z4518 u107 107),Z7618,(R Z651 u93 93)⟩,⟨(R u65 Z1701 65),(R (R Z5187 u84 84) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2489,Z5682,Z2489,Z2489⟩,⟨Z3589,Z6938,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,Z7108,(R u1 Z39 1)⟩,⟨Z954,(R (R Z4914 u78 78) u84 84),Z954,Z954⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z5328 u90 90) u93 93),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2825,(R (R Z5814 u107 107) u120 120),Z2825,Z2825⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4126 u84 84) u90 90),Z7243,(R (R Z297 u78 78) u86 86)⟩,⟨Z1182,(R Z5035 u78 78),Z1182,Z1182⟩,⟨Z2033,(R (R Z5415 u90 90) u120 120),Z2033,Z2033⟩,⟨Z3231,Z6751,Z3231,Z3231⟩⟩,⟨⟨(R u12 Z452 12),Z4322,Z7452,(R u12 Z452 12)⟩,⟨(R u12 Z1414 12),(R (R Z5113 u84 84) u93 93),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R (R Z5552 u93 93) u107 107),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3455,Z6857,Z3455,Z3455⟩⟩,⟨⟨(R u7 Z722 7),(R Z4578 u120 120),Z7675,(R u7 Z722 7)⟩,⟨Z1741,(R (R Z5207 u86 86) u90 90),Z1741,Z1741⟩,⟨(R u121 Z2550 121),(R Z5699 u120 120),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3642,Z6986,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z87,Z3863,Z7142,Z87⟩,⟨Z984,(R (R Z4940 u78 78) u90 90),Z984,Z984⟩,⟨Z1914,(R (R Z5360 u90 90) u120 120),Z1914,Z1914⟩,⟨Z2868,Z5842,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z328 71),(R Z4164 u84 84),Z7273,(R u71 Z328 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5054 u78 78) u120 120),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2071,(R Z5451 u120 120),Z2071,Z2071⟩,⟨(R u64 (R Z3289 u32 32) 64),Z6772,(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩,⟨⟨Z519,(R Z4376 u93 93),Z7515,Z519⟩,⟨(R u96 Z1584 96),(R Z5147 u84 84),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2402,(R Z5579 u93 93),Z2402,Z2402⟩,⟨Z3505,Z6890,Z3505,Z3505⟩⟩,⟨⟨(R u12 Z771 12),(R Z4618 u107 107),Z7735,(R u12 Z771 12)⟩,⟨Z1764,(R Z5252 u86 86),Z1764,Z1764⟩,⟨Z2631,Z5736,Z2631,Z2631⟩,⟨Z3690,Z7039,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3741,Z7062,(R u1 Z7 1)⟩,⟨(R u65 Z854 65),Z4672,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1817 u107 107),(R (R Z5284 u86 86) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2658,Z5773,Z2658,Z2658⟩⟩,⟨⟨(R Z190 u84 84),(R Z4063 u78 78),Z7185,(R Z190 u84 84)⟩,⟨Z1079,(R Z4992 u78 78),Z1079,Z1079⟩,⟨(R Z1972 u110 110),(R (R Z5384 u90 90) u107 107),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2956 121),Z6714,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4247 u86 86),Z7333,(R u71 Z364 71)⟩,⟨Z1372,(R (R Z5077 u84 84) u90 90),Z1372,Z1372⟩,⟨(R u121 Z2128 121),(R Z5491 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3372,Z6800,Z3372,Z3372⟩⟩,⟨⟨(R (R u12 Z572 12) u44 44),Z4475,Z7589,(R (R u12 Z572 12) u44 44)⟩,⟨(R u1 Z1663 1),(R Z5171 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2449 u107 107),Z5670,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3551,Z6919,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3787,Z7084,(R u65 Z27 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4724 u120 120),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z5311 u86 86) u120 120),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5796 u107 107),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z263,(R Z4096 u78 78),Z7212,Z263⟩,⟨(R u7 Z1148 7),(R (R Z5018 u78 78) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),(R Z5401 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3046 121),Z6737,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4298 u90 90),Z7401,(R u65 Z418 65)⟩,⟨Z1392,(R Z5095 u84 84),Z1392,Z1392⟩,⟨(R Z2210 u44 44),(R Z5528 u93 93),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3428,Z6833,Z3428,Z3428⟩⟩,⟨⟨Z663,Z4540,Z7643,Z663⟩,⟨Z1712,(R Z5192 u84 84),Z1712,Z1712⟩,⟨(R u57 Z2509 57),Z5686,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3595,Z6950,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3833,Z7118,(R u1 Z43 1)⟩,⟨(R Z966 u84 84),(R (R Z4919 u78 78) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1885,(R (R Z5333 u90 90) u93 93),Z1885,Z1885⟩,⟨Z2831,Z5821,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z310 7),(R Z4131 u84 84),Z7250,(R u7 Z310 7)⟩,⟨(R Z1203 u32 32),(R Z5040 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2043,(R Z5423 u93 93),Z2043,Z2043⟩,⟨Z3257,Z6755,Z3257,Z3257⟩⟩,⟨⟨Z459,(R Z4335 u107 107),Z7468,Z459⟩,⟨Z1461,(R (R Z5129 u84 84) u107 107),Z1461,Z1461⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5559 u93 93),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3470,Z6864,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z736 71),Z4584,Z7691,(R u71 Z736 71)⟩,⟨Z1749,(R Z5220 u86 86),Z1749,Z1749⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5703,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3649,Z6996,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3875,Z7149,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R (R Z4946 u78 78) u90 90),Z1023,Z1023⟩,⟨Z1922,(R Z5367 u90 90),Z1922,Z1922⟩,⟨(R Z2874 u120 120),Z5848,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4178 u84 84) u120 120),Z7282,(R u71 Z332 71)⟩,⟨(R Z1312 u58 58),(R (R Z5058 u84 84) u86 86),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2079 u120 120),Z5465,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3321,Z6779,Z3321,Z3321⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4388 u93 93) u107 107),Z7524,(R (R Z543 u76 76) u107 107)⟩,⟨(R u96 Z1589 96),(R (R Z5154 u84 84) u120 120),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2408,(R Z5586 u93 93),Z2408,Z2408⟩,⟨Z3512,Z6894,Z3512,Z3512⟩⟩,⟨⟨(R u96 Z804 96),Z4624,Z7742,(R u96 Z804 96)⟩,⟨Z1768,(R Z5258 u86 86),Z1768,Z1768⟩,⟨(R Z2635 u52 52),Z5752,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3696,Z7043,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3757,Z7069,(R u1 Z14 1)⟩,⟨Z871,(R Z4698 u120 120),Z871,Z871⟩,⟨Z1825,(R Z5291 u86 86),Z1825,Z1825⟩,⟨(R u116 Z2695 116),Z5781,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z194,(R Z4073 u78 78),Z7191,Z194⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4996 u78 78),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5388 u90 90) u107 107),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u121 Z2963 121),Z6719,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4258 u90 90) u93 93),Z7355,(R u71 Z368 71)⟩,⟨Z1376,(R (R Z5081 u84 84) u90 90),Z1376,Z1376⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5502,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3378,Z6807,Z3378,Z3378⟩⟩,⟨⟨Z615,Z4482,Z7594,Z615⟩,⟨(R u1 Z1674 1),(R (R Z5175 u84 84) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2453 u107 107),(R Z5674 u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3568,Z6924,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3805,Z7090,(R u65 Z31 65)⟩,⟨Z926,Z4732,Z926,Z926⟩,⟨(R u116 Z1856 116),(R (R Z5318 u90 90) u107 107),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2758,(R Z5800 u107 107),Z2758,Z2758⟩⟩,⟨⟨Z267,(R (R Z4110 u78 78) u120 120),Z7227,Z267⟩,⟨(R u71 Z1163 71),(R (R Z5022 u78 78) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),(R Z5407 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3059 121),Z6741,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4304 u90 90) u120 120),Z7417,(R u65 Z427 65)⟩,⟨(R u12 Z1397 12),(R (R Z5099 u84 84) u120 120),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u108 Z2280 108),(R Z5532 u93 93),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3437,Z6840,Z3437,Z3437⟩⟩,⟨⟨Z705,Z4552,Z7649,Z705⟩,⟨Z1724,(R (R Z5197 u86 86) u90 90),Z1724,Z1724⟩,⟨(R u57 Z2521 57),(R Z5690 u120 120),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3609,Z6965,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3840,Z7127,(R u65 Z64 65)⟩,⟨Z971,(R (R Z4927 u78 78) u86 86),Z971,Z971⟩,⟨Z1897,(R Z5352 u90 90),Z1897,Z1897⟩,⟨Z2848,Z5830,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z319 71),(R Z4144 u84 84),Z7256,(R u71 Z319 71)⟩,⟨(R Z1208 u32 32),(R Z5046 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2052,(R Z5429 u93 93),Z2052,Z2052⟩,⟨(R (R Z3261 u125 125) u128 128),Z6759,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4344,Z7490,(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5133 u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2336,(R Z5565 u93 93),Z2336,Z2336⟩,⟨Z3475,Z6873,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z745 71),(R Z4594 u107 107),Z7699,(R u71 Z745 71)⟩,⟨Z1756,(R (R Z5228 u86 86) u93 93),Z1756,Z1756⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5707,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3661,Z7003,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3903 u84 84),Z7158,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,(R (R Z4950 u78 78) u90 90),Z1032,Z1032⟩,⟨Z1928,(R Z5372 u90 90),Z1928,Z1928⟩,⟨(R u64 Z2886 64),Z5855,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4184 u84 84),Z7295,(R u7 Z336 7)⟩,⟨Z1346,(R (R Z5063 u84 84) u86 86),Z1346,Z1346⟩,⟨Z2083,Z5471,Z2083,Z2083⟩,⟨Z3326,Z6784,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z548 12),(R Z4396 u93 93),Z7530,(R u12 Z548 12)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R Z5158 u84 84) u107 107),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2415,Z5657,Z2415,Z2415⟩,⟨Z3521,Z6900,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z817 1),Z4644,Z7749,(R u1 Z817 1)⟩,⟨Z1776,(R Z5266 u86 86),Z1776,Z1776⟩,⟨(R u116 Z2643 116),(R Z5759 u107 107),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3712,Z7047,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,Z7073,(R u1 Z18 1)⟩,⟨Z882,Z4704,Z882,Z882⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5295 u86 86) u120 120),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),(R Z5787 u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4083 u78 78),Z7196,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5001 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),(R Z5392 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3020 57),Z6725,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z387,(R Z4276 u90 90),Z7364,Z387⟩,⟨Z1384,(R (R (R Z5085 u84 84) u90 90) u120 120),Z1384,Z1384⟩,⟨(R u108 Z2166 108),(R Z5507 u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3385,Z6812,Z3385,Z3385⟩⟩,⟨⟨Z625,(R Z4504 u120 120),Z7605,Z625⟩,⟨(R u65 Z1694 65),(R Z5181 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2464 64),(R Z5678 u107 107),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3574,Z6933,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z35,Z3818,Z7097,Z35⟩,⟨Z940,(R (R Z4909 u78 78) u84 84),Z940,Z940⟩,⟨(R u116 Z1860 116),(R Z5323 u90 90),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z5809 u107 107),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z271,(R Z4115 u78 78),Z7235,Z271⟩,⟨(R u71 Z1171 71),(R (R Z5028 u78 78) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),(R Z5411 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z3106 116),Z6747,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z436,(R Z4310 u90 90),Z7445,Z436⟩,⟨(R u12 Z1404 12),(R (R Z5107 u84 84) u93 93),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u108 (R (R Z2290 u76 76) u107 107) 108),(R Z5545 u93 93),(R u108 (R (R Z2290 u76 76) u107 107) 108),(R u108 (R (R Z2290 u76 76) u107 107) 108)⟩,⟨Z3446,Z6845,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z714 7),Z4564,Z7661,(R u7 Z714 7)⟩,⟨Z1732,(R (R Z5201 u86 86) u90 90),Z1732,Z1732⟩,⟨(R u121 Z2541 121),(R Z5695 u120 120),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,Z6974,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,Z7132,(R u65 Z68 65)⟩,⟨Z976,(R (R Z4935 u78 78) u86 86),Z976,Z976⟩,⟨Z1902,(R Z5356 u90 90),Z1902,Z1902⟩,⟨Z2862,Z5837,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4156 u84 84) u107 107),Z7265,(R u71 Z324 71)⟩,⟨(R u57 Z1242 57),(R Z5050 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2057,Z5446,Z2057,Z2057⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6766,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u12 Z496 12),Z4362,Z7496,(R u12 Z496 12)⟩,⟨(R Z1574 u32 32),(R Z5137 u84 84),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5570 u93 93),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3498,Z6886,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z751 71),(R Z4603 u107 107),Z7712,(R u71 Z751 71)⟩,⟨Z1760,(R Z5248 u86 86),Z1760,Z1760⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5718 u107 107),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3670,Z7022,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3946,Z7173,(R u12 Z155 12)⟩,⟨Z1046,(R (R Z4963 u78 78) u120 120),Z1046,Z1046⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5376 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),Z5864,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4216 u86 86),Z7300,(R u7 Z340 7)⟩,⟨Z1358,(R (R Z5068 u84 84) u86 86),Z1358,Z1358⟩,⟨(R u57 Z2097 57),(R Z5479 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3337,Z6788,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z554 12),(R (R Z4412 u93 93) u120 120),Z7572,(R u12 Z554 12)⟩,⟨(R u96 Z1638 96),(R (R Z5163 u84 84) u107 107),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2426,Z5662,Z2426,Z2426⟩,⟨Z3530,Z6905,Z3530,Z3530⟩⟩,⟨⟨(R u1 Z830 1),Z4655,Z7770,(R u1 Z830 1)⟩,⟨Z1788,(R Z5271 u86 86),Z1788,Z1788⟩,⟨(R u116 Z2647 116),(R Z5765 u120 120),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3718,Z7054,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,Z7059,(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z4668,Z7818,(R u65 Z849 65)⟩,⟨Z1814,(R (R Z5279 u86 86) u107 107),Z1814,Z1814⟩,⟨Z2655,Z5770,Z2655,Z2655⟩⟩,⟨⟨Z164,(R (R Z4058 u78 78) u90 90),Z7180,Z164⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z4977 u78 78) u93 93),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z1957,(R Z5381 u90 90),Z1957,Z1957⟩,⟨(R u57 Z2947 57),Z5871,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4228 u86 86),Z7322,(R u71 Z361 71)⟩,⟨Z1368,(R (R Z5073 u84 84) u90 90),Z1368,Z1368⟩,⟨(R u121 Z2117 121),(R Z5485 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3353,Z6796,Z3353,Z3353⟩⟩,⟨⟨(R (R u12 Z569 12) u44 44),Z4472,Z7583,(R (R u12 Z569 12) u44 44)⟩,⟨(R u96 Z1649 96),(R Z5168 u84 84),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2441,Z5667,Z2441,Z2441⟩,⟨Z3546,Z6912,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3783,Z7079,(R u65 Z23 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z4720,(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u108 Z1849 108),(R (R Z5307 u86 86) u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2735,(R (R Z5793 u107 107) u120 120),Z2735,Z2735⟩⟩,⟨⟨Z247,(R Z4092 u78 78),Z7205,Z247⟩,⟨(R u7 Z1143 7),(R Z5015 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),(R Z5398 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),Z6734,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4288 u90 90),Z7387,(R u1 Z401 1)⟩,⟨Z1389,(R Z5092 u84 84),Z1389,Z1389⟩,⟨Z2206,(R Z5525 u93 93),Z2206,Z2206⟩,⟨Z3424,Z6829,Z3424,Z3424⟩⟩,⟨⟨Z653,(R Z4520 u107 107),Z7620,Z653⟩,⟨(R u65 Z1703 65),(R Z5188 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z2498 108),Z5683,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3591,Z6939,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3825,Z7112,(R u1 Z40 1)⟩,⟨Z956,(R (R Z4915 u78 78) u84 84),Z956,Z956⟩,⟨Z1871,(R (R Z5329 u90 90) u93 93),Z1871,Z1871⟩,⟨Z2826,(R (R Z5815 u107 107) u120 120),Z2826,Z2826⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4127 u84 84) u90 90),Z7245,(R (R Z298 u78 78) u86 86)⟩,⟨Z1183,(R Z5036 u78 78),Z1183,Z1183⟩,⟨Z2036,(R (R Z5416 u90 90) u120 120),Z2036,Z2036⟩,⟨Z3254,Z6752,Z3254,Z3254⟩⟩,⟨⟨(R u12 Z453 12),Z4330,Z7455,(R u12 Z453 12)⟩,⟨(R u96 Z1427 96),(R (R Z5114 u84 84) u93 93),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2295,(R (R Z5554 u93 93) u107 107),Z2295,Z2295⟩,⟨Z3456,Z6858,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z723 7),(R Z4580 u120 120),Z7677,(R u7 Z723 7)⟩,⟨Z1743,(R Z5210 u86 86),Z1743,Z1743⟩,⟨(R u121 Z2551 121),Z5700,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3644,Z6993,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,Z3864,Z7145,Z88⟩,⟨Z987,(R (R (R Z4943 u78 78) u90 90) u107 107),Z987,Z987⟩,⟨Z1919,(R Z5361 u90 90),Z1919,Z1919⟩,⟨Z2869,(R Z5844 u120 120),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z329 71),(R Z4168 u84 84),Z7275,(R u71 Z329 71)⟩,⟨Z1302,(R (R Z5055 u78 78) u120 120),Z1302,Z1302⟩,⟨Z2074,Z5453,Z2074,Z2074⟩,⟨Z3317,Z6773,Z3317,Z3317⟩⟩,⟨⟨Z531,(R Z4380 u93 93),Z7516,Z531⟩,⟨(R u96 Z1585 96),(R Z5149 u84 84),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2404,(R Z5582 u93 93),Z2404,Z2404⟩,⟨Z3506,Z6891,Z3506,Z3506⟩⟩,⟨⟨Z773,(R Z4619 u107 107),Z7736,Z773⟩,⟨Z1765,(R (R Z5255 u86 86) u120 120),Z1765,Z1765⟩,⟨Z2632,Z5745,Z2632,Z2632⟩,⟨Z3691,Z7040,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3750,Z7063,(R u1 Z11 1)⟩,⟨(R u65 Z856 65),Z4686,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,(R Z5285 u86 86),Z1818,Z1818⟩,⟨Z2659,(R Z5776 u120 120),Z2659,Z2659⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4064 u78 78),Z7188,(R (R Z191 u76 76) u84 84)⟩,⟨Z1082,(R (R Z4993 u78 78) u107 107),Z1082,Z1082⟩,⟨(R Z1973 u118 118),(R (R Z5385 u90 90) u107 107),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2957 121),Z6715,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4248 u86 86),Z7337,(R u71 Z365 71)⟩,⟨Z1373,(R (R Z5078 u84 84) u90 90),Z1373,Z1373⟩,⟨(R Z2131 u107 107),Z5492,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3373,Z6801,Z3373,Z3373⟩⟩,⟨⟨Z599,Z4476,Z7590,Z599⟩,⟨(R u1 Z1666 1),(R Z5172 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2450 u107 107),Z5671,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3563,Z6920,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3789,Z7085,(R u65 Z28 65)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z4726 u120 120),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R u108 Z1853 108),(R Z5312 u86 86),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5797 u107 107),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z264,(R Z4100 u78 78),Z7217,Z264⟩,⟨(R u7 Z1149 7),(R Z5019 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),(R Z5402 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3048 121),Z6738,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4300 u90 90),Z7405,(R u65 Z421 65)⟩,⟨Z1393,(R Z5096 u84 84),Z1393,Z1393⟩,⟨(R Z2212 u44 44),(R (R Z5529 u93 93) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3430,Z6834,Z3430,Z3430⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4544 u120 120),Z7645,(R (R Z675 u30 30) u46 46)⟩,⟨Z1713,(R (R Z5193 u86 86) u90 90),Z1713,Z1713⟩,⟨(R u57 Z2512 57),Z5687,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3596,Z6953,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3835,Z7121,(R u1 Z45 1)⟩,⟨(R Z967 u84 84),(R (R Z4920 u78 78) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1893,(R (R (R Z5337 u90 90) u93 93) u120 120),Z1893,Z1893⟩,⟨Z2833,Z5822,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4136 u84 84) u93 93),Z7251,(R u7 Z315 7)⟩,⟨Z1205,(R Z5041 u78 78),Z1205,Z1205⟩,⟨Z2044,(R Z5424 u93 93),Z2044,Z2044⟩,⟨(R (R Z3258 u125 125) u128 128),Z6756,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z4340,Z7469,(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5130 u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5561 u93 93),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3471,Z6866,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z739 71),Z4588,Z7692,(R u71 Z739 71)⟩,⟨Z1750,(R Z5221 u86 86),Z1750,Z1750⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5704,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3651,Z6998,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,Z7152,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1024,(R (R Z4947 u78 78) u90 90),Z1024,Z1024⟩,⟨Z1923,(R Z5369 u90 90),Z1923,Z1923⟩,⟨(R Z2875 u120 120),(R Z5850 u120 120),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4180 u84 84) u120 120),Z7284,(R u71 Z333 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R (R Z5059 u84 84) u86 86) u93 93),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2080 u120 120),Z5466,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3322,Z6780,Z3322,Z3322⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4391 u93 93),Z7525,(R (R Z544 u76 76) u107 107)⟩,⟨Z1597,(R Z5155 u84 84),Z1597,Z1597⟩,⟨Z2411,Z5653,Z2411,Z2411⟩,⟨Z3515,Z6895,Z3515,Z3515⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z4631,Z7743,(R (R Z806 u76 76) u78 78)⟩,⟨Z1770,(R Z5260 u86 86),Z1770,Z1770⟩,⟨(R Z2638 u52 52),(R Z5753 u107 107),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3707,Z7044,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3760,Z7070,(R u1 Z15 1)⟩,⟨Z875,(R Z4699 u120 120),Z875,Z875⟩,⟨Z1831,(R Z5292 u86 86),Z1831,Z1831⟩,⟨(R u116 Z2700 116),(R Z5783 u120 120),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4074 u78 78),Z7192,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4998 u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1977,(R (R Z5389 u90 90) u107 107),Z1977,Z1977⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6720,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4266 u90 90),Z7356,(R u71 Z369 71)⟩,⟨Z1377,(R (R Z5082 u84 84) u90 90),Z1377,Z1377⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5503 u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3380,Z6808,Z3380,Z3380⟩⟩,⟨⟨Z620,Z4486,Z7596,Z620⟩,⟨(R u1 Z1675 1),(R Z5176 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2454,(R Z5675 u107 107),Z2454,Z2454⟩,⟨Z3569,Z6925,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,Z7092,(R u65 Z32 65)⟩,⟨Z932,(R (R (R Z4904 u78 78) u84 84) u86 86),Z932,Z932⟩,⟨Z1857,(R Z5319 u90 90),Z1857,Z1857⟩,⟨Z2761,(R (R Z5804 u107 107) u120 120),Z2761,Z2761⟩⟩,⟨⟨Z268,(R (R Z4112 u78 78) u120 120),Z7228,Z268⟩,⟨(R u71 Z1165 71),(R (R Z5025 u78 78) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),(R Z5408 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,Z6742,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z428 65),(R Z4306 u90 90),Z7418,(R u65 Z428 65)⟩,⟨Z1398,(R Z5100 u84 84),Z1398,Z1398⟩,⟨(R u108 Z2282 108),(R Z5540 u93 93),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3439,Z6841,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z707 7),(R Z4554 u107 107),Z7651,(R u7 Z707 7)⟩,⟨Z1726,(R (R Z5198 u86 86) u90 90),Z1726,Z1726⟩,⟨(R u57 Z2522 57),Z5691,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3610,Z6968,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3841,Z7129,(R u65 Z65 65)⟩,⟨Z972,(R (R Z4930 u78 78) u86 86),Z972,Z972⟩,⟨Z1898,(R Z5353 u90 90),Z1898,Z1898⟩,⟨Z2849,Z5833,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z320 71),(R Z4152 u84 84),Z7258,(R u71 Z320 71)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R Z5047 u78 78),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨Z2053,Z5443,Z2053,Z2053⟩,⟨(R Z3263 u125 125),Z6761,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4356,Z7491,(R (R Z491 u78 78) u90 90)⟩,⟨Z1553,(R Z5134 u84 84),Z1553,Z1553⟩,⟨Z2339,(R Z5566 u93 93),Z2339,Z2339⟩,⟨Z3488,Z6875,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z746 71),(R Z4595 u107 107),Z7705,(R u71 Z746 71)⟩,⟨Z1757,(R (R Z5229 u86 86) u93 93),Z1757,Z1757⟩,⟨(R u116 Z2589 116),Z5709,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3663,Z7010,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3911 u90 90),Z7160,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1038,(R (R Z4951 u78 78) u90 90),Z1038,Z1038⟩,⟨Z1931,(R (R Z5373 u90 90) u107 107),Z1931,Z1931⟩,⟨(R u64 Z2887 64),(R Z5860 u120 120),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4186 u84 84),Z7297,(R u7 Z337 7)⟩,⟨Z1347,(R (R (R Z5064 u84 84) u86 86) u107 107),Z1347,Z1347⟩,⟨(R u57 Z2086 57),(R Z5473 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3327,Z6785,Z3327,Z3327⟩⟩,⟨⟨(R u12 Z549 12),(R Z4403 u93 93),Z7533,(R u12 Z549 12)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z5160 u84 84) u107 107),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2418,Z5659,Z2418,Z2418⟩,⟨Z3522,Z6901,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z823 1),Z4648,Z7751,(R u1 Z823 1)⟩,⟨Z1777,(R Z5267 u86 86),Z1777,Z1777⟩,⟨(R u116 Z2644 116),(R Z5760 u107 107),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3713,Z7048,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3776,Z7074,(R u65 Z19 65)⟩,⟨Z883,Z4707,Z883,Z883⟩,⟨Z1845,(R Z5296 u86 86),Z1845,Z1845⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z5788,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4084 u78 78),Z7197,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5002 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),(R (R Z5394 u90 90) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3021 57),Z6726,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4278 u90 90) u107 107),Z7372,(R u1 Z389 1)⟩,⟨Z1385,(R (R Z5086 u84 84) u90 90),Z1385,Z1385⟩,⟨(R u108 Z2177 108),(R Z5521 u93 93),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3386,Z6813,Z3386,Z3386⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4506,Z7607,(R (R Z646 u78 78) u93 93)⟩,⟨(R u65 Z1695 65),(R Z5182 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2476 u44 44) u46 46),(R Z5679 u107 107),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3575,Z6934,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3821,Z7101,(R u1 Z36 1)⟩,⟨Z941,(R (R Z4911 u78 78) u84 84),Z941,Z941⟩,⟨(R u116 (R u108 Z1861 108) 116),(R (R Z5324 u90 90) u120 120),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z5810 u107 107),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z286,(R Z4116 u78 78),Z7238,Z286⟩,⟨(R u71 Z1172 71),(R Z5029 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),(R (R Z5412 u90 90) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6748,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z440,(R Z4314 u93 93),Z7447,Z440⟩,⟨(R u12 Z1408 12),(R (R Z5108 u84 84) u93 93),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),(R (R Z5548 u93 93) u120 120),(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3447,Z6847,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z716 7),Z4568,Z7662,(R u7 Z716 7)⟩,⟨Z1734,(R (R Z5204 u86 86) u90 90),Z1734,Z1734⟩,⟨(R u121 Z2542 121),Z5696,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3632,Z6976,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,Z7134,(R u65 Z69 65)⟩,⟨Z978,(R (R Z4936 u78 78) u86 86),Z978,Z978⟩,⟨Z1903,(R Z5357 u90 90),Z1903,Z1903⟩,⟨Z2863,Z5839,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z325 71),(R Z4160 u84 84),Z7266,(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),(R (R Z5051 u78 78) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2058,Z5447,Z2058,Z2058⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6767,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u12 Z499 12),Z4364,Z7502,(R u12 Z499 12)⟩,⟨(R Z1577 u32 32),(R Z5141 u84 84),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5571 u93 93),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3500,Z6887,Z3500,Z3500⟩⟩,⟨⟨Z758,(R Z4608 u107 107),Z7713,Z758⟩,⟨Z1761,(R (R Z5249 u86 86) u107 107),Z1761,Z1761⟩,⟨Z2613,(R Z5723 u107 107),Z2613,Z2613⟩,⟨Z3675,Z7026,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4051 u78 78) u84 84),Z7174,(R u12 Z156 12)⟩,⟨Z1047,(R Z4964 u78 78),Z1047,Z1047⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5377 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),(R Z5866 u120 120),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4218 u86 86) u107 107),Z7301,(R u7 Z341 7)⟩,⟨Z1361,(R (R Z5069 u84 84) u86 86),Z1361,Z1361⟩,⟨(R u57 Z2099 57),(R Z5480 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3339,Z6790,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z557 12),(R Z4414 u93 93),Z7575,(R u12 Z557 12)⟩,⟨(R u96 Z1640 96),(R (R Z5164 u84 84) u107 107),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2429,(R Z5663 u107 107),Z2429,Z2429⟩,⟨Z3531,Z6906,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z840 65),(R Z4662 u120 120),Z7776,(R u65 Z840 65)⟩,⟨Z1790,(R (R Z5274 u86 86) u120 120),Z1790,Z1790⟩,⟨(R u116 Z2648 116),Z5766,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3719,Z7055,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,Z7060,(R u1 Z5 1)⟩,⟨(R u65 Z851 65),Z4670,Z7820,(R u65 Z851 65)⟩,⟨(R Z1815 u107 107),(R (R (R Z5282 u86 86) u107 107) u120 120),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2656,(R Z5771 u120 120),Z2656,Z2656⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4059 u78 78) u90 90),Z7182,(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z4978 u78 78) u93 93),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z1963,(R (R Z5382 u90 90) u107 107),Z1963,Z1963⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5872 u120 120),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4244 u86 86) u120 120),Z7326,(R u71 Z362 71)⟩,⟨Z1369,(R (R (R Z5074 u84 84) u90 90) u93 93),Z1369,Z1369⟩,⟨(R u121 Z2119 121),Z5486,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3357,Z6798,Z3357,Z3357⟩⟩,⟨⟨(R (R u12 Z570 12) u44 44),Z4473,Z7585,(R (R u12 Z570 12) u44 44)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5169 u84 84) u120 120),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2443,Z5668,Z2443,Z2443⟩,⟨Z3547,Z6914,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3784,Z7082,(R u65 Z25 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4722 u120 120),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u116 Z1850 116),(R Z5308 u86 86),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2738,(R Z5794 u107 107),Z2738,Z2738⟩⟩,⟨⟨Z261,(R Z4094 u78 78),Z7208,Z261⟩,⟨(R u7 Z1145 7),(R Z5016 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),(R Z5399 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3034 57),Z6735,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4292 u90 90),Z7398,(R u1 Z402 1)⟩,⟨Z1390,(R (R Z5093 u84 84) u107 107),Z1390,Z1390⟩,⟨Z2207,(R Z5526 u93 93),Z2207,Z2207⟩,⟨Z3425,Z6831,Z3425,Z3425⟩⟩,⟨⟨Z654,Z4524,Z7633,Z654⟩,⟨(R u65 Z1704 65),(R (R Z5190 u84 84) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5684 u120 120),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3593,Z6940,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,Z7113,(R u1 Z41 1)⟩,⟨Z958,(R (R Z4917 u78 78) u84 84),Z958,Z958⟩,⟨Z1873,(R (R Z5330 u90 90) u93 93),Z1873,Z1873⟩,⟨Z2827,(R Z5816 u107 107),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4128 u84 84) u90 90),Z7247,(R u7 Z304 7)⟩,⟨Z1189,(R Z5038 u78 78),Z1189,Z1189⟩,⟨Z2041,(R Z5417 u90 90),Z2041,Z2041⟩,⟨Z3255,Z6753,Z3255,Z3255⟩⟩,⟨⟨(R u12 Z455 12),Z4332,Z7462,(R u12 Z455 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5127 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2310,(R (R (R Z5556 u93 93) u107 107) u120 120),Z2310,Z2310⟩,⟨Z3458,Z6860,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z725 7),Z4582,Z7689,(R u7 Z725 7)⟩,⟨Z1744,(R Z5216 u86 86),Z1744,Z1744⟩,⟨Z2556,Z5701,Z2556,Z2556⟩,⟨Z3645,Z6994,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,Z7146,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z992 u52 52),(R (R Z4944 u78 78) u90 90),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1920,(R Z5362 u90 90),Z1920,Z1920⟩,⟨(R Z2872 u120 120),Z5845,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4172 u84 84),Z7278,(R u71 Z330 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5056 u78 78),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2077 u120 120),Z5462,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3318,Z6774,Z3318,Z3318⟩⟩,⟨⟨(R Z540 u76 76),(R Z4383 u93 93),Z7519,(R Z540 u76 76)⟩,⟨(R u96 Z1586 96),(R Z5150 u84 84),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2406,(R (R Z5584 u93 93) u120 120),Z2406,Z2406⟩,⟨Z3509,Z6892,Z3509,Z3509⟩⟩,⟨⟨(R Z782 u32 32),(R Z4620 u107 107),Z7738,(R Z782 u32 32)⟩,⟨Z1766,(R Z5256 u86 86),Z1766,Z1766⟩,⟨Z2633,Z5746,Z2633,Z2633⟩,⟨Z3692,Z7041,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3754,Z7065,(R u1 Z12 1)⟩,⟨Z859,Z4687,Z859,Z859⟩,⟨Z1819,(R (R Z5289 u86 86) u120 120),Z1819,Z1819⟩,⟨Z2665,Z5777,Z2665,Z2665⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4067 u78 78) u93 93),Z7189,(R (R Z192 u76 76) u84 84)⟩,⟨Z1088,(R Z4994 u78 78),Z1088,Z1088⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5386 u90 90) u107 107),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z2961 121),Z6716,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4254 u90 90),Z7347,(R u71 Z366 71)⟩,⟨Z1374,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1374,Z1374⟩,⟨Z2136,Z5497,Z2136,Z2136⟩,⟨Z3375,Z6803,Z3375,Z3375⟩⟩,⟨⟨Z605,(R Z4478 u107 107),Z7591,Z605⟩,⟨(R u1 Z1669 1),(R Z5173 u84 84),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2451,(R Z5672 u107 107),Z2451,Z2451⟩,⟨Z3564,Z6922,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,Z7088,(R u65 Z29 65)⟩,⟨Z917,(R Z4727 u120 120),Z917,Z917⟩,⟨(R u116 Z1854 116),(R Z5315 u90 90),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5798 u107 107),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z265,(R Z4103 u78 78),Z7220,Z265⟩,⟨(R u71 Z1158 71),(R Z5020 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),(R (R Z5405 u90 90) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3055 121),Z6739,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4301 u90 90) u120 120),Z7412,(R u65 Z422 65)⟩,⟨Z1394,(R Z5097 u84 84),Z1394,Z1394⟩,⟨(R Z2213 u44 44),(R Z5530 u93 93),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3433,Z6838,Z3433,Z3433⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4547,Z7646,(R (R Z677 u30 30) u46 46)⟩,⟨Z1718,(R (R (R Z5194 u86 86) u90 90) u93 93),Z1718,Z1718⟩,⟨(R u57 Z2515 57),Z5688,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3606,Z6961,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3837,Z7122,(R u65 Z62 65)⟩,⟨(R Z968 u84 84),(R (R (R Z4921 u78 78) u86 86) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1894,(R (R Z5338 u90 90) u93 93),Z1894,Z1894⟩,⟨Z2836,(R Z5825 u120 120),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z317 7),(R Z4142 u84 84),Z7252,(R u7 Z317 7)⟩,⟨(R Z1206 u32 32),(R (R Z5044 u78 78) u120 120),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2047,(R Z5427 u93 93),Z2047,Z2047⟩,⟨(R (R Z3259 u125 125) u128 128),Z6757,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4342,Z7474,(R (R Z488 u76 76) u78 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5131 u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5563 u93 93) u120 120),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3472,Z6869,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z740 71),(R Z4590 u107 107),Z7694,(R u71 Z740 71)⟩,⟨Z1752,(R (R Z5223 u86 86) u93 93),Z1752,Z1752⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5705 u120 120),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3653,Z7000,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3887,Z7153,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1025,(R (R Z4948 u78 78) u90 90),Z1025,Z1025⟩,⟨Z1924,(R (R Z5370 u90 90) u120 120),Z1924,Z1924⟩,⟨(R Z2876 u120 120),(R Z5851 u120 120),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z334,(R Z4182 u84 84),Z7293,Z334⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5061 u84 84) u86 86),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2081 u120 120),Z5469,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3323,Z6782,Z3323,Z3323⟩⟩,⟨⟨(R Z545 u107 107),(R Z4392 u93 93),Z7526,(R Z545 u107 107)⟩,⟨Z1598,(R Z5156 u84 84),Z1598,Z1598⟩,⟨Z2412,(R Z5654 u107 107),Z2412,Z2412⟩,⟨Z3517,Z6896,Z3517,Z3517⟩⟩,⟨⟨Z811,Z4636,Z7745,Z811⟩,⟨Z1771,(R Z5261 u86 86),Z1771,Z1771⟩,⟨(R u116 Z2640 116),(R Z5756 u107 107),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3708,Z7045,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,Z7071,(R u1 Z16 1)⟩,⟨Z877,Z4702,Z877,Z877⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5293 u86 86),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u116 Z2706 116),Z5784,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4076 u78 78),Z7194,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4999 u78 78) u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R Z5390 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3018,Z6721,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z370 71),(R Z4274 u90 90),Z7357,(R u71 Z370 71)⟩,⟨Z1378,(R (R Z5083 u84 84) u90 90),Z1378,Z1378⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5504,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3382,Z6810,Z3382,Z3382⟩⟩,⟨⟨Z621,Z4488,Z7599,Z621⟩,⟨(R u65 Z1689 65),(R Z5177 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2462 64),(R Z5676 u107 107),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3570,Z6926,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3808,Z7094,(R u65 Z33 65)⟩,⟨Z935,(R (R (R Z4905 u78 78) u84 84) u90 90),Z935,Z935⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5320 u90 90),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2764,(R Z5805 u107 107),Z2764,Z2764⟩⟩,⟨⟨Z269,(R Z4113 u78 78),Z7229,Z269⟩,⟨(R u71 Z1167 71),(R (R (R Z5026 u78 78) u107 107) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),(R (R Z5409 u90 90) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3095 u44 44) u52 52) u58 58),Z6743,(R (R (R Z3095 u44 44) u52 52) u58 58),(R (R (R Z3095 u44 44) u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4307 u90 90),Z7428,(R u65 Z430 65)⟩,⟨(R u12 Z1402 12),(R Z5101 u84 84),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u108 Z2285 108),(R Z5543 u93 93),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3441,Z6842,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z710 7),(R Z4556 u107 107),Z7654,(R u7 Z710 7)⟩,⟨Z1729,(R (R (R Z5199 u86 86) u90 90) u107 107),Z1729,Z1729⟩,⟨(R u121 Z2535 121),Z5692,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3611,Z6972,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,Z7130,(R u65 Z66 65)⟩,⟨Z973,(R (R Z4931 u78 78) u86 86),Z973,Z973⟩,⟨Z1899,(R (R Z5354 u90 90) u107 107),Z1899,Z1899⟩,⟨Z2850,(R Z5835 u120 120),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4154 u84 84) u107 107),Z7259,(R u71 Z321 71)⟩,⟨Z1235,(R (R Z5048 u78 78) u120 120),Z1235,Z1235⟩,⟨Z2054,Z5444,Z2054,Z2054⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6764,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4358 u120 120),Z7494,(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1566,(R (R Z5135 u84 84) u120 120),Z1566,Z1566⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5567 u93 93),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3489,Z6884,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z748 71),(R Z4596 u107 107),Z7706,(R u71 Z748 71)⟩,⟨Z1758,(R (R (R Z5232 u86 86) u93 93) u120 120),Z1758,Z1758⟩,⟨(R u116 Z2590 116),(R Z5714 u120 120),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3665,Z7011,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,(R Z3939 u107 107),Z7162,Z141⟩,⟨Z1041,(R Z4954 u78 78),Z1041,Z1041⟩,⟨Z1937,(R Z5374 u90 90),Z1937,Z1937⟩,⟨Z2888,(R Z5861 u120 120),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z338 7),(R Z4196 u86 86),Z7298,(R u7 Z338 7)⟩,⟨Z1349,(R (R Z5065 u84 84) u86 86),Z1349,Z1349⟩,⟨(R u57 Z2089 57),(R Z5477 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3328,Z6786,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z551 12),(R Z4408 u93 93),Z7568,(R u12 Z551 12)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z5161 u84 84) u107 107),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2423,(R Z5660 u120 120),Z2423,Z2423⟩,⟨Z3524,Z6902,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z825 1),Z4650,Z7754,(R u1 Z825 1)⟩,⟨Z1779,(R Z5269 u86 86),Z1779,Z1779⟩,⟨(R u116 Z2645 116),Z5762,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3715,Z7050,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3778,Z7075,(R u65 Z20 65)⟩,⟨Z885,(R Z4712 u120 120),Z885,Z885⟩,⟨(R u108 Z1846 108),(R Z5301 u86 86),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),(R Z5789 u107 107),(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4087 u78 78) u107 107),Z7199,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5010 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),(R Z5395 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),Z6731,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4279 u90 90) u107 107),Z7377,(R u1 Z392 1)⟩,⟨Z1386,(R (R Z5087 u84 84) u90 90),Z1386,Z1386⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5522 u93 93),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3388,Z6818,Z3388,Z3388⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4510,Z7612,(R (R Z649 u78 78) u93 93)⟩,⟨(R u65 Z1698 65),(R (R Z5184 u84 84) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z2485 108),Z5680,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3578,Z6936,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3822,Z7102,(R u1 Z37 1)⟩,⟨Z942,(R (R (R Z4912 u78 78) u84 84) u107 107),Z942,Z942⟩,⟨(R u108 Z1862 108),(R Z5325 u90 90),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z5811 u107 107) u120 120),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4118 u78 78),Z7241,(R (R Z294 u78 78) u86 86)⟩,⟨(R u71 Z1174 71),(R (R Z5033 u78 78) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,(R Z5413 u90 90),Z2030,Z2030⟩,⟨Z3211,Z6749,Z3211,Z3211⟩⟩,⟨⟨(R u12 Z443 12),(R Z4315 u93 93),Z7448,(R u12 Z443 12)⟩,⟨Z1409,(R (R Z5111 u84 84) u93 93),Z1409,Z1409⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),(R Z5549 u93 93),(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,⟨Z3451,Z6850,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z719 7),Z4571,Z7667,(R u7 Z719 7)⟩,⟨Z1735,(R (R (R Z5205 u86 86) u90 90) u120 120),Z1735,Z1735⟩,⟨(R u121 Z2544 121),Z5697,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3635,Z6977,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,Z7136,(R u65 Z70 65)⟩,⟨Z981,(R (R Z4937 u78 78) u90 90),Z981,Z981⟩,⟨Z1905,(R Z5358 u90 90),Z1905,Z1905⟩,⟨Z2865,(R Z5840 u120 120),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z326 71),(R Z4162 u84 84),Z7267,(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),(R Z5052 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2067,Z5448,Z2067,Z2067⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6769,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u12 Z500 12),Z4366,Z7506,(R u12 Z500 12)⟩,⟨(R Z1578 u32 32),(R (R Z5145 u84 84) u120 120),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2347 u125 125),(R Z5575 u93 93),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3501,Z6888,Z3501,Z3501⟩⟩,⟨⟨(R u12 Z759 12),(R (R Z4610 u107 107) u120 120),Z7717,(R u12 Z759 12)⟩,⟨Z1762,(R Z5250 u86 86),Z1762,Z1762⟩,⟨Z2626,(R Z5724 u107 107),Z2626,Z2626⟩,⟨Z3677,Z7037,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4052 u78 78) u84 84),Z7175,(R u12 Z158 12)⟩,⟨Z1049,(R (R Z4972 u78 78) u93 93),Z1049,Z1049⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5378 u90 90),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),Z5868,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4220 u86 86) u107 107),Z7310,(R u7 Z342 7)⟩,⟨Z1364,(R (R (R Z5070 u84 84) u86 86) u120 120),Z1364,Z1364⟩,⟨(R u57 Z2100 57),Z5481,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3341,Z6793,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z558 12),(R Z4415 u93 93),Z7578,(R u12 Z558 12)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z5165 u84 84),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2430,Z5664,Z2430,Z2430⟩,⟨Z3533,Z6909,Z3533,Z3533⟩⟩,⟨⟨(R u65 Z843 65),(R Z4663 u120 120),Z7782,(R u65 Z843 65)⟩,⟨Z1791,(R Z5275 u86 86),Z1791,Z1791⟩,⟨(R u116 Z2649 116),Z5767,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3722,Z7056,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,Z7061,(R u1 Z6 1)⟩,⟨(R u65 Z853 65),Z4671,Z7834,(R u65 Z853 65)⟩,⟨(R Z1816 u107 107),(R (R Z5283 u86 86) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2657,Z5772,Z2657,Z2657⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4060 u78 78) u90 90),Z7183,(R Z189 u76 76)⟩,⟨Z1077,(R Z4991 u78 78),Z1077,Z1077⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5383 u90 90) u107 107),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u121 Z2955 121),Z6713,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4245 u86 86),Z7329,(R u71 Z363 71)⟩,⟨Z1370,(R (R Z5076 u84 84) u90 90),Z1370,Z1370⟩,⟨(R u121 Z2126 121),Z5487,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3359,Z6799,Z3359,Z3359⟩⟩,⟨⟨(R (R u12 Z571 12) u44 44),Z4474,Z7588,(R (R u12 Z571 12) u44 44)⟩,⟨Z1659,(R Z5170 u84 84),Z1659,Z1659⟩,⟨(R Z2448 u107 107),(R Z5669 u120 120),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3550,Z6918,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3786,Z7083,(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4723 u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1851,(R (R Z5310 u86 86) u120 120),Z1851,Z1851⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5795 u107 107),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z262,(R Z4095 u78 78),Z7209,Z262⟩,⟨(R u7 Z1146 7),(R Z5017 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),(R (R Z5400 u90 90) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3045 121),Z6736,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4295 u90 90),Z7400,(R u65 Z415 65)⟩,⟨Z1391,(R Z5094 u84 84),Z1391,Z1391⟩,⟨Z2209,(R Z5527 u93 93),Z2209,Z2209⟩,⟨Z3427,Z6832,Z3427,Z3427⟩⟩,⟨⟨Z657,Z4528,Z7637,Z657⟩,⟨Z1706,(R (R Z5191 u84 84) u120 120),Z1706,Z1706⟩,⟨Z2507,Z5685,Z2507,Z2507⟩,⟨Z3594,Z6949,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,Z7117,(R u1 Z42 1)⟩,⟨(R Z964 u84 84),(R (R (R Z4918 u78 78) u84 84) u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1879,(R (R Z5332 u90 90) u93 93),Z1879,Z1879⟩,⟨Z2830,(R Z5820 u120 120),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z306 7),(R Z4130 u84 84),Z7249,(R u7 Z306 7)⟩,⟨Z1195,(R (R Z5039 u78 78) u120 120),Z1195,Z1195⟩,⟨Z2042,(R Z5419 u93 93),Z2042,Z2042⟩,⟨Z3256,Z6754,Z3256,Z3256⟩⟩,⟨⟨(R u12 Z456 12),(R Z4334 u107 107),Z7463,(R u12 Z456 12)⟩,⟨Z1458,(R Z5128 u84 84),Z1458,Z1458⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5557 u93 93) u107 107),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3469,Z6863,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z733 71),Z4583,Z7690,(R u71 Z733 71)⟩,⟨Z1746,(R (R Z5219 u86 86) u120 120),Z1746,Z1746⟩,⟨Z2560,(R Z5702 u120 120),Z2560,Z2560⟩,⟨Z3647,Z6995,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,Z7147,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z996 u52 52),(R (R Z4945 u78 78) u90 90),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1921,(R Z5363 u90 90),Z1921,Z1921⟩,⟨(R Z2873 u120 120),(R Z5847 u120 120),(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4176 u84 84),Z7280,(R u71 Z331 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R (R Z5057 u84 84) u86 86) u90 90),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2078,Z5463,Z2078,Z2078⟩,⟨Z3319,Z6776,Z3319,Z3319⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4384 u93 93),Z7523,(R (R Z541 u76 76) u107 107)⟩,⟨(R u96 Z1588 96),(R Z5151 u84 84),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2407,(R (R Z5585 u93 93) u120 120),Z2407,Z2407⟩,⟨Z3510,Z6893,Z3510,Z3510⟩⟩,⟨⟨(R u96 Z794 96),Z4623,Z7741,(R u96 Z794 96)⟩,⟨Z1767,(R Z5257 u86 86),Z1767,Z1767⟩,⟨(R Z2634 u52 52),(R Z5750 u120 120),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3694,Z7042,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,Z7068,(R u1 Z13 1)⟩,⟨Z864,Z4688,Z864,Z864⟩,⟨Z1822,(R Z5290 u86 86),Z1822,Z1822⟩,⟨(R u116 Z2694 116),Z5778,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4068 u78 78) u93 93),Z7190,(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4995 u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R (R Z5387 u90 90) u107 107) u120 120),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z2962 121),Z6717,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4255 u90 90),Z7354,(R u71 Z367 71)⟩,⟨Z1375,(R (R Z5080 u84 84) u90 90),Z1375,Z1375⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5501,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3376,Z6806,Z3376,Z3376⟩⟩,⟨⟨Z609,(R Z4480 u107 107),Z7592,Z609⟩,⟨(R u1 Z1672 1),(R Z5174 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2452 u107 107),(R Z5673 u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3566,Z6923,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,Z7089,(R u65 Z30 65)⟩,⟨Z921,Z4730,Z921,Z921⟩,⟨(R u108 Z1855 108),(R Z5317 u90 90),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2757,(R (R Z5799 u107 107) u120 120),Z2757,Z2757⟩⟩,⟨⟨Z266,(R Z4108 u78 78),Z7221,Z266⟩,⟨(R u71 Z1161 71),(R (R Z5021 u78 78) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),(R Z5406 u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3057 121),Z6740,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4303 u90 90) u120 120),Z7413,(R u65 Z424 65)⟩,⟨Z1396,(R Z5098 u84 84),Z1396,Z1396⟩,⟨(R u108 Z2279 108),(R Z5531 u93 93),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3434,Z6839,Z3434,Z3434⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4548,Z7647,(R (R Z678 u30 30) u46 46)⟩,⟨Z1723,(R (R Z5196 u86 86) u90 90),Z1723,Z1723⟩,⟨(R u57 Z2518 57),Z5689,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3608,Z6963,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3839,Z7123,(R u65 Z63 65)⟩,⟨Z969,(R (R Z4926 u78 78) u86 86),Z969,Z969⟩,⟨Z1895,(R (R Z5339 u90 90) u93 93),Z1895,Z1895⟩,⟨Z2842,Z5826,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z318 71),(R Z4143 u84 84),Z7254,(R u71 Z318 71)⟩,⟨(R Z1207 u32 32),(R Z5045 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2049,(R (R Z5428 u93 93) u120 120),Z2049,Z2049⟩,⟨(R (R Z3260 u125 125) u128 128),Z6758,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z4343,Z7476,(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5132 u84 84),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2332,(R Z5564 u93 93),Z2332,Z2332⟩,⟨Z3473,Z6871,Z3473,Z3473⟩⟩,⟨⟨(R u71 Z742 71),(R Z4592 u107 107),Z7696,(R u71 Z742 71)⟩,⟨Z1755,(R (R Z5224 u86 86) u93 93),Z1755,Z1755⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5706 u120 120),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3656,Z7001,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3899 u78 78),Z7155,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1028,(R (R (R Z4949 u78 78) u90 90) u120 120),Z1028,Z1028⟩,⟨Z1925,(R Z5371 u90 90),Z1925,Z1925⟩,⟨Z2877,Z5852,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z335 7),(R Z4183 u84 84),Z7294,(R u7 Z335 7)⟩,⟨Z1341,(R (R Z5062 u84 84) u86 86),Z1341,Z1341⟩,⟨(R Z2082 u120 120),(R Z5470 u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3325,Z6783,Z3325,Z3325⟩⟩,⟨⟨(R u12 Z547 12),(R Z4394 u93 93),Z7528,(R u12 Z547 12)⟩,⟨(R Z1605 u93 93),(R (R Z5157 u84 84) u107 107),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2413,Z5655,Z2413,Z2413⟩,⟨Z3519,Z6898,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z814 1),(R Z4640 u120 120),Z7748,(R u1 Z814 1)⟩,⟨Z1773,(R (R Z5265 u86 86) u120 120),Z1773,Z1773⟩,⟨(R u116 Z2642 116),(R (R Z5758 u107 107) u120 120),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3710,Z7046,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,Z7072,(R u1 Z17 1)⟩,⟨Z879,Z4703,Z879,Z879⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5294 u86 86),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R u116 Z2713 116) u120 120),(R Z5786 u120 120),(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4082 u78 78),Z7195,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R Z5000 u78 78),Z1129,Z1129⟩,⟨(R u7 Z1984 7),(R Z5391 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3019 57),Z6723,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z386,(R Z4275 u90 90),Z7359,Z386⟩,⟨Z1379,(R (R Z5084 u84 84) u90 90),Z1379,Z1379⟩,⟨(R u108 Z2164 108),(R Z5506 u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3384,Z6811,Z3384,Z3384⟩⟩,⟨⟨Z623,(R Z4502 u120 120),Z7602,Z623⟩,⟨(R u65 Z1692 65),(R (R Z5180 u84 84) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,(R (R Z5677 u107 107) u120 120),Z2463,Z2463⟩,⟨Z3572,Z6932,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3809,Z7096,(R u65 Z34 65)⟩,⟨Z938,(R (R Z4906 u78 78) u84 84),Z938,Z938⟩,⟨(R u108 Z1859 108),(R Z5321 u90 90),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z5808 u107 107) u120 120),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z270,(R Z4114 u78 78),Z7232,Z270⟩,⟨(R u71 Z1169 71),(R (R Z5027 u78 78) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),(R Z5410 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6745,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4308 u90 90),Z7438,(R u65 Z431 65)⟩,⟨Z1403,(R (R Z5103 u84 84) u93 93),Z1403,Z1403⟩,⟨(R u108 (R Z2289 u107 107) 108),(R Z5544 u93 93),(R u108 (R Z2289 u107 107) 108),(R u108 (R Z2289 u107 107) 108)⟩,⟨Z3443,Z6843,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z713 7),Z4560,Z7659,(R u7 Z713 7)⟩,⟨Z1731,(R (R Z5200 u86 86) u90 90),Z1731,Z1731⟩,⟨(R u121 Z2538 121),Z5694,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3613,Z6973,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,Z7131,(R u65 Z67 65)⟩,⟨Z975,(R (R (R Z4934 u78 78) u86 86) u120 120),Z975,Z975⟩,⟨Z1900,(R Z5355 u90 90),Z1900,Z1900⟩,⟨Z2851,(R Z5836 u120 120),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4155 u84 84) u107 107),Z7262,(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),(R Z5049 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2055,(R Z5445 u107 107),Z2055,Z2055⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6765,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z493,(R Z4360 u120 120),Z7495,Z493⟩,⟨Z1568,(R Z5136 u84 84),Z1568,Z1568⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5569 u93 93) u120 120),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3491,Z6885,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z749 71),(R Z4602 u107 107),Z7707,(R u71 Z749 71)⟩,⟨Z1759,(R (R Z5233 u86 86) u93 93),Z1759,Z1759⟩,⟨(R u116 Z2602 116),Z5715,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3666,Z7017,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3942,Z7164,(R u12 Z152 12)⟩,⟨Z1044,(R Z4956 u78 78),Z1044,Z1044⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5375 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2901 u52 52) u54 54),Z5862,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4199 u86 86) u93 93),Z7299,(R u7 Z339 7)⟩,⟨Z1355,(R (R Z5066 u84 84) u86 86),Z1355,Z1355⟩,⟨(R u57 Z2095 57),(R (R Z5478 u107 107) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3335,Z6787,Z3335,Z3335⟩⟩,⟨⟨(R u12 Z552 12),(R (R Z4411 u93 93) u120 120),Z7569,(R u12 Z552 12)⟩,⟨(R u96 Z1637 96),(R (R (R Z5162 u84 84) u107 107) u120 120),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2425,Z5661,Z2425,Z2425⟩,⟨Z3527,Z6903,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z827 1),Z4654,Z7760,(R u1 Z827 1)⟩,⟨Z1787,(R Z5270 u86 86),Z1787,Z1787⟩,⟨(R u116 Z2646 116),Z5763,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3716,Z7052,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,Z7076,(R u65 Z21 65)⟩,⟨Z887,Z4715,Z887,Z887⟩,⟨(R u116 Z1847 116),(R Z5302 u86 86),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),(R Z5790 u107 107),(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4088 u78 78) u107 107),Z7203,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5013 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),(R Z5396 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3030 57),Z6732,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4283 u90 90),Z7383,(R u1 Z396 1)⟩,⟨Z1387,(R (R Z5088 u84 84) u93 93),Z1387,Z1387⟩,⟨Z2200,(R (R Z5523 u93 93) u107 107),Z2200,Z2200⟩,⟨Z3390,Z6823,Z3390,Z3390⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4516,Z7613,(R (R Z650 u78 78) u93 93)⟩,⟨(R u65 Z1700 65),(R Z5185 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2487 108),Z5681,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3579,Z6937,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,Z7107,(R u1 Z38 1)⟩,⟨Z943,(R (R Z4913 u78 78) u84 84),Z943,Z943⟩,⟨(R u116 Z1863 116),(R Z5326 u90 90),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2771 u125 125),(R Z5812 u107 107),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4120 u78 78),Z7242,(R Z295 u78 78)⟩,⟨(R u71 Z1175 71),(R Z5034 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2031,(R Z5414 u90 90),Z2031,Z2031⟩,⟨(R u64 Z3221 64),Z6750,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u12 Z444 12),(R Z4316 u93 93),Z7450,(R u12 Z444 12)⟩,⟨(R u12 Z1410 12),(R (R (R Z5112 u84 84) u93 93) u120 120),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),(R Z5550 u93 93),(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨Z3454,Z6851,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z720 7),Z4576,Z7673,(R u7 Z720 7)⟩,⟨Z1740,(R (R Z5206 u86 86) u90 90),Z1740,Z1740⟩,⟨(R u121 Z2548 121),Z5698,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3641,Z6982,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3862,Z7139,(R u65 Z71 65)⟩,⟨Z982,(R (R (R Z4938 u78 78) u90 90) u93 93),Z982,Z982⟩,⟨Z1911,(R Z5359 u90 90),Z1911,Z1911⟩,⟨Z2866,Z5841,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z327 71),(R Z4163 u84 84),Z7272,(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),(R Z5053 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2069,Z5449,Z2069,Z2069⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6770,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4374 u93 93),Z7512,(R u12 Z503 12)⟩,⟨Z1579,(R Z5146 u84 84),Z1579,Z1579⟩,⟨Z2401,(R Z5576 u93 93),Z2401,Z2401⟩,⟨Z3503,Z6889,Z3503,Z3503⟩⟩,⟨⟨(R u12 Z769 12),(R Z4614 u107 107),Z7718,(R u12 Z769 12)⟩,⟨Z1763,(R Z5251 u86 86),Z1763,Z1763⟩,⟨Z2629,Z5732,Z2629,Z2629⟩,⟨Z3689,Z7038,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4055 u78 78) u86 86),Z7176,(R u12 Z159 12)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z4973 u78 78) u93 93),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z1951,(R (R Z5379 u90 90) u120 120),Z1951,Z1951⟩,⟨(R u57 Z2945 57),(R Z5869 u120 120),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4224 u86 86),Z7314,(R u7 Z343 7)⟩,⟨Z1365,(R (R Z5071 u84 84) u86 86),Z1365,Z1365⟩,⟨(R u57 Z2102 57),Z5482,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3351,Z6794,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z560 12),(R Z4416 u93 93),Z7581,(R u12 Z560 12)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5166 u84 84),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2435,Z5665,Z2435,Z2435⟩,⟨Z3534,Z6910,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z845 65),(R Z4664 u120 120),Z7784,(R u65 Z845 65)⟩,⟨Z1797,(R (R Z5277 u86 86) u107 107),Z1797,Z1797⟩,⟨Z2651,Z5768,Z2651,Z2651⟩,⟨Z3733,Z7057,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36299 ok36299)
