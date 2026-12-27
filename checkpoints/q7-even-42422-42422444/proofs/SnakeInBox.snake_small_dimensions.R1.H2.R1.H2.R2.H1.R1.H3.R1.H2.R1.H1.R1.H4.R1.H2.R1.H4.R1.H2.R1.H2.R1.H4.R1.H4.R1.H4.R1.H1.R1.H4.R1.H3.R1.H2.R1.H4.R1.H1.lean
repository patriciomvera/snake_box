import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1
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
private def s42756 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 8560081973902582349860) (lf 57349)) (node (lf 2214846491) (lf 981883684142137396) (lf 2214846491) (lf 2214846491)) (node (lf 1531963) (lf 9150503894947532996662) (lf 1531963) (lf 1531963)) (node (lf 999920078253867162) (lf 8191020976244990836744) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 1138699) (lf 3244337) (lf 1138699) (lf 1138699)) (node (lf 12148121765) (lf 1117004865827602443) (lf 12148121765) (lf 12148121765)) (node (lf 117111747289221) (lf 1053968763756265536) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 8191291192222633558024) (lf 15504007331) (lf 15504007331))) (node (node (lf 5435957257) (lf 3244383) (lf 5435957257) (lf 5435957257)) (node (lf 6862972516324592599178) (lf 100059853537304) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 42336231399437) (lf 1103475376321282056) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040041) (lf 8191264172823892541452) (lf 2040041) (lf 2040041))) (node (node (lf 963870385950048390) (lf 123151744958475) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3959873587) (lf 9150422824656682041388) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 1103478676735262756) (lf 14295916739) (lf 14295916739)) (node (lf 2007251) (lf 8560289130689348747284) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1597573) (lf 3293455) (lf 8781442906086034505770) (lf 1597573)) (node (lf 1318945) (lf 1008906378532012043) (lf 1318945) (lf 1318945)) (node (lf 12685058221) (lf 1008908577555349562) (lf 12685058221) (lf 12685058221)) (node (lf 53332690034775) (lf 6125012661583527231496) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 86321394720901) (lf 3440955) (lf 86321394720901) (lf 86321394720901)) (node (lf 88859811120685952352403462) (lf 1035945571368353878) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023044291) (lf 9150621000632472748108) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074085041039229092) (lf 5903633720499123699724) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1543675923) (lf 3359083) (lf 1543675923) (lf 1543675923)) (node (lf 130304007577771) (lf 1117004865827602456) (lf 130304007577771) (lf 130304007577771)) (node (lf 8117504253868195217548) (lf 1103478675124649996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1071986469458690250) (lf 8559964871516177481748) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1269787) (lf 85771235622940) (lf 1269787) (lf 1269787)) (node (lf 1387139475112869908) (lf 9150593961442522431532) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14295916693) (lf 1103509463463952426) (lf 14295916693) (lf 14295916693)) (node (lf 8121147447) (lf 6789167513528898502678) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1409392645) (lf 3277083) (lf 7674737348549831868472) (lf 1409392645)) (node (lf 1008894837821505680) (lf 102262098051083) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5033746499) (lf 1008918473160097856) (lf 5033746499) (lf 5033746499)) (node (lf 14967070879) (lf 8191093033839028895752) (lf 14967070879) (lf 14967070879))) (node (node (lf 385041) (lf 3162443) (lf 385041) (lf 385041)) (node (lf 12416508041) (lf 1117015861950873696) (lf 12416508041) (lf 12416508041)) (node (lf 1613961) (lf 9150566962934502342742) (lf 1613961) (lf 1613961)) (node (lf 135805324288199) (lf 6051252709085342334988) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 46731190542357) (lf 3506547) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 1117019159478976536) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 1103509461987557396) (lf 14027448523) (lf 14027448523)) (node (lf 13503521126143666995278) (lf 8560009907512451268628) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1286173) (lf 918828887084204043) (lf 1286173) (lf 1286173)) (node (lf 65424633159703) (lf 98963563216948) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967038103) (lf 1103509465208782916) (lf 14967038103) (lf 14967038103)) (node (lf 16712016057) (lf 7453223280784909303834) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 73735) (lf 3227943) (lf 73735) (lf 73735)) (node (lf 12013887651) (lf 126453166161984) (lf 12013887651) (lf 12013887651)) (node (lf 11953868503918561476612) (lf 1053959967663112256) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15101304993) (lf 7674638242969750470664) (lf 15101304993) (lf 15101304993))) (node (node (lf 1433739) (lf 3424597) (lf 1433739) (lf 1433739)) (node (lf 1044936279761125512) (lf 819740897712504856) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 120410416455883) (lf 1035951067114553440) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129454243941) (lf 8560054939110678544396) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7822230220957683957892) (lf 94567328481304) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1958063) (lf 1116978477548437532) (lf 1958063) (lf 1958063)) (node (lf 12396716473473078771728) (lf 1103478676064174106) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584211025) (lf 7231952420594004721684) (lf 7584211025) (lf 7584211025))) (node (node (lf 121506572230805) (lf 1116987273641295883) (lf 121506572230805) (lf 121506572230805)) (node (lf 1515577) (lf 9150620987438333214772) (lf 1515577) (lf 1515577)) (node (lf 16711950549) (lf 6272523563778688778248) (lf 16711950549) (lf 16711950549)) (node (lf 991297) (lf 8560199061995336056858) (lf 991297) (lf 991297))))) (node (node (node (node (lf 548869) (lf 3293449) (lf 6789194543922755797030) (lf 548869)) (node (lf 6375596059) (lf 98963563118603) (lf 6375596059) (lf 6375596059)) (node (lf 172627285327898) (lf 9150548930943806783542) (lf 172627285327898) (lf 172627285327898)) (node (lf 15101305051) (lf 6124994647185017716744) (lf 15101305051) (lf 15101305051))) (node (node (lf 614411) (lf 3391797) (lf 614411) (lf 614411)) (node (lf 15369412773) (lf 981901273039798283) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 1117021358502264896) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 6051198665889813790732) (lf 1876069) (lf 1876069))) (node (node (lf 9731940489) (lf 3375457) (lf 9731940489) (lf 9731940489)) (node (lf 8633913991695749628042) (lf 1116994970222805016) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1495237412451287052) (lf 1103490769484300296) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1630363545429098538) (lf 8560289126291302236172) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 13745439023113) (lf 126453166161944) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550840499) (lf 1053936877918748716) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 1103496268921569316) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 6493974572352735019030) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1204363) (lf 3227925) (lf 8781541985277836836906) (lf 1204363)) (node (lf 35736342732825) (lf 100063074762763) (lf 35736342732825) (lf 35736342732825)) (node (lf 12550856879) (lf 1116994970222854202) (lf 12550856879) (lf 12550856879)) (node (lf 12913153249393756454942) (lf 7453178234893030866952) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 112711552868493) (lf 3350935) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282355879) (lf 1026940568519524363) (lf 12282355879) (lf 12282355879)) (node (lf 1630405) (lf 9150566961834990714964) (lf 1630405) (lf 1630405)) (node (lf 1892455) (lf 7231799293808627335180) (lf 1892455) (lf 1892455))) (node (node (lf 10134659219) (lf 3506539) (lf 10134659219) (lf 10134659219)) (node (lf 130303739125901) (lf 1008923970718318616) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898083468) (lf 1103509461450686476) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1071985919098699946) (lf 6272586620770541846548) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 85232590957989897410068490) (lf 954848892238331932) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 101716973740197) (lf 1116987273641852972) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832803989) (lf 1103496269726875696) (lf 14832803989) (lf 14832803989)) (node (lf 2040055) (lf 7674728322658879438870) (lf 2040055) (lf 2040055)))) (node (node (node (lf 4630814725) (lf 3473693) (lf 8560226100085774745656) (lf 4630814725)) (node (lf 123156108116112) (lf 116557292929088) (lf 123156108116112) (lf 123156108116112)) (node (lf 15235326147) (lf 1117004865827602496) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 6789149491433807593480) (lf 1843297) (lf 1843297))) (node (node (lf 647179) (lf 3375437) (lf 647179) (lf 647179)) (node (lf 11879620745) (lf 1117018059967332363) (lf 11879620745) (lf 11879620745)) (node (lf 15638077577) (lf 1026938370301657174) (lf 15638077577) (lf 15638077577)) (node (lf 127008828350631) (lf 7453205258689818394636) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 83418980732527781374738436) (lf 3408249) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3154468903) (lf 9150359765465805717532) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 1103472078725873686) (lf 13893198023) (lf 13893198023)) (node (lf 13503521126143398363182) (lf 7453223277486374420500) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 18143888187405) (lf 963864887586111532) (lf 18143888187405) (lf 18143888187405)) (node (lf 11437512781245968597014) (lf 954862084565925940) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 122609976631495) (lf 1103496271471706186) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007229) (lf 6494019610548032061466) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1122439) (lf 3162411) (lf 1122439) (lf 1122439)) (node (lf 55528894275619) (lf 7516717067) (lf 55528894275619) (lf 55528894275619)) (node (lf 13758931139) (lf 1026940568519524416) (lf 13758931139) (lf 13758931139)) (node (lf 1859683) (lf 8781478916191355863048) (lf 1859683) (lf 1859683))) (node (node (lf 1695879) (lf 3359063) (lf 1695879) (lf 1695879)) (node (lf 58827831877675) (lf 1116978477548142616) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314784459) (lf 9150621013826612281444) (lf 129207314784459) (lf 129207314784459)) (node (lf 13282196226605860044900) (lf 8560081960708442816524) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 47830836387863) (lf 102263641554968) (lf 47830836387863) (lf 47830836387863)) (node (lf 62126769446957) (lf 9150548916650155622428) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101206735) (lf 1103473178908606496) (lf 15101206735) (lf 15101206735)) (node (lf 7584161841) (lf 8191183112428646236180) (lf 7584161841) (lf 7584161841))) (node (node (lf 103914654638229) (lf 837768495797583924) (lf 103914654638229) (lf 103914654638229)) (node (lf 35737953558553) (lf 8412553067204515938358) (lf 35737953558553) (lf 35737953558553)) (node (lf 1794139) (lf 7453115184498247565320) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 6494019613846566944800) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 286739) (lf 3244301) (lf 7674674288259443916838) (lf 286739)) (node (lf 1319071) (lf 100064618348598) (lf 1319071) (lf 1319071)) (node (lf 12550824107) (lf 8486529194683838267446) (lf 12550824107) (lf 12550824107)) (node (lf 15101305045) (lf 7305586267904576503816) (lf 15101305045) (lf 15101305045))) (node (node (lf 1663115) (lf 3522869) (lf 1663115) (lf 1663115)) (node (lf 125906229436549) (lf 1035944471588290644) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736546106338197510) (lf 9150566957436944203852) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1603338648727339044) (lf 6789068428839538032652) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 10805715081) (lf 3424613) (lf 10805715081) (lf 10805715081)) (node (lf 24741897609229) (lf 125351036977176) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 1103509461182251016) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407546245323) (lf 6272568606372032331796) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 31337759301641) (lf 136348502523928) (lf 31337759301641) (lf 31337759301641)) (node (lf 12282388643) (lf 7896125292435443646508) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 1103483074916057126) (lf 1744981) (lf 1744981)) (node (lf 1108019663920054450) (lf 8191075027137100775446) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 1597587) (lf 3277079) (lf 7674674293757002055728) (lf 1597587)) (node (lf 53330676293657) (lf 102263641604154) (lf 53330676293657) (lf 53330676293657)) (node (lf 1499311) (lf 1008908578629353530) (lf 1499311) (lf 1499311)) (node (lf 123710025195727) (lf 7305631303900850290696) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 112711552966797) (lf 3227973) (lf 112711552966797) (lf 112711552966797)) (node (lf 8486322024707295297670) (lf 1117012563684425818) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638077639) (lf 8486529211176512684116) (lf 15638077639) (lf 15638077639)) (node (lf 56631493189671) (lf 6051225687487578062860) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 10403111059) (lf 3285391) (lf 10403111059) (lf 10403111059)) (node (lf 103915460010125) (lf 1035947767908483096) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376005711) (lf 1103472078591655956) (lf 6376005711) (lf 6376005711)) (node (lf 15906676941) (lf 6125039689778361270292) (lf 15906676941) (lf 15906676941))) (node (node (lf 120407060603027) (lf 1026906486276390940) (lf 120407060603027) (lf 120407060603027)) (node (lf 101716973625493) (lf 9150422829054728552500) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641470535) (lf 1103490772705525816) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023639) (lf 8560226081394077073430) (lf 2023639) (lf 2023639)))) (node (node (node (lf 13221568645) (lf 3244321) (lf 8560199085085080240196) (lf 13221568645)) (node (lf 2886000675) (lf 117653516058635) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 1035944469373550656) (lf 14161633475) (lf 14161633475)) (node (lf 6510223393) (lf 8781397851398063046664) (lf 6510223393) (lf 6510223393))) (node (node (lf 647215) (lf 3178833) (lf 647215) (lf 647215)) (node (lf 15637717129) (lf 1117019160754192486) (lf 15637717129) (lf 15637717129)) (node (lf 50033081294923) (lf 1117010363386036310) (lf 50033081294923) (lf 50033081294923)) (node (lf 135805189808295) (lf 6789149493632830849036) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 99516339626117) (lf 3539321) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879702695) (lf 9150395794262824747036) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 1103483073842315286) (lf 16040714439) (lf 16040714439)) (node (lf 16040943823) (lf 8560036929110215540756) (lf 16040943823) (lf 16040943823))) (node (node (lf 1279038238836817932) (lf 1008900883859898412) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16577405111) (lf 9150566944242804670516) (lf 16577405111) (lf 16577405111)) (node (lf 9076798001593970114710) (lf 1103509466953613406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 134156258083004) (lf 7674611231267590848538) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 1122313) (lf 3309867) (lf 1122313) (lf 1122313)) (node (lf 10773348923200854310916) (lf 136348770959424) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377182403) (lf 1026943867054456896) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 7453376393276635529224) (lf 7181492323) (lf 7181492323))) (node (node (lf 7600842271574581133446) (lf 3359067) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 90068884532267569981440010) (lf 837768490630152216) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8043708269824413548682) (lf 1117021358502314090) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835916005) (lf 7453313345080875483148) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 84022336846697872777953286) (lf 9328656408) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11216124835161333661712) (lf 9150611967044938924060) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 15101206673) (lf 1103489671583268896) (lf 15101206673) (lf 15101206673)) (node (lf 974931) (lf 7674728321559367811092) (lf 974931) (lf 974931))) (node (node (lf 121506572181645) (lf 918833289358835764) (lf 121506572181645) (lf 121506572181645)) (node (lf 66524816023605) (lf 963870381587300406) (lf 66524816023605) (lf 66524816023605)) (node (lf 1558297154224209946) (lf 5682263782215928414216) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3252619) (lf 8781442900588476366880) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 3162383) (lf 7305703380186586021930) (lf 1106053)) (node (lf 14966579355) (lf 954863185621057590) (lf 14966579355) (lf 14966579355)) (node (lf 846779546229620890) (lf 9150620988537844842550) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832803997) (lf 8559964864919107715080) (lf 14832803997) (lf 14832803997))) (node (node (lf 81000833945388945089052676) (lf 3506487) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10846928735012479320070) (lf 1008923973335646294) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893165251) (lf 8486529206778466173004) (lf 13893165251) (lf 13893165251)) (node (lf 125909316706469) (lf 7674512144379207122956) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14027071633) (lf 3178857) (lf 14027071633) (lf 14027071633)) (node (lf 1351104630041640972) (lf 136347495432216) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912724033677) (lf 1103469879031496716) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411962059) (lf 7305586274501646270484) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 31338296188937) (lf 810733698323546123) (lf 31338296188937) (lf 31338296188937)) (node (lf 6863008549520194945170) (lf 9150548925446248644652) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1531270608053633044) (lf 1103512761730449446) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007221) (lf 6493992586751244533782) (lf 2007221) (lf 2007221)))) (node (node (node (lf 872488965) (lf 3522841) (lf 7453367412465659838520) (lf 872488965)) (node (lf 87046201075363972919787536) (lf 954865381221548043) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 4362477601) (lf 1035930176393625658) (lf 4362477601) (lf 4362477601)) (node (lf 15101321423) (lf 6272631650169745866760) (lf 15101321423) (lf 15101321423))) (node (node (lf 7527046286980976582794) (lf 3227975) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 15637733541) (lf 1053965465221333003) (lf 15637733541) (lf 15637733541)) (node (lf 15637995657) (lf 9150621005030519259220) (lf 15637995657) (lf 15637995657)) (node (lf 128108608643271) (lf 6789095450437302304780) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14161240211) (lf 3359091) (lf 14161240211) (lf 14161240211)) (node (lf 8707655931444491223180) (lf 1035953265466703896) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731147) (lf 1103483073708097556) (lf 7449731147) (lf 7449731147)) (node (lf 1957999) (lf 7305631310497920057364) (lf 1957999) (lf 1957999))) (node (node (lf 8043492070650799079562) (lf 810742500255236140) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9002857884217955877012) (lf 1008905279020466228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104419007622332438) (lf 1103509464403476536) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577650871) (lf 7305631313796454940698) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11074183301) (lf 3227941) (lf 8560289160376162697290) (lf 11074183301)) (node (lf 15235063971) (lf 123154362794048) (lf 15235063971) (lf 15235063971)) (node (lf 55530505150531) (lf 981902372551442496) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101321425) (lf 8191120055436793167880) (lf 15101321425) (lf 15101321425))) (node (node (lf 1302673) (lf 3293521) (lf 1302673) (lf 1302673)) (node (lf 15637880969) (lf 136348502524016) (lf 15637880969) (lf 15637880969)) (node (lf 99740291179273090748661770) (lf 9150621008329054142554) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076843046387410583718) (lf 7305676342096147333132) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 810733704834072708) (lf 3383707) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1433771) (lf 9150422815860589019164) (lf 1433771) (lf 1433771)) (node (lf 62128917192783) (lf 1103496267982045206) (lf 62128917192783) (lf 62128917192783)) (node (lf 1076488969238724782) (lf 7674611227969055965204) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 103914654638235) (lf 1053936877918584843) (lf 103914654638235) (lf 103914654638235)) (node (lf 12282290327) (lf 8486529193584326639668) (lf 12282290327) (lf 12282290327)) (node (lf 1843415) (lf 5682227753418909384712) (lf 1843415) (lf 1843415)) (node (lf 1958111) (lf 7453277323980437848090) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1188963496369373188) (lf 3506477) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15369281699) (lf 1026932871938015243) (lf 15369281699) (lf 15369281699)) (node (lf 15369674949) (lf 1035953265466703936) (lf 15369674949) (lf 15369674949)) (node (lf 15369789635) (lf 8781541966586139164680) (lf 15369789635) (lf 15369789635))) (node (node (lf 3288473613) (lf 3490139) (lf 3288473613) (lf 3288473613)) (node (lf 129204227498147) (lf 1026919677798285336) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478159274122) (lf 1103466580228128776) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1908967) (lf 8191237151226128269324) (lf 1908967) (lf 1908967))) (node (node (lf 84023517546408279781031942) (lf 116553869885451) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466419) (lf 7527082324569524437036) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 1103509462792863776) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 8560181044298291658772) (lf 679987) (lf 679987))) (node (node (lf 8117414157133615939724) (lf 963869285364187188) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 136901614297269) (lf 1035927976698970166) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610245066907) (lf 6789068426640514777096) (lf 122610245066907) (lf 122610245066907)) (node (lf 3350935) (lf 7453250307880231714852) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3211529) (lf 8781442902787499622436) (lf 90117)) (node (lf 2214846487) (lf 1008905281637974068) (lf 2214846487) (lf 2214846487)) (node (lf 32439015923739) (lf 9150539923744552026166) (lf 32439015923739) (lf 32439015923739)) (node (lf 999920078253801626) (lf 8559955857719852957704) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 106507) (lf 3309873) (lf 106507) (lf 106507)) (node (lf 11611185285) (lf 1117004867103031372) (lf 11611185285) (lf 11611185285)) (node (lf 125907840311429) (lf 126451354222656) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772442819) (lf 5534689831825006821388) (lf 15772442819) (lf 15772442819))) (node (node (lf 3288604689) (lf 3277151) (lf 3288604689) (lf 3288604689)) (node (lf 8633859947400709554314) (lf 100063074762776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 1103478674856214536) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 8560199054298754662412) (lf 1925227) (lf 1925227))) (node (node (lf 963870386419851398) (lf 123154631229464) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3691405347) (lf 918828887084367916) (lf 3691405347) (lf 3691405347)) (node (lf 14295916691) (lf 1103483074781839396) (lf 14295916691) (lf 14295916691)) (node (lf 2007219) (lf 5903651740395191353366) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1204359) (lf 3326223) (lf 7305739408983605051434) (lf 1204359)) (node (lf 35736342749209) (lf 1026920779927552054) (lf 35736342749209) (lf 35736342749209)) (node (lf 12685058205) (lf 1026922976333267002) (lf 12685058205) (lf 12685058205)) (node (lf 53332690001951) (lf 6272586614173472079880) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 95117487743109) (lf 3473723) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745419427) (lf 117655261069323) (lf 11745419427) (lf 11745419427)) (node (lf 127008023109831) (lf 9150639015030982262860) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003056068993060733092) (lf 6051207673089068548108) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1812111379) (lf 3391851) (lf 1812111379) (lf 1812111379)) (node (lf 103915460059301) (lf 1026937269984591896) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707800064226900869260) (lf 1103483073171226636) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1071986469458690218) (lf 5903651739295679725588) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 50031738724379) (lf 918820095219302428) (lf 50031738724379) (lf 50031738724379)) (node (lf 1387137825643986964) (lf 9150611975841031946284) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 121510330785941) (lf 1103483075587145776) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986798679) (lf 7453313350578433622038) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 2483134469) (lf 3326235) (lf 8560181064089500958776) (lf 2483134469)) (node (lf 123156108132508) (lf 1116994971498381370) (lf 123156108132508) (lf 123156108132508)) (node (lf 13356277955) (lf 1026932871938015296) (lf 13356277955) (lf 13356277955)) (node (lf 14967038159) (lf 8781388844198808289288) (lf 14967038159) (lf 14967038159))) (node (node (lf 647185) (lf 3195211) (lf 647185) (lf 647185)) (node (lf 15637880999) (lf 1117015860944044043) (lf 15637880999) (lf 15637880999)) (node (lf 15637979273) (lf 8634085150467459645526) (lf 15637979273) (lf 15637979273)) (node (lf 128108608413863) (lf 6125039685380314759180) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 46732801155093) (lf 3539315) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 128650377510936) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 1103512760522489876) (lf 14027448519) (lf 14027448519)) (node (lf 13503521126143666995246) (lf 8781370836397368541204) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 18143888236565) (lf 954857684640038923) (lf 18143888236565) (lf 18143888236565)) (node (lf 11437233557518980268054) (lf 1116991671687970868) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 16577650887) (lf 1103496271203270726) (lf 16577650887) (lf 16577650887)) (node (lf 1121531563521933496) (lf 6272640667264605274138) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 188423) (lf 3260711) (lf 188423) (lf 188423)) (node (lf 15235113123) (lf 128649974513675) (lf 15235113123) (lf 15235113123)) (node (lf 11953940561512599404548) (lf 117655261069376) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123709890896033) (lf 8781442887394336833544) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1695883) (lf 3473749) (lf 1695883) (lf 1695883)) (node (lf 1044936280432230536) (lf 85766202163224) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 129206509478091) (lf 1053965465624068192) (lf 129206509478091) (lf 129206509478091)) (node (lf 66527500755045) (lf 8781415867995595816972) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 954862087519248516) (lf 98965106622488) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1450033) (lf 8412670146501176623132) (lf 1450033) (lf 1450033)) (node (lf 12396716473473078755344) (lf 1103483074110750746) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7584210993) (lf 7305739396888977145876) (lf 7584210993) (lf 7584210993))) (node (node (lf 103914386186381) (lf 1116987274916986924) (lf 103914386186381) (lf 103914386186381)) (node (lf 35737953558581) (lf 1053941276368257076) (lf 35737953558581) (lf 35737953558581)) (node (lf 2040021) (lf 6493884492663606050824) (lf 2040021) (lf 2040021)) (node (lf 925793) (lf 8781559990880253329434) (lf 925793) (lf 925793))))) (node (node (node (node (lf 155659) (lf 3326217) (lf 7231952430489609371686) (lf 155659)) (node (lf 6375596055) (lf 1116991672695062580) (lf 6375596055) (lf 6375596055)) (node (lf 1414162721943142426) (lf 9150566945342316298294) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853205) (lf 6272568599774962565128) (lf 14832853205) (lf 14832853205))) (node (node (lf 1155211) (lf 3424565) (lf 1155211) (lf 1155211)) (node (lf 15369281669) (lf 1008922873824018516) (lf 15369281669) (lf 15369281669)) (node (lf 56630687883331) (lf 136347495825472) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731139264581) (lf 6124985642184786214924) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 10805715085) (lf 3514795) (lf 10805715085) (lf 10805715085)) (node (lf 1417261) (lf 112155286831128) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 1103492968507588616) (lf 114912724082885) (lf 114912724082885)) (node (lf 1630363545428901930) (lf 5682272796012252938260) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 31337759301653) (lf 9060614168) (lf 31337759301653) (lf 31337759301653)) (node (lf 12148170915) (lf 94565516705836) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 1103509463061299236) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 6789122477532624715798) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1335435) (lf 3162391) (lf 7674755355251759988778) (lf 1335435)) (node (lf 53328528777241) (lf 100064887177270) (lf 53328528777241) (lf 53328528777241)) (node (lf 1532087) (lf 9150503897146556252218) (lf 1532087) (lf 1532087)) (node (lf 12913153249393488019486) (lf 6125039683181291503624) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 95118293049477) (lf 3547567) (lf 95118293049477) (lf 95118293049477)) (node (lf 15503581351) (lf 1053962166686400523) (lf 15503581351) (lf 15503581351)) (node (lf 15637995717) (lf 8634085149367948017748) (lf 15637995717) (lf 15637995717)) (node (lf 61029942616135) (lf 7453160222693544607756) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10403094675) (lf 3539307) (lf 10403094675) (lf 10403094675)) (node (lf 97318390243469) (lf 1026938369496236056) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1103512759985618956) (lf 1695823) (lf 1695823)) (node (lf 15906726117) (lf 7305604288900155785236) (lf 15906726117) (lf 15906726117))) (node (node (lf 102815008792731) (lf 981870486713761803) (lf 102815008792731) (lf 102815008792731)) (node (lf 101716973740181) (lf 819754092523339828) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295802005) (lf 1103509463866605616) (lf 14295802005) (lf 14295802005)) (node (lf 16712130791) (lf 8560172038198548529174) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 9463472261) (lf 3490077) (lf 8560289150480558047288) (lf 9463472261)) (node (lf 1335331) (lf 116553870213131) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 963886874261880896) (lf 13624729795) (lf 13624729795)) (node (lf 6510338129) (lf 7305658325498614562824) (lf 6510338129) (lf 6510338129))) (node (node (lf 385031) (lf 3457357) (lf 385031) (lf 385031)) (node (lf 15637815461) (lf 1117018061242564708) (lf 15637815461) (lf 15637815461)) (node (lf 1908873) (lf 9150611998930776129622) (lf 1908873) (lf 1908873)) (node (lf 135805726941383) (lf 7453223273088327909388) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 99516339626131) (lf 3449251) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 810733699129049116) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 1103473178237517846) (lf 14966972619) (lf 14966972619)) (node (lf 13503516619794991923246) (lf 7674584206371291693076) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10477894764999764770828) (lf 981879282806915083) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12416639155) (lf 9150539922645040398388) (lf 12416639155) (lf 12416639155)) (node (lf 118211661586583) (lf 1103509465611436106) (lf 118211661586583) (lf 118211661586583)) (node (lf 1941725) (lf 6789167515727921758234) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1237127) (lf 3195179) (lf 1237127) (lf 1237127)) (node (lf 55528894341157) (lf 9329049664) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295802051) (lf 1053962166686400576) (lf 14295802051) (lf 14295802051)) (node (lf 6913040483) (lf 7305793433487435923464) (lf 6913040483) (lf 6913040483))) (node (node (lf 1433759) (lf 3408215) (lf 1433759) (lf 1433759)) (node (lf 32438747488291) (lf 918828887084204056) (lf 32438747488291) (lf 32438747488291)) (node (lf 129206509461699) (lf 9150639028225121796196) (lf 129206509461699) (lf 129206509461699)) (node (lf 1621357445551800420) (lf 8781442889593360089100) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 47832447000599) (lf 102258473893899) (lf 47832447000599) (lf 47832447000599)) (node (lf 11215908654132681342992) (lf 8486484144393913319452) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101206733) (lf 1103475377931894816) (lf 15101206733) (lf 15101206733)) (node (lf 62129454063665) (lf 8560117993903508357140) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 103914654638221) (lf 98965106720820) (lf 103914654638221) (lf 103914654638221)) (node (lf 66524816023607) (lf 9150422830154240180278) (lf 66524816023607) (lf 66524816023607)) (node (lf 52232909840411) (lf 7674476113383164837896) (lf 52232909840411) (lf 52232909840411)) (node (lf 3187075) (lf 7453250305681208459296) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548883) (lf 3260685) (lf 8191183122324250886182) (lf 548883)) (node (lf 14966595743) (lf 100059853537291) (lf 14966595743) (lf 14966595743)) (node (lf 12550824091) (lf 1026920778115612726) (lf 12550824091) (lf 12550824091)) (node (lf 15101305037) (lf 7453160220494521352200) (lf 15101305037) (lf 15101305037))) (node (node (lf 1155085) (lf 3359031) (lf 1155085) (lf 1155085)) (node (lf 8412526040113556504708) (lf 116555749425163) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504384708614) (lf 8634085144969901506636) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13134550210374361710628) (lf 7231790286609372577804) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 11879456905) (lf 3457381) (lf 11879456905) (lf 11879456905)) (node (lf 26941055082509) (lf 126450682822680) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 1103512759717183496) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407546245291) (lf 6493929535256949604372) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 18143619751945) (lf 136348770959384) (lf 18143619751945) (lf 18143619751945)) (node (lf 12282388627) (lf 8265060173910305767468) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 1103490771497566246) (lf 46734814781461) (lf 46734814781461)) (node (lf 2040053) (lf 8560009908611962896406) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1597603) (lf 3293463) (lf 8560118009296671146032) (lf 1597603)) (node (lf 87045020344130017658339344) (lf 102258876825611) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1499295) (lf 8486529196882861523002) (lf 1499295) (lf 1499295)) (node (lf 15101321435) (lf 7453205256490795139080) (lf 15101321435) (lf 15101321435))) (node (node (lf 6346382602072256233604) (lf 3342661) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879637157) (lf 1026943867054456843) (lf 11879637157) (lf 11879637157)) (node (lf 14027382921) (lf 1026937270790029396) (lf 14027382921) (lf 14027382921)) (node (lf 61029808136231) (lf 6125012663782550487052) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 12013723795) (lf 3309935) (lf 12013723795) (lf 12013723795)) (node (lf 130303739076749) (lf 1117012562409111576) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747535) (lf 1103473178103300116) (lf 7449747535) (lf 7449747535)) (node (lf 15906676909) (lf 6272613642368306118676) (lf 15906676909) (lf 15906676909))) (node (node (lf 120409073885339) (lf 1053928081825431563) (lf 120409073885339) (lf 120409073885339)) (node (lf 9002857885867424759972) (lf 918833285130879028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641372183) (lf 1103492971728814136) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023607) (lf 6051252716781923729434) (lf 2023607) (lf 2023607)))) (node (node (node (lf 10000375941) (lf 3277089) (lf 8560289157077627813956) (lf 10000375941)) (node (lf 11208532131) (lf 117657073008704) (lf 11208532131) (lf 11208532131)) (node (lf 15235375299) (lf 1053958868151468096) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457250336) (lf 6494019600652427411464) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 81605370723245044590002182) (lf 3211601) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416589961) (lf 128650377510923) (lf 12416589961) (lf 12416589961)) (node (lf 58829979623499) (lf 8634085152666482901082) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870068535266394310) (lf 7453232280287582666764) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 117108525670533) (lf 3187075) (lf 117108525670533) (lf 117108525670533)) (node (lf 1450159) (lf 819740901605031964) (lf 1450159) (lf 1450159)) (node (lf 16040845519) (lf 1103489670912180246) (lf 16040845519) (lf 16040845519)) (node (lf 16040943791) (lf 6494019607249497178132) (lf 16040943791) (lf 16040943791))) (node (node (lf 1279039888305586188) (lf 1026915279751708683) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 101717107859607) (lf 8634085131775761973300) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101255893) (lf 1103512766159634536) (lf 15101255893) (lf 15101255893)) (node (lf 16577847519) (lf 8191120065332397817882) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 9739988966106397196292) (lf 3375405) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10773348927598900822020) (lf 954875276826345483) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14295867589) (lf 1053965465221333056) (lf 14295867589) (lf 14295867589)) (node (lf 6913024035) (lf 7674737322161552801800) (lf 6913024035) (lf 6913024035))) (node (node (lf 1187857) (lf 3391835) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 98960341893144) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634004080183119200394) (lf 1103458883646619656) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257893) (lf 7674674273965792755724) (lf 15638257893) (lf 15638257893))) (node (node (lf 84023517438318590189256710) (lf 112155286503435) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879702701) (lf 9150620974244193681436) (lf 11879702701) (lf 11879702701)) (node (lf 1008921229322190992) (lf 1103490771094913056) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974899) (lf 8560172037099036901396) (lf 974899) (lf 974899))) (node (node (lf 6936696433977169445004) (lf 954862086109429812) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 66524279119897) (lf 981884780365217846) (lf 66524279119897) (lf 66524279119897)) (node (lf 1558295504352788506) (lf 5903624711100845686792) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293443) (lf 8560118000500578123808) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3211535) (lf 7453277332776530870314) (lf 1138821)) (node (lf 1302679) (lf 954863182198259723) (lf 1302679) (lf 1302679)) (node (lf 12685107381) (lf 9150639002936354357302) (lf 12685107381) (lf 12685107381)) (node (lf 14832738461) (lf 8781325793804024987656) (lf 14832738461) (lf 14832738461))) (node (node (lf 81000834017446539126980612) (lf 3522871) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10847144907794593103878) (lf 1008923970718318603) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503777987) (lf 1026932872743518284) (lf 15503777987) (lf 15503777987)) (node (lf 130307766132933) (lf 8191020978444014092300) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 14027202705) (lf 3228009) (lf 14027202705) (lf 14027202705)) (node (lf 97318390292645) (lf 963882476215304216) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323533) (lf 1103472078054785036) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407411962027) (lf 7453160227091591118868) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10330428900450345598996) (lf 810733704162213916) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1482805) (lf 9150566939844758159404) (lf 1482805) (lf 1482805)) (node (lf 1531270608053633044) (lf 1103478677137915946) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023543) (lf 7453223278585886048278) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409359877) (lf 3162395) (lf 7674728341350577111096) (lf 1409359877)) (node (lf 123705863954589) (lf 981886979388424203) (lf 123705863954589) (lf 123705863954589)) (node (lf 1597507) (lf 9150620990736868098106) (lf 1597507) (lf 1597507)) (node (lf 15101321375) (lf 6493992579054663139336) (lf 15101321375) (lf 15101321375))) (node (node (lf 7527046286980775231620) (lf 3260743) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416589991) (lf 123154362925152) (lf 12416589991) (lf 12416589991)) (node (lf 1712325) (lf 9150639019429028773972) (lf 1712325) (lf 1712325)) (node (lf 135805726957799) (lf 7305604284502109274124) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7748434236364146507923) (lf 3391859) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8707709976289488486540) (lf 125351842578456) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989319) (lf 1103489670777962516) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929895) (lf 7453205263087864905748) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 8043618172539944263818) (lf 819749699509993516) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9002857885867424645268) (lf 1026919677798383668) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134471) (lf 1103512762938409016) (lf 14430134471) (lf 14430134471)) (node (lf 2039929) (lf 7453205266386399789082) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221666949) (lf 3309861) (lf 8560289163674697580624) (lf 13221666949)) (node (lf 11476983971) (lf 123151745286155) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 1008923970718318656) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321377) (lf 8781415865796572561416) (lf 15101321377) (lf 15101321377))) (node (node (lf 1433745) (lf 3342673) (lf 1433745) (lf 1433745)) (node (lf 828759099600830600) (lf 136347495825419) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99740291233317385855918090) (lf 9150639022727563657306) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9076870068535266164902) (lf 7453250294686092181516) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 954848892909928580) (lf 85763786211339) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16040452267) (lf 1026906483658850332) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192781) (lf 1103509462121775126) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211049) (lf 8560054943508725055508) (lf 7584211049) (lf 7584211049))) (node (node (lf 121506840682651) (lf 1053936880133685292) (lf 121506840682651) (lf 121506840682651)) (node (lf 16577388711) (lf 1026919678603984948) (lf 16577388711) (lf 16577388711)) (node (lf 16711950551) (lf 5903588682303826657288) (lf 16711950551) (lf 16711950551)) (node (lf 16510730462) (lf 7453313352777456877594) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 1188963496839159814) (lf 3522861) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 99517413499043) (lf 1053954470104891403) (lf 99517413499043) (lf 99517413499043)) (node (lf 14295801989) (lf 1053967664244621376) (lf 14295801989) (lf 14295801989)) (node (lf 15369789603) (lf 7674755336560062316552) (lf 15369789603) (lf 15369789603))) (node (node (lf 5435957261) (lf 3539291) (lf 5435957261) (lf 5435957261)) (node (lf 129205167038635) (lf 1035926877187244056) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679437) (lf 1103469878763061256) (lf 1679437) (lf 1679437)) (node (lf 16712016101) (lf 8560172032700990390284) (lf 16712016101) (lf 16712016101))) (node (node (lf 118209782145171) (lf 116557561364504) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691421747) (lf 9150395803058917769260) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 1103512761327796256) (lf 6107619411) (lf 6107619411)) (node (lf 1666396739890462770) (lf 7674755343157132083220) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 8117414155484147122316) (lf 963869282075574283) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16711622839) (lf 1053942375476887606) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 7231790284410349322248) (lf 122610245001371) (lf 122610245001371)) (node (lf 3416479) (lf 8191120070829955956772) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155653) (lf 3227913) (lf 6789167522324991524902) (lf 155653)) (node (lf 6375612447) (lf 1008905279020367883) (lf 6375612447) (lf 6375612447)) (node (lf 172627285393450) (lf 8486466144289054965814) (lf 172627285393450) (lf 172627285393450)) (node (lf 990912328639266970) (lf 5903633718300100444168) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 221195) (lf 3326257) (lf 221195) (lf 221195)) (node (lf 15369347237) (lf 963886874261880843) (lf 15369347237) (lf 15369347237)) (node (lf 125908377182341) (lf 1117019159478976576) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442787) (lf 5682263784414951669772) (lf 15772442787) (lf 15772442787))) (node (node (lf 5436088337) (lf 3318163) (lf 5436088337) (lf 5436088337)) (node (lf 8633913991695816810634) (lf 1116992771199516696) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1495239061920104516) (lf 1103483072902791176) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 61030076604459) (lf 8781559983183671934988) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7896026205551422750854) (lf 125353654517784) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691405331) (lf 954857684640202796) (lf 3691405331) (lf 3691405331)) (node (lf 14698602707) (lf 1103489671851704356) (lf 14698602707) (lf 14698602707)) (node (lf 2023651) (lf 6272586621870053474326) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1335431) (lf 3522835) (lf 8560118005998136262698) (lf 1335431)) (node (lf 53328528793625) (lf 1035927978913873974) (lf 53328528793625) (lf 53328528793625)) (node (lf 12684992669) (lf 1053944574500143162) (lf 12684992669) (lf 12684992669)) (node (lf 12913153249393756520526) (lf 6493947543058389352456) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 95118293082253) (lf 3506491) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282290339) (lf 117657073221718) (lf 12282290339) (lf 12282290339)) (node (lf 8486466157489704943750) (lf 1117004865827897420) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074083391570215076) (lf 6272568601973985820684) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1812127763) (lf 3441003) (lf 1812127763) (lf 1812127763)) (node (lf 95119232770189) (lf 116555749425176) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 1103490769752735756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1071986469458493610) (lf 6051225691885624573972) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 85231410240267290920763402) (lf 954848891969896476) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1387139475112755220) (lf 9150620983040286703660) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 117112149942421) (lf 1103489672657010736) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798647) (lf 8560117995003019984918) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 4630618117) (lf 3375389) (lf 8781541992974418231352) (lf 4630618117)) (node (lf 1008894837821505680) (lf 112155286831115) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13624713411) (lf 1035940071326974016) (lf 13624713411) (lf 13624713411)) (node (lf 14967038111) (lf 6272640657369000624136) (lf 14967038111) (lf 14967038111))) (node (node (lf 253963) (lf 3244363) (lf 253963) (lf 253963)) (node (lf 15637733513) (lf 1053967664244621323) (lf 15637733513) (lf 15637733513)) (node (lf 1908945) (lf 1008923971792142422) (lf 1908945) (lf 1908945)) (node (lf 131407143526599) (lf 6272613637970259607564) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 46732801187861) (lf 3252619) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 1117021358502264856) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 1103466581167652886) (lf 14966989007) (lf 14966989007)) (node (lf 110620845065368920025317422) (lf 6272631656766815633428) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 18143888236557) (lf 954857688331354156) (lf 18143888236557) (lf 18143888236557)) (node (lf 11437512781245968695334) (lf 9150503893848021368884) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 14430036119) (lf 1103509465343000646) (lf 14430036119) (lf 14430036119)) (node (lf 2007277) (lf 6789149501329412243482) (lf 2007277) (lf 2007277)))) (node (node (node (lf 319495) (lf 3309863) (lf 319495) (lf 319495)) (node (lf 8338730055520019054755) (lf 128652189450304) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940565910645915652) (lf 1117010363385823296) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15101206689) (lf 7305739390291907379208) (lf 15101206689) (lf 15101206689))) (node (node (lf 1302663) (lf 3490133) (lf 1302663) (lf 1302663)) (node (lf 1044936280432214152) (lf 1026906483658555416) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 120410282221763) (lf 1117015860944175200) (lf 120410282221763) (lf 120410282221763)) (node (lf 66528037642343) (lf 6789194529629104635916) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1237015) (lf 98965375057944) (lf 1237015) (lf 1237015)) (node (lf 35737416622125) (lf 954848890426392604) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027448525) (lf 1103509462390210586) (lf 14027448525) (lf 14027448525)) (node (lf 62129856716849) (lf 7453313349478921994260) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 121506572230797) (lf 819754097288069172) (lf 121506572230797) (lf 121506572230797)) (node (lf 31339772813337) (lf 9150639001836842729524) (lf 31339772813337) (lf 31339772813337)) (node (lf 2040033) (lf 7231754255613330292744) (lf 2040033) (lf 2040033)) (node (lf 925761) (lf 6789149504627947126816) (lf 925761) (lf 925761))))) (node (node (node (node (lf 286731) (lf 3178765) (lf 7305739406784581795878) (lf 286731)) (node (lf 10805829787) (lf 1116991671687872523) (lf 10805829787) (lf 10805829787)) (node (lf 12685107371) (lf 8634085132875273601078) (lf 12685107371) (lf 12685107371)) (node (lf 14832853197) (lf 6493929528659879837704) (lf 14832853197) (lf 14832853197))) (node (node (lf 1269899) (lf 3473717) (lf 1269899) (lf 1269899)) (node (lf 99517413499013) (lf 1008922871206674443) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687948871) (lf 9150539935839179931724) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731139018789) (lf 6272559594774731063308) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11879456909) (lf 3375461) (lf 11879456909) (lf 11879456909)) (node (lf 26941055131685) (lf 119852807749656) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323595) (lf 1103496267042521096) (lf 130306155323595) (lf 130306155323595)) (node (lf 1630361895557480490) (lf 5903633724897170210836) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 18143619768329) (lf 7516389387) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170899) (lf 1116987273641459756) (lf 12148170899) (lf 12148170899)) (node (lf 14698569875) (lf 1103512761596231716) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 7305631311597431685142) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1597579) (lf 3211543) (lf 8560199070791429079082) (lf 1597579)) (node (lf 53330676293661) (lf 1116992772206690358) (lf 53330676293661) (lf 53330676293661)) (node (lf 1532079) (lf 9150539925943575281722) (lf 1532079) (lf 1532079)) (node (lf 12913148743045081579550) (lf 6493974564656153624584) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 112710479093893) (lf 3178821) (lf 112710479093893) (lf 112710479093893)) (node (lf 15503646887) (lf 119854284357643) (lf 15503646887) (lf 15503646887)) (node (lf 13356277897) (lf 1008922872280514644) (lf 13356277897) (lf 13356277897)) (node (lf 61029942616103) (lf 7674521151578461880332) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 12013707411) (lf 3162479) (lf 12013707411) (lf 12013707411)) (node (lf 103915728511117) (lf 117655261069336) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465227) (lf 1103464382010146836) (lf 5436465227) (lf 5436465227)) (node (lf 15906726093) (lf 8781343814799604269076) (lf 15906726093) (lf 15906726093))) (node (node (lf 120407194837147) (lf 981870490002604060) (lf 120407194837147) (lf 120407194837147)) (node (lf 99517816152213) (lf 7822239241346715402292) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 1103512762401538096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 7674755344256643710998) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 10000343173) (lf 3522845) (lf 8781695115361749106744) (lf 10000343173)) (node (lf 2617548835) (lf 116557561364544) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 981901273039798336) (lf 14161600707) (lf 14161600707)) (node (lf 53332689952801) (lf 7453232278088559411208) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 385055) (lf 3490125) (lf 385055) (lf 385055)) (node (lf 12416491657) (lf 126451354222603) (lf 12416491657) (lf 12416491657)) (node (lf 1044949476048404616) (lf 1035945569556414550) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 135805726941351) (lf 8560027917512914272268) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 117108525670547) (lf 3473785) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 8412526031313100505116) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 1103475377260806166) (lf 16040714443) (lf 16040714443)) (node (lf 16040943847) (lf 6789149498030877360148) (lf 16040943847) (lf 16040943847))) (node (node (lf 1279039888305635348) (lf 981879286095626284) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12416639143) (lf 8412679166894570913844) (lf 12416639143) (lf 12416639143)) (node (lf 135804653068487) (lf 1103509466014089296) (lf 135804653068487) (lf 135804653068487)) (node (lf 1941693) (lf 7305676349792728727578) (lf 1941693) (lf 1941693)))) (node (node (node (lf 1368199) (lf 3244331) (lf 1368199) (lf 1368199)) (node (lf 55528357404677) (lf 136348502523968) (lf 55528357404677) (lf 55528357404677)) (node (lf 15369543875) (lf 119854284357696) (lf 15369543875) (lf 15369543875)) (node (lf 7181475939) (lf 7453367386077380771848) (lf 7181475939) (lf 7181475939))) (node (node (lf 1695903) (lf 3424599) (lf 1695903) (lf 1695903)) (node (lf 90067113590792198824411146) (lf 1116987273641295896) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314800843) (lf 1117018059967430756) (lf 129207314800843) (lf 129207314800843)) (node (lf 1621361843598311524) (lf 7231952416195958210572) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 47832446984211) (lf 9060220952) (lf 47832446984211) (lf 47832446984211)) (node (lf 11216124826914795126800) (lf 9150566931048665137180) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027432081) (lf 1103478676466827296) (lf 14027432081) (lf 14027432081)) (node (lf 7583965233) (lf 8781478922788425629716) (lf 7583965233) (lf 7583965233))) (node (node (lf 121506840682637) (lf 98960341893131) (lf 121506840682637) (lf 121506840682637)) (node (lf 66524279136281) (lf 918834384642506806) (lf 66524279136281) (lf 66524279136281)) (node (lf 1558297154224275530) (lf 8190984947447971807240) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195139) (lf 7453277327278972731424) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548899) (lf 3293453) (lf 8560118003799113007142) (lf 548899)) (node (lf 10671579287) (lf 100064886784054) (lf 10671579287) (lf 10671579287)) (node (lf 12550758555) (lf 9150611981338590085174) (lf 12550758555) (lf 12550758555)) (node (lf 15101304989) (lf 7674521149379438624776) (lf 15101304989) (lf 15101304989))) (node (node (lf 42334217805837) (lf 3408183) (lf 42334217805837) (lf 42334217805837)) (node (lf 1368103) (lf 1117009263874179083) (lf 1368103) (lf 1368103)) (node (lf 12027736550504854511622) (lf 1008918474234003532) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1603336999258325028) (lf 7305577262904345001996) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 14026940553) (lf 3506533) (lf 14026940553) (lf 14026940553)) (node (lf 1351106279510458404) (lf 128649974513688) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 121509793849485) (lf 1103463281961631756) (lf 121509793849485) (lf 121509793849485)) (node (lf 130307900334251) (lf 6789077440436839301140) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 31338296188949) (lf 774704907143184412) (lf 31338296188949) (lf 31338296188949)) (node (lf 12550824099) (lf 9150503889449974857772) (lf 12550824099) (lf 12550824099)) (node (lf 186922681647172) (lf 1103496269055787046) (lf 186922681647172) (lf 186922681647172)) (node (lf 2007269) (lf 8781370837496880168982) (lf 2007269) (lf 2007269)))) (node (node (node (lf 7158066364012550996100) (lf 3326231) (lf 8781478938181588418608) (lf 7158066364012550996100)) (node (lf 87046200935750735069642768) (lf 102263910039610) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 102266796621982) (lf 1026922977138868282) (lf 102266796621982) (lf 102266796621982)) (node (lf 123710025195679) (lf 8191075019440519381000) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 7526974222789667537028) (lf 3162439) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416508069) (lf 1035951068658057312) (lf 12416508069) (lf 12416508069)) (node (lf 1908935) (lf 9150611997831264501844) (lf 1908935) (lf 1908935)) (node (lf 65427854647335) (lf 6272586616372495335436) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 14161207443) (lf 3342703) (lf 14161207443) (lf 14161207443)) (node (lf 6936768500368374268044) (lf 123152819290136) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214727) (lf 1103475377126588436) (lf 5302214727) (lf 5302214727)) (node (lf 15906480301) (lf 6493974571253223391252) (lf 15906480301) (lf 15906480301))) (node (node (lf 120409073868947) (lf 85769423388683) (lf 120409073868947) (lf 120409073868947)) (node (lf 9002857885867424759956) (lf 954862082686713908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672326) (lf 1103496270263746616) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577781975) (lf 6125039693076896153626) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 11074117765) (lf 3326241) (lf 8560199086184591867974) (lf 11074117765)) (node (lf 11476967587) (lf 119852807749643) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 116555749425216) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321437) (lf 7305676339897124077576) (lf 15101321437) (lf 15101321437))) (node (node (lf 1187979) (lf 3244369) (lf 1187979) (lf 1187979)) (node (lf 15637881009) (lf 1117021358502264843) (lf 15637881009) (lf 15637881009)) (node (lf 58829979639883) (lf 1008926170815397978) (lf 58829979639883) (lf 58829979639883)) (node (lf 9076870068535266394278) (lf 6494019602851450667020) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 117110136348821) (lf 3219847) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040468655) (lf 9150404801462079504412) (lf 16040468655) (lf 16040468655)) (node (lf 8781650092566125297862) (lf 1103490770423824406) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911055) (lf 6789167512429386874900) (lf 16040911055) (lf 16040911055))) (node (node (lf 88521223397525) (lf 1026915282369413164) (lf 88521223397525) (lf 88521223397525)) (node (lf 12282388647) (lf 1008905280094470196) (lf 12282388647) (lf 12282388647)) (node (lf 1761493) (lf 5460866824533992112136) (lf 1761493) (lf 1761493)) (node (lf 2023663) (lf 8560054946807259938842) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9739988966106397196292) (lf 3440941) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11611185315) (lf 963882476215304203) (lf 11611185315) (lf 11611185315)) (node (lf 15369609413) (lf 123152819290176) (lf 15369609413) (lf 15369609413)) (node (lf 15504023779) (lf 8191246156226359771144) (lf 15504023779) (lf 15504023779))) (node (node (lf 1140957193) (lf 3440987) (lf 1140957193) (lf 1140957193)) (node (lf 129204361732267) (lf 918833285130780696) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058124478226456714) (lf 1103463281693196296) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15638257893) (lf 8560117989505461846028) (lf 15638257893) (lf 15638257893))) (node (node (lf 84023517546404981246148614) (lf 112159514787864) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11879686289) (lf 9150638988642703196188) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 1103492970118201376) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 7674737328758622568468) (lf 811091) (lf 811091))) (node (node (lf 8117288054694580748428) (lf 954862082686615563) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 66524816023577) (lf 1008906378532094006) (lf 66524816023577) (lf 66524816023577)) (node (lf 122610379350219) (lf 6124985639985762959368) (lf 122610379350219) (lf 122610379350219)) (node (lf 3318163) (lf 8781587015776552484896) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 8191147095726255112234) (lf 1204357)) (node (lf 14966579351) (lf 981884780365135883) (lf 14966579351) (lf 14966579351)) (node (lf 12685107373) (lf 1116992771199991862) (lf 12685107373) (lf 12685107373)) (node (lf 8265136760400524181660) (lf 5903651732698609958920) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 81000834017453136398098442) (lf 3359035) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 10847144912192639614982) (lf 1026938372113596502) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503843527) (lf 9150611993433217990732) (lf 15503843527) (lf 15503843527)) (node (lf 128108474179749) (lf 8559955859918876213260) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7674638256168252833928) (lf 3309929) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103915728511147) (lf 1008918473160097816) (lf 103915728511147) (lf 103915728511147)) (node (lf 130305886822541) (lf 1103473177566429196) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407411765419) (lf 7674521155976508391444) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10330428896601853558792) (lf 819740903416971292) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339638579237) (lf 8634085127377715462188) (lf 31339638579237) (lf 31339638579237)) (node (lf 186922681532436) (lf 1103483075184492586) (lf 186922681532436) (lf 186922681532436)) (node (lf 8121147495) (lf 6789149499130388987926) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 2483101701) (lf 3195163) (lf 8560172056890246201400) (lf 2483101701)) (node (lf 123705863938193) (lf 1008908580441292858) (lf 123705863938193) (lf 123705863938193)) (node (lf 4765294659) (lf 9150639005135377612858) (lf 4765294659) (lf 4765294659)) (node (lf 14967070935) (lf 7305649318299359805448) (lf 14967070935) (lf 14967070935))) (node (node (lf 139275) (lf 3293511) (lf 139275) (lf 139275)) (node (lf 11879637129) (lf 123152819290123) (lf 11879637129) (lf 11879637129)) (node (lf 15638077637) (lf 1117009263874408532) (lf 15638077637) (lf 15638077637)) (node (lf 131407277777095) (lf 7453178237092054122508) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1220629) (lf 3424627) (lf 1220629) (lf 1220629)) (node (lf 8707709974640019669132) (lf 1117018059967332376) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731143) (lf 1103490770289606676) (lf 7449731143) (lf 7449731143)) (node (lf 62129856897071) (lf 7674566191972782178324) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 8043618171440365453450) (lf 94562295316491) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1499191) (lf 1035926877187342388) (lf 1499191) (lf 1499191)) (node (lf 14430134423) (lf 1103490773510832196) (lf 14430134423) (lf 14430134423)) (node (lf 8121032761) (lf 6272631660065350516762) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 13221798021) (lf 3162407) (lf 13221798021) (lf 13221798021)) (node (lf 12013854883) (lf 125351036977163) (lf 12013854883) (lf 12013854883)) (node (lf 46734412128261) (lf 1026938369496236096) (lf 46734412128261) (lf 46734412128261)) (node (lf 123710025113761) (lf 7305703361494888349704) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1695889) (lf 3375445) (lf 1695889) (lf 1695889)) (node (lf 1044936280432230564) (lf 136348770959472) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 99740291233317385788735498) (lf 1117012562409291866) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870067985174806694) (lf 7674611223571009454092) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 954862087519248530) (lf 85771235328024) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1433767) (lf 1053928081825726492) (lf 1433767) (lf 1433767)) (node (lf 12396644407632502292496) (lf 1103512760656707606) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 62129856913489) (lf 6789194534027151147028) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 86322065875085) (lf 94565516541963) (lf 86322065875085) (lf 86322065875085)) (node (lf 16577388695) (lf 9150611980239078457396) (lf 16577388695) (lf 16577388695)) (node (lf 2040023) (lf 6051162634893771505672) (lf 2040023) (lf 2040023)) (node (lf 991345) (lf 7453376403172240179226) (lf 991345) (lf 991345)))) (node (node (node (lf 1122437) (lf 3178801) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 112157702848523) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543813) (lf 125351842578496) (lf 15369543813) (lf 15369543813)) (node (lf 15772475619) (lf 8191264170624869285896) (lf 15772475619) (lf 15772475619))) (node (node (lf 2214731785) (lf 3162463) (lf 2214731785) (lf 2214731785)) (node (lf 129204361715875) (lf 98963563118616) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535388921925) (lf 1103472077786349576) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712016101) (lf 7453376395475658784780) (lf 16712016101) (lf 16712016101))) (node (node (lf 819742003734659206) (lf 119856096296984) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3959857203) (lf 7527091331768779194412) (lf 3959857203) (lf 3959857203)) (node (lf 14430150867) (lf 1103473179177041956) (lf 14430150867) (lf 14430150867)) (node (lf 2023669) (lf 8191291198819703324692) (lf 2023669) (lf 2023669))) (node (node (lf 8117414157133615890572) (lf 963869285632622644) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16711622837) (lf 100063074844726) (lf 16711622837) (lf 16711622837)) (node (lf 120410684874907) (lf 7305577260705321746440) (lf 120410684874907) (lf 120410684874907)) (node (lf 3514795) (lf 8560054952304818077732) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3260681) (lf 8781415882289246978086) (lf 286725)) (node (lf 2080595991) (lf 1008905281906409524) (lf 2080595991) (lf 2080595991)) (node (lf 172627285393434) (lf 963870383332311094) (lf 172627285393434) (lf 172627285393434)) (node (lf 999919527894007962) (lf 6051207670890045292552) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 352267) (lf 3375413) (lf 352267) (lf 352267)) (node (lf 12148056197) (lf 981901276059746388) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172895966150788) (lf 128650377510976) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8634112179769926238370) (lf 5903624713299868942348) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 5436219409) (lf 3342687) (lf 5436219409) (lf 5436219409)) (node (lf 8633913990596238000266) (lf 102258876825624) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495239061920104460) (lf 1103489669972656136) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1630363545429098570) (lf 8191291194421656813580) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 18143619768341) (lf 126452897726488) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282405043) (lf 1008900880973955116) (lf 12282405043) (lf 12282405043)) (node (lf 14430134467) (lf 1103490771363348516) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 6125039690877872898070) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1597575) (lf 3195157) (lf 8781478934883053535274) (lf 1597575)) (node (lf 18143888220177) (lf 1035927979182309430) (lf 18143888220177) (lf 18143888220177)) (node (lf 851282596235411612) (lf 102262098100282) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 105784551419033653416149022) (lf 7305604282303086018568) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 112710479126669) (lf 3522875) (lf 112710479126669) (lf 112710479126669)) (node (lf 15503515811) (lf 1008926169741606923) (lf 15503515811) (lf 15503515811)) (node (lf 14027382981) (lf 9150548947436481200212) (lf 14027382981) (lf 14027382981)) (node (lf 9003074085041038983332) (lf 6493929530858903093260) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 82814444134824463330082835) (lf 3457387) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 130303739125925) (lf 1117009263874179096) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 1103496267310956556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1062978719843958954) (lf 6125012668180596998164) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 85232590831888008332066826) (lf 954848888546885643) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103916265447603) (lf 9150638997438796218412) (lf 103916265447603) (lf 103916265447603)) (node (lf 14832804037) (lf 1103490772168654896) (lf 14832804037) (lf 14832804037)) (node (lf 7986667575) (lf 7453367393773962166294) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630683653) (lf 3440925) (lf 7674755362948341383224) (lf 4630683653)) (node (lf 123156108132496) (lf 112159514787904) (lf 123156108132496) (lf 123156108132496)) (node (lf 14161584323) (lf 112157702848576) (lf 14161584323) (lf 14161584323)) (node (lf 8265145767599913156766) (lf 6494001586253917896712) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 385035) (lf 3342667) (lf 385035) (lf 385035)) (node (lf 12416589989) (lf 125351842578443) (lf 12416589989) (lf 12416589989)) (node (lf 1712265) (lf 8486529212276024311894) (lf 1712265) (lf 1712265)) (node (lf 131407143526567) (lf 7305631306099873546252) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 83417800140907063963435012) (lf 3375481) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449485359) (lf 136347495825432) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 1103469879702585366) (lf 16040730831) (lf 16040730831)) (node (lf 13503521126143666798638) (lf 6493992585651732906004) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 15944730714125) (lf 963864884028997643) (lf 15944730714125) (lf 15944730714125)) (node (lf 11437512781245968695318) (lf 8412670159695316156468) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 16577650839) (lf 1103512763877933126) (lf 16577650839) (lf 16577650839)) (node (lf 2007261) (lf 7453232287984164061210) (lf 2007261) (lf 2007261)))) (node (node (node (lf 581639) (lf 3326247) (lf 581639) (lf 581639)) (node (lf 1351717) (lf 9060614208) (lf 1351717) (lf 1351717)) (node (lf 11953940565911115702276) (lf 1008926169741606976) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1013431976714698912) (lf 8560117987306438590472) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1433735) (lf 3539285) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 85769423388696) (lf 1400875) (lf 1400875)) (node (lf 129206375243971) (lf 1035953266137808996) (lf 129206375243971) (lf 129206375243971)) (node (lf 66528037642341) (lf 7453277316283856453644) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 30238650343447) (lf 100064618266648) (lf 30238650343447) (lf 30238650343447)) (node (lf 62126769446959) (lf 9150539909450900865052) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085573325) (lf 1103472079396962336) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584161873) (lf 7674674278363839266836) (lf 7584161873) (lf 7584161873))) (node (node (lf 88521223348365) (lf 819754097556504628) (lf 88521223348365) (lf 88521223348365)) (node (lf 66524279136309) (lf 1116991671688364084) (lf 66524279136309) (lf 66524279136309)) (node (lf 136354475983060) (lf 7305541231908302716936) (lf 136354475983060) (lf 136354475983060)) (node (lf 794689) (lf 7674593220167616217120) (lf 794689) (lf 794689))))) (node (node (node (node (lf 548875) (lf 3195149) (lf 7453313359374526644262) (lf 548875)) (node (lf 10805829783) (lf 1116991672963498036) (lf 10805829783) (lf 10805829783)) (node (lf 12685107355) (lf 1008906379606097974) (lf 12685107355) (lf 12685107355)) (node (lf 14832853149) (lf 6789077433839769534472) (lf 14832853149) (lf 14832853149))) (node (node (lf 1400971) (lf 3506485) (lf 1400971) (lf 1400971)) (node (lf 125906229502117) (lf 1026937269984591883) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027664488512300269574) (lf 9150548943038434689100) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1603338648727339076) (lf 6493920523659648335884) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 14026940557) (lf 3391845) (lf 14026940557) (lf 14026940557)) (node (lf 26941055131661) (lf 123151745286168) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 1103503963624030216) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407546245347) (lf 6124994653782087483412) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 31338296188951) (lf 9329049624) (lf 31338296188951) (lf 31338296188951)) (node (lf 12550856883) (lf 7822338316140471222316) (lf 12550856883) (lf 12550856883)) (node (lf 8043744303020015894674) (lf 1103478676869480486) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1728691) (lf 7453205264187376533526) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1335443) (lf 3227927) (lf 7305739412282139934768) (lf 1335443)) (node (lf 35736342700049) (lf 1116992772475125814) (lf 35736342700049) (lf 35736342700049)) (node (lf 1532063) (lf 9150548933142830039098) (lf 1532063) (lf 1532063)) (node (lf 123710025195735) (lf 6789122469836043321352) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 112711552835717) (lf 3195205) (lf 112711552835717) (lf 112711552835717)) (node (lf 127005875298467) (lf 119856096477274) (lf 127005875298467) (lf 127005875298467)) (node (lf 1712327) (lf 9150593983432754987092) (lf 1712327) (lf 1712327)) (node (lf 57731273252903) (lf 8559964867118130970636) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14161191059) (lf 3244399) (lf 14161191059) (lf 14161191059)) (node (lf 130304007577741) (lf 1117010363385823256) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 1103469879568367636) (lf 5436465223) (lf 5436465223)) (node (lf 15906726061) (lf 6051252713483388846100) (lf 15906726061) (lf 15906726061))) (node (node (lf 102814874558611) (lf 1008892084880637963) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916265447573) (lf 9150404814656219037748) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 1103489673193881656) (lf 1761367) (lf 1761367)) (node (lf 2023655) (lf 8560199059796312801302) (lf 2023655) (lf 2023655)))) (node (node (node (lf 11074084997) (lf 3178785) (lf 8560181070686570725444) (lf 11074084997)) (node (lf 2885984291) (lf 117656804573248) (lf 2885984291) (lf 2885984291)) (node (lf 15235342531) (lf 1008922871206674496) (lf 15235342531) (lf 15235342531)) (node (lf 6510338081) (lf 8191102041038283653128) (lf 6510338081) (lf 6510338081))) (node (node (lf 647199) (lf 3539277) (lf 647199) (lf 647199)) (node (lf 15637880997) (lf 1117019159478976523) (lf 15637880997) (lf 15637880997)) (node (lf 1663051) (lf 9150639020528540401750) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 6272640659568023879692) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 117110136283283) (lf 3506553) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702699) (lf 810733702350274588) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 1103478675795738646) (lf 14966972615) (lf 14966972615)) (node (lf 131407411994831) (lf 7305658332095684329492) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1279039888305635340) (lf 1008900880973791243) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12416639127) (lf 9150548929844295155764) (lf 12416639127) (lf 12416639127)) (node (lf 122609976533143) (lf 1103512764549021776) (lf 122609976533143) (lf 122609976533143)) (node (lf 1810621) (lf 7453250302382673575962) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1630343) (lf 3260715) (lf 1630343) (lf 1630343)) (node (lf 10773132750418740527108) (lf 136347495432203) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747289283) (lf 1117012562409111616) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778806307) (lf 7674728314962298044424) (lf 6778806307) (lf 6778806307))) (node (node (lf 1695919) (lf 3490135) (lf 1695919) (lf 1695919)) (node (lf 90068884478223274941366282) (lf 819754091852234776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314768067) (lf 1117019159479058534) (lf 129207314768067) (lf 129207314768067)) (node (lf 1621361844068098150) (lf 7305739392490930634764) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 47832447049751) (lf 4295163915) (lf 47832447049751) (lf 47832447049751)) (node (lf 11216124835161333678096) (lf 9150593952646429409308) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709085556881) (lf 1103483074513403936) (lf 123709085556881) (lf 123709085556881)) (node (lf 974947) (lf 7453367392674450538516) (lf 974947) (lf 974947))) (node (node (lf 103914386137229) (lf 98965375156276) (lf 103914386137229) (lf 103914386137229)) (node (lf 35737953542169) (lf 954863182198341686) (lf 35737953542169) (lf 35737953542169)) (node (lf 1558297154224275482) (lf 5534689829625983565832) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227907) (lf 7674638256163890004000) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326221) (lf 8781478932684030279718) (lf 77978150488493595035746308)) (node (lf 1302683) (lf 918834388870463542) (lf 1302683) (lf 1302683)) (node (lf 102816351084699) (lf 1035927977370370102) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832804045) (lf 8191029983444245594120) (lf 14832804045) (lf 14832804045))) (node (node (lf 80999653353768227677749252) (lf 3424567) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 56628540203047) (lf 1117009265149542484) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768159698950) (lf 9150593979034708475980) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603338648727093284) (lf 7453151215494289850380) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 11879587985) (lf 3539301) (lf 11879587985) (lf 11879587985)) (node (lf 1351106279510458380) (lf 7516717080) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130305886871693) (lf 1103464381473275916) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307900137643) (lf 7231799298206673846292) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 31337759285257) (lf 810733703893778460) (lf 31337759285257) (lf 31337759285257)) (node (lf 12550824083) (lf 9150539918246993887276) (lf 12550824083) (lf 12550824083)) (node (lf 186922681647124) (lf 1103509463195516966) (lf 186922681647124) (lf 186922681647124)) (node (lf 2007253) (lf 6272631657866327261206) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1089541) (lf 3408153) (lf 8560199074089963962416) (lf 1089541)) (node (lf 87046201075363972919820304) (lf 954865384644313146) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35737953509409) (lf 9150611983537613340730) (lf 35737953509409) (lf 35737953509409)) (node (lf 15101321431) (lf 8560009900915381501960) (lf 15101321431) (lf 15101321431))) (node (node (lf 7527046280383705464964) (lf 3211591) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11208532105) (lf 1035951066443415563) (lf 11208532105) (lf 11208532105)) (node (lf 1630345) (lf 1035944470044786772) (lf 1630345) (lf 1630345)) (node (lf 131407277777123) (lf 6493947545257412608012) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 12013756563) (lf 3482023) (lf 12013756563) (lf 12013756563)) (node (lf 8707709976289488486564) (lf 1117015860944044056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989323) (lf 1103478675661520916) (lf 6375989323) (lf 6375989323)) (node (lf 1067481769849749676) (lf 6789122476433113088020) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6862900449933387776138) (lf 1116978478823964700) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9002839869819446395028) (lf 981883680853590068) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248672278) (lf 1103503966845255736) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781943) (lf 6272613645666841002010) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221601413) (lf 3195173) (lf 8560226107782356140102) (lf 13221601413)) (node (lf 12013838499) (lf 119856096297024) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 1117009263874179136) (lf 1613893) (lf 1613893)) (node (lf 123710025212113) (lf 7453250292487068925960) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1187975) (lf 3260753) (lf 1187975) (lf 1187975)) (node (lf 15637815433) (lf 1117021359777448042) (lf 15637815433) (lf 15637815433)) (node (lf 99739700883462732043010058) (lf 9150612001129799385178) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8781695141208057757862) (lf 6789167508031340363788) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 117110136283269) (lf 3416479) (lf 117110136283269) (lf 117110136283269)) (node (lf 11745452199) (lf 837755296893321244) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 1103492969447112726) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 7305676346494193844244) (lf 16040911023) (lf 16040911023))) (node (node (lf 88521223397517) (lf 1035922481624170540) (lf 88521223397517) (lf 88521223397517)) (node (lf 12282388631) (lf 9150593965840568942644) (lf 12282388631) (lf 12282388631)) (node (lf 16711868629) (lf 5534653800828964536328) (lf 16711868629) (lf 16711868629)) (node (lf 2023647) (lf 8781415875692177211418) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1188959098322862084) (lf 3457325) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12148056227) (lf 963882479772155980) (lf 12148056227) (lf 12148056227)) (node (lf 13758931077) (lf 1117015860944044096) (lf 13758931077) (lf 13758931077)) (node (lf 15772459235) (lf 8560181037701221892104) (lf 15772459235) (lf 15772459235))) (node (node (lf 2214731789) (lf 3473755) (lf 2214731789) (lf 2214731789)) (node (lf 102815948431523) (lf 1008905279020367896) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634058123378647646346) (lf 1103464381204840456) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712016103) (lf 8781478918390379118604) (lf 16712016103) (lf 16712016103))) (node (node (lf 84023517546408279848181766) (lf 116557292929048) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 97318457409680) (lf 1116978477548830748) (lf 97318457409680) (lf 97318457409680)) (node (lf 5839167571) (lf 1103496268653133856) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 8191246162823429537812) (lf 811059) (lf 811059))) (node (node (lf 8117414157133615939732) (lf 954862086377865268) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12416639157) (lf 1026920777310011446) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066955) (lf 6493920521460625080328) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326211) (lf 6789149506826970382372) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335429) (lf 3260687) (lf 8560081977201117233194) (lf 1335429)) (node (lf 1826975) (lf 1008906381149601846) (lf 1826975) (lf 1826975)) (node (lf 12685107357) (lf 954865381221597242) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 6051225685288554807304) (lf 1826911) (lf 1826911))) (node (node (lf 81000834017453136196747268) (lf 3391803) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 10847144912193109417990) (lf 1035945571099918422) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15503909063) (lf 1035940071998275660) (lf 15503909063) (lf 15503909063)) (node (lf 9003074085041039229124) (lf 8781316788803793485836) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1204243) (lf 3342697) (lf 1204243) (lf 1204243)) (node (lf 97318390292621) (lf 112157702848536) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 1103475376589717516) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 129207851638955) (lf 8191029990041315360788) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10330428900450345582600) (lf 85766202163211) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1387139475112869924) (lf 1008900882047959084) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14295916741) (lf 1103490771766001706) (lf 14295916741) (lf 14295916741)) (node (lf 8121147479) (lf 6494019608349008805910) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 4630585349) (lf 3244315) (lf 8781532985775163473976) (lf 4630585349)) (node (lf 88521290514576) (lf 1053944576715079738) (lf 88521290514576) (lf 88521290514576)) (node (lf 5033730115) (lf 1116994970223247418) (lf 5033730115) (lf 5033730115)) (node (lf 14967070927) (lf 7453223270889304653832) (lf 14967070927) (lf 14967070927))) (node (node (lf 253969) (lf 3342663) (lf 253969) (lf 253969)) (node (lf 15637815463) (lf 123154631360608) (lf 15637815463) (lf 15637815463)) (node (lf 1908933) (lf 981902374027870294) (lf 1908933) (lf 1908933)) (node (lf 131407277777063) (lf 8781343810401557757964) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 29139004497941) (lf 3473779) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488437388) (lf 126451354222616) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449862223) (lf 1103496267847827476) (lf 7449862223) (lf 7449862223)) (node (lf 61030076833839) (lf 8191075026037589147668) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 8043618172539877081226) (lf 94567328645164) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 31339772698647) (lf 1053941275965259828) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967038151) (lf 1103496271069052996) (lf 14967038151) (lf 14967038151)) (node (lf 1693419988264484920) (lf 6493992588950267789338) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 7231862348606289805445) (lf 3211559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15235080355) (lf 126452897726528) (lf 15235080355) (lf 15235080355)) (node (lf 55530505150469) (lf 1035945568885194816) (lf 55530505150469) (lf 55530505150469)) (node (lf 15101305041) (lf 7453277314084833198088) (lf 15101305041) (lf 15101305041))) (node (node (lf 1302667) (lf 3391829) (lf 1302667) (lf 1302667)) (node (lf 1044931881714614408) (lf 810733698323546136) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 113813212455107) (lf 1026943867859796064) (lf 113813212455107) (lf 113813212455107)) (node (lf 1908841) (lf 8191120057635816423436) (lf 1908841) (lf 1908841))) (node (node (lf 954862087049461892) (lf 94560952975371) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16040452263) (lf 85769423683612) (lf 16040452263) (lf 16040452263)) (node (lf 12396716465226540220432) (lf 1103469879971020826) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129856913457) (lf 7674638249566820237332) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 103914386186389) (lf 94567329038380) (lf 103914386186389) (lf 103914386186389)) (node (lf 9076626847213796245654) (lf 1035926877858742324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843413) (lf 6124949611188743929864) (lf 1843413) (lf 1843413)) (node (lf 991329) (lf 7674755346455666966554) (lf 991329) (lf 991329)))) (node (node (node (lf 1187977) (lf 3211569) (lf 1187977) (lf 1187977)) (node (lf 125906229436579) (lf 112159515082828) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377247941) (lf 1117018059967332416) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007363) (lf 8560199052099731406856) (lf 15504007363) (lf 15504007363))) (node (node (lf 3288473609) (lf 3211615) (lf 3288473609) (lf 3288473609)) (node (lf 129205167022243) (lf 1116991671687872536) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921869) (lf 1103473177297993736) (lf 44535388921869) (lf 44535388921869)) (node (lf 1908965) (lf 8560181039900245147660) (lf 1908965) (lf 1908965))) (node (node (lf 963857191810515078) (lf 123154362794008) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3557187619) (lf 9150404810258172526636) (lf 3557187619) (lf 3557187619)) (node (lf 14698586323) (lf 1103475378200330276) (lf 14698586323) (lf 14698586323)) (node (lf 2007267) (lf 8560226080294565445652) (lf 2007267) (lf 2007267))) (node (node (lf 1302559) (lf 981883680853491723) (lf 1302559) (lf 1302559)) (node (lf 136351858475188) (lf 1116992771199598646) (lf 136351858475188) (lf 136351858475188)) (node (lf 999920078253867210) (lf 7674512142180183867400) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3547567) (lf 6789194542823244169252) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p42756 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e6484d506380da418a198c3310fa145361b0913c80e74534039510580d644128d4c0850246070c0d251a78d0600d28d2c72d0fa1468e4468877926e21da8d0c6770e4d07d6035820f02f907ce0fa87cf03e5467e2ec8246a33b46740e281c31d2d467676481c71e7501ee07f807aa337084c32d8240894b01bc2525199877e2192463c8a9118d20ee4a9883aa32f020c07c83130086025a8cac031090d464e3f28238a323083c07850758066121a673c08f20e9207e3468ce68537019414d40d3903e034a8c7c11b0a8603c28c6c11b23171514078485d90ba026a8c4c0612225461e3b2855ea2f301bc8bc5185916a20028c1c83d116d46063258560a2c711048b1511ba236034a879c34921e545fe08d917aa2fb22dc461c955118545ee047834f01e113d604884f4a2f317140bf481980c2034c40c8953100201dc0038956a23b192c31448b981a644740b9481d81a6206440e8953128a200445c80750012123a8b9c0d3103220744a98945100222e48b9848e89f3024427c517780da0d44078517580c245ce0048076a2e300e404d516f81fe14d43f8516d8a5a01842208490a2d70184248516991a2157a411c82301a5459e069881912a6200403b516580c206340b951638e0a1372842c64d2109458640288d48fe301843f850f79032034a4abd0f7053524ee4ab893b0ef5455e0309156a2bf2014440515da1da01ea8adc0fd22b3018403d5157807a01ca8aac18d01fa0d1443251538fce08d2891c061007e01d2881c64d0ac121960309123120a219414c8011000e440a891c061101220cc891511ba2360a7a884c01701a644243f64871920a21c28a8c06b043a17040bf48b1928a22c28a7c129227522fe45488bea1c7438c89f485d90ba034a40dc81b01a542160698561210a2062413c03b00c203f40e18075104e051a8a6d1390465452e03080f5012e01d48a4c8051021451e2bd86210bdd0bb604382ec9113255c444489f92ae227a8a2c8db1152205a40ac871120a20523fec7fd11c9208641080d291bf255c46f514386fa0e828a0c37d080d44fe1be839ea1d7042c8754827904e2554401513d8a8e03c23fcc1090ff144ee035821b079e05f2890c37d224121a64a9886890c32514430513990a220164a28804a26f018c069911d02f144861cf90db080d22764ac889c90d721ac890836c911322241cf480f92aa203a877d0ef06d944d634890fb8ef643ec486512d92aa21aa88dd11b10c1445e032912c90bb20644a9880c8ff3022c02580b28feb22fc06987f910451fae42e88650fd61fd440088bd222d44ce40e80d28fe3034c40c881d0fd61fc440088b9222f445c03b5131928a22e2897c865120a22f2896c251053544ae0f3823ea25311042d98496a24f04643328246a24b196c123512380e600140b8512192aa21fa88fc0910a8203c288cd11901a520be4a2882ea23b20bc88dc9451039446640f909d02e1220e3fa8882a22f002424850eb8116079c875482b92a620aa88ac063007a03f40c6911380e643b606990ed100121064988840a1ff43fc42e5111840e05c2887c43706d544364a9885c907b255441e48b592a622d2885c1a701a620f4884c9551035441e4278234837702340dd5105825205f2418c8311262218a881c17100e6440641590ff92a6200287ec955104d43ee4ac8938a1eb023c87a50958122425287cc7f510c9248e4ab8922a1ef219406987f5104143d61ac8304837f02340df50f384a20a620dfc131037d43c61b590ef81a621f4876c953103143ae02980b2a1d316ac0af489b811a06fa3ffc7ff1135436e86d889c929f097412f87908ffb1ff44a750e7814e14a2872c1a30399438e4a490e192ae222286fc799070e0ed286ed0970069224e4ac8892a1b7256444350d98af2165a86bc16b078d24f649e877a91e7211c470c94b11c123c6478895910891fee0b585ef11e61fec47585b691f323e448588a4a1ab2374869c95911e143460d1840aa19f1dec47a894b1279433646e88e992b223a2865c3a12193223c863c7fd11ca165a862c8471117252c44550c38af617ba860c02f00621a1a85fc61b014e08f40fc50bd84c60d6c18150bb8f4e05ac2db50b986b20c0285bc357060542d6396860d09d2147a859c5770b2942c612b8255083142be20c808f04aa0d64181432384aa0c8c1804c9f8a9e327a856c5cf0b9204ea855c6132153084412050a7875a04b40ac50838896420a64fc5bf2119326e0488549089613e264ccc9919361b843738ca0993732943718c9e9933327464d86e5193142960038001068a0a6c851c36d10ba254c43e50a1883a106284fc8bb213b24c441846c18d721b043c8509b88360e241d9509981c603a401a509784ae09643c850958a9613e2849c55301e14246097858ea11f184c292508d8426191a47ec95311f9422e094815a8493184c2944243849203641215089822e0dda843c55d116a42164a988d0a10702442a484f08cc7198c3e846578cae1f42840c79905121a9a83fc091088a142c2a084f0a0fb0a4413f8034a0f7186c21287d0a0f3186c3e850778e2641d61ad8304a0e7096c180490f92ae243a838c6130fa141be26985f2a0db1b3c831506b8ad215c40785069827206e2833c5810b0600d2832c3810809418e12d835705614186310905f8af617b282ec3690629) (q (ReplayFast.packedGroup 6 0x1834302529f80ae02d294ec80f116d4a6e220929989224a5e8c28076a4ef153c10685c924ee17e411e8646a52b084c08c918aa527018c2d98943213e05e2948c03f251f03fc03b528d8cfa1c82945c61503f94a2601f8491250f461403a52859e0a1acc77e4ec9a50a38cc07a8ec8a50b03f407b8de8a507012c05a52818a8e1d6293fc13103e949f62c285fea4f7085409881b6a4f31cd429352778bf241a293ac5bd0bfd49ce10a817c8c5f1614304862f0bfd49c6095820d03aa06da937c0fb008a140c04d51a18e564682936c1b7037604e42ff486b861a093c435512b822e44aa331c20f048d0cb687581e700a60cbc196832b048648943cb8662a34f1a148d3526b806204b409784a524d31b143658790a4cf1f441978376a4cb18643e8521d84124872227c7b30fb51136227844d0f21498e45f848ea4c3056c92fc42307651fce42d87f2a4bb43fc14d525b807a01e292cc15f0c3207e28e6c32f2399495e49688f50bd949561a99088a4a715e42f652518b8a0602927c24d22ae43fc14c524d870e0eca925c54f09494926298890aa48f01ac10d80f0a48b0d4c1bb52438072140c03a9241a292026291fc21d02f948f61aa8376a4771cb439352398cee1a7a91bc21b06a60f3c21a519180d6464291ac0eb047d48ce07a803900e948c61a59132a45f17a40d4522d843e10d2915c10d06560dda914c211047d489e1a9821f2319424e10f9092a44b056c0b1812d0765488e33e8726a44310f4247521f8b5e05fa90ec53b12ad486e4548866a43304a40c2514d843601ac8a65217877e444290ac29b002a1242909c3dd07ae1e42908c3450d5a1d7c3a2509386c2424a89cd1390469483e1be8404a41b140c04c520b877a10d2119c7e7046548264008076a2a7454c11952078012123a902c7930fa1428e1a286ad0ebe428c14d52038b6605e2883c90b220d45a64859168a403229c3bd51ff805e0a4a8fec14b04ee00d28fdc9050e8d47e68e88434a3ef17741ff51f5843617040c151f38e4e19dc3428292a3e3110c25251ef900245628f6c251221a21a414c82f123d70ef48de51e9a1f220248ac51e7880206928f2c6170fa1478e84b8292a3c301dc8efd0ff21e5477601e8076a3b71a7417151d98f321e4c1ff51d78fee221a8eac6af2206445a8e9c4350f6247461b087daa39f10f424851cd8a3602da8e5c7b10fb5472610d9104a38f0fc457e51c586c20ce62a880f0866b0ce43e6833490d70d0c43582eea38723442ae51c1a1e620c488851bf905644428dec401086946ee4028074a373043c28c80b6a36f20148ac51b58e5e0cea8d9c1c10ff146c61b687e506d546be8808074a35b025c8948810a35707ac0f687d0889311242238790a31f0154199851d016d0cc61998330a2e30824485516f80ea4404888516b8f62459631b87daa2c7224c443515581fe0d0c01e830d049e0bbc894886ca29706348885129900a01da88dc299222b43e44048076a20744bc248407b80c201ea42ec08310b9255e0328956a1ef019488d50ab820e461a4acc08922dd1fae03387ea92ab080c88a4953820215724a5c531220525160449162928714dc89448278246209a4a0c083229524fe30d90aa927b01bc8c749378406459249ac20322a924ce297916a9263020c8b8407780c201da03cc06100f101d60308074834b02140d2429980ca0a6204dc0830135027e041809e85df021c17741a7810a069a0d4c0850351124e03384928923019c24840978106025a26cc08909b1123e033848e892f019c24b449580ce125214ec06505390a8603282a0853f019414f417980c605e20b9c06302e505d6031817482ef018c0bb417180c605c226bc08909ad136e04484da8133020c04c409d81060272178c08705e1137604484dc925b252c49e48ed929623b244bc94b112d24464a589108fdf25143f7491b928a246a42cc94510b120a64a288289217254c87b47e992a61fa2460c953125922ae4a988c0824f22ac09348a79156229a448c8ab112121ee455887a909b22ac4264839915620e2477c90b11dd239648588e4919b242c466484b9216212a493c937124d232e49b88ca922724dc48947f792b21fda490c959124122a64548934923f22a448f49079152241a46dc8a911b522ce45488b2920b2414499491d920a247242dc90510b5240e498890290a724c442947ed92aa1fb2457c955115d215e4aa88568ef7250c3bd493992821dea412c93f0ef51fde49c877a824f209409340178fee005a3f9c7f3002d1fbe3f780168fdb1fb400b47e98fd2005a039c0fd00c201ca879c06521e544460928063222146a610091a8a17b023c85e50b7811e42da85cc08f2171327e32d8c9ea14f01648534323811e0c8a278c09109e102ee04580ba816f022c05b46a18f2a1a821dbc799076d0ee63cc83b8a0db01b483644f3812213ca27bc09109ed0ac603682b08613023c1844301811e0c02181c08f06050c160478304a0e7023c8394307811e0c1a83bc08f20ed05f6035817c830701ac0c1418580d6061205ac08b016902ce04580b28173022c05c418180d606020bfc06b02fd1a7e3ca869e8d4f1e5435346a38f2a1a8a352c7950d4916b63cb85ac876b1e641da43bb8f320eea1d9c79907651f0e3c987c2a0d3023483441b9811a06e20dbc08d036d06f604681bca137) (ReplayFast.packedGroup 6 0x1e42a01c5fb21052f1e02d85ab090d2d8e09a85cb03092d3621281f9251604ac44d4b2399061d346434ae58a9a1c6422984f293e74b2c9fb4773924e23da3b7c79d0f3e1e843b9876f0fbe1f743f089f31256229c63a8c6315ca18dc6368bfd0c124c2421581a1080e309a572d16b06c2299c6418a6b17fa1d543a68433085603c46438c27080a101c17481a103462e2c5af8425014a185496581f893e731d463189f322d60d8439c8a67190629ac5fe87550e9a10cc21580f1190e309c383870909a6133c1748c471716184c2b780a90e6a14924f9d16b0e72320c636874d0c5e321c26787068d17221c44887f712a21a2c3df49a5934a27cc572814316c527ce09f81451645269657c8b4d02822f1a4cbc9f3132e050c4d249f3828204fc4f954018bde23c647881cea7cf02549f353ff8f5e1f6a9fec57d27f71ee43c853f98cda1a3a3b8c7710ee6432a9fbc6150ccd4fd6108933aa7e71f343e581f903ee014c05b53f189d2149a9ecc67527b14c0e33693030e0d4fbe1c6814f07714fb639d86710e0d4fae212873501620cea9f4c46d08fa00d29f3c1d311e6166a8cac01d23294f9602b80baa44702440479222a7c740148078705202d4bf697e8916a4bb022c0478733051e0cf2819d25d00ed40968128ef5061e40ca9f0c8dd11d216da9efc2e902d63e129eec14126154f1630993c4a7b719f43a68728a7b31bcc34f53d7941e05144db53d5827a165a7d4c091011a183c3014ea99f523ab427e8ea89f5313fc2808fa8a7a71eac3e153d18f521c043e153c58122022c39693c4a79f116c9e6c939279723942ca53c991ca24e29e3c61b0a493efe3048fbea78b15ac29253c38d224f06489888ca77f0a1419a53bd86f604fc1d053bb86f60e829dcc5390e92241441053b79e5e071474453b58cda1a429d9c2e91e513efe048808d0c66180a794c08f1e523efc0e281c71e653efe794808b011e3a340e18ec49d6f022c047808d034602547df8eb7061a3ad29d8c4d30e0d4e8626985ec93ef0e0486b49a98122023430593a092f726a44fb8965028a25ea4fbc141027e27da4d4c95d1336050c4d453af9e163a0c0e28f0ca1af1e9c86b53ad8f4e05ac0a085b7275743342cb53a98cda0ba4269870ca74f15e40a190caa74b0e849d1c89111cd496604580290036023492c81f29f7f022c047808d1d623ef41878fbea74315fc30246b78d6e1e429cbc421272d4e7e174840b0e124e7649388a2a737244c3474f298116023c0468eb51f6e0724794539980724a6e29a929aa72f0a0419e51bba37621429cac03900ea452449853938742458e8b183c6947b1f9c51e539180ae02da9c7c26104c61e429c6c79104c610629c5c087068620829c4d301084a02d28bec5350882125c8be84dca70f046c2b9538580ca09343f453838a7211043598496a703049445c537f89e613e43069308a6fb022429b890aa6f703e40818dda84df09341375379821a0c7c05b5377842e10540db5375822e4dce10880f08a23184c28887d0a6e3045c9b7c21301e14db61a7831b26d70954180536984220d4c21a53679dea01047b5519f8422467a9b2c58525bd4d8e3368694a6c3418c16f535fa67603c40468418a6bb13fc27e8e92a6b71f7464353598fca33c29abc7e519b94a1e943848ea6ab1ca439684f0a6a704640858e98879314bc94b849487870f0c3b983c8a6a30c34176486b8e0a21aa9a7c03909fe02629a6c6b309294d2e2f584d6902b0c3c40a534980b2057a40ac097102a0bb28fbc6cf056145963c48211077a45941de8211048e036c21a838923ed4d1e420881301314d161038125034947de1de91f6a687175c0af5165a2ca0e242ed83fea68345842af533fa376204299ed149012d4cee047835901e14ce664d9083266f1cb439153358c1e07ea999c137082618f444d533182420494742451b8a3615ca997c13711354cb63f688029173018c45c532b80ba00d2994c24f06220bb28b2c43506c24592993c67f264b1edc3c853238686093c18682eea64314f43558490a63f1d941b7531d8b8a4c6e10a813103094c661c3842307694c5e10b841506b210d298ac41521714c4e1979311821a02da987c61b016207f2986c66b0d214c2e2bb8596a26b19ac89a53098b0a18020b1c12b036d05760b1801d02b94c1e22b8594a60b043c2b953038d1e24444925301821e02da97fc7850d414bf6448839ea5f71e3435252f989d218ba97bc38908314bd646f890f0d1e1dd42ca52f38afe16b2978c7b90ba14bbe1c383b6a5db248443952eba1b6450a974c2fb21414b9e47088a0a5cb19dc39052e38c1a13a42ff52e18c1e4b7e0d98600a5bb021404492ab0af24b6e47a92d991c2165a96bc4750a514b5645788d282a7054c2d652d38cf619e401a52d18afe17fa967c7870bfd4b3620e87d0a59708f411d80f0a59305541dc52b986d20c5a567c87711452b361b08758956f2b3495c8ab70bca2b3a963c14503a14b1643d8318a5870a241d952c1913a211295fc2fb0e454af633b86a0a5770df420552b98fc62b3295bc25506054ace044808325654ad60448087255d4ace2ad8506a5630214041822d039d2b3e3ee8acea55f19b438652ad8a9a1d62955c5790be54aa64658848a54f019445e913121f244cc006829aa54b022c08580f0a5471f343e7851ea543))) (q (ReplayFast.packedGroup 6 0x51ce396868309ce1c82a38c253056151be17d8336a8db015c0595109810a0494103910890bb10f42978503008a49bc42e881102d251ae898848ea8371acca0d54698c3607f2a33c81110b209c2a32c6170b59518e3c0877d0ba151860eb80b4a8bf15e42ca545d90be0a6aa2dc6330ccd51662fd81b88cbf197c3e84323881a0c8a9c5c2ed10e24e2aa2bc3bd262d1ff62bc87fca8ab163c3c85453841651462d98172a89f0c4c1268345289e204442c886104de0a641cd83bd07fd513e1898096a89b082c0b8544b81fa01d2a21c20301fa510aa24c1c928911fb604382510fd9512607b8098a88f1a7c3c585aca88b1abc1a28103254e125c00780152849510e0c69381a27201d2994c80100e94a66189809a929b25347c85117920e20d283cc24d053141961749064a04701bc035878b0f0a17427dcc18d1e713e56473889107493e463b787be8ffb1ff42ca4f8d84a2255a7c3c34926513c5e13583a527821a5a787c349222d3b1e73d85011bd538ae89c915693d31e5439889e895832b043ee8aba9c3b1efc3fb89469c2f22ec898909d2266002c0b94df58cea1a8254cc79913d11b6e87083a48daf1b6c3c286d694bf039406b8246943f408c187902e8b4f169c3e84a1994323ee40e38ec6943307240e18eba92ef0934a12496d8882135a484c207270120c63ef87e714d91fae3f58df31baa07146f847eb8fd6376c0e38e1c8fd707240e18dd88ca7005c45f849687831c042ee83c087f30fec52f43c18bc6194c4bf943502d60f040c880e501ae091c01180190fd60fe44188a1887f31f9c50883f9085625b23f5c023003220c450f46538782039406b897f048e194c2ab806f00d224243f581930bc613344bb845720f2293e3d3857727c216623f5c10100de01b40358f911f263e347c3852f0d5e1fac5488a4f05352a4600a80072531242632983c10202039406b897f048e01bc036806b12123e447c98f8d1f0e14bc35787eb053e293e1a687d91f29242607280d712110f0607280d712fe091c329855700de01ac03483c11c0a1ea483c87c30bc6133422b944300d601a470c806f1c2201b470486af1c2e0ef43d38a908783039406b897f048e194c2ab806f00da01a478b83bd02d6293c54c90790bc613346fa8e371c5638c422b87a90d5e0f04548cf0f15213c5e07280d712fe091c037806d00d2008c00c94451c6e38ac71887a90d5e1f0c1fe83fb13ca28942f186db1432057c0a18f16a88b039406b897f1213091c01180191212178c418c3f902be0fec418544387f62422501c41f1405510601f80752687118c987c8af100520c6035806910613e861748fa0a5fb200445a848ea5134a7404c515f91b643362ae8a9f8fc6157a548ca2515222a7c2bb816b21993e2e3d487c293171ccc3e847ada2ae200414b890a87f31eb41fc898a9e7f10f49444f1fa3ae0e7a786d2fd261938d68af836c9beb039406b80690462091c71a4831832e20c46fa8df91c1f063c6f74df580d601a40ca8ab5830e383a418c06b032e01a47028df3031638ba0cbc197033206340c98f14832f065c79b81911e19065e0c481971f150a86150883102f12a2e70a81871bfd297e3d687c28ca7194c4bf4a37884a4c3a501c60f036607da329c65315164f441fd87a90f820ff4037806d00d2008c00c8909146e08c45018a5f0bc6057c4bb8f3f02862ad47878e0094bf01b4035806900460064704818702d637d49a18a98946f4f443e0865315160ff40368069004600644f58f1f14be178c0af8977146e3cfe0378069004600640af8977028637f43578e029e3f4f441fe87a90f8227ac3298a8b00de01b4034802300321b6c2f1815f12ee050c3ec8e009213287c1188a108ca72a2c07280d70f524f443e0824707f60ff40348e351e3e17742f1865312113c7e034806f1c6238dc0368e2b0d5e261c787c7d90db52a2e4bf93d10f820ff43d483fb0bc63c3c48485dd0ca527e687083a092132a2c3f38a488ca7008c00c815f01ca035c123806f00da194c0a18f391e823cc43578ab51e2e1b6a329c9f9140627942bb8653121242ea78bc7d91e7d3c3e011801927a20ff42f1815f01ca035c3e0824701d201bc03580fd0bba3c3c4bf818d032650fc78c8f1f097615cc3238f1709f600fc94d80771e36200c2fd850f101e3a0c9d780989e1f25fc037806d00d606340c98f0f1e321abc790543f831a064c78e5079953208c45274a37828637d24f4c42320f12266477889892d328dc4f4814312d150f630787d092db293c4b689eb146250ee0a1942b28734e8c8a1497792ee2a2c1188a48a86f1f9c4b650cd8b6e43342ca52fb8e660a3c97d83b2931701b4035838707bd25fe4c587e312fd50d654c87e7149d50ce037806d286319d436c4ab5956a1f9c52f490991d22422a17c13f275d50b62bb942b219a42eaa15c143261509ce12688b7117a215c87c891d04e60a741f386eca853201c45d848f001201d2a13c71d0e3e1b4aa12c34512ad46660c89198a8471fac14d54218f161e3c132541f842a45e2a0ec24d28370d3414d54198aba44a689488d495c719f43944adf95d22b8c1f88adea82f03b406e8246a82b1d3c33e86d2a827144ca08c44509e1503e1a380f9226517e62fc889aa81b107c83c540b8bd606a240ac34310295026031820b1041501e2c3940588a6) (q (ReplayFast.packedGroup 6 0x2ab432585f08c9f02140418087136a02ec0e780550c9a3fea198c317141225cc27d80850112020c0438ad30662193c76d8ebd0ec2277439b88cf1146271c20a8a408ec3020c04380891db625cc05e8003018e0c2c399832706422b1c7658ee7256a0db44948881119a2014284868d1e0601dc2658de88c9f0cc450483170ec22b4c4b984fb0f96021404489cb13ba1cdc4678849114623dc4e38a410c9e26d44d98a0d155a17cc955857b15261754551464f810a020c0e781d1028a088409e8a9314ea15043338abd0c9e19447834a7589ea13cc2bf84450b5926ce0428083216e29cc077854d0a920c0c182803304c613dc0d986011d663afc75d8787136529ce27a84f30066114496f830690f71f2c3ed8787082a1802385c6b328450cc650483170ec21f2c3858331021e042c333887a86632b4c198897309f61f2c0428089272202e405b805313ba1cdc46788a311ee271c52089c1155a17cc95585750b5a2a4a4e0c1b30c050cc64b987cb0f8a02f400180c70112020c043830b0e660cc41978329158e3fe480d92b512520db446688810a1220143468077205a132c72b470b94120c5c3b08ad312e613ec042808714ea037427a84f300421c2c4e08a73017529d6569897309f6021404389cb017202dc00f802109ee13cc077830314e728344ee87371482233c1be88a3081528363e687cb13c306cc4e9c6010f1e10624e5cad30e171c2c4b949c7810a021c95d49c181b60374181803309e51d8618b8ad314120c5c3b049b38d661b7455b476192e6187c38584fb010a02244ee8737119e23dc2f887611559233e0448083010e21dc465892706321424386826708ae19a433886a30dea2ada3b0c76115b6179443dcabd0fce29a23b0c7df0c662af2385c08901061ccc56392b512522334284845b1526177c2f18abd0fbe2b6a18bca090ec21c2c18b80850112187c43d85f115561f8c319877490f70c5c4b988f711964acc4e087748e171d8430f808501121c2c2f888f7119626ca385c72b0e5e1d8450483170106021c4d988cf10f61f8c3ba86330e16274c4e549b3941225cc39580830112142418b92b30eea26cc4e385e50fba2a524d9c973062e4acc2ef87748ec328243b08a0d062e021404387e514c628cc397872b06fa29cc567840a8ec325cc044808313661cac4f0864914ea14244e387e50ec129d64d9872b0e5e233c43d87e514e7020c04389bd13a629724f0c31713c126ce18b89731366298c4e0877525664aa495849c1862e2702506c3170f9a1f2c50681b30c02180c3c784190e2e29ca506c31712e613ec3f18775141a29d24e3c45b138d29d618b8a738fca298a506c7cb010a02240418087141a155c3338a730e221c4c76d81d71f9d29ce3e58a0d0aae199c11e872f0f9a020c04387db0f121e14216837714ea10645398ee30eca3b5253ac0850112105438b8fe30eca3f62506c72f010a02240418a0d0fb64ffc3c487850f662adc2168a75082a1c5c8318ebd1f8e3f7c7f186b32602043c7ee801927e6150c9fa4a75956e1f3404180870e52106499c8a731dba3b8c76c85410d664d547678033056129ce394872f0f96075c3338541260200849aa4a0d8e5e020404280890106021c38887130ea61d448158edb1f9e4c0408781ab003203c24f0c7e30ee9274e1358318938317944e049c78bca1f7456449c18fba2b523bac9730f960224041808715721cbc39589cf156609ac18c887510e621e444590d3119a142422b845b151a1dd42d689d3027a2b0c4c083f307491dd604280890aea15fc2f98aa68ec3296c2ef8a4a8e172704559431792e60c5c04280890106021c4e392b50e164fb43868739156e19a43ba93ff13c21f8c3b08ab30a0e18cc4648aa921a617ca4f0c7af0e665264378c6f10f861b5436984a9056a1a8a4e3c9730112020c49488cd0a121f749598317138e27845648ac308b6177c54a49e18112020c49488cd0a124acc4e9c5e51566116c2f18a8c938f1ccc4e785e513c10c5e0448083010e271c385892b125221ec4669497062d271e0418087138e1d8c18b49c78112020c43c88cd0ec2141a4b9c9730e6229f43f28a4492e725cc041808714f21cd439689d3158e2b144e3831706d229724e3c0850112021c43990d312421c2c9f6870d0fc61ce455b877515664ffc2f989c18c662aa24b9c083010e25cc4e08a7d0e5a2b4c4ee92b504d64b1449549c18e6a29f24b9c9c713821cbc39a8a7b256a249447089730fba2a024b9c5dd14ea178c539942b12e5276637b87c2938f021c041826b063221cc49092b50fca28324e0c9c10e5a276495a892511c2271ca4cc7dd13c1271e2f189c30bba271ca15895e941b298c3968a4494132824502d4951409282650485e51419525e3b68506a92b1f8c5044a0d8fba283240ec81d0006003c943549395220a72a48c78d0db1523e33b872b0d4152369aa8722a9171e3c1ef54898a9a0d6c38e8758a8472a44a1153098c7a4c22a43c05902c14eae2bb93ab290d30ce37386e518652bc61fa83f115e1521e2bb85b8a90b2cec58f845b1649520e20c831b215d250601c89408bf304e42fc528382124a0aa40c57f0c0151fe10c8162a8fb1a0401a547b887e13f426b54798e3a4dfa85bc25b216d512e0cc944aa8ef01243468462889f113c21a5475826244ea97dc42125f5) (ReplayFast.packedGroup 6 0x7ec08580b6aa9f134c939554d8af241baaa5d53f215e1a82992c7950cea4c92aa4c28b0d4d551e33d86792a5923de31e88f697df0fc45f7554588ea550e37f869ea833186c3988021015a120ca0c554186f61e841e2553f8f1a19eca7d4bb582be54ca577cb0515de2bcc1f58afe975b2f2c5da83eb175954f6017858f2a19546e046802b29f52c165808b052a3554ee27a95398a961534a6055378ce21cec384553580d201bc06b80e90ae61332a99c41f2a3a54c610881f6aa5f035406f824724b154b620f9527006a54ae0d794faaa5303743235527872a0e5c01a5525811a022c0fd55238f421e7c5f85521848e07e2a8fc6ff09992c161f883e307de2c12a8dd51b17fd54760fb81fb0216091aa8dc3e516312c061f383f307e22c02a0cd4190a4d54661a78302aa2f178c63a551585161a8aa89cc0f0fca2fd2a88c47f2a1f1114279550d8f2a0e5433d8790aa171edc15686750dea1b52a64c69f29921a9aa84c7950e625032a83d0e111d5541647a88ed2175540e22284f6aa0308ac0e654ff973631bca5e8c0aa9fb1a043c854fb88320d6418154f98ff214a2a7bc67b04f21a82a7ac7b50f2153ce1bc83a0a9e3182c2bf805d00b216b2a77c7e118a553b62bd8e1ca7974fe49e58914a9d715e4a74c5771981539e1f094e58dbe3e2aa71c3ef15d9439e30d90e6a9c3116c93954df920a22f2a6ec1430b2d536e0d082e708314bd622d92f4a18f15e48638914a9b31df43bf86d294e72f2c3f08bb4941b16cc74d487b8f962834539854d10f5535e17392aea9ab247445e54a1a9422452a69c37b23ae41caa68c671299f0dec3d287f6a99b0dec1cf54cb923644caa64c78d215d531e3db83dea94f1edca5354c58bfa1e42a58c41f036652c2a59c0a729654e969d2942aa98705ac4738839033553063d487daa97f0dec1f1839ea97b0dec1f1826b073d52ee1f086df0f8552e602a80baa96f0dec1f3839e93c3183c20f89e0a80b1144a0254b58742528444754b382be07eaa58c6010f021f42a57c26b012a0c62a56c891074552ae2ba8596a953015405a54a5922a245c44888e5294a0e8a7fdc3f11ff5529e15686d8a94b1de42cd54a3821e02d2a50c8e50b39527e2298686a93b0b94941833e9e873cb47a181c51d3d526e2c681b50c0152662a084f2a92f116c859547b8f6a1b4aa3cc4110f2151be225854909e551260a292dca8531ec43c8541f8f6a1b72a0cc4f90a8214a2a07c03109f1054e30b848102a5102e47c840a98eb31d43f287e10fce339263ad40f0fbe1f7463a540f99161f8c63b540b97ca4ff63f08bbea7e300c4010815ea75b249c95753aba74616529c4c7e1190d4dee2b680f0a6eb161c01a536588a613e29aac11903f14d3686d920ea673239448a52e58a9a0d6c972531f8f5e1b72972c309006613e296fc215026206e286ac94921c2237c1d087790b2d418683090d526154b662b58666a58b501c27c52b5850a1a9a959d2d9124940ae3d2902aa5631884a1652a98f561b4a36dc6db12914a668488790a52716243c852738af24aac86a8594a4d716240bd92f0a4bb041c8b452438efa1f42906d2bb23fb436c89f51f78ce248028e6c37d2791443e49689250e1942f685e87e50fce2f5285ecbb90fc62f0237bc6f70da9338e85e87e70fca338a85ecc730fc6321a858c4750d4941ce1f193baa05b2ddc0a28cbca05724b4492501b841a03c27fdc3e717f53fe612d835706113f8e06d80d9061200bc0db4fdf825605827dec375067d3b9e49393ec9dbf1b847864edd820250625a6c61516993b6614391fc9dab1e7c9d54ecf8a9a51e2765c1012851205607c881495ab020ca074ad3820e4c7a1e4c10107912b3e081910e9593082c9494ac58aa249aa561c53321552ae6397946e9567045c3314aad80864a623f6c0650fd92aae104940a955318349f84aa38f2e4ff228dc10f0a3509be01e826e952b14f49a64a9381f64832546c35326e92a062bb93ac94fb03ec921494b820a252a4a2c5351289250e0338942904f064c41349c18c1e270253dc52d28f529e610c945894eb0104a244a41841e05fa4e5c131283d26d607f937a93671b84986497386be47da498c10f271123de3079364919f04c49394879821e4732424c0f512611dd63598ab68c9f1cac97245f9843217e2191c359064517c6210925c8a0f1c6c85e433186ae41ca18bca09010a02240418087062e0cc4397872b13ba2b1c135831910e622744e38a410a0e17c476d84151d7917c62838331062e1cac5638a0912e6020c04480870e5e2774135831910f22334284845b152621cc44e89c71482434c38184fb010a1dd47e78ff90c9e015430f80bb0be206cc55647758a0e0cc418b872b158e28240418089010e1cbc4ee826b063221cc44e89c71482021417f8761082a3f02283c331062e1cac5638a0912e6020c04480870e5e2774135831910f22334284845b1526141c43990d30e06021438b88491d6a1dd430f85fb0be22ab23bac083010e177c76f864b0ee921261988717062e1cac5638a0912e6020c04480870e5e2774135831910f22334284845b152621cc44e89c71482434c38187cd010a193c30f85f1155a17ec7de90b10ec30154149464f8112020c4b9808713ba0c6443c88cd0a0e21cc44e89c71482212c86984fb010a177c3ba864f141a)))) (q (q (ReplayFast.packedGroup 6 0x51f633f947c995b1e8465654e78d020a9c36c54c988de16b2a59c8db10a94e9e30f94c8a71709dc1438034a64f1edc156867f09361b62961c49d0db1161e2c39326a56711342e852b1a28a15728ebcbe7297a307285dc389215e10641dc82e7027a4aca78fc6430fb5338e14383b899a70d0c9c54cc3820e1d941a390ee995b0dec1f387f7279a1a2c4a3839f0d1a1efa655c37b07ce3c7a649c94918e7243c46f93b52b0a165a3fdc7a70ff5313e1f583e9164d30360a98c74973f4e8c2cd4b9daae2221a5c3c7a706f624e237dc5770cda4f321cac37b03c30f949d2415382a607841ca8c710fca337a0f0c39502a61f8c3f38c7c82a717740a98793072a107c0f0861926f50786aa9815303c210ac37d8b9d18e632ac6618c9317a63034669845b04d652fc44788f791ca517a37dc8f72aa60784215866d0df61f948eb8b9e91ef1e4c0a993a68df72e1c5dc8c5b189e2fd413588f682a71774aa990bd03c242ec3f28b9f04d62afc3c9842b2a26338c33687a914b21bec8eb88f702a632b285dc5dd2aa642f40f08b8704d610aca898ce318b623dc2f18c4e91ef0dec33685770f4e1dec412889112260e7ca7393b491df4ce49b141e18f260e5420f81e10c321f4439b81e10fce1f8c3c98a6719c629ac3d4842b0cda2ff447b85d7217a318c1bd87a702a631b4310857b127223bc85d8b1682a718640d9857f296618140a9956691ef563c2eb8b17034206cc6318c6718d907862ee92c32a0a078421587e70fc6318c6368b1717fa4ac485e41e191ee0782a82c8f70f264e9e1ca841f0c1e4dee39b87d0a5871f9c3f18c5483c30e540f048f78fce1f8c62a842b17fa23dc63692c3217a4e9c58b52c38bba1f8c3f3841f0c363154216838911ee31b45338c632b1a18840d081ab25864dec22b950491ef1f8c30d87e70f2610ac5fe8ce30cda1ea40d988f718c62c5ca9987a70aee04f498588dd11d21fdc85d83790c3e5594ac155078742541c2db559788ae19a434a4cc398e62e745e9826b08563034a5f888f11ca324c47b8cc3292e32aaacac0d31206189aa95c41f005e54aa8ebcc0f19aa2f54662826b06f615ec3d391d7297d564e3d3959186f6475aa82c08d0aca5412ac7c61902aa54caac6c793083e1f443d48bb5085e0e5c1c483952a665434ac6815f0216046406e802100b613e42908736ab1b091ca86558b86f61e9c4965589834207da8ffc05923fd561e22b84cf0a41561609e82670771560e20f953308324e3409e82e70aea4ace959956d8cda1c22ab5c26b0632468c1d2538da71a53eaab3c4e52a4d554e1fe93d0a967186caa3841f2a3653ec20c801f004a00bc1ac938f085e03c42bf94b2aa8f18fc2708602a6f71ea43c9937b298254fe2a58646a6f71534a0284f88acb15949bd553da55654d63b98706aa5f01bc19c55058c3614840ee83fd0769535e2cd933927f14e9e1bd83e5274d4b0eab695528a0b134c282527384d653328a3c1b32a65432e269845b28be49cc64ac8e30342249ca6b841883c30e243c9841f07fa0ecc1da8737215e07843e84c678af6319a5dad4fb083200bc5da4c678c4254148a34c41889a12925dac0330b1e4e3a476c45b28be4ce434b439598ea545c47683951577313c3f28cac94bf0dec2bc90ca8df7316c3f28cc4872b2ed421587a92a2e177437d8f8b258632541f088ed2a12338ca898c67188242f41bd8a59072a0684aa688f511160e840a18b0f0fca2cd21cac41f2a5e5424a8b953f29f60e541cb87cb14bd296655d87e514b1297ea97950d14be4fa435193492ad554360fb81f927c3014c0af4c95aa2e1ea45da85dd25861bec20f838929f60684ab7951b11da54246718c671882134c9f092730f96115ca9a9546988332543f28c40a7c315e4671841f071253ec0d581a12ade546ca8487952a9a134c47a927311c2115c2cb9535027a54b422693e103fa091c088912709994f8698080b702121332633cc670fca3352961c0332a792ed696195090f2a107c30787d12b06187c1e087a92a2e1bec5da950ca587107c1c492c291db23b43f387e32a2e3152476d3e111da31d421587e70fc642f46368bfd06f61bec7c58b1707c24e9a9f0c79511da10ac3f387e32a12107c0d9860f26121f445fe8c63217a560c30f942d162d23b63f387e32a2e315463a841f2a2e54241c493e12b0a06843f387e30856321c6238b1718da2ff4aa6857911ea1774476956718c55616a7d803318ea1ea42ee953ca7c3107c1c4956f0fce1f8ca8495170f2a06cc30795510fa210ac984813d2b062ff462a8c63162e187c3d3816b261615dc9f055838c1e06cc43d86028de319d437855818e72187ca60557f8aa6191aabec135030155ee2c39428aaf31bfcaba55778a9613d2961c3fd258555d614486a2aae7161c3c85571a1a617baab7c15105220ee2ab6c8f511c2517a5dac1b30c1e107c5da556b85165542ab4d55100ae07eaab3c6212175559639c94c0aac74fa434f5547aa8e1a7aab0c2b50db1557e3c487c2aabb11f435153a582864e925dac78f0b1a53ec00f8bb4aa1b107ca9781b32a7e545c3ca87912a1a4b841cb821f27d254749a486a2aa97152c27954c98e721f6a1cad54b29920e541cb93e8aab719d4351547b893e51eaaacc50906221c32aabc61f0bd955564a487beaaa715e42f7555183ee) (q (ReplayFast.packedGroup 6 0x572621181af029607eaa95d58f27f506c60d8952aa7f716149fd55c7869e0d5439155c5869e0c02ae1c2e90809570610a817e9527011454955bf84aa0c1aadec3890769330610b889a8d1733043458cceab77111401a55b989ee19e422286a4ab6f04840b955b586b20c22ad9c45109e156c6035821b026a4dd40c255af87be56b610d817e99571e3c3c68caaa0fb108c83e49098b662422ad5c60f0b1a06c4ad5954b0c0956ae30795330c0213cc0d89098a9d35594a748ca8ab4f06b4300507da0fa564cad355a98f6e563c3c855a782960ed2ad2c03b00e9568e4908708ab430f7cacfc1350f214a4e3dc9292ab3b1a843c686790cf60ee4acdc14b006956660f187d0ab270e2c1c68034ab1b108c238958cab1f0e44ac751b980ae46e2ac8c5852a65563e1c98034ab1b0554ac1558783621812ac1d3ef07720e2c01a557182aa0eeaab3c0b1278d2076033881c989f313c601517d8bd645f2902c6152409551e096812f0f2154f639787d0a5af186c96b55338c1e17fa5a6d2cb01e202945a6552b8b1a18024e9c4250cee1cbc17d87232a5606cc30787d913a554aea8486770e5e0bec39187270a9a13c422282850d49546e3979513884a53fe30a87d0a9871eec63a54bda5c227049c4c58b09e52fbe5f787bb07ce2eb29bdc02927a94d6e58c87e5168d3e8e0b58fa2804f009c2ef8c0c9ff72fec58a816b18c12f7e37186e717bd2eae3ee938895df1eec57783f507da2eaa65fc313128132b664583ef168d32ae22a9526977f13f476e48f7960a23da5c4c66d0e0d23de5778bc307d22eba345c4d3191d137e2bc8577197d009e0138c0d09be1e3c1c4838f11ee1f8462993ab0d1523de26f838f07121e3c0138c0d11ee1f843ee8bfd17824eac43d857918d923dea0580268d172efc6358b8917f609ac7fd837b0af21e841cf888f0d1623da43dc66d1959137e43d84df004e4d6c3f0876f178231546368c87171609ac2bc866d195610ac5fe535b8fba009a26fc027181a185420f879910f6137c9bd4c93a7160eca26fc7e109be4d6a5dac7e10fba2e2a26fc7dd0fc21dbc215940b083e31b45fe857909be1fec64987be8ff70fb458b44df88562ff46368a67085e1e64a95841f2a3630343718c830f5e17645da8c6309be2c5c0d0861f0ff552c62bc857718b1502e3ee906f8fc23152013c0272a2630342ec838f07120de43c78c0d2756475ca96940b0cda52c4ab28b0520de0e7c1d0826b02862bb2837cb05110e1fdc3b8906f02862c62a58ccc10aee53faa05cca7172e32ec6018c57195215eca9953d58036057ca9253ab8c664b829accc490fca3292013d0cb004d4d5e5d4826b17cd23be477945ea3af4d6464450cb8bb2303285fca6d15b31f9456c50bb8aee1e9c0b587fb0b6e068447581f711be4f5260dc8c311a50c6620f951b181a06cca7d90bf004a03c427086311381009e6068615083e009c3be87d10e6e1ebc3d987a90f3621ec9ab9565063241bc644866d183541be1cd87e523ad306e5c68bff19163214135837b174f43ec4d943198f5221ec9ab95652b0a1ebc5d387e5063232225d3c7a9085e2f9c3d487b3183a2b6466895652a56107ca8d8c0d174e068426f861f0ff62d1a26fc41f085a159c9fb81d525960ee49c5846909be41ba5d3c7b30f52307456c8c0d083e546c85783b3077210b43eb83e1027a159c9fb8597168e0884a6143198cda303420f951b14da2f0c6458c850dc21cec9e590bb08ae06840d5953d099e52c2013c41f004e0c64ac195652816551c21590cb174e32246518c1b08b64eaca5e50cb8cda432c6248b95191e21d46005547994e2e5c65d8c570cda21d42158c02a817009c18c9583181a107c30a958528161e649bd540b978a432ca054319981a107c30a87372409009ea8995832aca009c3cc952d06321f9421591d6aa6719b443a51d799e22ea466891d7183a19b4ac948758f4e5644a5e4319981a107ca8d95832aca009c3cc952d171a3224632826b0cda0c640d0842b17fe322c53687a706f6562c41288f5122617bc4d9861f190a15ac2169566863331945c6842b06322ffcac58874aa5b2f0c671c7e517cd009eac1956510f63034a95841f2a362ed40138791085610b43348ce3073654b43f28ba9183a3344ac991d6aa5b19a40d5887b083e546c6068b8d19162ffc5368c6504d61e9c1bd9533104a55c448989b31909338eac2841f181a546ca95887b176a009c216842b0f2206ac0d095832aca561c3f28ad917ce54cc2b38ce32a5a425c1dc81d527ee187caa355878f2219a420f8c0d085a06ac0d0887b2a3618546458a6d19122f0ca99856719c655c4a968c85212e1b8439d83b9279654f40ee9586ab0b315c3f28cbcab0721ec9abd35718dd53fe605959329fd0c6643d8c0d083e546ca7d8419217e2ed4216842f004a0b9c99d87c50ace0c6431c80930fb615348475571981a06ac2b3841f0d0254b405695670c724b2c9b2946900b641baab3c7db27ee1d5496555658af215ec6535547997a30745a38cd10af21feaa99c44908a641ba671c15119c5544e2f28c0c804f06ac3c3858f004e112422894b1885a41be30a85670a42075c05393f70c7203c22b3c56f0ace03c243dcc0d083e546c30a81b30c6653ec21789c1296210b4012887b217e551c07847738ee641baa82c4bf05bd) (ReplayFast.packedGroup 6 0x1e5c21292649fff0da47ff56af88a217dc27c4aa38f2e0f7c10d95a1154605faa3fd2a128fe17fab56c74d0da55aae02980baad531ccc1478df4ad4f0a1439986a0ad4b044412055158aa65452b51c4e913815a861ff82dcad3f1ebc3a686d4ad3b1614ad9569b8bbe121ab4cc06100c6019c7085697840e080470256958c9a08dab49c06101fe0d0c06956918f961f340fc568f8c1218540dc55eb809657aab46c05526014e862bd93a0a98b531420c568b8fce15828d8c88123615a2639886a6ad0f04ac0978600ad0b18642d6568387ee4932b40c08f06b657eab3fc56b18e959f63e487c703ed59ee0e481c31d6559e63cc8790aa871cacaa15677868a59d63579638a25f44bc7874fd5810e02147ea56738a7a1c2a9a1c03f087e14049a1967095d70c442808aeaace303d403b566f86b60c22b36c2ad05b959ae3bc85b89e573cac74a4f279e4e3a2a795cf39038a3caa793cf27038a3cc2b34cacb13c609ac50749b1936227541888f28a8cf010c18994671559599e01c8096accb04940b95663824a069ab30d38f0601597e2a585fb2821597610b841524d939d673a85eb1ce1596e2f48628acb317a4b2bc54b28215956101818d00e5594e2f58628aca33e042d98f78ac9f4e3c85c564d888214d4248564b8a82543aaf3c09515d9101e1c084069e1708640db4e0f843a060a6fbc1951c1d25fe4bf95e71bed37c6785818d1be1383e11081971c1e2ad2b24c087010a3ad234cc69916f151761a4945cac8f2d4c3ee8b54ac8b061c0c78e90a1e3021c1a1830d21e1590e1a1836eac8322cc40b46638222198aae0c1312b8158fe026815eac7b0444123563b8a92112c25242738d5e09cc2485639a54e1244b1bc00f002a255ab19d61f0c0a180435184452a9520c63958830ab2319d4ac8545d8fda5172b16c6090c661802b05c12903014eee10d818293f3050c4fc5075828a4eea575caeb2c5a2e525c9c0ff1c6a01da5c8c35f28e12e3e1bd83e727492e0e02e907505252df6296855e96f301741494aeb97062bac5c885db2c652baea7283e12c162de45c98b8f07f62bac5be9393828605ac1bd87a727252e4eb1b85e1172558de3f38b82ac171b7cb16960b17294bfe1fe82892abe0ecc3e692feac6b106c1dc56338fce2e4ab18c2890cea0ecc3e686a0894319fc25086d8ac5f055498c562d8fc22e0ab0fc78b0c021814229954aac3b152c27848ff8c4e069c41e88fea5ff4bfc3e155918dea1a82a40c4ef0bfd50de02e95baa60b143c98254358c7a564295ec5eb1f89480e35986ad2085462e10681b68ca7034406580c70ca5459e03091669e27041c1b6855f11b62212543c03b0246070c07e8a49834e578c03a4a2d89fa51da508c11500d2087c8c54357811e0d5c0784a0b8a6a110424749eb860a0c04131872093cb04c453c49978416480a4c8c10f0a82143c05a802109e125fe0c9818d1e2525a639586ff2579258e39786ff0cee0a1435048318cee1c8a1e0c60b2901006600c83c112c620c44f2961f2c1a282a418c0190782258c1f083ed27a2282a1e0c3e10782587441883e527a22642418d3d114590f0652c943707e60fbcb068a6c803350d45088831003227ac52c401992fe05ac1e08a590c421e9c1bd83c7112a438446f942b077a00642f18a872776039406b8997149225a41238a029493039c07291bc94630a4c16f4a1194b225fc4f5962b142210ac51888310bc650ec524562b8fce29624f5c7e713d558a64038074ac4f1be436b56259162118ab11c67d250d006601180190bc6057ab10c7870fae4b82b0fc3f307ea27aa8a3c60f228d440e29e824d220558761f383f312cd586e38e84f2ac3306240c38e36ac2f1e343c283deac2b0df43fb53859c921acc7325209807a4e149045613897e16b2b08c3790fed583e37c86d8a65b4cb403b560d8e020fe2b05c3fd1f1558262d98936a57f1e5c3c885a107714a1e39792be9d9714bc7654ad3868e2b4a560c187250d20c64188ac0a64f1be4993556f884655ba972c71d25c92ae620e8ab8955b03e45564aa98e5a2aa20d8c60f036109f6399827cab7b106cade544f825229029dcc0f5289d2176031885c8f5b01943d651ed81124ee288cc063223138ae1a491ec9c2f03f471546f180c6385a291c7ab0de1148629187cb0a41440e359910328354a1e10195b6926f0634765909d126e004c0029286a8b71824a2d5607845257da8e8c7a923a1581621082810765580e34f94f727d158060a29142abff10843e855fd8c76199aafdc119227957e687290c5228557de2bc81410b2e23cc872551586aa4dc25fdc7e117f550ce1c983910f6e50cc33a932727d25454ac75521811a022ca9055f58116024429355f3811a024430255f182f60f7aaf7c7870f1204eaaf6c99314e20fbc50755eb821202daaf4c67908e21a7a47bc8f7160b2c145774bef97de2eb29ccc0f52731579e0c981871c19579633d8279054a0992af1c83d100557863668790abbf15e42cd55dd8692508aaedc7b70db15636242958c84fb19ec13e86a0abb304bc0fd55d7841a226aaeac1fd03f204ac9a455d380b6057aae8c21103e555ce3dc9572a0fb0a4483e4e2f85d20c5255ac1971c5e2ad46fc55cf883e53fa4a8c89112a21efaae6c4710b0216b2ae5c08d011e1062a90c0d501be5482addc0912b75))) (q (ReplayFast.packedGroup 6 0x19d43d786d89313022c04793be8447088c4c48a2715962a94b818ad095d7107419d4aa5944e1b7c06f80d501c2023c0468aa5057a285c21a90a106ed2a9656e8aa5142e038406f801b011e00ac04684350ca6428414996a0954b022c04782c1056e0cd44f18a7f0ca657b4b348fff14e129fe0708a7781be10d250bc7892921268e48f886692eb006c014815901be05f4045808d142e29dc4d1897513e205aca174a2781be02440458029011e023436f8f8b05a60b341fe85e50bc6131c26083352c7a58fc29081f312f626c45138aa10ece29fa4d8c08b011a07cc0488f491ede1a344d88e969543022c9ae8a26953b022c0478e8d1d120c347474a319d121a347494a278122022c290808f144d28ae3048604944f3d2c7ac8e9915d63dc24c4c6df07f2272242fceb71561088e42f822313125c144dac6df07f1262636f83f915a1217e111885f01c200ac1588091011e28c44c48e451c9a28ac728853508821aac1a5874b136a24ba4c4c0df012200a404786af15a2289c54e85af030a26240b58e0b1c26386c1a4853508821c143a594df26412a763578aa0946328c43578ad1153a2a862ee8aa0953b1abc51380df012200a404785af030a26240b58e0b1c2614d4220912f092128c6070802b0562037c0148a3102fa3822518c0e100560ac451887d91c9d28c60468e21040e024472684410a6a16cc2f5862d28d62402515ce450e0a39424eac1c5046926d6898849084471b7c1118f8b139120563f28adc8ca7023c046841b25ed088e42f89c9102a1e4c36f89850f5e1aa403380e101be03540458029011e02344da822307f610d43298401056a0aec19a817d13aa1f64954878b0f1a4e3420f823f1462388c7298e5b2d2e0d1c5154a31849e387c7218e3b2d2e0d2c515c75f23d92756008808d13aa093c70f8e411376381a4eac08f011a388c7058e591377250c8c18aaa936b194c15d896181be022c4b08de3136a041c8938dea92c303e407d80f71cc2449c71646538f5e2582111c815088214d403380df011600a4047808d0dbe088c7118de11376194c3ec86d71cb60ad471c82bb008605f47298e0b068e4422329c6df011e2054111808d1c4626ec0458de1088214d43d786a900ce037c0148e5912c20ad471c804302fa382c09285b30ca644224b0c6df12c126ee35483bd079a0f3c36b8e0b0fb204945648e588447205422085350dbe26143d786a90446258636c878d01c2037c06a801b011e00ac04683fd07f610d485083771461088e03380e101be022c014808f011a0f3415a8435057605f419a82231c4a378c71d8e0d00860c44092910912c226ec0b586528447022c111830f061a3772111c0df005205f420080d512c226fc4dd89d519a6009c1118167047e381240ac6df130a038406f80d50122022c0478de91cae28ac54e83cd056a38fc15d8043049e0c4421a83351cbe10044b089bf13aa20541148027047e38ca54ec08f0122395c0468e290d52020436f8e4d0dae0d2412887d9243a39f2515c091011637a406f80fb1d92449c73d49c995ba1f94538498f9bc238e41898e52930b1ebc33e96ac90bf0244047808d0dbe39c472a8e27130a217c56589c90f96488c56b87051cf21f6473a8ab1135218344c78a96939328ac3d787d9139128ae0468e2701225bf24e4c08f1caa02447388e790da61c1433e8ad6931f2a0cb8096fe90bf1b7c3d587c30f56023c72a808b0dbe0ff41fd885f05760ad44c78e5d066a38f4186896090bf1aa4046808f1caa038406f801b0056392c36c8f0f0f1a217c89689c91c7a0a4c511d0a1086927260478e550116379c07080df237a3e1a4c7c0df00520fec0be8e1107fa023c72a80d501160aec15a8e5d066a38f418689bb13aa05ac34689c91cd6176c4c782471c61261673289852e09263e014801b030e43a46fe4985a9ca037c014898529ca037c01486e107f605f44c78a2b1c2205ac2ee8aa4930b17741fd898502fa2a74511816b1c215c1656597038dc22b72b80c02d00362a0c24384d313522ac2b7fc45b1cd55bf63018e751561399656880df01aa00a42ee85e5131205fc5508e1102d6289c1fd8e65048e063c7184399806600c41cc558b8e621a7aa7ec57b09a6562c4928706a5431ebca7e4f0b8062162c9508f0b0bfd18c627086310bfd5bee047809123415be617d841d15725bde19e810d01695bd62108281066d472e31e91caa7f3116c9fc56f38fca2f0ab5cc7930f2e1e645f396b919795bc63ee8bc0addf1f7458b4bdf87ea2eea5eccbdf17b21b945ed56ed8242082c0b956eb8bf64232b74c10101fe36a2b73d1770da95b96126829cadc7152c2a98720adc31ddc1cf488991122252b6fc7e3168d5b7603c9185141543ee33590fb0d1d5b6e62b87dd18a95b6612696d7868a0a6ab6ad18500f15b4e45a88acada314c476e56cf8a26121ab66c519253d5b2e0a28bc4a51303ec50584ff25115b260809122ad8f0954a1b4bef89fe3b725d6cbef175a300c1f18c56ad8b1e543c987972d795b0e3728b3aad831e4c3cc83ff11ee36bab5fcb6702862d42b5eccb5197a1b8465c56bb82fa00bc1584cb78f2a1e5c65b8cb18dca1b9c6584cb78f2a1e5c659ccb30dc632da9ebc13d0f8e1f243c987970f3254949eb8a96ad73050c5a356b78e5e19f439156b58cfa5ace3a68722ad63) (q (ReplayFast.packedGroup 6 0x26fa4c4c4230c3254924c1c08b011a4cd24bec5790282165a4bdc061265925c64d08a6514ae291c51a82e912e125d6045808f272d25c6048808b011e023404a8edb1d6a134c0d18a3e92cb25c44b2897107ea27ba4b8c3f107e625c206fc0df10df1f843ee8a6a848b022c04791b483531d643ed415389a654d42f640df939206a4071802d01be177425240df81be1eac36f83fd0f85037e2f181530352127c4ce824512ea037c06a8247003600a40af808b011a07cc4bd886f147a0df4503899b045a3ca42018f2292eb27bc5298971149a50ec51a42458f5652ea0a9c1530bd2194c0d4849f0f561e4c4ce802d00521b7c12286c50bc6163c3c883791f160f84437c86f13de294c4b893a5149921be3f2838f8fce2afa122c1a9093e037c071899d02a617a432394c082a71eac4ce808b011e023436f838f10de260c0a990a10f1a3e2c37b82bb056a0cd20a9c65301be0354048808b0052006c04689b9139a26fc4e8815313b626a41228161132a271411681451e523cec3828f4290df0e3c4378091011e023485087d90f1e181c52b87e5155d0e3e0d4899d01be03541c782470116023432985e3003600a40af81f30616038406a8091011e0ddc4ba84190f1e1f643038a0114ae26b44be8aaf06d226221c7c30b0ca626740d480e101be03544c18153048a0ddc4ba84af071d25d6185849f01be00a400d802b0f9a178c25b84a902c205fc4bd93d90526263c54e8a0f0a470c441878f46871f194c24f87ab0122022c014801b011e023436f838f08321e3437b8f8b0a460ad42f184a902b225ec2908975154226c24cec5e5139121ce3979222902b1cd483d41a9902a06a4439899d136a0fdc03886df13ce0a244ef82e493cf21ccb828ad0933b038440a865314ed21ce40a86df10e60ff49e949838122023c571495d8f121e3436948738dbe06a4038881510e6194c53f48738ca6290c1fb8387055a581436b95db05c60b844f187390cd219f41b1826715ae38bc17495a310e520560d4895d14e206a440a895d933a26d450c8a1f12ba279c20f925892bb037c014817d01aa006c0468159047e28544ae85e50bc6260c4bd822d1e4528560388a150312064c7c14a1f81be26d407084349433037c01489b502fa26740388a1913ce496420f8a7e943325c44f780df01aa00a400d808d02b208fc4d0813f142b37c4791499d8dbe038406f899d13ce496420f8a1893fb1e9c0b5916293cf1b7c1fc80df01aa091c30a80e101be00a421a841f0bc24f524cec0df01aa08fc4ce85e312f5267600d802902b20244045808d133a1ba48ce89e70bca260c3f3897093cf037c0458029011a28542ee817f13fa065c9d783fb02d6279a50ac0df011600a40468a1f0bba178c0bf8a53149a065c9d785b3285a0fec50a4a1f81c2022c01583ef04523a1c79b80f500720fec94d86a90d5e0ac4798499d803600a40ac86df133626841fc895d07de037c014817d133a283c1bd83a1110e224c0488a1f144603f40c683c31e363c641a485352845288e048808b1e723a1c9cc8f3a943f1e941e283c70d5e3ee250cc3f90869283e0478f291e663c440c6895c931308a409f8f3492c34edc79242239d823ecc0e38f2e835306a436f83f904450e3e1c795ca8447088c50789892df62b5c4f18961143210ac0d4496194e2088c507898913c6258456896fb15ae038c070808b011e1d6456e873b06d240847758e6306220adc8014a1994860ba44b08ad104465bec56b80e301c2023c3ac8add0e7640a43579006941f25840d4822313bf1b7c1fc8ad12df62b5c07180e101aa022c014801b011e02343ac837715ba17c439996a713be0a1439d8a0f14860cf435387cf084a11d423c961f136e058454b8ab1028a068c79649df811e02341c790a093af071c76149618352088c36f8675294d21be4ef89be89ab038406a83768353035407084d506ee06a226ac22301c2037c047808d0dbe5a9c3c68a228353088c51381a90dbe29fc26a8653011e02344378f8b154a0b343e684c108321e34351486f81c200ac158808b011e28bc5388a0f13c62b443d2837b07c621bc13382cd297e221c44983c50d5e287c777486f8dbe5a82374ca191e551356045808f0e662baa0d4c2231312289c53f8a610802038401582b12df6037c04880810052023c046817d12c213544eb886f0352397472f8e531c4a391c706853506920944103895683535a6411196fb0d120244040808f011a0d9418783690352388c72b8e0b0dd2081c29a94ca90df02440458081011e02346f08de91bce37646f18ddf1bae094429a820728491356045886f09aa379c3578dde90df39743578e4689ab038c07081a90d561abc3ac8e5083535a64048808f011a39c472a8e271c9638441a48251061e081c09289db05da334c43784d5108206a2530c0e10056289c15882230116023c36f865314e228544f78a611f160dec3d283e113120b7c4df8267073e221c44983c50d5e39546f3830f1cb9289e11186df1bba289c4c48a7f1bd629c44df8f8b056a263a6f5c675011e023415b82c10d421f3420c955f14e1377611186750dbe1ebc36c8ddd05823e2c40a4ddd84461b7c33a87af0db2262440a8f8b056a263c4efc7e513bd263e045808f131e37ac6ee830d1bc537ae18783111c752b2e16086d8954b0b3426086a6944f) (ReplayFast.packedGroup 6 0x44cc722c2050406080474d8e831d0a390e09891509c8308740bf464b8a5a44c450585af020a019c0448e250c963a6c102864d0b66034c74189032b82594c742464b8882192c71fc7d91d3d38961a28e249c7b09341a2852f00ce041c2a9854d1d363a5c0448e3d1d0e0814326942512161abc4688e9d0a5e1574261935c9c7b022429780671c7a22f489890f922660a641058209077a3a0c93f8e849c7b110426584910d5e3a72311c0671d1e041c01e8077100222d488686231d160d141268e0705323a7c1de85530a9a3a6c74b937d1416082c10485af1d064c6c74246239d1e041c01e80771016236c40088b50c461aa45758e9f0aa6153474d8e97141616cc74183d92d75188e295810722da3a5c2a68e9f0eca188c2b04e3b82224d4c6ea8e39807a38a2719c03d253538c60c28e82941b424c5064a118a76284474d4e25858a3a2a516c43d0a5e037c59b82730d1a3a3c083876b1c421abc745835f1c4a123c718854d1d2e274496a8a2c9c630444034919101e23a0c1098a0c9c4b1a34024843d116e22bc5168e97117e202c45e891d1c52375459b82730a9a3a3c3b58e250dd538a608080769c4b1aac74f86af1d160d7c03688bf1016037c9488dd502224dca710ce21092109ce2608e93087a14bc1648e89146201241698e9104e60af47454b3789823a4c21e8e9f16161d7474782c91c492b8e083876b0ac12b462608e928c972b4457146238a7a24cc8b684950c963a5c3118b371d35389e1628e9c9c4b1aac51893211c43535437549458882251446291312641387e6208e9496fb2df46ea84371d1e387c742808512ae09341648e889c3f044c1a98e111d1a01a414a808d042e03c498b83bd21ee022455b8e970eaa152470dc2d70dad38460438f8c96fb01940cc8e1116fa021c04283bd1c273a3498b8e849c23242c4ab8801000e512a5bec29f21ee4434001932885a30b4474e875f069a14f43598b7d0d6614f489888610922383600a941a9c172c2c74e8e071c130b446ea4e07820e38161a696729bef3a4c285964a942314d42978e971d3202445084deb8bf6326a3a1c0bf0d5a3c3c43388a90e861c0c3828e971bd6326a661c75f0d5a037c1a280650496003400a800704a23a341ac830306120c2c20a836d1d0a22048988805264201dc74a8dd519863a6c29f82091be1330e03783590a9e087c508933b1d3204442998cc304023a1a3a1c75f0d5a0d143a14df38dde1f841b747458ebe1ab41a28df1010e02140068e8d1d0a428c14d841506b20c2c433830511521c0c3a24df1868a01944ab882112ee43bc1258251120a3a241858e8d0e8a0c8c98a90b90e061044a7d49cd8d5a364c4e64deb83fe033c2fa85571bd64d4c7438201040a37c26f5c54900de1d7c356834526763a347878867221a22a440087450e0651bc2858e93252212cc6ea45f58ebe1ab406781ff068a3a645858e9500de15242258deb0bea4cec7468f0f10ce236c45490ab0e8a13ec38184f29be33a6c2fd8e849bd7112c2a4875f210613e427d87030abe484448288d88beb3a645858e95089601bc1b186ad019e07fc06f83451a2a37ac742820704123a0c74d85cf0bee17d4b1d817f030600741de95a9053e19f4433961f11b613ec8554deb852a17ec74d820b040a3a0c74381110dbe51d41714de39d321aa41a28d93103237862998ddf8a62377674f8dd98fb23a6a6c9c003001a40ca669c0890a5a20625d9d1591ba92d8e0c28b63026649a259bc52f176624bc460913111a21244855843b002a10f427d8b371d252ece1a387650a5e1d2259bc54b01220d1c3b2852f2cae552c2fd87031d0a08041038e871d062cdc74586b30e8a486c14d4b3780d607fc5858e9d06ba03c40888ae395c63752325c00f068e1d94083852f00ce208c8b488db115215843a384fb08823a5c21d87032a96192c74d4b0b96162b4c3b283470d5614bc59b8b7d925e1d2259bc7650d56246c3f086ee96171aac1a387650a5e21f4460874895d73a3c1a387650a5e041c5718e9d15d62bd645e880922ea4c82575c6ab120a1d22571c347020e59cc74587650a5e0ae4744803d00ee2024405888311b65a2c1b74ad1858a0b4474591031d112abe0ff8aaf1d0e07d409881831d0a2afe1048ab58b823a6a557c201119e3a12552c2510972506c74a4aa181be1d743af8e991d1e2a761a9893c952f4bac8a04a7787b2418c4c28ff894c30cac8dc46b78d761ada52bc425014a07f2513ca2714ae0fcc1f78c4894af2ecc1fa8bc48b875b7c59b45bb8b8616ec3c8494f8b9217344a74a53a8e20b92526cd490622345a523ca4706220c347534a479d460c3c7cc4a3f98ae2d840a28bc2947b183cad34a358c36147a513cb2115ea0fc45854a23a6ba3dc250fca1f1ef6140474c4a1f8a0613f474b4a19820244a44e84a15831a05da507c43d2641281e6e98dc50d66365a500c05d090d27be07a939493cf014c0b049db80ae1e543cb89da93bf016c0b049db888a5b3a4e8c4fd16f927361a68818938b271435686af1b8d27166cc86ab1b2526fe8a2855e937322e437889b58026123a4d8c217214126b63c683ab07520e2c1c6845500be00d24d0c57925b617b20cbc137036d062e0cb8ab51bee37cc0c58e04933b19c49d8499b8afa53d24c4c1551311265686483a2931f0ab4171497192e2))))) (q (q (q (ReplayFast.packedGroup 6 0x96c9fa821b042e087c7438e831d0a4cc474d818d05663a2401e807522de200440483bd1056247415894530d523a542548a310dd612bc3ae8e989e7302148c48f31807e3cbe2548e928e8701bc06f80f126760d741a98e8d1d163a3c04382511d6a03fc3a194249e5b0d3429587489e5704048b34a0d8bee5234b57402584b63a341298e890056009479586cf12aa283474a4f2b8b5e00cc7948e791d293ca62a884a49e470d2c74f83431d1e255412e4a7781a203041a0806d01be110453b86a920c60ac4a388e8d005e3a241a1803d1d1e01dc40088b5091e16bc0c08e830b6609748498e9a94ef030453b8f231d1d29de22080d1092222fc40584890182037c36f8d1506864a6c8ac8e8d006e00f412d90631d121b3436382b51d2206447418a772b6251e2792c0df01820d0408d9177127a151c2a08e951d3e3a5c35582bd1baa3c8e1598e331d113c6e357949292430acc74448c9822e4642284c52f007a38a440588db1012247440088c1116a040478d8e9f0eba1aac990855f0dd645b421e8509119224843a0874906964aba78dc52f007a38a440588db0202154c74d87672301389e1af8557058a0b0c15f82b90d7e37547488e8f1d1200f47138e950a5e38a44008869116a20ac4558f1b01da188a78dce8f06be1d6438193231d1a418ca4483bd1d2e110450584dd0bd22d8c2d78dd500da06442d991111d363a1410c83570c8e196c08e4e27807a1afc2ab84ab1c4e3a4c3818e29100221a445593231d1a522474b8a1f1e2314b421f84d89dd71d743b28ec99d3a0afc7474e2786be15443ac4b7d89723a72568c2bd058a3a3c5858e9c945b14bc4318e8b145a3a7c3558e26945b14bc4318e8b145a14bc5be88631d16004474381050406019c034843721e22b4474688d7011e424c1628e9b1d3a19345714b7d90c63a2c0088e8702263a3c21b8ad111ae0b1474e865115c5218e0088e87031e01a45be86a90d661abc74f8e9d0c963a5c75b81131d1e0d1421b907915a2218a75bc54d01220d8407882171d0a4704a448e8c96fb09340088e87020a063c1018069053a218c84e8ad102ee05c45be84370b664cc41a68e8f1d36023474f81132125389616b8e9c95a300447438105031e080c4298651047128b615e8e8e802328b40088273896e3a52008ce251d3613047498ad11d16132c74e80df022201a4357843d0a76124445e913121f223547878e8d06b60044741820f232257ec2a68e991d2e09cc7478b37820e1dac4e840119d16132c74e86af09823a4c21e8e251d3614ec24888bd21f23c3c74688bb213a2b4400883bf1d220b3416982111d123adc7474011853a00444cb4ad189963a7426384b71d322cdc74a4a2d86ba08440888069056e0b147448e9d01be12dc0788e951d92151c74c8a2d15a13b2659b8ec3898e3a62760d4d50ddd3ade1ad808f022201a4b408e991c7a03c275ac0df0d5e1ab474a91c51d3d3a9e45487488543002c00682a09d471d9492e4e7d8b7e3a6a722ce6b04712d8e1ec8e8292ab021c3678e9500ce1afc74e80f301ba036406d80d512aa375408a81111cb23a647438e8f0a5e1dac1a1830d1c8a43ba4aac24f04ce1b3c74a86bf1d3a1aa407980dd007a01dc94d88011006202474b886912aa215c4418e8f06860c34991827106da1c0c518876b088a3a6428584f292ab046c74c89550a5e14cc74a86cf1d3d255608b8e8702363a6407980d9007a1aa40438d1516c63a541e485af12aa0d2c74f86c70d9a39d47418e798b66376273ac3d9030a39c6099959e92ab01844aa890b1d06080474283d926352d8e08d8e99007a38a4354826710022024886891d142a3a2c36786c31d3e3a743ae86eb095228c250ac24f06920a6a4a7c1131baa00f408d8e9901e6036468a80d10a5a14bc29885331d2e3a5474d8e9f0b9e58ec5b186cf077a446c745425d8226375401e81171d0e046c74c80f301b6080c0c68e711d160974296852f129e3a5c74a82b12c760ef42d780752202285212ec0f30226375408d8e99022e3a1c7388e8b031a080c01e80dd01b6345473a8e9504ba0ac41de8075100220ac0bb83d507b616bc6204e75822e3a1c0898dd5031a080c043806102363a6407989370b66455c74d880112160d2c71f425d8226375408d8e99022e3a1c7388e8b04ba097c01980dd1a2a16ec252494f9a2a14b429785311d2e3a5474d894f2c7539c604383491bc22552735c18d1ccb05f474142ed86860c348de82ec9c6316bc2d98e308673082c10482051d063a1493f8e8682eb0d7468a802f026e05d43c892930f6a0ac20bac11f005e059410b808d0b5e0d7403687850d8e0ac41de83cd1d220ce40ba909d100e39943ec926a9ccb085c046855101e22ece03f80f317650ce6741818f03223a1c6ea8e2502220ce42e84e63916a20ac73183bd07b20f347418e91032205da731d06d20c63a5435484949cc314c48424e5f895e3a6272ece91056a3a2272dc70306113966034811301e1395e8c9894a9cab07040db4e53892246148ac4e51a1fe0a7a727c34506923a3c8bf8e8c9c9b11249954e4b80da34548ab80751d1200dc129803f006a11247494e2580d2044426082131d2612dc2638e951d3210f429784cb1d3a037c59b855301e20d041ad835f1d1a4754745464b820a019c296808905ae3a3c712864b1c8f) (q (ReplayFast.packedGroup 6 0x3a34747936d1d120af46ea8191007a46bc0b841759d0600c43678f290b1205d409d50ffa5263ca2878c4151d0943a62158955899e0a5c0658341006200740118029005e009468a82b112e619f494686c30da23a7c32787290e5a1cbc74e834706023a3ca938aa1127a0acc15e87911d323a246ea9067007a28642438e92852f032c1a0811f004600a401282971d3e0d2c1a38e8d1d1e3fe485b841508020c6c7428e89057e0dd415e8e9d01e23754792803d1d3214247148e951002153c2a4883b1d362aac74b46c7a1d205e214bc0cb0682047c01782970aa2154c2a68e951d363a5c36382b1077a255474185b3132e43a684f8a0a92ab00bc06583410d8e0f6415846c78eaa0a5e0658341004600a4017802501e20a5c1848e8d06863a3c3ac895512410a5e01483410046032c018801d1a2a549c14b875909b71b1caf04297806210040658341023e00bc09a858d02723a0c27c8e851d2e0a5c35486cf1d2a26ec6ec429788560ac2065c0c10682047c018801d004600a40128e8b069a0d141a48e9f1d1e3a347278e9901962a3472c8e871baa0a5c2009527082a103474284db29063a243ec8759007a3a6c3ea864d21d204d42c68e8309f2063474b91572bc62aaa874c6a901a2030468a879124d23a5494d8edd1d2e13ec57244db9d160d3474f8dd91d160d24746834d1d3e1c7474b8703052e105474284010046393c74c80d1023e17ac5558843118e137426d844126ba1fbe2548e94852f3a2c1a28e8f004a00a41a080cb1cb237540118a8d1d0e393c74c83491d1a0d3474f80d1018200c40178d1506121c6c21a839325261f64864874d1d3604d47948e832c123a52065ce8b069a3a7c2a68e970aa23a5422085531d36008c7278e9906923a341a28e8f01a2033406580c70682047c017875106060c2418d8401082a3a24742824d0bd62aac41f88430fde241c01e86291baa193414b4e4f869a3a7c01285471c9d43263ea871b0f2142ae3ed87850e413b3e298861f004a3454a3a83cf22763a140c181330b1216bc2e285c71d2a1e447678e970bd6282c45d90a3920618b2767d13b006200941e7818328ea3b3c74790a31d3e0d3415d8e8aa147153438c937e9d9f0d1c1a18e9f1d9e3a32557c3cf155d39861028e609e5b1ab41a6829b10ce22a4796507b807e3b72819c5330a7a14e474c8e951d2e024449e4e559d0e03cc7478e55079a3a4272ac18d04060ef401284370856395473acfb902e139560c68203023e00149988e5500e5097e1af803d1d22192c01282bf1d3a037c83d807722ee200408b8375116a20ac47e8e870332097c74190a1002640cc12e8e8d066210ac831425f9d0e0d7c0128d1507b21f6474d87d50a620814326862b0b5e39d412f86c7056142867438e91004a080c0b883bd086a4216ade8f8b11ed41ee2a885091d2940ce35486cf12663a52814c2bf1d39408601e89209c4b154401283551cb2037c712500781be3a72801c35522793ece433910d117e2004248800900f13d2616b82bd0dad3b2674e85091d113ade5188e57857e3a2a518c6b31c7d1bc67468087061a43ba139c6f1091d00965188dd5004a09ca518c2111d0e3d2474c864b03fe087c74d864d1f664564403880b10a6236c72b48638fca252a325c101020a28c214bc0111d0d039625b8dd4804b3b2401285b3043e3a6a012cf491d32084474381050a5e0094745806503fe085c742808501ca0a5c899913109290a5e0128e8b068a3a3c7a48e9904223a1c2978105126e37540128e8b05920b4c7448e91077e218a072c2171d0a021410f8e9b1e923a641088e870a5e041449b8dd5004a3a2c06c80e50d521abc3598e9d1d3e192c74b8f8712120a5c75b4f8785b259127a4cf491f0d3ffe16c8e909ef7131474e4f499e9203f47bd4f49895e3a547d98f491f7344048ac4fb38422086c743818d1d0527361a689cc9f334e3c1844f8d8cfa1c7436a4f83861213e4200922e804b3dec0128f831baa0b04b228ec89f0f131c6ea4f83804a0634764c21b1d052b3e08180ff14633a1c0088dd4804b2b3c4158a3103fe086c10b8f491d064cc474a8ec902e63a7c01289729ef708447434f4983fe086c10b821f1d064cc4a288e9a959f28c4400887d1e92375400882c1057a0adc7438e911d1e3a247bd90631d1a0d0c1868ace9ef70b1474e82bd1d1e0b0474880111d0e10dc0818f431d3e03ac35482a70d9e1b3474a8f7b06e2590c1858e8d0436085c10f8303284e3a0c7428e9b0e063a5c2d9917c9ef71dac7614f43868e3d0a7b8c0ff22ad3d2603d8e8f0566496c7444a31946237547b882b31d1e03fc8f78a311baa0ef47a44f71946237541de8e89007a01e44008f499056084410d82171d0e3d247414a31877a0b0416282bd056e086c7418a311d393d6658986e5162d28c67488e8f145b3a2425b84c709823a5474c8e93146210f4516876b0a5e38827a5c4af1d293cee29e85331cbe3a5279cc5b309293b261088217043e3a1c7428e9b1d9202140c6836f1ba93b2610b821f1d0a3a6c0428ec906df14fc16282bd05823a747478e91068e1d7c08184372812220c1b74ec9843e3a6c29f82171d0a02140ff8dd501fa3ce41a38f3b1d913d268a58e849e8f0aec7484f438ebe0dba79cc9091e723a5279dc0ed01b203ac0728dd501820d2c1a38e8d1d1e) (ReplayFast.packedGroup 6 0x44cc898882121f2009435c8e950d66506c87b8015077a125c2d781828d7317d40988e85010a032c8b389cd007e3a742558e928b9f3cec0328acf0bea05d40988e85010a04d409980cb0062208487c8acf01de036c1ac87451d1a3a741288aa5283637542e78e948beb05d407780db02623a1409a81330062008c0148025019e08241008e9b1d0e424c0088a8d06ba3a7c6ea8e8f1d16173c74a8e07224e3a622e7c0251a2a1d0c2e78e9d0d8212920bac1311d0a04d40998031004600a40128d1502ea3a2c38580f101e6383474f86b91d2e2aac74a874b1d0e04644648e8f12aa082474d85cf094a17d43608e9c92ab00a401180250e1603c43a58e8726a6383474f88c91d1e1d9429980f302ea3a2c0988e85010a2afc6f8474b95563a5435c8e971c1a3a7c0ba874b0a66394c4aa8e990cfa12c4b4f474b82623a141008abf0d723a5c7068e9f0052008c012870b01e203cc0ba8e8b00ca0214065811f006200bc069882110822414708874b1d1a1c0c7c14abf95563a5435c8e970d521714b1d4aab8d723a5c7068e9f0052008c012870b01e203cc0ba8e8b00ca04c47428085026a032c01886b30a7a330c74382011042386c4828f250e061d2a35cce0d1d3e00a401180250e1603c407981751d1601940988e85010a032c08f802f0a721ae474a86b319863a1c10080d31042386c7088841120a3a6c7468aab157e1d2a661c0f3002259cc6ea46b99c1a3a7c29c80290046009438580f101e605d4745806502623a1409a8133019600c468a8e33094a1aa43d787910cfa1ae474e8aa123da1d24100892f1d0e2184464829b19863a3a719ce0d1d3e14e40148023004a1c2c07880f302ea3a2c03281311d0a021409980cb0b5e42b474d82090bd6428c0694e1b810a43dc1de91f49c1b00a401180250e1603c407981751d1601940988e85010a04d409980cb023e00c40178d150faa1f643c88e9b04122cc474b85370bd6034c41188411206231c555862d080216bc70683091d1a384435487589c1b1c0c33e84dd1e52110474a4b318e323c92385c1751d162cc43858e8d0a5601940988e85010a032c7068e950a9e15242a88e9b1d2e3a7c10485eb0e0a208c4638f489c1b383474c81751d162cc43858e8d0a5601940988e85010a032c70d8e9f0aa6153474d8e97041217ac06989032239386e128852b02623a14065941b0d66219c70888bf041243a474d84410a963a5a706cb310e163a3429580dd02ea3a2c0988e85019600a42a1914d0a8a3a5474f8e9b0d6608247084b3182ea04c409a80250c96396c74c85450a82181c5988dd516d703f48938e8696633a143258e990a823a5c2a28e9b0bd6150c74f80111d0e07cc0818e8f1c3600447438e8b0c963a642a18e950d662dac1138b308e1714ac0ba8e8b02623a140658e0d0412080474d8e870aa6153c0088e9f1d2a1c2c6ea4e0d8a5605d4745806502623a1404280cb01a620848998823108243e489888c71c663a7c84285491d2a1acc70690e98a561242842c1311d0a0214065852b02ea3a2c03280d31082208c4638e331d3e44cc898811f005e3a5c874830908022aac84250e99d2e3a7c29580850196019441188c7226644c43818f490bd6421674d854f1d2a1acc22084909e9314ac26e8441087e3cbc74a4e338a56047c01785510aa6153474a8e9b1d2e17ac55584411c653c9627c84f30c1a180273ac7190fa61e4272dc02300520094079864b01e2151c74c4e53826604c429f853d0a723a6c74a8e97215a58ea4aac031004600a4012852b0a6613cc2b28e9882eb0f640ba47f18a7a2b446ea8aeb057e1fc43558e9c82eb04d4099802f1a2a0ac40ba8e95128b1b24368879082eb345409a8133005e0ac426d8e9f0d5204c474280cb12aa0b146ea81750a7a047c017864b01fe3a6474785410a8a0afc74b8e9b1d3a11042f58491128a22dc746883d11862aac719c4dd157f100472d41759a2a136c16281751ba90b1674f853d00ce122404280111e920b041628e871d1e3a4474e8201086e040c41088831e85255668a8135026600bc15884db1d3e008c014802501e225546ea8ad1022a3a624aac0290046009407880f3026a04cc01782b102623a140658174852f4dc457541759a2a136c74f853d0d5202140128183157e1fc2065c341052e05d474f802f019625543a682b0945b3a649a981151d0e37540c6915892ab0ef40ba8e9f01960334060811f12aa3a3c1ec83cd1d063a447198dd5058a0adc5168e9c9c67064473a4955804a0acc15d82bd057e3a246ea8e9d04be3c9474c417582ea3a5406580d101820d040178739068e3a3c4aa8e97088238cc1ec83cd1d063a4415e82bf1baa3a740c886ab1ca538ce74a82b105661aa47a48e891c6637524aac3471d1e05d414b80cb068200bc4aa82b1057e26124aac29706963a3438f83471d1e032c0608d15077a0e4c1ec83db079a1e447418e9102723a1415982bd1d12375401e819122dd05d614b80cb1a2a05d474b897312aa3a7a4b9c031005e25cc3678719072643fa4aac0290682008c01281751d2e152407880cb005e0d2c1a38e8d1d1e255415886c305760dd47489085060125560ba8e970a920a5c1a58e8d0e3e032c68a839307b64a4c1568c4082eb032c06680c1023e25541de839307b20f348748e831d2205d474f834b068e))) (q (ReplayFast.packedGroup 6 0x3a4405f8e950b66030c7428137023e009489b83bd0f820ffc1b08435059e58d2072d2a72c6e125a061c0c301ca3a7c0ba8e83010a02fc74a80cb004600a401283551cb60b140788e59022e046c6ea8e871d32063429789091bb10b160728e9f02ea3a0c1038085017e3a5403180cb0a5615342a988231d2e3a6c45f82c48187039474f81751d06081c04280bf1d2a018c0658e8f159e1ae441188bf018615342a98e971d360b1622085b3091d030e7478acf02ea3a0c10380cb010a018c35c8823120e206c89682d1077a0b140728e9f0fb23a6c3a28e8d01863a2c12880bf1d2a05d474185b3040e032c01880250c5a17a42f58e9709f21c0c8de82f08e8b02fc74a81751d06039474f8e8f0fb23a6c2d98acf040e032c04280630d72208c48380310c5a17a42f58e970e3a13e235cc0e51d3e02fc3688e9485a33a3c16280c31d1602fc74a81751d06008c014802505a214ac2978a1101e24d4c6ea89351d0d0b467478acf01ca3a7c0ba8e83040e021405f8e950196047c73c9136858b1ae4072c0c31d1605d47418207017e3a5406586b30a7a1d1405f8e9501863a2c35981751d06047c0118029004a039416280f30c9603c474c85450a823a6c74b91bd13750b1605f8e950a7a030c74586b302ea3a0c103808500c6032c410882321f222fc162874b1d1e0b44a0d8dd5002a001c24b816b22251d2e0ba8e8301863a2c16283bf1d2202fc74a853d040e032c0428063104243e435982c7283a3a22162c0bf1d2a14f40ba8e83040e032c04280c31d161acc87b40e5817e3a5429e80c31d161acc0ba8e83040e021406583bd21ee034e05f8e9502ea3a0c08f802300520094079864b01e23a642a285411d362b2474b40c3817e3a540ba8e83023e008c014802f004a030c06980f30c962b3c74c8e8f06a245dc801918d0562150474f8e9b077a0afc74b8e9d0d562b22069c35d058a3a7c04281751d06081c06580630342030c07280d3213a02fc74a811f005e009415883bd07261fc489b899702763a642d78e9b0b1a12e62a286590c8d0b1604281751d06081c065806301860394069909d017e3a5408f802f06be0ac41de89971bb1039605f8e9502ea3a0c0118029005e0094295853d0a7614bc74f8e9b1d320d7cafd918d056203c408a8e551ba9030e0d0835d01ca05d47418207010a02fc74a8063019612e474f80c3058a14f416182b91baa242c7488e89100206448ab44b989723a640d0835d01ca05d47418207010a02fc74a80630196008c01480250a8e03c4516880112161b4629d8dd8897306841ae80e50d5205d47418207010a02fc74a8063019614bc3f888231d3e22fc155cf391bb1039605f8175159e396c74782bf018757bc4ae86d30f1604ea05fc1751d06018c3a58d1501ca02fc74580c31d0a081c06580850d863a743678e9f05561b4435480230052009455084b89033150c74c44b98fb61d242a788a901e203cc41140c3826e04e44a240bf8972375407286a901860ef40ba8e83103202fc10381671d0a4c5c74691e91e1d206601480c301960394354874b097237543a283bd004a2064747893d1d32192c70889551d19206625c8dd50e96039435480cb159e364c40c4955a62e3a1404288188e8b0d4c1ac8e8f1d1a2b3c70844b982ea3a0c0088e8704061d2c07280230052009424e84b3097201fc74c8e9d01e2192c1b0835306ba3a7c74787451d151d2e2578de11d311c2e0118029244d039672f80310e9612940728e7c8b9f1d9471f4173807e192c50c855f1d2e13eca0140e58c9605d4741820b0a620394018874b094a16bc0ba8e830196047c2e781730e1622e22e7c0310e9612942c480c3077a05d474180cb004a06440c684a91d223a1c749803f12aa3a2c2e78e9f22ce45941b08087086a04ec20a8e8c92ab032c8318e8d010e459a3a5c0c3077a05d4741802f01de14ac2a785430aa20ac474d8e991d3e3a2c105864b0b9f12dc6ea89cd02f312d474e40c382ea3a0c03180cb018614ac2a785490a86154474d8e971d323a7c10580890c96208c46d84a9096a3a4c74e875d13a1030e0bc909d100e12dc6ea80c31d16173c74784a925223a4a2e7c029004a34543a58351127a40cc2e78e98818712dc6ea8179213a201c41990f901961d0c4aa8e8f01861d2a4aac0cb0d831b0403b4743a51e1b06003829882f305d47418031004a34540bc80cf0416080c1038e9b1d0e3a140088137027237543608e8b0b7e12944aa92691d324d4c74f84b10e863a724aac74b1d1e032c0188d15094a1aa4934829f1d3e219c3b28ea68d830d74360417982ea3a0c065811f0062008c014817902e216bc25b84a51baa1aa40c68191095212bc25a8e871d223a4c74c8e9d151a00fc3258de11d1e25543b58e8b22ce0f3451449559b2643da3a5c35302ea3a0c065811f004600a401280f11cb203cc08b8dd51d0e0634101817122321c2e84e80032c511b060148023004a03c40ba8e83006234541058203040e3a6c7438e8524ee04dc4a285bf0949173e2968e9f1d2e1b3c4b9875882eb05d42e786b986c23a7a2e7c1750b9e17d61a98e8e8b9f05d42e7835d1d15173e56785f502ea04c474280850196173c74d853f0d7237541688e950d821ab45be46c1959e38441ac8e8c85a32b3c359897705a23a2235cc5f500ca04c474280850196) (q (ReplayFast.packedGroup 6 0x3a7c7128a110aa63ad474a8e971d3611043268491117622f448190f9053a0ef4718862a954b132c74e80df004a208474785f51cb214ac15e8e8b00223a1c5528e9f1c4a154c74a8e9b0d5e0814b1c4aa589963a7406f802510423a3c2fa8e590a560af4745806505923a240088e870d5a50744308e471d3a3a2c356873901122adc74b85490dad17d62fa88219d8612dc74a88211d160b040088e87154a3a0cb2282031d2210dc56784cb1d3a037c0348b0b1d3e2aac3268e9b00fe424a555c52f047252cc5714aa590422a867458a2d817e00941ec817c9043132c74e80bf004a28b47418821146245e474a4a31868a14bc3578ae311aa44c44309214945b0d1456784cb1d3a00447438203096e3a542979674942315341aa8e58939b02fc012817e93773a54435c0bf004a45e2410c0111d0e02fc32680d28d8314bc8e746239d2a3a2c3608e89049a188c74f8e071616506c6ea8e9d10c200444408e8715a610dc7ff46c1868a019c325852b017e00947058e9f0a9a154c74b8e9b0112110443596391042242c89986af21f220048988e9d091e38c41de86c11c1121ae05f8025040a082c7438e8300220b446ea8a0b117a22fc87c880b0fe21b02311c36301de009471e86231ba90ce674f854d1d2e154c74d84410112019c325852b017e009412d8e8d06860ce48999131091e38c42d98b62867325dc19c436f9d1e1dac56785510a923a7c74b836f04a6096c744886b1d190dbe2a48e970112153c74d85511d3e2b3c05f82b112ee25cc6ea80111d0e0dbc5b1497784162d8a4b9c06101120d1c2958ea322ce4d7401b8443213124261598e89007a24242a885491d3e3a5c15f8e9d0eba2864797490984be0afc803402d8a9e12a42df8e93094a58ec25a803f005a3a5c74e825f1d1e1dac50c425f804a45dc12ec1171d0e09740cc8f4684bb0acc744803d022e3a1c08d8e9901e602fc48490630576097c74680751d3e09744058eeb1d06236c4a58955a47e3a6a484cb6301e60acc7449159100220ac1de825d22223a34742825b06ea4c5245cc0f300ed22a688688b52836005499047f1877a05f2385c557159e378a35cc6770d490bc6a4480891d2d0b4605f8025243d0b163258e99004a2daa150c4bb1d250a5e56785f482eb1cbc19f40d3a2a23a6a065c20526f9030e08d9002817f345401880bf1d2a030c74281370272032c295853d0a7614d474f8e9b1d2e17ec73a84f88197034c74d80cb0c962b3c74c870b1d1d032e05f8e9502ea3a0c14b8e8b01a63a6c06582a104063a1c00887d91baa59cc74f42a1852e3a2c15083bd017e3a540698e9b14620a5c74580c31d0a032c70893171d190a860698e9b1c7e0a5c74580bf1d2a032c35990f7017e3a5414b8e8b0d661ce40698e9b01863a14018808701122adc7468e970a9617ec27c871f263d0a5e1ae80d31d3638fc14b82c501a63a6c15080bf1d2a05d474182f11baa24dc74382f11baa02fc74a802300522bac15982bf1d924dc214bc2c501a63a6c15080c31d0a02fc74a81751d06032c2d7829702d20b4474f82f11baa0634743865b0e963a5c04487f085a3034c6ec4297858a034c74d82a101863a1409c813702ea3a0c065811f005e345414b8dd500223a1c10182f11d3e136c16882b1077a4462178c0bf15a23a5214bc0bf1d2a05d474185af058a034c74d82a10196047c01786b905e2080c743829701ba034c74d865b004a091a14bc0bf1d2a1f6474f802300520a5a3a5c54b2dd51ae60698e9b01863a1401880250112000c74b80750a9617ec278880b0c8e13ec46d84978c921572178c0632232208c8c483bd117e002415886a912650b160698e9b0542030c74281751d06018c06580230052009474c92950a8a3a1c0788203022a37540c682c50b5e196432385fb1d2e0224485880114590b1605f8e9501962072150c02300520094079864b01e2151474c40d381863a1430f80d3077a00bc1508e8b06ba0ac468a8139026e136c9ff40d385423a2c1ae81751d06082c05f8e950b66030c7428139026e032c08f802f1a2a265c41a88bf01a644dc0438089001e3a3474b8497082a1aa47fc82b10e3e0f6c3c840d3817e3a545678e5b01a63a3c74f86ab20510a8617882c51d1e02fc74a86b91d3e1acc1a981751d06082c2d980cb023e034c150913685e31d2c74382c51d1e02fc74a86b91d3e1acc0ba8e8301960efc74888a901fa0bc2454c20b0b6603923a5c2c51d1e02fc74a86b91d3e1acc1a9802511521d2c90580d29153030c74281af058a3a3c08b8025047d1d2e05f8e950d723a7c35981751d06082c2d980cb01c91ae61628e8f02ea3a0c10580bf1d2a16cc0618e850196047c01283551cb60b4489b86b9077a3a1c08b8435035e08fa168c0c31d0a00c4017808701123a341688e968d730b1474783551cb605d4741820b017e3a542d980cb023e22e40c6964505e30b4c6ea42c582ea3a0c10580bf1d2a16cc065811f159e0b146ea80111d0e511474e86b91d3e0bc47c388b885e300bc04380891d1a3a5c17887458e3a59ba35ccacf02ea3a0c10580bf1d2a16cc065862d8d660392178c0c321e10b1656781751d06082c05f8e950b66030c74280cb006200bc07286b30d5e3a7c74e82c5010e02247468e9706b60b462a6871d061206d427c42c582ea3a0c065820b2332) (ReplayFast.packedGroup 6 0x3754567825f0d5209bc74f86d1284509be0088dd501ce049c7458345159e59ca12fce8301ce049c745834500223754567806104be3a7c359853d0c5a2adc4ab90f71216001c0b5932884bf034c74c80e7024e3a2c1a280111baa3dec35789591d2e52247468f0f221a200494882a081a7122407381271d160d140088dd5159e009470386230a5e3a7ca1186a901a63a34047835b01e201ac741826f05e20184485913322ce45cc4008861000e45640b5829881a7049c74580111baa039c7038e9f0912188c05f836104be09bc7419247011a3a1410480d284df082c6ec425f824e3a2c12880870a5e00446ea80e7068a2b3c03080bf004a242c8999173100221842d79159053205ac14e417995d63a52093c35d00da00940938e99223e3a5c0bc825f1d2905e60938e9900da00942a180f101be05e212fc1271d3201b4012825f1d36151407880df1ef5097e0938e9900da3dec22080e7159e00446ea802501be03c42a38e9f0d561d7c1a38af526422564441891d117e097c7a186ef10163a441fa9158824f01b4073836300223754012826f1d3a037c078812706de3a545858e9f0672154c2a682b11d363a5c1de897716c616cc3638a0b000a22fc4058e28824f00446ea8e9d01ce2b3c05f8025052e3a54367854f0a92128c74f8e9b1d2e0ab41538185024e25ca14bc6a90a5600446ea80e70ed600945858e9f0aa6153474d8e9722da44c446a8ae3129619241238e8684df12d474a80e706c600446ea8aeb1c4e3a7a12fcaaf024f082c74140e9807e2862073c25f1d323a3c074806f024e039c74e802505aa0b2c15f8e911d123a2c1378801221a2854a0e8e8d1d3e15448bd426f8022375432580bf004a455c0c8866084bf0b14747417989623a72074c0e71ef603a40128e990c96097c746808f22ee05e4745425f84be3a5c74a8e9901ce3a7472b812700223754897916c84bf3a5474c852f0022375432580e9024e009404891771d1605e4aee8e8c82f3049c0738e9d00223754012834f22f60ddc03582d506363a0c7488e89077e259a074ce95024e039c07780e901c63a740088dd5004a0b2c15f8e891d1600f40bc8e9f283a219c88688bf100238a474c918d0a823a6c74b894327060b4474141798022375401e80bf004a3dec2a98e991d36192c1e48e31077a259a093c0e71d3a00446ea80bf004a097c74582d505963a44744803d055605e474a86b30d6a1ac474f8f7b247a3a64185864b0a5e3adc14b8e291d36200440188b5221a22ac42b826f073a0c742a68e970112110450592090b6216cc71888250ef60ef4493812721e6137218ec6b31d3e0d5435480251a2a1d64381872f1c561f4418e8e8c82f3039c0bc42ab8f9e1f2c0088dd501ce3a741658e89007a0b54748825f1d161424077852b1ef63a64325837706160cf417382ab1d2a1acc35a86b11d6e3a7c71482971d36153440088031d2e22d4455885701121104505826f241216c42d9839d104a1dec493812709bb55b42f584dc85573a6432580111baa153c2a88e9b1d3e0d34155886b23323a0a330d1791d0514263e787cb01ce3a7416580250a123a54037917b067a4912284c2c51d321f3c3e580111baa039c74e82cb1d1200f412f8e8b0d5200943598eb71d3e38a474d923d10020cf445a917b291201ac74b8e830b66282a162c0e71ef50aae1028e870cc2505a14bc24d007a38a4138885b1011097e81480e78022375401280df01ce1aa414b8e8b00da097c1598e8905563a543558e9f01861422155c0111baa242440c429781ce037c01286ad0d5e3a7c74a83552a5d039e0088dd5052e01ac036806f1d060b147458e9501ce261c51283bf1d220b1c744824d007a01dc40088b5221a22a414d8e9f01a20aaa4c3c29700223754073806d1d1601ac1628e83077a259c74482c71d2206444c340e78022375414b806f00da3a2c03582c50dbe285c07383bd0f6e0f7c1638e8912cf5b9449ec03d2229039e14b806d00223754745806b1d06039c7488191077e259a073c29700de01b436f8a170dae3a540358e8301ce02fc01287d91d3610d429d8f391c62082c3ea88bb06ee1b6448182c7083a408c31583b90c92006214bca9d1d3e037c01282971d162aac1a980f0852f0a5c06f80111baa00948bb849d1d2a0acc74482c5157d0a5e06f80111baa009414b8e8b04be0d441598e89154a2afc74a893d12123a6255fc0111baa00f494d8e970a8214262848e98852f2a7474f80df00223754012834d155645ec0788e8d052e3c3c8868801157e3a5429e9422957f00446ea8f3100ed2aae1a680df0022375401280ef0a562a94a118e95127a153c2a48e991d363a5c3ae8cd31e5a08241288e851d1a10549b6824d1d112a9600882c51ba92a7606f80111baa009406183551d3203c432585510a9a3a5474b916d117a43e494d803d1d120acc7458f0f1d1a1d44410d36d0646105420894828beb0d1c899401189963a7406f802510423a3c008864b1d322a744108e8f004a132c74e80df0bea0d4c72c45f59d2a208474782c91d120af4745802509963a7406f80690022192c74c80c31d3e1ab4a0e8867117e02fc2a085451d2e3a6c9c189430b5e0a760bf8e828023208474782c91d120af4745824d0226132c74e80df00223a1c03480bf004a17d472c852b154a0334727834d1d32)))) (q (q (ReplayFast.packedGroup 6 0x3340698e83002237540058e95005a200473c8e62805b01bc0088dd5022e3a3c00283451d16034c74180f322b238ec0c88e5c801700141a18e8d068e3a7c1a28e8b01a203340698e8300de03cc06e80d50022375405f8d150d9e41b41e683d507b63a4462081910b5e392c7318800800b01bc002800b1bc24d4a005c011005a01bc08e800500163d2a016c00500de036c012811b2066377c74c400b8a7a14ec6ee400581ca3a2c0698e8300de03cc06d80111baa01840128005032206347488e87079a0ad49a981171d1210d4747800b005a3a6c0b383ff01ce0b0ca608e951d3a38ec2d9876b1002398c3784167871258d2073c02d01ca3a2c002800b00de034c74180111baa063474381171d1e064474883cd056a3a249a980f300c20ffc16194c11d3a41b43b586f0805b0394745800500de034c74180111baa0634743811703223a441e680db004a10d49a9865b0fb2090c74f8aeb228e327c74a400b802237540698e8303223a441e6806f01b600940c68e87086a045c9a9820704163a1474d84130fb200b40bc8e9e800b034c7418005054200140698e8304163a6c0728e8b00160a5c07383d5005a3a540379353002237545758e3e805b01bc9a980d31d06082c74d82071d0a00446ea8d15005a49dc4a240e780de4d4c00282d110122474400886901a63a0c1038e8501ca3a2c00582971d1e036c01293171d1a039c74482b528e20ae474886a91d3a1dac3de86ee81cf093c176400581ca3a2c00582971d1e034c741806f01e600446ea8061222600dc002803f007a44647498e89077a0972005c0d31d0601bc07980db002237540128087010a0314001800b1d1a3a1403a8415100220ac905817081cb00446ea802501ca3a24126806f01e6036c0738801221a0a641de816710d20a7474782ed1d1a0a6c0698e83058a4c5c3d682071d09059e0728e89049a039c400910d053201bc07980111baa01840b3826f1215039e0728e890022375401e80e681cb034c741806f01ae00446ea80bf02e60634743935303b620041558e9301ca219c43088bf02d2021c0448e8d2d8e3a5a0b4c0111baa01bc0698e83031a3a1c9a982ab1d2603cc030913302d212a474a92071c51039603780d31d0600446ea8173031a3a1c9a981db10020aac74982f10532059c0b580e50fdd0bc60088dd5000e38a20edc0111baa034c7418173031a3a1c03780f300c202fc68a910d04de242c0b38207053243cc742824b1d1a4ddc98a832303b60c9c3e8426f810e02140068e8d1d0a515c14c4173853a3a3c0698e8300de00446ea82c504de082c1018e9b1d0e4d4c16888011016443446d81731d2a381c71f417380de034c74182031d0e4d4c1058e9b040e3a1406e80d701aa00446ea80bf1a2a49dc1788e930b9e05ca178c05d088600d412590970536173435491f085a32ecc037426f84de01ba162c0d31d0601bc07980111baa021c04280c51d1a3a14a2b8864853b034c741806f01e600446ea81171d0e080c43283bd052e021c0428e12852f034c741806f022e3a1c101826f81e600446ea806122b90976129806f01b6035c06a80111baa02fc15886a9006a56ec2218e9712b23a52093c65b0e95039e45c806e81a701bc0088dd5017e009407381171d0e034c7358199079e3a42069c0d3085609747458127221a034c1de90f31d1a23f403780e7022e3a1c08d8e99139a16bc07980111baa4db4744824d249e253c066834d1d3e1f6474d825f8c9a18aa12ec0d300de039c0088dd5055a0972069caa1139a034c09388b500de039c08b8e8702363a644e685af01e600446ea80bf0a5e2a5450584951d3e3a5c35494891d1a0d2440e820512a9049e03780e7022e3a1c07980111baa02fc0128801024e39ac8ac4127824e0f647454127900201bc07381171d0e046c74c89cd0b5e03cc0088dd50b8a170474a8e9b0a5e08148ac80e503323b3c74840e7939a034c0738801221a22d47478a2d1d160d144e685af017e00942e08e9b0a76123c00a87f10531039e05f802502fa3a3c5168e8b139a16bc1de8ab5068a00446ea806f0a7603941028e8726a638a43a1800924c6219a072c06f01e600446ea806101ca0a5c74c9173000638a2037c06f004a097c741820b04063a6c8928e8681a7171474a406f84de034c74a806f01ce049c7458345002237545678025058a3a3414e8e93007e459c0448e970a924cea14ec2c51d1a023c13780d31d2a01bc07381271d160d140088dd5159e0184012829d2266022474b854901e20d6c74f82d10d52364a168c0d31d2a049c74584ab156e1ab474e42c584de039c0938e8b068a00446ea8acf00c2021c899829d8022375414e8e99100a0aac74980d30fdd0aae01f8e288543080c743429d81a63d2a137c0d31d2a09bc74d85311cbd09be0698e950b7e397c0088dd5019e034c74a80e7024e3a2c2968e970e1658ea12fc9bb01a702fc01280d3019e097a0b3c3bd017e00940b38e6481a7034c74c80111baa039c56781271d160d1414b942282d302fc01285af02d20a7212fc25f243e097c03582a10a6a09bc74b42a181a63a6407381271d160d1456780e5052f1abc7bd426f81a63a64012911f01a63a6407381271d160d140088dd5159e59cc74f8f7b06b61abc7468f0f10ce443445f880109260024947425f81ce049c74583450022) (q (ReplayFast.packedGroup 6 0x1d62722c21723f138fe83183349c7b2b942ff4e3b8b0a4c24a148217032d38ce63e87e119d938c61f883f3162138ae3c487830f1e3e62713c133030138963a6948c9287250c30249d584022752552c67d15492b2608c8ac896cb27345b249678402259a70fc53b1e71266e3cb899a9c3713947854e17810e5a4a709c6f52c6134560178d1495d71cc496b40278d12009a4b6c53512d9209639a8aea80d301a44124e118a5e48820bcc42102f128460488a109c1b046c91e4e0b841e449a704c617299118c630486309c0f19f4b4f46998cee550a12cc2590d3132de65b96c49bef00e4b3844a18f6a12821abc541260901b603683569be3182c96846b583ce1ad2366c1d50d99378e39592389bc3020cb2441bf842a06fa6efc6fd25fd377608796cc9bb3108cace4dd58726568237bc7ab0ded364e03191089a2b0074ad54b0181fe4a6a4b2c9652bd92bbe5808aee99a70f9caa04cc382164a7a64fc10b28c10bc62fd82f097cb016486e49d581ee27525f1c2072cc92f4e29b84fd0c9a29ec60d8952858b0c3cb33406b80d6023c12a812900b200d41ac90b904364adc2089105058a05fa5e4c35b0e3a4ada5d9c78729152df630987310ad611d428f4ab58cd61b8c55a4b6b87d227da5b2cc0d0e6a5032585cb0b17a61f8c5f14b6384aa59ba55acab521652c2e9fe85e517c9142637f850895eb04f4ac44aeb88ea2b4e37f92b495a31bfc4aa4acf8e6a4b32564c54701cd2afe371866b08b6525c55ad39b11c52abe22d857702824f9a555c14503992aa68138ef7061e40d2552c74d251a1ca4397833095431eccad74a9d8cfa1a041844a4789d251fc2c6815b00b6014c55448c7918e291c7524a9587ee0572543c117048d29de17f8264947b0df41d14a2d9fca3e740c68e48944b0d7415847ff8ffe1dea128c25128b928660d1822921ca4b042034a1789a61dcc3834a158346101a4e6c72d28191ae639586b892770e0449d49bb8c7a1614971498b8a5e157a4c3c04508c2590404c497784d6243c87096e10d2118ae033862a926f14bc49b4973840608d24b3c193150d1dee33587a30ef5256637f908092af1ebc31c87550fb5255623a9688929f1b8c7864943836e06f410c85fe924339bc27f8e6c92133aa47d348c78126291c7cb83131f3d22a600f802f02b521ae1ae922c90cf036c91a486582a2052ca3e485b87624d22421c10b01712106294860d09f21482412c11127e920763468079261e119240cc54109e11fd629b934a8fe338a429792fc8fdf07e402981f68f5b016402a81fa8e970ba4a9b470b88b6535a097c12f26e91c16210828f2b051bc609581b88da3014ca5146cd825608340dc46b582161ac602980b48d431c9c19e86618a9a504a325c72f06ed18d631a8a3c8c5b00cc180830706b651ca315ca0f0a7a1fd2311c04501ee07149a381a68beb10542fc45cfa5a61a8a2e6c72f05f6107419e45b1ad1e1f421a6c1510699150e0a881668a13580ca7b92d327d2552226ec4212b260ee2251c6a30d4e1e343e683b88927116c3474481890251921edc6750de655721eac37505bd0f4621281f6877f0ab4b13439d8d421f34926436f88420a04b41434d851a059a1a4c0310042056219cc3390282050c5a7433996ca04fc5e443278122152c9b740d381a63ba4766830d1dc10c8e5bb813f17cd0c762b5824886370834b5242f1843254fa176c21911350b463ca898a858b1a0cab942a18692384214ec1452872167214dd1a3073d0a663cc95fe852f108c964426fa91e58ca12ec72f05f61c9a12dc15729e2059a0edc4e9247505e61468157077105de11483691fda3fc43828fe88167043c0594173883e1e5c93241718e6a559a0b4c733050a5642073c36126e5039608185f481af14c407d84ff0bd6069c4218841118e204c26b80090131034e069901f06224002069c313061e3ff205fc2172ba101be287930100425262016c10524910096290873519361834294401180ae56ea005c5b31ef9001606b8e8b01a63a0c0088dd5005a3a1c0c6800500de03cc06d80bf004a002c1598e89007a3c8c03a8e8d1002096c41580e505760afc99890a08017039c1de80d71d16034c74180111baa00b4743818d000a034403780f31d1e04741a3834300163a7c7468e951ef6418c53b86df0d521b3474b8f3f284e37da073c0d71d16034c74180111baa00b4743818d000a01bc07980bf004a039c74783431d1a096c8ac80e5100246fc74240e781ae3a2c00280d31d0601bc0738e8d1e462482073c0d71d16034c74180111baa00b4743818d00de03cc05f802504b60394742902122dd039620a9377262a226c3078a5681af034c74180111baa00b4743818d000a033403780d7017e0d14727834d06923a3c74c8e9f1d1a0394742841526ee4db40e08e891c2e19346ec40e581a63a0c0728e9100de00446ea802d1d0e06340798fb9242d0396002834d1d3e01bc06b8e4f1d32034c74180111baa00b4743818d019a03cc05f802501ca3a248ab88071016214c46d80e70fb23a6c326894b0fca3912073c005068a3a3c16a8e9d01a63a0c0088dd5005a3a1c0c6806f01e6039474491571002443441580d1019a037468a83bd07a20f2c0bb96e51e3616bc3548e1e81cb00141a282c71d1d00b6002806f022e3a3c1a18e8d068e3a7c1a28e8b01a2) (ReplayFast.packedGroup 6 0x30a073c01901cd489e00c95a8a447006496949ad803226b290fc0192d01487600c95148a1300642844cab803232aa6ecc0191bb1486e00c95baa42f0064a95507d803241f290ac0192b25484600c958c8acf00642b3520b8032563a5a6c0191699159600c8564a40f00649c552018032549a8f7c01927d147b600c93f4a2f700648bd51e980324dc28f2c0192675475600c935e951b006454651cf80324a928e5c01925953b6600c8ed8a127006484940f1803203c2835c01920d500d600c8034a0cf006483351c5a8560fbc7ca51c38d0655ea3d6c6530c661eb28e0c735053146fe88d9286a35f2b3c4e68026a34f18ccb1693890c05468e46e83810fed24e633688e507021e9c49c519d87024f328ccd2cf22252e9e33587a3174d464eb288f20a31b0f3c9dd5183a4da180a8c0c5310ab945fe97a9554a2fb1cb4b594407834625f49738406a2f31cd4058833ca2eb0ab4703517387021e8449644038cda134c2bc845b1efa525c9e688e308064eb28b8c4d3260545be269845b0af2517c47188dd124e434c5c495810bd92a964c28e0721062a928b2c7cd076545763d1866b2401456605d93e500aa1ae28a5d5c7021a0dda8a3c72d09d21f6439247ad8c1e006420d81b30f5a4b840a882fea28b107ca1e513da746525a76fc26b1dbd44be30684e903b65974301512980323ceca4080348f5b059c1c4841b03665a8c3d692e92aa1449e30486330f161e142ff8719222544761cb838902b1446e00c91a6a23316ccaca51158e9a588a889c6330fb5442e1a68708992700646495109803209dc9c586831e81440e17b861b0162440c223845124f1440e00c841f006a1054aec47098032278497082f71e7510163d787db0e7210143bb8708a2031d349ff50ffabae07f287cc731049143de10681d5047d43ce20a81ba9d9f16cc76750f180320544acd4f93823645da738c12902fd38de738817e924324846f241999c3206647c9418f8322063c71b50e9887a1182872c43d2205438e81983b8a1bb055414b878f2d09436e84e8ecaa17f1cbc39150ad831a061c67a50a3898a199a745c1411d1542863cb90858c221f42836c16b06f6541a30ec61d0fa140d63ca872b0fa140c60aa9684a047182c979500784ce25a256cd10d10024a3a533c52f091d29662f484f08033299c8188a67206a006452c85e5200e2b6200cd0230c9200641fe85e6a06b299c2ef962aa0671e3c2d650318bb258aa814c42501621cd419f5027840a08d2811ca670fc24f4485f502182aa108cb42878f0769407e09e930aa00f1f845334a6d84ce426a533d00714ce4f445364a678fba299a80dc66b1d15401e533901b0bba401a80dc7dd14d9401e1fe85e50031400e33e874d263d400633586e10d1d0bfe3c78f3b05fe106220bc791082e59827fec7cb1ff93fe67fc8b6e9fff15343ed4ffd8e421c9c1ad96609c570d647154ff98fc62dda7fac73108fe185ca234ff188ea562a7f7c1392aa1008e01880231d1e3b64b41496189fe2122111c22312c13fb67fc83369d63023480d4223844607240e18eb09dcb3fb477981071dc93fb607c80fb20613fa604a80049f731cc46fa49b98a06011421e86c12da6118a139c9b9001e09ca75ec08301123af27d6c7911f4f17dc2a595b2819719340654f9790de27227c3cc7f0fca33b27c1c53d09291d2629983470eca1d22363c5b30d8d3df626994e09ef714b427f855d228a026a7a5cb1718aa321c6368c4716be050426989a09e931f7463e494da76a244c4a64f47a0ce16b27a1c57b18993d063c88f3b8b1a162c01a4ea98fc21f7462349099d52242475585031f593ce639a831c9e63111423a883109e53cbe29987650ac1277e2d290908dfb19c439d81528d4b521c4ef86a487f31bf41fc4f2d84ba15349434f2381da13c278dc0d901b618cc2274af995f23c3e63f8b3d07de2f72786c72f0d0a0be43914f0b80ee37dc01d80049dd7107417d91b49dd31534b0d4ee1836a163409d4ecf9c224a749374ecd810a45c2764c0852215032e29681050196470a761c2170826065a71ac0ff1c6a4a4275bd0e30f7d3ad637193ca9d4f1e5c8f243d987b22892751d04d2406405274fc63327fd3a763e5872695cf0ce4573814515f93a6e5408cd097bf15fc2c6815a8a47148c0024af99c622f7c57c4ba5974a2ea43708ba29d33427c5f14e97807603f40c980749d2b108414083ba9d27021c1a191329d23488401f96d49d1f0fdc98c4e8d8f1e16042c1938b052d3a2e22d94a109253a26292946d0a3d3a1e2bd81a3142d3a162a694109d0710945b087e516ed2a5e0d18a969cfb08640dd4e798bba39d62ec8c749cdf41cc86d84069cdb4b9c2cd4c318fca30c2735c951228539962ec94c29cc71d349464e5f96be2f0409f8b169cbb08448fc4e5ba5060cd25d8c03100420582578caf117620fbc5844aabac0243145554e5784fa558a72ac275050600d2729c7e5187d2ec65788bb09c9f50e486c4e4bade22f0a723ce472d7e050409f8bca9c8f2c9c574814515fd0c8e1918b469c771f3c31e93090f6238ec7224e239e8258647c94b4b96963fbc3af8ff496971dac3ae8ff0926b3f247db8fc31f0a24d47114adf95be391c5a883f51695391e56f83f307de2d8271dc5850f9e1f2431e91cb261238ec21885ff0a9a49ec38c92f10d8a))) (q (ReplayFast.packedGroup 6 0x2c5c62a814107b6320c2ec8c63261605ac9b9c8dd1daa224c1e1c6af07850f6e3f08b1716be31540a08955188e1e6433a96a907b6556c3d78bb5017602549b995470009395e23c8e56a7cf0e745fe53cb89424f2a9ead23525f94f4e63e86e31905332666486e319994f3e01884f2a7970e74a6187bd0fc22c5c63e8b5f18aa321c5fe86e31906089c540c5d918c5089e0a0930b02d62a0447188dd11ce3b5430f853b124e224c41c93ff03361ce410282272ada0a841e143db85220f6a5a1c7dd2596530c2ef8b42a76f0bdc1325361873a1f845fe4c1785160f6a5a1c7dd298617641ce87e1182d21ee5c7857710f62d0a60bcbfd18c641bc5c78b1688cb4a0c9b04017802e22cc2324c07873a304c3718c16959b2b348b5479f8f3e1e8460353b1898e0b8a9d7c3451725308e3c5878d043604ea5f4d13f184652fc5f4539fa5060b7a7f6cfed05bd1bae48e86ea9f6b294c1714f278ce24e7a4ebcf272cf6275c7da53ad8aee301633884d3221d1e763ce8c049dc30e5c77053a382aa108c81083b5273711ec2359214a72b4e5c143827727294e661c093cea72f108c92f83bb02a248529cac42321e248541da538d8346553a9c5c059006948e61c59238a707133436782dea21f0e048874c058f3e1e8460245ad812a4e0a23fc47f0b5938f630487851c7909fe13f90669d4f1cd475344058c3e10129c4c10f29514e0e0a08004a6fb1e543989070a6eb33040d6863323f14dce5af8b170282001402d815a9f730a247dc536f82ba00127a5d20702cd0e761ce84a18bbe530a1f8c1291c810e7673284a10dbe0e748ba948f05120fc21ced37307ee1ecc1c384a105120edc92f86df26761f34840805b0862037c219936f073a22a48e3906b12aa1f3c1b784c1268e42247a58666a6e70e7473283f0a38f18cc88986091e764ab42ff4e3d8f1618cc71e911287e310ac1f84f59884a0b421f8c3f10fba1f8462a8c631eb22f04a1d8c2687e30fc48e38bc10dca2ef28e3d1c70dca2bea9b8c79f0f3a1f8462f536f9cca1eec2f3535fa6025a429aecf2924961f6a3aac7e1184d0e7625086df0cea1d541fb828907391d5625086df0f660ab4a1884a901be3994a6184a12a161d543ab843320d619d43d98795055a1b7ca1987d913e64a9c1f0842b2ab60a2c13c8f410fba1f845e08c2718aa31b472f8e4e9e97187c7a552b58fba4ad29a9c83123424d2e3a884f09e971f743f08f4a87e30fcc1f88f58a68f0b941e682dea4fb18dc3334ff58c7a49f272bc2891cad16b630c86df0e623fd4b44814d0b592b4e3998ad2a6770a24b415335851609e401a5331a0d6133272bc0df0dbe1a8c25186790cf64aba382c7331cad1a7e95787048b5b1b7caf4879501be1a7c3c587850b594cb6860954695f70fd41f88afaa65718243e85329a496133298cc3c10a964c524f5c9eb0e494c562bf860b261f250c0958604a60b4b6c1ef52ffa0ce1e4297ec7970afe1e4297bc0fd1e7d4bd62fc8790a5e710c407852f1aa8e0ee2973c58b0b1a13cc8c58602a5b70e1c1e7817f02520ed2957c157255d16b65f285aca5a7087c07844a19cca491c37186e709421f8464144a1a5a6128415687b72986491c37386df25b61f843de91751782321c215838707ee0dbc2ef8c2715420f7c5da90f518aa04a417481411ea94b6e92386e725af1f8458b52d3a48e1b9c96992d48943491c37384a125ab1f8463144a1a48e1b9c95a92470dce128496592d3a986491c2ef86e70fc22c5c62a83f3287610ac61352d183625432967c55306aa03c2965c7e117814b268e38b1707e62f028e3c3f5238d4b0603e82e0a56b1f845af4b9d973a450a957c14f0069491e3ee8ed98fc231f2250c7b708460e1c06f86df1d1e008c1fb9683055a3b641ef84a12b59172e3ab875501e10f5603f83d4877f172c3c8407d877e4c9c15687b700fa01fc90583df0862491a1dfc49d0eaa0efa954c12907bd4a9e6ea95ae932b15dc0a28994a54b04bca7a529d8256056a94ac89319a547f68fe920ea52715e45cf9142a4ff184c8e05279807a510a3a7c74f282a1524946440b87020ba42054307a71e0c1a887c2e9221d49de1bd894e8817134c2bd81a3081617ca7a3c38725de099c143827720ce3d1cacb967891e323c42f947738ee64ea2936c1a318cd49ae1358a3c973b068c5ce52658e5a3a9a836c34929310a3609d8481006909ee21085ad21c6160c2c0828d04f600d2823c37306ea03c2821c211089d40f6080929a9deb410c77a904b20923e94767903ca0770374076823e8c87190c07850398a8e1482776c7a707ca41b20c8c90912420644763d03b1d8e13fc27e8eec9d8f40e42818ef09243248476384fd0a0637a281dcef3208e140481d52638686401287fd0ff03f549760aa8e8ea4b70554ade52598e9a339a8bcc42522f102fe05f91f8852f0a0414b46c784160484363524f93e6472c078810f2515493610b9530a49303b43ac523991520ee217fc10d0171006600c82fe9e8f00647a34eb180323ac27a0c0191e813cee00c8f3a97cb00645f24e8d80323a3272ac0191ca9395e00c8e5695930064564470580321c122e7c0190b9d137600c84dc864f0064193412f803204ba4f9c01913e548d600c947c90cb0064432511f8032447a008c0190021393600c8e4ca45f0064a1b40c38032) (q (ReplayFast.packedGroup 6 0x40ec93e433995ce0ce459249f9970a3154628874b183d190e3dd83f5a9fe31d21f5ce6507d50fb6322864287d70fd45fd83f5184a27e41f68291044e1e741fa83eb0f7e252446f84a129de1f841448b1514ca4f745ae84231cae407c1dc4c258fc231821f6c9f9044e1e741fa83eb094231aca7787e105220fac3df894911be320458a8c6118f619ac9ee857716ba24ec0138c2487d70fac1f68b1498d727e414082270f3a0fd425082910f7e1f844a388e91292237c3ce8c531ff6320458a8c6118f619ac9ee857716ba24ec2db8c250c3e059c885813d21b231aa4fcc3f509422fec5858aef05221e841bd87bf12921f844fc43f58fc20fd2639d06305b5309e43391ce96af1bfc144895486a30d441584b4385121bfc579c5f10e66395c6ec43f58fba2ff43ee83f50fba128457982271d1a2c5a579c7dd18c60a44a9187bf128e252446f87dd09422bcc62a8577261604f46418b170ce24f7449d8c271686059c639828918f92d0e211841b16ad2bce3ee8c550aee2d0c58994d115e53766ab78dd89d1b2d0c62a44798dfe11e41448e5722ca4202353ce8d206109fe144827e8d3f17c439995e904fa1a9c242869e89031e3c2404fa99f7e45ca72bc6ff1cad1c267d48708a2173ea4885507d8c3646ba011c42300453cbe0838f2e858b03d4162425f8a62097a228c54b08a12cc63c58b309c3b041483e493781fa24da13fce1d131209fa879c98927453af61f293bc93bf085c8794447888e277a746c9891d19386e3068e1a9a2b00c468a4e2b810a3af2713c4111c5538261eb8e268b03160470446a18d421c8a4d6c78f1359291e01c93b8941b1834523481d807a207247fc20911fd217607d885c8e870d143a1402d840a00b212fc20504bd11462288a0c81af082406b4b3188a62cc2908c72f2df141f610296949fdf41f49cb49f998a627e458a4fbd8fc21f7463e897717693ee63ee92ca9e8f016c9124ed98dea556a639c66d18e538764c4921098e715dcb088c729beb1bd47dc4c878e6a02a47de4c1788aa1e1c36c4a6d867e0cf41b98308929b1e3c1d592a482c74c5427980ed02c64c62113c227129a1cd4210879914d71eec527d07118e92536250822702d20dbc14887dd0fc21dbc83783f5188e45fc63e47fb8f1e3b0cb16479f889215f602d8486893f472c0fb446d8f5e4bfa204c5df18e90f7e3ee83f4844f1ebc11386f5051237d43e6933b0e621f2c33a95750f32305c23c846d07be194c1c48167093e1e44aa3815b0b1e293c60643df844e1ebc43786f50cea55d42368c17051237d43e687991cae4bc47f7438f8f1e160c2c09207076d089e11383870f6e0fdc15683df04361f743cc8291071e399496d817f254e108c094866925de099c3f08c7d162e31546318b5f0d224ce49ee438f844e0e1c3db83f7055a0f7c10d87dd0f764974551878b071e4b6cae0817f0f9e106c01481290fc231d45da8c7d190e309c5af8f4705d2243444e84092c5a068c636438f8f6e0e1c1fb82ad07be2a8c33f817b0afa174c1c78a6a87eb0fd41f587fa844f1f74732894d0f3e089c0138ed8844f1f74732894d0d521f848378c7d17fa321c58b8c6316be0fb4113479f8f3e0a4476c906f0fc22ff46438b1718c6309c1f6866d0aee0e0470e494da98639943d787dd05224afc3f08c7d17fa321c58b83ed26e629b44a652bfa9861f7473287af05220f849b9865308360e243f08c7d190e2534133816727de055c91ad235257d4dce3cf829113361f8463e8bfd190e309c6318c6d0cda0e04a7652ffa46a4bfa581c4232ae10fd65fe83f516054d862e98c74a6230e1c3db83f7055a0f7c3cc817b0b0e481a2bed2070af94b5e3c792a59c121202810c989272a11bc810499b8afe18cc722962c89030e2c9578481242915f62be879913364a841db867f255d435e0b5966b21ad3d0e217842d23a9312e7a18c4aa38318cc72e945a95971be456584cc9fdf00d490382a704ca339c36a4c398f961e44aa38fee986b30e43718c348f6b0a9c9db449f893e1ed4a7392a4a1bb52ac3c842918fba0a42527c9570f5e18cca5e91a7035a47e24fec957234d21ee4fe83a087b7224c86b429187b6530a13fc15521ba5a14148827e87b7177ca61906f0bb2293c1ce83db23822c0c59d8b2d10f62bf28e0d36107b61f845a1cb43178145ce3198ed592ae4ffc3ab89f2880b03fc8b343db87b61e6430a876f149e1f849f392d71daa31f49e98c8718c619b48d7857702d6309c8e0893b22e62ed447588a1124a0ba420285b69dab1f849f3876f01be3b5463e8c47190e318c336949708b6255c2bb816b11ba4f3447483810b6e309c30f842f085a41ac4f94ed58fc24f4a527d4c3149e17643f08c550fc20e745e08bfd162e2d0e5c78c62949f0f6c14484230dbe037c72b83b9029655bc2e791ef027a0e743b787bd0fc241bc5fe8b17190e17646318a4f02d6320c76a87af0912539a527c39d01be2ff436f8e572ade0a24631816b1686293a72bc78d07160e348f79574949f318c2bb8671073a2ff4211879501be1b7c1dc813d02964c2c76a85cf2446238c46e86ab08ae11b43c889270fee1c1c52790910702133c30f89c1184d2d0e1ce8bfd0512108c3c483b9027a4dcc985432b86564c421edcb432796395c9e587e10f7a2d0c1ce86df0f760a2463a8bfd16be) (ReplayFast.packedGroup 6 0x25f455082a90f7631d443791c692fb4feca4f94348dbb183c92f84230f3250b4a9091088bdf0e1c3cc8a0d09d20edc13b923b0f161e147a492e2877f2a041c3879d0f321ecc2f782ad298e089c3a6821b0cfa1b741df8e368bdf2a042158a81073a1eec6298c750fba1f84923875520de31b458b8b5f190615e4afb897d034619ac11088dd1d16434c62385ef0c26187c96c4c5395020e743dd8c750fba1f849239147225e41bc58b8b5f1906311c0a0901a93f327e462952ad98ea451e21986332062182421892ad23053d26b27914695030f7c1f5879915020e24329879d263e4e5484d947124b6520c7a4531fa986177c540879d213609dc1f594c30ca60a1ca3e95bd29060e243cc92cb29020f7c7a44a81a9860fac3ce87991502108ca3c90f307be4c7aa16c6150c663efc0d89395006600848944a8187be2a0287dc45b21f51d563ee8754a7a71ebc3a6867d18261be436a4a81a986177c98f8a81248d4c7e1f5931f248d31e6211861b2a4250b2609c86b2201304660986e5182130d69e986e70dca31e2619cc33186926264c486a702aa108c235939b240e0ee23ced4c30bbe1e72a41c3eb0f761e64a3fc41b266f51e463a4a998f5e1d3437c93368f3b0fdc1f587bb0f3a530c92383e115320fac98fc7dd0ede1f845fd86df27a62a94319910095330fac1f0872d15322a02897c633224e44ba540c7dd07d61c0c83787e116be2c5c54086df0dc64f4c59187af266d2a067c8894911be4f74540479d98ea1e6420d947907c2491c3ce816728d6520a3ced2470f3a1e6420d8c7528f20f84a4190f18ca605440a5911b07620e243cc87af0e9a43c4226931f05861b4a3cec799083631d4a3c83e10f3a059ca358f48a8fb18cc304941722513d263f0947f1e911e763cc841b18ea51e41f09247290a18cc88085d90fc21e743ee947ca90b491c3cc8c7525960f841c494810f32106ca3c94838fc251faa40c7af0e9a19f48b59298a8ff1f743b7947da7a62feaa3cc72d20e151c634187af0e9a113498f82b90da551b6b1081b300321e420e6c229039951ae16782b51c0d08c6118822916dd518623986a6a8bb43642ce845b1921515e2ec8f28a8a353ec5a186f0a873446c97e52a5883250e43784b4381d60c0ca1c495585121bfc4aa879908421ccc5a18ad32d4e09f423e878b0f0a29b495292fa9cb754dc65d47b585a6396a340c6810f693d2e32f856b0e6d3a761c68f4b09e23a7299bc67d266e0cc436a449b8f32126c9348139240d512e33d892103122422a1cc217083143c632990f10cfa50e213dc61104f5511e39796f482eb10840ba54458f32106c32f5439854e29da9f4cc3f16ee30745a38cbd080e337297fcb3d196a335c61b8b712c0e31fa87fd3e9168d143632f86590a1a17fa50fca1f25fe380a7a5c4230c0a015c87f4b858ca64abc7a54485890a2e12819d033076d50de14486f5291d4f2e61b82e917454d7e22690991881139e27390fea2e719949af4a3597fe2c645c6917318c918161c690ff27965544273c0b701b2226a234c4690e5a139c2b58a348aab06cc307858b09de1812275c4eb0aa9413665d904d185950ce14486b8a86302442259394a85f1e648d2542da72a4e8e341862d8c5a4e8a81ec03d2079305e33f8c16a5ef14ec97b52fbadee0cda639d28318e532ce6598cbc86a30b941a882e0a4771cb491d92fb0e41508e4f182e9148550767fe8942a82f1824a4d5415989e315a9fec86721120b6c17286f905614fd63708b468f871f0c2f353e9983a05ac66853cb8712485431693ca956b1f74a428b2d167e2c9455a8b3aa7cf13bc98a4aaf97522abc5a34f1f8f621d4478f53cb8f1a4e8c90a495d89361be44ae53bd96ce32a46168c8d1d0e329a9dcccbd168e2ddc66e95f7187d2abe6528cbd16ee33b45578cd09d3732f460e8e9b16ed23be65e8cdd11de33b29dbc78d0f12583a9d1c4e724754e5e4d98b3ca70f130425f82e2a6e732946768cef203632f299cc45b19794cb666c90d919714c6623485650999063e0c78e671fe606347d25305997a30746768c3f19ba33bc678926d8f4a100a7cccb7719a22d1c60e8c3f19ca49b466e4f6f8a8e4e1a711c4b50ba12c7619a833f0e5e3e62511cb1d0fbe2c8250fce2303260634790467b943e288c7b746798d46128c33d867921e14bfeb0c8e18a2e705ac4634f2ba42a45ca30bc6170a4d3bce795916701ea3bca822d2ff0d5a1abc82252ffa01a1aac80b52fb86b60c02978cff71da20c448024199861e3b3a0c7c18f03314b2e018802102b5489691283baa1bb1e6409e83ab21b94b063cc865307123d0295fc3870f6e4c12952c0b501b63e6293ec03b0072001292eca2505c546be07e8238a2e74abc1da51718c12469a826c2e9172d3d1e82290170d5e4132147d2fb051e3d1c1dd516582822766370901a8f571eac1fe89d8a21710cc3d98609085618cc88991830a9a13cc8d38031036d40c63d99112a03f0ab437c92c09ff719c4b0a497792ee55527fac957085a10bc0784e8d811e022c19e4dd98c1a3fd2640c7330a1131ee08080748fe71fcc138416f82de0f1a635c7fb0f21312ea588c4a85331ccc14c4c6188b645c2612c7e12ddd2fee62a917f188d2e16238921496bb1f843ee8bfc8fe310f43f84b15a18250a2573d32d02b529968b58acd0a8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c16793ef07ee0eac3cc827b011e446c3c890670b460bf43e887130f391fae1fe83f704f61c94051805f0fd619069f487e516c2190463f47eb859e0ee43c6878f0f32177c44f964f0e46137405d85d507fa0fdc05187eb1f31227e3e596128fd70b3c1dc838d07ee06043c783fd01460b543cc964f0dd11c9616789688dd31f9451a427b859e017c3c483b907fa028c13d815512d204f436f8683a6e6190e3f284bd98fe321462489d918ad12064db8993148628bc5388a19156109ee05183f707fa0b3c02f8789077204f423d96ab0f62582c16a848104f628d2240c3fd059e017c3c483b921721024454447b971a2e045768b7f169228645cd41bd983a286466e405f87ee106c53f8643037a0fdc20d842307fa0b3c16c87cd075e120471d805f2226179c23d902280bf190c0de801d07ee106c211879907fa0b3c16c87cd0f9e0ebc2408e3b003e0e9c3a983010d061e2c2bf87270bee47e406c80b900be12f48e085e68d071e4457289428c8706f416783af05b2108c20d801f0f9a1e1405183f707fa0b543e7801d09021a0c391830101b602e402f87870c8618cc71d847b0bcd1a0e3c387d307be180405c80d9036d1206010801f09021a0c3ed961d21721c92341c753086a036405c84bf00bd190658c8c851892459462b448180421e1447684dd2156120439144dd8042007c3a98751060213c439341bd89ba0ebc0de8641097e408a320c3f70836108c71d83fd0bce167e26291c0837b137420d87cd07ee06f43ed821f086a03bc1ac848d8e461c9434184f0837b0ff40de8e75231906f60de840587fa39d20dec3f70ea21d4c20d842309ba088c05d83af074e1f343cc81bd086a10143c895b30e4d1016611911a837b106c97281bc8447085c0dd41bd87ee1d443cc83a718821d4c1fe841b01460ebc21182d905860b541678301005e06f4715859f086a08440ff818f04461f945bb8ca521fe2d1c04a82291d41088e5b08c7f1632321463289d70fd6088c374826d0b4e12341a284048b3f106c3a98301005e1e64b3080330b1e167ca1944dd884602ec1d7841b074e1f3c3e682d905aa0b3c1fb83fd01461e1c3c287b109ba0f7c39187210c86383c32046438f9e4c5c300464189da13bc32086330bf6090c09d803505fa03c4262811c87bf1ec43c387d30c0217fc98d83de89bb1e143ea87230e42120685c8359086a00cc79143df8f62522451a827b0fca2ea213dc8c7044f1f9487f418f97521f945c640a38f321eec0c7836f050210841f5872f12ea089c3a6867d01460ecc13d907128e6120437c947b0bcd09ee0c784210502028c1b783eb0e5e089c73187af0e9a44544ba83df1c0e26143a78aa5286252741ba827b22ed028e0c7836f07d6089c3a68f0d0cfa1ebc397897508420a043cc80a328e60f7c70382bb067e02bc26e954700690f7e37c82268147063c1b783eb0e5e089c73187af222a25d414086f91c0e26143a78aa5089601b603682bb02e901b63a68f0d0cfa1ebc3cc806d0756014c7a0406d8e9a5adc26e80a300da09ee32093fe844f1e640c7836f07d61cbc2108a6b031e0dbc1f5872f0842089c3cc8642844f1eec63a8799031e0dbc1f5872f08424214140822707661fec74a827b06ea1ac419e82e70716426c912804d06a21b7c1ef8a0c84f7089c0c7836f07d61cbc2108281067e31cca234227831e0dbc3cc83eb0e5e1084321818f06de0fac140827b044e119690880530b99089ea61818f06de1e641f5872f08424cac13d83e1044e0a0444f846506ea1ac419e82e71546283244fc18f06de1e641f5872f08424cac1f086df05aa3e44a23894905ce227a13dce6504f525fe31e85a5a276388a13dc27b031e0a0421083b9071a089c1b787bb12fe119416983750bce1e341f587fb0b4a1cbc97d87270e4600849a5497f8f7631d40c7836f07d60b54a2382e708420a0436f83b902ce0f843fd8a0c8b4b06044bf85a515471f8461a497fa07647b22d2ca1f156909ee0c7836f07d61cbc4ba85a504f6530a3ced22d0fb5169e4bf8f351c5a06247c445a5831e0dbc21083eb0e5e1e642d34465831e0dbc1f5872f08420a0419f8465288d089e0c7836f12c60faa0c7c22716ae089c551818f26761f344ac418f95460e1c11387b305120fdc977805b18f2426c218925f073a16940ad86ff025213041729089031e30922d2c7990892016c0a785a502c61e443ce922298f3089c629c28912d12a8e1138289150325a41f54a0d9f22252444fc89f0fba1f845ae875518da2d7c1c090d092fb148c7a2497188925152476c7d32c3a1c823cec7e112e11b763d98aa121824a9a316d10b0bcd185e34392988c17446c31680348b0f4f9c95744a18ca615549ca446f8c1615fc97e846f293e4c3a237c9a925fa408c8608e4c81674bbc0a781572d061eccb1783870f3202cc95782a50baa2a82059c7cd08de501430b80b32545089e2508226877f1ecc88d879115460a9483342a9935250e2113ca81070e1e743cc83bf1d1e108c92f82a9055a531c113821b25b619f403593110b0e4fec0718e2485532a0421582a915020e1c3ce83bf24be099c747813d073a23b436e87dd0fc2491c5d5906f18da431c9da48ed8fba1f84923906f18da23b462346dd88461e64a3c8c7885532a043d983870f3a0efc92f82771d1e05440a587990dba) (q (ReplayFast.packedGroup 6 0x1a4211861507ee0ee43c4838d198202e60ba81f680d30ff463a8069081602e4210828100be0fdc30486331f7e5a1c0d4842f0bbe48e40ad8a25009a0f5416f823f06e641aca2d41a98f320fdc210932b0e5e1824140805f0946516c2ef9239259606a4a4c8787261d01a61fe8c750b860fdc205960b075604f405c84210502017c1fe80a30f320f0c2ef9239259611f42be909109ee1a1c3c882fd0ca64a9451282f300d20f54358864106425114113469b968e2c845a08b2713b22cf2113c69b1932089c484469b8fca4dca320c33f0f9610bc3eb85f1a0d6199a1e1c3f7014602e41fe85c30816582c1d5813d08420a0402f83e10e6617c413e96a70d3e4204adc878508ae016c51281a925f601a4173935b0786329464590ff16ee3374678822909a63e3a1e1c641112a23ac34d87e517fe321463287a521ae05ac1e1469b8fca2ffc6248c6518de32240b584d31f5d190646f8923265a167472d45c387ee102c05c84210502017c1fe80a30f3231d4232813d037a523c39790850c85102e05c842105020ff41dc840b0ff6179c81189a92735102e1fe80b90502059c1fb84210772017c1c58789081606a463a446b9c4e1ed20d4d5b50f6a289416f8373086a03b431d81a888170ff405c828102ce028c1fb84210772017c3cc872f18ea1e34b5390850c810b669cf8b1c80d34a9481d8a8d00d20b7a118c41b0712059c857827716860b348c683fd01460b6411885df0b850b668c68653204611ac2cf423183420ff41fb80a3037200c427b82d90bbe090c118869b0e2e102c04a8b5516d22dbc6338b6c8e2f325c6008c8f18ce324234dcb7f17322e6c6338ba0894718cc304903b25ce469c2ff93cf2315102e0028ddb03123a8213dcb8d16c22ffc6248c65185231bc2058c8881730ff4051827b094604f405c84bda6b61a6c23ec4bd191502e613d84a307ee0ec41fe80a300be02e4a47935b075f028c1fe83f72c160eac1d7871708fa31d238bd2cb115213dc16c94510dd31f949f4447d8c1238f431996872af211f40ad44a381460ff41fb805f017209ec25186d1a6b616b434dc7e516ee08a4557468396e61b845b844a381460ff49ad828900be128c22b8167291e0ff4051827b07ee02e42d687e519e230746778cd1197a30fc33887a50aee46722d6cb8d16c231242d68c568c8b33c46528c1d19a22ea45bb8cdd081630fa2cfc1671dc2481a05cd4b905fe1fe405c80bb05be036c00f82b085f31e1cb16405f81460ff436f827b00be04f417c45878c7610d217cc6ff0d050b665c68b6117fe32246248c6518de02540b584d31d5505d632d8e5c80bf028c1fb83fd00be0b3c0b3817508420ee43c78789071a0be416c8c7507bf18549ba80a10b4a3d640fb8e5d0c3e150c1ef87e517fe30a46448c8518923194637926d18ad150e652930519a10f7e65a8c9d19ae33ac67494eb0df90b661fe82d918e90be6167842107721e3c16a889f1c4e5bd216cc2cf02ea10841dc816700be0b541fb83fd01461fec71396f50e66177c320417580be0ff43cc8175084631d4a7f81778dfe1cda0bac3fd02ea31d2071c0e101c626dc4c98a7113c62b5c56e875902ed05d616782d90772059c02f83f707fa028c3fd81750f32421430887370d36438a16cc2cf02ce0fdc1fe80a318ea1f3c16a82cf0bbe05d4319859f048a210c43383df208509163e790a282eb1bfc32040a1959a18dc07691d280bf0ff402f842101421cbc3cc83f481430fdc16c82d5059e017c0ba86b101b244142108245288e0be436880530d6a2ae41fe80a117be516c2c385e70f62191222ac13d05fb190c0de42d9859e017c21083b901421fec1c687890f1e0b5412283fd05b102861fb82d500be0b3c17e83fd01422ae4051864085fb1e6402f84210e5e4214154c3fd18e902864b1805f859e1e6402f80a105fa0eac39286530552150c0a5911b28d90aa61fb82fd00be0eac8e480a105aa0b3c1fe80a30f32115415489692d5604f437485e70b0a1912374c6df2656444c2ec87130dd24dca22ac2cf05fa1c9416183ab0f0a29dc3d887870142017c1fe87170bce4fbc5c2846b09de12d422a4717859e0b0c39282fd07561e1453b8653027a028402f86df07fa028c3cc947d2656055c395868284cb183c3c395f30f0a53fc319953322521c5c1324725859e017c05082fd07561c9415483f707fa167c2f385850c7a25fc0948e2285534fbc0ab82a88e4b0bf43d8878701420ff413d85e70c1258b4319927121450bf6050805f059e0fdc1fe816707721e3c3c4838d05fa169463a46458c7a388a2d2d3752c590bf6167816700be0ee41c6878d0f121e3c05083fd0f3250743fd809105b325fc2f3939b2045028616780a102ce04f436f83fd014609ec4b49373027a190a13dc3fd0811028616786df07fa028c17e80a102aa25a409e868281430bf43cc827b07fa017c16783b90f1e1e341c680a10e4a00842d285d90c8a587444d8ffd2a3902861fe827b05fa0b3c02f83b905b21c941c590b90f1a008405087292c3a1f6a050c02100360e2c85c878d0ea61d4479484dd09e23a743e589ad0142493407847258b461816a9286048b47185463a42fd87fa39d405183f707fa1fac09e81bd0e4a0bf432141bd96ee30fc5a381bd19150bf63f582cf07ee582c05183fd2d560b5437487eb02ae) (ReplayFast.packedGroup 6 0xff6051955309490efe21183b507760a1c30243b780d2017c8794069aaa60edc02f80690712581484d828904ee106c3cc83bf215e2d0c0da87370b6231d21dfc069076e017c84d828704ee194ca3e8c74876f017c034909b04ee194cade8287076e04bc1c49605083651449528799238650a479585070e2a45ac30e43b7aaa601a402f909b07125814ade84090512028c09e84bc80d3554c63a85d900d10e1699c8ca4860f0e045d342fd99d633b467482fd2a6d091612287e50fce337a17ed3cb19d50a3e60a8ceb186e41945d1424598e21f8c63e40bb8e4e1c843a9936a80d3554c1478799017601a412283870f6618b40b1940526290a3e03480bb048a442c3d9838700be1e649778277051211bc36e82b904f73e2c2f34245aaa631d413d806900be18243fd86331f7e5814b4385df2596481c1228c9284f7554c63a805f00d202ec05187fb09463efc1db945b04ee0a1c79d962d098e4c6c0c5935a80d301a4aa98c7480d3554c2ef80690176017c3cc827b070e1ecc36e82a5051e4b2c30b428f84f6017c034836f0bbe028c97794b90da109ee05185df00d2115405185df0176017c74a93e90fca09ea034c05f00d20bf4210828e85fb028c05d8ddf00d20a2402f82fd060e4cec21884330f9a1f3c37f895908ae016c260815b05ca00a4844906b0cce187c1c28ca5187e32f46788cdd271a2dda1c2c7e5190a31246258c6f0dfa3222183c0a31bbe0a6217ec0a31bbe0a24977829984f61f9432240698c220a64144805f00d24cec1c392ef0f661f340a78aa102ae053c1448ddf01461e642d085ab0f22420491182bf136e290c4f1885f150501a66ef80bb00be028c034813d090211e2034c6110512377c02f80a30f320edcae690330f1e1e2427b8485060e05d403440bb877e0e141fe83bf01760e1c1d6838512d204f405182fc81770e141df80bb07fb1fec1c1d5530bcd0aa69a98445234102ee1df805f1d2a0e141c38383077e0e2c1c3805f1d2a42e41c2878d01460eec3e6872309ba02ecaa982a881c31f9407043df8fca1f8c58742458f9e22a4319968702b601341a893fd04890efe1ef813d077e314caa9805f2c0a028c25e42fdaaa60bf21dfc3df00be028c3cc814f02ae0ff41df955313910ff61ef8157029e1e6420487a90b421e4453f911a87bf017cb0280a3076e0a24a5c83852aa61b421c2d55308110e0eaa994b901460aa637480e084db22a4a28405f880a017a132cb43181a42bc0dc81a98b122c52071cb47272e2d02070c5ad163101a606a80e106ee038a02fc2a904ca01a40d4815102aa0eac1d8813d0846017c1fe80a30f3253fc1368af30e5e11f41c186330e110e0e1c187e5194a334466e8cbd19e2134c9858c951ef909b63cc8069084653fc13283df04da1eb439b4383996a32746658ceb19d2335c269930b0ce2238c46e892721a61c34a6d954c84db028c1fe8069035205541ef83f7027a0f8423e822f8fca32945a38adb183a33bc87f8cd1175233b465e87a50cd615dca2e845b279a238c46e88e707060e1448988e910721a542dc819b033a09b4245822f12f50f7e132806907be18ccb1089e11382522488943df80d206a41d8805f04ca194c33c845702aa523c1fb960b027a0ff4051950309ce1f946428c4918de32241ef822689cf329467790ff1752337465e8cf10b3a134c33888e31f36232c493955887bf238c2698ee684cb0ff463a81a9076201a402f826508460fdc3cc861529fe1cbc1ef8fbf05f2516c2b484c7234e06b40ee90471c7e0b7a1efc0a307fa09941fb879900d2108ca7f872f035204f40aa83b100be2bcc151c47d0fca150a132c3fd18ea01a40d4814b02a20eac1d8842300be0fdc3cc94ff07be09bc17c945b22e606b49ba8fbf0c6653fc30a8737225241ac151826485f318cc0ea82f91cb909be7df86330c2a19e413784bb28b509be0ea8e5d0f0e09ba1e1cc031952329c65c8cb5185a0f0cab2838122b90f7e05183fd00d206a40aa83f7027a0f7c252c643194a30746778cd1187e33b465e87a50cd615dc9cc43df81460ff403481a902aa0fdc1d8805f291e0f7c3f28ca5183a33bc6688ba9187e337465e8cf10f4a4eb21efcb8d17fe32146248c29189631bc64487a518090f0e6018cbb172e4194616422798ca4c2c62b41a980d2108c1fe81a905020ee41c6822700d2108c0d4828107720e343c4878f02ce0fdc1fe80a30f3253fc39785df07bd06a615481a900d2108c1fb84a502ce0f0c1dc44a580d206a431981b10f32108ca7f89830c1e09dc144828722521cda1e1c63303621e3c3c485a483530ff40d48c74844f26242f341a987fa06a40b38289044e01a421186152a4a0a1caa881af240e0b1c1668277231a0e241fb879929fe017c051873707864a2cb4693f70c3e139c26684a526bd139e1fb80690352108c30a952502ce0a1caa881af240e1e64a7f82890e6e028c1fe805f044e0f0c945968d27ee187c16382cd04ee46341c48e4d094b1f4c9ad8499943e102c60e8cd119ba42ec65e440b8b4e2d2c3b5943f15150f0e1c4842f08461854a92823d085a47548358751093218e4275422780d2108c30a81a902ce0a1caa881af131106a603484230c2a017c0d48289050e0b34aa884e70062177c243822725165a3499493f6844f199432d84cd094a3ca407790428353))) (q (ReplayFast.packedGroup 6 0xe9c1d4846b0bbe4bfc22b86f90ff609243c683790f5e05d425484bb07764edc369866d05761ce47f693bd0f9653ac9e686670b2a187c47188dd124e434c383868b0f4e30049d08c0a84931be4552417980be0fdc05087fb014605a4a1b82988143028463a41639826381a050c05f07ee1ebc0518163050206d411380a307ee017c0b1946b051202820b1c05f07ee1ebc0bc8163044f15ac8e04163814605e402f83f724fe2a640b180a18bbe56149f492ff29d61f945ff8c65185202846448939044d073633693c882f30fdc02f89570f5e028c3cc81b5039a06a43cc83f700be1ebc0bc80a302c606d421083b9259642443c886691392073445495b50f6a1e7c4ab83bb0df209242669269128a4ffc16f863b208d092605183f727d2017c32c822fa7fe1ce49de812f0fca2d8458c822f17fd05e602f83f7014606d421087af27de05e44e49234839b1ebc397867d22023eb473141b592ae1ebc9e98299035318cc3048e45234d058e02f87af01461e640b494372b2237d433a8ed90f9a4d6c3c893e508920ee41d78163088d017eaa9805e8167159c847405f816610ac05983890836194c02f8799036a1ec40d4861b085e0734140834d190e02c481491792c0a059cae48373208e0bdc881914f07da4acc84c41cd80be06a40da80b321961e644e641a9836a1ec412480b30712106c329805f0f3206a41408735190e059c0e685d515ce02bc02d833f067a0dcc1f687db085e4754a449038839b26ec17d92a4835309240da80b30836017c3cc81cd266e1ec41c4841b0ca6017c3cc81a9054609b413b920704ca501c6ec426d8712106c3cc816724724b2c1db826c85fb1614a1442a38c2629920e6d361036b017c3cc81b5102a02cc0da824901460a8c0138f86836b02cc0da879908360efc02f41b598ea017c20480a3054602cc1c4841b0ca60bf48e492cb115209b45a194fb036a068494e920700a615aca2d8867047e045c18181cd14690bf6124840901460a8c059816704ce0bf463f8c8519160ff44d942fd88360e240b390af034207363f28b77168e334465e8141039a23cc9ee42f99d362d1a151c79900be51fc059428f8ca6059c2c094650b06481a124c0b30836017c9be8c74816739d41d980b30846017c3cc82490e6a41c42f34249880a017c059842301461e6412483f7070e1ecc2188e8f26765a0c36e8151029609dc15c82b726be2724219931927290926051840500be02cc1d982a3027a0bf414783830492505463a82f929d60c1c1dac7e5183a0fa45a34383827a0e0c17c8c74870756149ad828f29d604bc23c87e5060f2ffc1c18c8485f315ac17c42fd816627a402f42a380be02cc21182a3076a0e341838c74851f0a3c9ce82fc860f1e2430d80b8854731d4051840500be02cc1f0935b0c36108ca9283b326fa11bc1dc826704ee0a1c1518f3b0c6654cc0d884e5240d0a8e1e194eb054604bc23c87e517fe32141838c6488f333bc60e8cd113ee0e043ff446f80be02cc211861b0f1211561c680b9a6ea02e2202c05f0166186c211942e8767017ca3080b2854730dc6748cb5182a0a3c67594eb0f4a0e048fb40b380be1e640598421077d09266148beb07d22c22071ccbd1cda038a097ce531851038e5bb8c3f183a285466e40b39cea0a8c1d9805f014602cc13382890812038c2f791470bcd038e97f8407080a0ff4071930d187632145b98cb92c0e3362059c3b305460e1c218805f01461e6497796830f9a1f3c09780b3049217bc9564249a5961ecc84887910cd2101c63a92ff07fa101434784572bea10cc2b38248880f322c5bb8b4704524ee2124d2ff027a10141fe868f08ae092428f90eb099e199c30f87e518ae268463740b381460a8c1d9805f139202ca151ce75054631d21fec91511ca1f941fe4405a5fe1a0c3708c3b190a32e466c960716810ff605082268547028c02f812f0bbe0a8a1dfc735149d0eee6448b75187a336c65d960716890ede2c2868728510ece63a85d9025e10241fb805f0146179c151c3b30c6644bc2b5945b20760a8a1d9d3e925fe1f945ff8c851852315ca5880a10707089c3d2866b23450a8e4338759208508be2038c6e825f2d5c02f40a196c22c640a08c5680d32dfc5c08b49172e2bb42038b9a80bf554c034805f014256f40a5909b050e09dc1c496050ca64e543cc842f085605f411787b1025e470c2268c0d0c6e1742117c05f01420e24b02909b051201a42118799045e303439b94fe845f01a4050838900be581484d842b2b7a028c144813d24b6128423e869b045e0fa46278c15180230644ec8c1c8143554c034805f07663a54b02838d05022c0c1b783830146255463a813d0f121e3c05085a505450eceaa98c75070601a4211879929fe0ecc99d873687671e64034842329fe0e0c1d982890e6d0be617c945a8767017c034861508461e641dd83b302a2052c3c4838b144a4dd40ba87d1080a07e21c1d55318ea01a430a84230f32017c1c185db014650b4a7f87b122d618dc78f872f0ea61c3c4e483bf13e6551c0a88cc122e50e0e1fe83b707050ff6034861508461e641db805f014650b4a7f872f0e560efc0a8814b07fa0e1c3d98431154210ccb41879f054a0adc15c935f1f16272499843fd80d2017c30a942d0f32108ca7f872f077e04f439583b707f91016af5931305b5) (q (ReplayFast.packedGroup 6 0x39aa132c05304c90a66011828e852f15dcb0a428f8fba4b22146c7dd256a1f8462a828117810a26aa386a4850f1bd4b364281828a1dc486a87be84ff1ff43df4277828a2e7c83a426f883a0bec350426da422015c2e64265a5f61ac406d830884b71b7ca478290849318243004231991a02545cb422f9062193c18080ef2821089e052935484471adc93484cc837b19f48be867d037a1e420e6c7dd190506f68808fa727b506d661287dd0fc2512c62341a98862159a0bac0d92a51059e8128ef482af26c40dc4155989232242698c6e82a31d4c3a880f0829f0154195414ba71e56d2071c2e701c3133c8d040b982f20faa051cc1d01431f945ff40698dbe378c148405f8ad62062011c05f0046194c20d838900d20fdc3db82ad298e437cb418129262256ba034c05f0f5639d4034406d995e116c64b406980be1ebc01183890836194c3cc806900da21940a8842f014206cc307946d1e8210b413b8681181a0c644fe40a18f32008c02f87af071201a4329806d10ca1e440a58155083625c42c780a10502179c217895729fe411c21680f123960294b48931706690286051802301423032051c0230712017c3cc90f128e2426a050c79900460e2402f87af280a00cc217841b0ca653fc21680a3051251c405040a380460e2420d805f085a1e64a7f8653085e426c76c90f1014353ec39b81dd0ace1482036c05f0f5e01a403680a10bce017c3d780a111524b2c0118653222618cc216842f282e3fd437c906b006a481c03f945b00b6045c9c140a180460e24329805f04b6053c9ea406d98ea008c1c4841b00d24a9403688a900be1e643d792cb21221e4433e945105e60a0433a865312ae49fc217879f01e21be483583d500fe1b24266406d8f32017c0118653071201a40ab814f08da1684950406980be1ebc01183890836194c3cc95bd02ce463413b828128d60b3c15a90af00da01a40d792071c9a1134a028c1680db008c0b3828704ee194c02f92c10cfe167a034c0690bce028c034802302ce0a243cc805f0f5e0e2420d82812b7a51ac8578277168641a43c88669058e0b3c1668267231a194c2168f8720d601b422b84cd0d8a4ffc30f865b05f20ff434887e508162c62036c69507fa23bc67840698046059cade805f28d601a4239828e80d3008c0b382812b7a52e4118402380be1eac63a85d900be1eac63a802300be01a43db838700da0ab4a638799254e57043c5962c8047177c02f80690f6e0e1c03682ad298e086c709836f01461e6495395af257e39c4014802325de099c97f867d0f6e0ab4ad780290cd2531c10d8e710862255c9b2840707fa1a4434a86df08ae01f4835898f25460bfc070406980be1e640508df524fe2a64034842302ea017c0508df500da01a481080a324fe2a6487a93bb025e27247c393950062330405c8b8d16322ffc6328c6f1912312c17487a702d619b4887893b1f0a23ac2f585b681730ed43f290ff17523e8467840698142017c93f8a990146038c3d78227277643d4111840700d202e409740e380be028493f8a990f5e266c11190f52776017c54c806d014604bc4e480e3027a06f423d80b98fca2d8458c8bff01723192071c05f0f3216041c792d725420a3205ccc6f1912068c9ef40a180be01b405180a1050205a40bc80e301722c0c0da40e380be01b4050960502f23a5409e816901461fec2ef8f87025e038c3f28b61189231bc6448c4b18ae068c336870b0eb6285a071ccd1197a0e142bb80e282f31d34b5b910105ea161a050c05f00da028c3cc93d30172028421194ff0e6e384c4e48e568173255c3d781a88143028c02f93d3053101b663a80a107ee01b430d805f1bea108c3d7879929fe51e439a8175017205e422a41758f5e3d2c8e040b9814601b405084230f320fdca3c83e10172561402f8df526b64eeca7581790772099c16682cf058e3e1c0e68175121a23749b190b3199d073621183b90c36549402f80a308ae15ac76a84cd0c3e196c0fb849b093105e6051805f00da37d405083f708461e64a3c80b907c256147c394eb26b61ebc4e4886502ea237486e4175825e224c0ba87e517fe319464487a7070219b43fb4175983a27dc66840b988461e64a7f805f0f5e0554353851d02ea51a2036cc750142108c02f83f70f5e1854036838d075602e2036c0a302f20a0403680a107ee18547ac842300be255c3d783b9052e052c9ba91a7036b3e1c0da87e5187e30746688cf1197a0e141c087a70df506d65ff8c4918ca30a46378c8918ae1e9c201417980be0fdc05084230f3253fc30a87af27a61cdc1448ed902f20e341d593752ad105e6050805f07ee108c3cc94ff27a61cdc13f82891db219d437a87af077255bc61c826f12e102860508c7480db017c3d7872f0e9a21ccb5b8249251a1be47c684ed09de01b2050c0a1074e0de41fb805f01461e643fd81791bea51e49ad81b52b0a4fa497f94eb0fca2d845ff8c6519121e9c0e693dc836b0fdc93f8799074e51e41d5805f0f5e028c4a689b713c6290c56b8175276505e602f83f701421fec1c6818107520eac1d3878d0f1e028c3cc8179036a092423585df25fe099437c93e90492255c3d78175077608bc31d8659159609b43ab86cf05b2411c06f8a1f132509b63d7886b0da908be336822e84cb028c1fb80a102f2017c3fd81b50492) (ReplayFast.packedGroup 6 0x55203ec41b0bca01f457c41558e0e1f94885815487774b241dd42f385e60fa2147c3f319d90a1e147828687e72f6c1f98b3a850f0a1c145c5d908350a1e223879507c20fdc3db82ad050e19d414582791baa4c9c01a43f7888e0fe41dd96f3088e0fe41f68451077e15dc1f483fd077610ac1fb87e506fa2c640a194dd11c6239c49388910e960e8c8038c8888a3177c20d44498352516a223c41b00fa17947874421978a30ac6508b9519460df4793441b883631d2157c2af1e75106e1fc807d0489103650084cc85eb1edc17a440ba18a074a203cb97028a2d22202c0050a460c4c7a944038b7a484a03ec02300fa0f56b0689648727068c8a04259872657c20ddc78b0f1e4a9a03ec07d07c24f42059c0db0e5a44bc05384e9016506563f28bb880fb31d42ec829900460fb403e83e9077610241df819508560fda0cac7a30cd615dc3f28b1917864734a15407d8532008c1dd83ed18ea1a241f087b704b20eac99386f9086610ac4ab84312b6a01f480f906b01e2263c915811706ea516c5bc84f90a42008c1ea857b078e19b41fb8a2709ea134c0ca8adf0376068c74387730ec60ff48238fd8832b0f5426983f723962d341fe82e927523fac49287e511162c645e1819524d50ff65c694e316f50fde5788c2887db2f3c59783ef18c90fa65a08c8507de2f821eacbd116660fbc63743c796162d141f78c88877f2c9c62b83ef17950eee6568be687231f94677438d97ce1b845f04351870e498497742f980b20a4a17ad4c7025256ba170c08f01160cea0d4c433035102be05784771e710a8e30995f30c6203c212cc02f07220a94ad741e982da07a41f5872d2d6205b41f594c303d24f14151802304b10a8e11d866502e2138c8e5904705ea4faa12cc0b1084a186c51b81f90256574c79c41e9a98605b42b581e91f521a241f5872d004607a427494c30ad642d423b823702da423c22b92f90f760ffc30d83c705f22524487868f0cd2076c8a59063054508de149825523e507a60f483eb02da08dc20f8a98846f530c0f483eb02da1be43968a99071a255c4c28411077e3d0a0f4c023078e530c2b587bb07fe19241f5872d02da186c27d82370cb609648d291ab03d20c7426084bf2092399c82593672da109666da8db71b7214c425f84cb2d8241ec682423784b2530c2ec8023078e0fac9e2856b02da11a43dd83ff0c921cb430d84fb038257f43338183249608dca0682e102a201fc1dd8457097e0d421e3c68915450d460b681c105f2252448786971f4a399c93c8ff285c315ac30d86670c7257f4234872d291a418c1a8831d097e13049c3936d05c10d4605391e4846f36d46b78db11aa2041429782030aba235c42987e1046d09660b6877f20fa530c1f593c500461eec1ff816d0d0a1dfc2ec80230e5a53fc9dd83c7063a12fc260825906a10f1e342878d0f1602b40f181ef0276182a1e1d1491bed0efe25784a921cd0eee2b690e6876f503c44d43a7864e3ffa1cfc21f042e4b42151c2db05ba130c264851e852b04a4a864281a2862bd48a040198366183c97087ef00310946655841882db008c577802307d61eec344816d0dce1b8c3f08fb918ea320c0ab829504d62ed20b6cb5d1f720dec0b683eb0e5a1eec15192b50fba1f8463a861304a21e5c93292cd176a09ac4a78c83081a5ad2128c7e10fba0a0462a416d8d12008c75487e102da1ef40b686e70172099c128829585221b7c5fe8c35299a381c4438295252909460b686e7178105b6577839f2de21eec63a80b904ce1f741f58b5d0ede0deca66894f11122234641891310ee055c1d386971716318c22f8459295e0f141e3816d04a10e7e1cf86e716bd0e7e1db83bb076e02e413383bf06f61e844a8839e877f1f745a943bb87ce0fcc57043b991ca525a1dbc7dd169d0ed63f08c42817306d405c924684cb099453643b388661ecc0a887db0c724bca05cc29901710ebe22d859a87571be48ba40b98f76102405c87dd0fc20e743b78bfa839b1e5c2bf8e3d18d505e633e922682af44540bc40b9a986008c3dd8b051d520734354802307d61c0c3f08b5d0fba2c8c5e087a127fe1ebc1d391130c3e318c636857b01721b7c7038985052a122466988990b6902e63ee87e100462f045ae87a122fe502c05c8977176902e61f581570171073675481b515460eac3f081cc8757008c33587e116ba4ad43ee8bc10756177ca0543aba0ea4f0424943a9873a30421d3c74d22d50e3e0a191c4837b1ebc0de438d8cfa45f21c1c78b08a10e062a68b3086f3185424f43738046478a1b7c1051cc10d36100862283ff07fc323432b84d649da0abc2fb242209b4232801d0042408c195878d02ae4ba2195c25d1e5a13c217fc39928090b663ee8338836b2a040da87b70cea3b6437982ad09521b62143c6f5050e0ab4a8582e1022648f20dac2992986177c4b485d91502008c12d8f91128e10ac19582d90c2a3d6454089690866176412d842b1f22252449188df1a2a3efc8188e3d0c660bfc0bf8ac9047a039c3f0854d13f254cc301857503ae075498386a3099606d2195c7dd17561f843b7875518962f0418ccffb19050c1e3ed928127ed0bfe818945b08624a0217cd3710f7d0bde07d8f7a85b3008c14782d885e72bec5de83f316250b66540802304b610ac151c7dd0fc21dbc3aa8bc11cbe)))) (q (q (ReplayFast.packedGroup 6 0x169e80985b700d6403c0bd90110a62169c4088817100a236c17e9009022e044c7f28e49246601ec0c98f4c8b4f404c2db806b201e112c06a85a71c92044c08890091fca0d1c1a19017200a3ba438e84fb19362ab453a860d1fee3d34b4382552715169e035900f019a05ec808853101e6170c80481171fca169c7a681930392171e89c92328b870bf446a85bb900a37da2d3c17b202214c4079807b1016236c2d345b5838a3f1203dc07101b201ec919406b82f6404429880d90b6a235446988051186203c0359009021a045c0898ed11fca392427f8a7524663d3403dca2d0b8a39c2035c17b20220d0c802806b1da201ec8058df7095a392203dca7b152617a42f581c113be3f12035d00502f640446c88109021639247f2807b1c723a5c5168ff71e9a0c9403545b98556402a2dac17b202203cc2ae84ff09fa3b44805810d0b6a40222dbc17b2022404c298858f1da20424086810b1c9240242db8ae305fa405480784ab08a2402a2dbce4900c23f940bd90110a6203cc46885ad1d9a28b44e58fc485fb05ec80880f30aba13ec17e45ad80c223544688805005a000c03a42fda10605ec8088d911e5e2b8c80b90150d7a2b9417e963a8b1f05ec80890130a6203cc041858f1f3a018c105890b0b59163e0bd9011202614c407980dd01b603542c78fe5022223247249009007201dc76e880b0a06236c80585b595c612ac80a45b19c9200e40bd90110a622fba2c7c08302f6404480985310b62163c01645b182f6404407985ad91a2169e2ae85a58a06167e254900a8b1f018403f8e4888073d34285900e82f7043c08a8ed11c92100c0bd92328a7311b4802450b838207147e2812b28b105ee201817b202e04647f2810f1da203cc29c858f1e9a12bc285458f900e214c0e491528a7308143ec90128a174034201817b202e04547248061021e3b4408d900901b2142c3ec82f28a17200445a880501f2401428585af0fb2404c20d8e711f39142e2479221141610ec805900f0a163ba2201c1151c9201840878ed1007204647f2811b2012036406a8d91145a064c2c38f4d1ce204a42d785c50b8240341799013040a22e44008805116a03e4910848f200a402c21d840304c6016c01a417b822a39240878ed1007204647f280f302f6404c29c80750a7f28b40c985c107e23d3229cc4af201a14f40bd9013023640241a381151c9201840878ed1010604647f280f3100214e448582011f8905ee0bd900b0236402408a8e4900c2043c76881191fca14fc1028ad5100a4a42250ce491fca48cc51681931e9a39c42d785c50942403229cc803101e20040bd900b023640241a381151c9201840878ed10072020c08c8fe501e614e448582031f3a04c42b68501201e17ec4f281bf03820b1420a90048adb026c04c830f03824ddc80245398a7a14e4806900f0ada500a0bdc4a7201a14f408d9009068e04547248061021e3b4401c808302323f9407980d902f6163c56a880523123a5c516859d9ce23d322c7c1191fca0814100820320263f147218f9c82f704647f2817b040a080c809836b8b823e720bdc4a7201a14f408d9009068e04547248061021e3b4401c808302323f9407980d901aa364456a881b12162014407887d23123a5c516858706d63d342de85c702f63fdc2d590971c9a0eb4ae9458994ea3d322c3cfe51c9228b40c991051e99160e6a087d08b031e4c5b245779e76561c01a4543a0522d8c9f5413ba076219c75891910275148e3f28cd0853b329c617829d179d147e8168be681c7580444390d3113a4aac07192ba8a3715e40a294d287230e44642440b827e3af4115840a81c30b9c07085f289ef03f488344ed80fa2eb2151cb55028a300a054d12f0c661cd430987810f921df43009113042e0d84151856701523f8ca2d8117067513ae2fd961c89d3151496944e78f161e3409d44e38b56574a26ec5bb07ed0e361c68bdc880b10144be44c98f760e741ff40078a7a1acc7d9941b002a001cb6a8490897b021c91844a58e7e1362251c75d0abd12869108495207e1acc805449f880e2dea241c3e11f1509be24186b9283109b69a6914283b71ccc33b89d305f61ae413781db04d9126687088df0931126e09f822b2bf112661d0877929b9124e4ab843325e5122e090944c890b49f403a448182fe485c0be447d80ce022429a913288f70d1483c436b82060c4c8cb822906d511e6370846286a30d44ae941fd83fa07e4095963e88e701f447b446f981a56fa236c25500460a4a235c2e91c5e4bb4ab6425da5d21e3412e44698e6242c2199c26b0665119680e8f9f0b664062199c023175d015602a89312d1a0ccc32b445f80aa24c49c4851b2879116628190870d81115606d80d9086903e607c8e9288a314b427e8952889b041c8779169061613ecaf5444788264cba20dc82b116a16cc29d89b528a50ff601f80752d9203f47f343f7889a4d721f9c34310b90fb632d918b04910fa6a02949887ab501427843498692056490592a8878f0b6472341bb8f0e06ea1dfc02f003a0a4a179d00d0a76404a145d42315ad01f601183d500460a2c03e42879caa0cd212cc7b904b105563c9881480fb0a1c20d85e500fa1e5414281690e66177c4128ad312c61bfc0da84572d4e19a417983bb07da0f1c1df873b0aee544c1df83c70776391c2cd88e3124e) (q (ReplayFast.packedGroup 6 0x5ec80880f300f640341a88ed10806044c80484a12016140c26590150ed6262c46a91310d8212963ec904489431304201c3511da201ec8068e49080605ec808852f01e612846fb44a38b5e3842250d15f1015100e00783511da205ec80885032016035406e80db00f640340c28fe523d24e1a0c2ced11c9205ec808852f01e608840c280e910a223541b1900b080615744ea84fb09fe12067e2965f201d100e0bd865120210f0e07980d914ea02644b6840286c714bc28190cc86a3003c084810b1c923f94074915b02f64044007807b0212042c074825f201604348048801118212fc80a87d9202e41143a442ef8b5e170449b8f9c84bf043480481091c9205ec808900d01e600fc03a88011016201446d825f0eca03e212fc17b202222d470885af02163f9408690090a5e019c07989d10ac2403c32482f11f8a021410080e581ca03e63ec901681d33f9429f8e4880f712d403d8ed102120434171407b896a4054254900b02f64044079850301d2402408b81131c9201ec08e80f9202d047629984a281f31f64007407b9fca23544698805101e01ec2c440e9801e12a4805817b2022140c0498d9101ba12d480a85bf06c61dac25b8e49023a097c32d908d01d214cc80790172c7617dc934400f82f6404406e80d901b6404c298800f0c9a3f9408891cf022e3924768900900d6403407c84b504bf05ec80880f3202a37dc3b5934081f3003c035900d01b2036c06e817b2022404c3268fe5239e1694768406b81b2036c06e817b2022404c3268fe5239e3b440888e490072045c804806b201e097c2ad80f9202e0d1c5c990110a06402c804830b06260c3c7fb900500ba16b212fc06b201e036406d80dd02f640443268fe5239e3b4408b90090a62097c1858313061e3fdc8028bc9256e405c38183470eca2b0c8fd88d884bf036406d80dd02f640443268fe5239e3b440888e4904970f0c424406b82f640443268fe5022e402406c80db01ba473c76881111c9214c422084ff00d62584408880d226222ac505862109ad01ae0bd901109fe036c1858313061e3fdc80292b70e0613642dd88c4801f404c035900d001e3b4412f8fe50222032c2d8900e819704447248039019605ec80885311dba03e608b900902223924041806702f6404429880f301ba036406a8d9109f6140c22c8ae5201640142229411068613cc38180f910da44b443888051036502427882091f3a01747e28131090103e6187834300ce0bbc991824b1fee48bc2dd80f90412082c7e281311f39097e041806702f6404429880f3040a097c1b7802d226623440c2855d1c92140c089900b20121dac261901484bf032c0bd90110a62097c724811320120d0c802835111aa234c89888c3101e1284807844109fe282c3fa84d70b663f142f48f9d082a06fa250c17b202203cc06d871d08b22ab47fb8255256e1d1418584150b6a027222cc4fb0a063ba4222900a86a305ec80880f31b22157457184fb09fe40542d3900e84bf08140bd90110a6203cc06e818511aa24042ae84fb09fe140c807900b2cb650420c2c071044205ec80880d901aa36448988805246628b40c985871e9a04a473885af0f7216f47088a67201610ec02d85ab17ca0d42065c06702f6404429880f3202e0614804811702263f94724825f201e110427f855d01962354469856d1186129212fd017030a40240898e49022e3f94033817b20220364250845912962354468880511fa48cc12f8a2d032616bc2ce4459830a402408b8fe5040a044c724817b202214c407980dd0e7a1164805856d11aa24042ae862909f616de2f494108adb036489888051f06387c91985af1f3a064c2ce44a19fca081480b808302f6404429880f301b20dbc01691330eba20048989015097e12820c2c08300ce05ec808853101e6037406c8d91068e1d94797836f11aa234c4688fe5100a203c4858ecd022213c41058fc51c9216c47ce8039201e04c42b684fb0a0605f4ae0900b07ba5a7484b922e801f01ac8068067202605ec808810d021640247f2800f201e02240c29017068e1d941b74185a01e0424724817b2022404c2db8185201516de298803f177d0616807808902163f94086900900ce05ec8088185200a0d0c1b7876b097e40520c2c057201e04340848e4902f640440c284f1064a16b68ed846c89e3392471c8ff6830b11040bd90110a62037406c80db1b22200445a916d091e1aa42d785b30eb23e743ea871b1c6d003e0858fe5040a0434804806702f6404429880f3001e20044058805116a236c74981850aba3cbc802843b09f63ba480b400f82163f94102810d2012019c0bd90110a6203cc6c8800f0aba2b8c79784fb202a405c2d390051d2613c489881848b4f3ba4a4486bb280913c621e82fd897e402a0c2c17b202204348048f2f202e14c4079855d09f62b940858fe5040a042472480dd01b2364424789330b5e16cc3548f9d2912401470b89030c5217a4ad984f10f2200c43d98184801f042c7f281091c92019c0bd90110a6203cc46a88d122620bf401685ad1d9a003c5168fc5091e16bcae042fd821a402406e8d91068e0d0c80b90050e3a0bf427987d528090bf60848e4902f616e4808406b82f6404480985310b6e01ac807844b0b4e3b44084810d1c9240241a3834305fa405c80288d51dd220142dcc5130b71) (ReplayFast.packedGroup 6 0x5847a6806b107e032c185830f09ae40147e2820904c20c040e3812323cd032e035881101b2036c06e91cf1da204447248039019a05ec80880f324de258404d900b201e13eca08406b82c23d3406c80db01ba473c76881111c9200d4809800f2262201491981891f3a04cc52082730b5e40340358a0b01950586066803520261b347e28209001e058412b80d901b603748e78ed1010604447248039022e40240bd9011006a404c2988df71de6200c1a38343101e405c8028e2708220c0438e830b12c2403a0b0c0d901b603748e78ed1010604447248039022e40240bd9011006a404c29880f31fee37dc779831310060d1c1a1880f202e40144b0809b08b2403a066c5e9019a05d47e2825f1da207140e38fe51e9a044408b816100b20b6a0b0c00f0bd203340ba8fc504be3b440e38f4d025a00d41e0816084bf00d4007878f0bd205d4300860d0f9e1f2c1e086071f8a03340e080d502163f940e18f4d025a014cb5589e7075a0e2490a838b09de09920bac0cd03823b0c00740cd806a003c0728ed102ea3f940888e49019a01ac806825f04e63e741e1966306e63f121e1c5bb107d0dce08b9009022239240078ec309ae07544a0835183123d32139c1330b8a290212fc03500d64034809800f0412082c7e28f9d07ae4c72066c1751fca04440728ed1006a404c12f80cd0b1e16c480680cb8196403a12fc0f302f6404401a90130a62039476881751fca044472482730496402c00786270b5e097c1e142738b7624020bac0e51da205ec8088035202614c400780f301b2193410281751f3a092c805825f0c4e24044178ac10941097e01a90130b66142a125c50325622a4a0cbc8fd0c51039600780d901ca05d609983d702f904de42a823481cb05ec80880352026042c7f2864d021203cc7ce8a2d12e6214440284c2806b003c0bd80f304e600d47f2846f01ca402c0cb8e4904960ff440088071076214c09b8fc50b120394805817b006a065c1258e4907fa202c46d827320220dcc768810d2012097c0ba86491e5e03e212fc3731da200d47f281371f8a070c7a68053001e04b4072900b032e092c12f817b1c920ff440088ab082e404406a85e914f6403c225921502b104de072900b02f600d40cb824b1c920ff440088ab082e003c80880d9026e06e453c835086e70394805817b006a065c1258e4907fa200445584171fca003c80880d9038a0dcc7e2900f026e06e429fc5e914f5065e20b80351fca003c06c81091da215540e281c91f8a3d340cb804d2239105e072900b02f640440e0853f082d167625b900c882f105c7e281c101ca402c0078273006a3f94237817b01e6392412583fd1002201c41d88530b1308d432481750bd238242b6c1a7024a3e7220bc1c101ca402c0078273006a3f94237878d0f121e3c0bd901101e6036c6c8856d1c92092c03083fd14fa2014768810d04be02940539009082e500c802900f0a5a3a4a2b6c1c10aab0394805817b202214fe089810920123b442818a93102e236c56180f881cb0394238c4c11c9111be10183c39c123e721b9c1c9078506164b38fc481cb00d47f283731f3a080c038824b00c2003c0bd901101e612a4806852f030a0434804915b100a3a4c802826101ca0224042900f1f8a04dc00840e580e200d47f284a9201a0614086900900c20dcc7ce820302f64044297824b22b620140724373801e09cc0998e40849700d4139800f0f1a1e2406c8d911c6e28b201ac273001e1e343c480d91b220444724824b201600d471b8f9d0312196c7a685ab0bce12fc7c540358496402c06a80dd01b647a480480d9239e3b440888e49001e1e243c7817b20223644919880110d20dcc27d84ff201e1114275954b1f8a1c0c2378941038e3d34096805b006a2f941308ff726464012237c00f01b603541858313061e3fdc802825700ba48041804373a466200c4078039001e1e243c780f301b603546c889ef155a0264185830f09ae3fdc0e090051f8a095c02e83730602071c900847107122ec47a6424b81aa037406d91e9201203648e78ed10222392400787890f1e05ec80880f31b22140c29f8fc5049629f44f781c706160c4c7a68ff7025a01645f2837308761a24a20424b81b2036c06e91cf1da2044472480d523d24024139800f0f1a1e243c78d911c6e3e740c4865b1e9a05d4096824b06160c4c1878ff7200a095c5f290a706021554237424b82f64044281824a8a7f036406d80dd239e3b440bd90110a0603548f490090222392413984d710922034455865b02ea0bc41a8c5e906a1135e007878d0f121e3c06d8d9106160c3c26b435194f6403a139c53f04e616fc806427384e6402c0848ed1008a05ec80885030b5e384445b88c3101e0d4229fc5af04e6402c0bd90111c9216fc806803f0fe109ce0bd901104e614bc285c4a92019135e20b90048987456c72442738b5e003c0bd901101b216fc2e0900d1f3a130c1398e491d9642745f193331f8909ce261900d01e6044c08890091fca080c139834701f1130e00784d70222130c7f244d7801e036406d8e4903123d34096805b0b56057c1c48387086905860e0802302c1130e0c384a19e9a008c09684e285df16fc177900c880714b480743c38a163d321a8c1091da204447f28a751e9a03cc06c8099078607040e285e900f71bc47e2400f801e))) (q (ReplayFast.packedGroup 6 0x540078fe500a23d340f380012451014672484a9201604040078fe503123e742e28a412b8200c47e284b5202a0144925963b1e52404c80790170bd613f453d8c1b023901460078fe5096a0054045849d151a0b8a00ac00f1fca084400a404f8982402a00ac0152016013c02881811f3a003c7f280011b22130472481891e9a0d4c9b48023047e2a1c87b841f09c653fc017812d0c9605fc20c41819f3a3644b0b80230f66375426084e306a239220bfc3212a31014600a900b0982392412b800f1fca0144768804f041e05fc0148181030600548058001097e40541ce8035201e0bd482286d707221794559403589fe00d212bc0150b3d01462e28ed1001e3f941078051220a3d3402088cf1f8a071c02785af201a095c944900e84af003c7f28001041e05f40148353151a1ec41d340518b5e013c00a900b1da2003c7f287b904b2095c7a6804104ca0704139901501be0e745468ab30bb61714806805129ce4a241c8900f0a9a4112028d01501be00048069289201e486c0288e490792411417ac3550a9a4642139c01505f909960078fe504bf083c000823e84af005480582558046071609484e280f703ec4df8098809f00549c3900a806b00e47148803101e03ec04c8edd0382192412040159da2140c02284570aae0054027803500f602448078521087e118401185910052006c4f8815f02863d3203dce490a06011407d800f1fca06041558edd1016236c54f4035802a392476888b30069013e00a8e4920123b442dd85031022231446a8849155a2b0c185830f1fee405c802825517920d6c181900f0e063c4200aced10a06011403d801b003a013c7fb84cb202a1a340e29009155a519c40880152c4907162ce8503008a003c7f28489087a26e42319045115a487445a90131c2216cc2d7819d94823e7203dc4cb001e3f9480a80df00f6060476882c91fee140c0ce88b128ee10f42ce419d8a0603ec46a87670abd06062998531202e4874809407ba02a008c768850308ae03ec0078fe50002402416e876b00f63f1410681810abe234c4078a93038209042ef8fdf06723d320c0c557001e3f9400085330a5e14b42989017201a403c809844b09d637ac49f87110a5101ee3b580df0a0603ec0078fe5000201ec561855f202e14ac073407b8a06011407d88d511a622c44078a93013607040e3830b061e3d34802815d08da16443448466801f003c724807b1f3a061c7a684b709820134263900d2016404421e852f0996008c082901502ca3f14092819d1da20714281824b152603341a681810c9a205c4d0900911b62cda0cec07b1f3a061c7a6800f1c920134260900b098e404425b900d087a008c08281651f8a049404284cb0a5e080c0318017030205d40bd91b28303003c72484c12016131c80884b7201a10f408284cb202a14bc1648ff728ee22c446a86510ab9005e80a800109f602dc185817b05924de400b8ff7200a116c22e824f0fe505ee80a900905ba1dac226832524c5005e16493791fee4014024868d049e005a0bac085202a402416e876b089a157c1a188d3200a20f412a832523ce42e20b2c12b02b2057c0e081dd0b223b44066c503130d01ee0078e4900f6132c80a407b80f6003c72480cd01ab131c80840cd820a57042d7821513961304721900d2016404c1798e110c9a44c446a8ae312961574804875d09fa405c508900e80f7003c7248fc500f63d34260900b01aa00a426384cb096e404480a900d087a058480980cd01c9058600091f5073a424c074d00d202e4114990875d1d81039606a84b7201a019c26390110a5e04142659015026a13048058fc51e9a070c100808504423644809864d04963b449dd83dd2426039480482dd0ed611341a18347200a405c192850681cb00042659015004613048058f4d05923fdc34680e52506519456889a481cb132cb42924507a218543e140d58982402c7e28f4d22a2404c26384b720224034ad680cd838616bc70888bb2262214c46a88631c3901ee0078e490252008cb1f807b0baa390203dd0130252003c72480232c7e04f40b285d50302178c26585df202a131c1ce819d202220dc3268aa121c253cc5eb400f844201c40c98a2d1e9a04a40749013001e01ec2e2925102fe570417a80ed1f8a47c4b1d900b201e12bc2f58bd3202101ee0388221145a086c03d40cb8046057203dc071044203a4179900d03263d34516812901fa05fc2d7802309c6402c01f9297244101ae011815e808710f424788bf006b202c6fb400f80e20884516821b008628b2000c0d501b2003c3c4806b1fca000476881091c9201ec0e080350326161c7a6838700a60d2201ac0011da204247248061021a402401a901300d63f94102817b202219340668531001e03cc06c915b1002201c405885311b6111c11c894b1f8a0d9c766409d80c208142988e93100a456a03dc00101ca3b42021c3d70b0d000601a901300d63f940bd90110c9a14c407980830196157446988d111ae203c429807b1c3a02640008043007200b47fb8e49059240241b2809c80f705847a6806b1fca033406c81c1038a01ea065c17b2022140c065900a82c305ec8088035202601ac7f2864d0a6203cc02081c90496402c06592b10131032e066817b2022037427d84ff2822403a035c0352026003c06e80d901b6473c08b8ed12012) (q (ReplayFast.packedGroup 6 0x201c8098853204d095602884bb2015090680282c52011053602780512016070400a81d504763f140a68f9d0bb2513a0a6c6651c9203d403080830c9240440a69015048207ac29784ab20190906724800f100248ca0f5c207001e20ac41d890b22224d141a091ea829b081c01c80f5001e05d491984fb09fe2004405900f1076236cb3185e928223a1429590170eba1582027c04f00a3014407d80f501d24042028c1c1002a19240a68f9d00a2131c25b9011201a14bc1254051838219240078e4914fa40443328fe500a225ca0a6c01503821924007812922a2404c0218e4914fa40443328fe5040a171a028c851100a48ca021c5df00d50056007805103d6402c00a814d0382010c27d850f1da201140748175a46603d4920404380a2010c00ac051098a403c0f5900b00a2003c26384af1c92403429a8e91002a05d20f8d00d001e03f42528f3e83db3924007807883d712ec02841c5820a003c01c92331006201c407885301324d3c4ea84fb090105fe082800f236e2352035c129009a01aa0b2c54f05e20864807853f0c8d016e724800f236d01468088015001e016c7f2810502fe402c0288e49096e0134265900d004610f4b1f816502523f147ce817503033a647084073820a003c4b9824b10aa3b4446d80170ab901460bf900b1fca041400796c91016236c03981c500a2404c326918080a30bbc0c08050838b000427d85030d623b420c0c01505de179c101800f20165b2440588db100e214c082800103023b44358865109f646bc3f285628303003cb64880b11b604141b1900d096a3e2a039c00f02fe402cb64880b11b6201c4298801107620ac0388fe5020a005409e81c114fa3b440f781dd03e23f140428201046a193480982ef07e23e745f1966300e62c944e8906082ff3f940bf82551f3905fe254900d0982392425f8015126e05d62d7827a829b0054065405ba02200540078001029a402c02d84c1095212fc724900d02ea466c0ad908b2026047c7ce85b321b6514a0bad01501be40447248101201a003c0e081e703aa3b447e2803924662004401883b101e02649a784fb201e11145e38fef09c6071408f8f9d040e106c0d396592025053600a814d1c9212dc265900d202a008c21e852f02ba07040f38ed1008a140c549807b02f6204436088b108f1053600090a9001e07040f38a7d1da101ce082800f000236447248061007e5b240398801100e214c11a855912160d041b39267201103e623e964d0e7a03e2028c3f11f39005600a90110b22003c2d585a10b52402c2ea85e300a213ec0a68e49096e132c806901502ea05ec0bc86c082f710f445b9131115e2354a3b8ff705924024083876b131505e60a796c3167905d6398847f15a653e20a7c6e327e905360078d91020200fcb648803101622bc46d90e908c2119c806843b087e12d48079015012258ec08e868d202e3fdc56286cb17c9014602880152022003c2ea8b1b1652156c5964051802a404400785e3144616ac80585af00a2403421e852f00ce178c00780010a063b4404586b500a61ac405b8fe5038207740a68fc5010a08040a78e490996005c0bd9015190204941648f9d1fee582c346839d1679053e1008105001e5b2440380d590a6194411a40518bc616ac80585a10b22003c0008d91096e12d47249015007e5b2406f8801100620ec45780510a0613f4768900f0d6a014c3589083089651bcb1d8fe5038207740a685e902f23f141e0923f040215b2028c00f1642119c3738b1e802b16ac8058051201e10fc00a8591001e131c26285e31c92405440e8ff7029e378c06a414fa01e003c6c8829116422d1428084d31da22ccc6f8863f08bd035680a900f1c0e32641718501029e3b42028c015008700042a08572802b13ec2c8800f098e16ac724900b007e0054257900d21d222cc405923300ea3b4407f832d2011005680584c71c923f9407e803f001e12bc03a900d100622bc874400f80a23b4406a8e49002a40440078fe5000219940ba82412336083c8098f9d095e12ec80682f3201616cc02141758382003c7f28015202219940288ed101aa392401c80f50976402c26284af1bee4054171900d1002200c21e88b5101e4c8404c901709f63dba074c4c71c91014600a9011001e3f9402881e71e9a035472481891c163e7206ac0d5002b0054028c00f1fca000411f800f04223f9200ac015001e3f9400081e71e9a03a472481891f3a083c1238015001e3f940748e490202075c7e281eb03da0144806852f00ce00046c8865b20261f4410481752016015c8c7851d262602dc278900906522014749900482eb00540078fe503ae3f140f38f4d01d2392432d9013041219240c48f9d041e00ec0288123010a403421e81010a5e01dc8b38edd12f6202c1a084fd1522236c8e7900f0ac2153439e901681d300540078fe503ce3d340eb8fc5024607ac0f681c100a240342978d91009603a47ce84c10996402c80a81750c92196c80987d10b66384447f91310bd623548078ae30a2e4c4c80441758002003c7f28211048d03a60078fe5041e005402581e71e9a075c7e28123010a07ac0f681c100a2403429780670002364433184c10996176432d900b202a060c80987d1087a0e7410480e9002e05fc804810702e905fe197923c825b40345058495201e19848224051896e) (ReplayFast.packedGroup 6 0x3d3409385af019e051c80684c72022004c07d85031c2214bc0e081c722623f1446a84970635051e25b80cf824e024c008900b001e392407a80cf0b7e404c181909d100e448a067ce490b5e004480580151e9a003c8068485100222d44159221019e0bccadb836a824f00540088f4d024e3f140e38013098e39248058047001e05d427d82c8824f004480580151e9a003c0968f9d0242049c8098147095e40341798130828f04b47ce81272026082c00a8f4d0242018c04180112016011c0078001202203ec0a38531201a152475884b7068243b40f641478a5e04c6a2985b3106a22fc9104011802a3d3400780111da20bf4254900d0976404400980fb0392071c7f28fc5098239242428801025a3e7420d8127202504b60988a408023111400a8f4d001e0004096851300ae02d40e084c11c9200ec25d9011020201d440190fd0022121c2c881490242048c7ce95c11f89004625f80570002144c05a939104fa00440c294130c1e051a0c2c4bf0976404426084a9201a3924080805b125e14bc80a80570002144c05a854b0a9a06c480b90452a061d743818740828f0004289939100ae02d422284f3084a3644a9e40cd884a54f202ac0151e9a083c10a81851fc9004e0a3805505c6015480481471c920334009805d001e1a744a0830b061e14e202ac14704820c2c72480cd002a3d3402a81231f8a4044020800f02ea13ec27f900f088a13ac80982f524aa3f92009c09300023fdc009830b25e20c4c804834f06ed004e0e280151e9a01540918fc502423e7400980cd202203ec0208097102244c4256900d2b8216bc53341c5838a0906724800f128107161778e49002a3d3402a81211f3a048c7e282150026047c066901101f60104049800f00024bc48bd80751002200c45a880f269e403c2a4854b201a404c53382f50b5e29047f24055a02203ec00a8f4d0082003c0a38e4900aa403c99f934e80ab051c72480cd202203ec00a8f4d0082024c00782fd09524034242817512822004401880b09f60c2c415883b21fa236c0a48591038a3f9413480552026514c7ce8a412b8200bc8ca81351f8a099410481a504921004117950280ab005400780fb01260bf4254900d090a202c46d852f088a024432d805505e20902134cfe509f612a48068445012200042ad827b097e404c3ef90152a96084c0a890031f1641141c841c5a022033432881c4828f1304066d01120162a4c40888292262003c53e8e49002a3d3402080cd0b260cb40a3859d152620444589131101a140c0418067060a10f470886c108c61fa43d182690dc20dfc89a432d802a3d3409081231f3a3f144e595c109464032066ca93102220a407d8041019a004c0a442418bd209047e243058a5e140c03d427b81f614bc2b0800f1296106c7f2827b1f390c0e00a8f4d001e16bc2e296ed1f390bbe7248ff7001e32fc804412d8952403402b851300024a7c9c884450b5e00547a6800f098212ec25f85d51c92404480a848700760404297827d00ea016c008880111aa047c45a82ef025a3e742e081b085fb11142d78091001e000425484c1097612fc8068e492022405408092330a5e016c40088d5116a123c24a8013208a0bbc2a68f9d0b82404c17a80e71fc908be742822e85eb00547a681c90c9a0712177c00f1d9642742978091000224dc5f194531fca3f14809832709d6424c1a984fb202e461c8044241802a3d340e381231002200c41d880f0482069a164c0151e9a3f140e38e49001e00048058a7d20221504162c6650ae5090600a8f4d038e000410490130a9647b4546824084f71924132c20f0467000412340f78a1e099476888111026203c04180f7105e214c1198fc5096609ea119c0f7002a3d340e4800f040208cc4ea427b802a3d3413d82190bf612e42d785c115823e7213dd00d00ce00547a6800f0002404c179820504ae206cadb83411f3a085488f427381d209cc80680151e9a003c00080fd04f6200440388b510a60b140e081c91da226446ee85fb2016404c179843d0836123c7ce85af042a49ec98d8429223d0b162a080010ae6003c3248659046a0814809427b802a3a5c7a64273802a3d3400784c71c9200ec07e91bb098e392407e80151e9a3f1410081c3001e454a132c0151e9a13ec2878a751da109662f4907e84af16bc2d995c11f39095620a83052cde109400f803305a25a6a0adc0151e9a003c10e821304323e747f28fc5038625ca0a6d6c922c21142065d63b1bd612d4703407382ba056c02c909a80ab152cb0e941309f63b44021c0fb0ab9005600a85df0086032a027c5df0195010e00a8649001e07040278ed100a6079c0ee8fe51f8a02141008055201605348088105046a214440296c91c9212dc021900d09963e74033843d0a5e0494039414d80aa402c0278ed103ce3f940ee8fc5040200540e08649001e131c724803f01fa4e0202ac04f1da2079c7f281dd1f8a08040f78053038200540a684a708e219240078d9101fa08d44288853100a01547fb8f71201221e432f4055a37214646c88a61064a0154804900505e6385a0a6c471009e3b440f38fe503ba3f1410080150c92003c0e09011020a08d4428880503de00046c891571fee463ca7f405189f6144c201855c809f00540e0864900a2402c0278e49029a3f9412a9011038b03d40079233038a))))) (q (q (q (ReplayFast.packedGroup 6 0xd042f590130426473c2a99017068e0d2c804831f2009014600a8f4d02420044807900d0a6a019c00b8fe50112003ca29901304261304724803b00ea07ac4004017802e0154808864d0022403c007805b201a0144805814d096e392202dc05b00a2402a02dc011201e110400b8055202219340828537001e13f40a6855d1c92235405b913114cd014602a80b51da2005c808864d020a081400780010982016c42888d500a208d202ac017040a004480780151e9a003c25d900b008e015426384af1c92403407e8075100a11f202ac05501d102de2d780170c3e005412b85b301c9015606080151e9a12ec80580470022403c00b8537001e01d440084af201a3cfc20d8f9d098a02dc02a90152012037c061904480ab00448078215257a015205bc00106860d1c8029017011e4532028c1c100a24a7a00bc017202502d600a8f4d0392004a00bc017201a004480780151e9a02dc06580b50b5e1704505815b1f39032e00a8f4d016e402c0238011201e005c80684410a6a003c32486590bca404408284fd029a157472488d5099644c445890150d82053c23140b78022403c00b900d088214d400a8f4d001e000425d84c1097e40447249015020a00ec03a80df100222d42489093208902d6008900f002e403429a900b016a131c2628e4903e2405205ad00b0022403c00b900d088214d40079011020a13f405a84cb1c925b2479f88011016201445a88ab11b629ec26c898b0bd21cec80b855303fe03e205ad00b0022403c80884fd020a403480a80b51f8a086405b898b11aa234c89888c30d8229ec82285e92afd02de06f80010ed61d7480492cf202d02d606f8011201e404427e8105002a3d340078001016a04748499016816b070c100810501aa235a00bc011201e022400a8f4d001e12a42df900b008e10fc2579011020a14b427e84b7096a392480a814d2d925104324880110161a3441d88ab11b63fdc26c8165166e1c0c7e290091042048c10091a9231225ec1759004802300547a680171fca02d476881c9002612bc05a8ed1002e3f9400a8f4d0392004c008900b008e003c13984fb01ee05d472440b5816a143c80880171fca032c809864d0a6202dc806810509f6157425b817f1c91032e05b900d002e3f9400a8f4d0b7e032c25b84b52c763f1472489670bd2381c64d40cb8b7e032a05bc0151e9a005c7f281271f8a070c1008085019e02dc05a850f202213ec048800f0002051c1a092d2828f14bc033810522d21f8c8834127816a145c28a8d912b3202dc0008091019e086407885fb085a39f2067c0b50a1e4044008900b0a5e005c7f2810509f600547a6800f2026049c102864d046a15740e188d51f8a44c412b8e10816f02d428790110a5e005c7f2810509f600547a6800f0a9613848098127040a193411a855d0382070c4688fc508364b7c7ce40b5802e3f94008900b002a3d340078001019e404408280b701da14ac2a59013024e081432682350382070c94180b51f8a392400e96c9037220042f48196816f033c80880171fca004480580151e9a051c05b85af0b7e17048068f9d0a5e48840add09f158102de0a380171fca00547a680b7201a420ca0185e9096e3f144b38e48816f051c00b80151b2202dc72492832bd610940ad865507a254f42fd957682b702dc72495eb2506051c00b801505e20f44307821f0c8d02de06790110a5e0044805843d00ce051c30f80171fca041400a8f4d008e133c00796c91e7e200445a883b1c221e8c05b864905e23f1404281230402070c41381a723521fa482f857b06fa19cc86740b7801e033c808801120165b2440388530a5e019c0a380171fca041404880151e9a00040ad80f1068205847e285fb09d613d4018802108a605446609287016d05860428201038613da0a3c0171fca033c8088105001e404c102864d024e08d411c81c1250639240bf8862824f0044805800f10a22014b648e490b3a213c0a3800f0022402c42888052d9239248989013002e3f9400a8e1104ae106c072c0e51f39033e00b8fe5095e09ca00bc001019e3b4400b85410a1e0b1200bc091000240440b0900d0a92005c10880f0802f003c8088127002e0584806963b096a4054354801120163924b648809123a220c080834106a640243b58df282c3003c008900b002e3924b64880b11b6200445a88050202018409380cf1da2000436081611f3a2904096820f030600747e2808502f608248098431064d05ee2978091000244cc1a080f10a9a405c25e873d068e40144c5900909f64de20b0c52f024e012c00780112016005c72496c9100220ac402810100c20004a2990130cb60bc41938fc5068202141039132809700547a6811f0242067200bc0112016024400084b70996403480a843d0a5e005c0bd8491208a15340734017819e3b4402584b7201a14bc008900b087a019c2659015012200547a684fb193e3f140428123002e0824103901302c23e720a4c001009600547a6900b008e003c708817b09f602d464f80b703823f1456981231656116c0a441278022402c007814710025b240938e48828f16bc008900b116a20ac708900d0b7e0c0c80941278b5e033c7688011201600547a6800f009612dc265900d202a019c21e8e110a5e05ec27d8c9f1f8a02140918181002e3e7410485c12025033e008900b002a) (q (ReplayFast.packedGroup 6 0x49c7ac937d21ea052421081350cf657948f74149a66a06d209ac0230c6604d40a38149209a315c6538cbd06d211920a4c14326b5051e011952c826b2bb45bd8143172d049e30486330c06030401183bd0c9217a409385210e6e0c2c090839d00aa326409883910cf604ce0a18178824304cc0908f7920aa415c77f804705ed048609080051e423e047678f7e8243011c09d81211f5e3ec417b8eae8243048409a413ba0b23c2417b905a826b16cc4cb91170c4904ce82890531ee63eac363904e82630e74b5e41278c1218cc30181a10bfe1ecc0118015206210ac7df812719ce150c12a41278b16049c2a18a010669049e22b858b0aea01f439b84770aee0a94a108267024e29cc890812d985a1f8460f4127824e2c2c0968bc3177a3ad45dd412d8fc2338a093d121024e050c58487e1160d049e7ca8598823b008c0088665206218cc21584330c1208fc8c181170222042c08e81270e3a1c448da87d10f021e541f6802f003a0a4c9a341278856451a08ec6330856182421991830ff6008c81887b31f7e1f2473c842707ee50148a39489066a449c05992fd0f221634382840c82330ffc7da40519c8e05b44d24011824e04d431986090422004406d80dd01e608f408c811102161154a4d817d0bca014488987872c5a4c5c8b586090c66444c3c385ff2c765a6401183ff00ce19242f48fb52c26047405a8e4701063d9c7aa8f5d1e2a3da47b18f6d0a6604b2028c02307fe019c31986490bd21f543ac912f039a3ed425f84b52d320144a44811d016a391c0418f671eaa3d7478a8f691ec614c4096c3430416446208ec16d248d01461ff80671d8e4d640b683b4802308447df86330022039c1b0854d025a10d2008c211024e04d43198609298245ac88980230f0e1e142ff962d2c764c5c09880ef06ba10b403383ff047e04cc00081c10cca3b9408e830b217e0fac1c8801100a249f47858803101e025c77786b31ded047631986092982019c01183ff1dca444c00087872c5a06848b585ff2c761e6c324801105c60b6c36f961304ce04ec0288f0b1016236c0a3811d15521acc8208f2f205d051e3f087bf1292243c870930d17d22eea09dc3910fc2317c6288b1317f22e3c5de40118c661824a60802307fe019c8b591130f0e58b498d81a10bfe58ec26084cb05ba00440b38267072201548908c32826318cc88987872c5a3efc09880f0826b3efc08b936904222a3409a91132c4208fa09ac2110c661534096c9c1047d049e3048127022e4914168841d26d1049e3198609024e180c2ff820d0f0e47e400a9113262e06cc8d0903b0eb1049e31981272982444c3c3962d262e20c41f5839122d658ec011806707fe04c409681111d620d7437f8010825b18cc093821122261e1cb16813102661994096413383ae309a096c633024e444c3c3962d262e20c4098812d2a22408a098c0ef207606cc821412d8c66049ca60802307fe444c3c3962d262e20c41f5916b263658ec09681b3208603bc798951e825b019c81d8e47016a3cc47b38f551eba3c547b48f6303323d82093cfbf0a9a52241b091cb0eb21c44093810b004618243ca87d11f7e18cc9df842729361422093cfbf01cd048e23a90f8823b2dec8908b80822b00e401f8efa820b0e9451e807d17d503e631f854d1be103de0a891be816f02dc5bf40e986f60f9443d40e58bbe545a019cafd0fba2bfc2f28032812b08c404a96ca81c738042d98dee81ab2c84af38ae8819f068c07140cba08a3a8a060d5c11c8649d205bc333182902d6723936e80eb04547da40698906019e011847280b70a140ed405788ae01a2019c7e315ed00860198021052501565ec838c80a34e14734404b919e383cabe8600805300548e54017886247e200ac3612225004e8ef8df6802300549018f46801f036c1aa96e6800300547248013002e3f94008900f001e000425784b50952404480a900b02025b2427e80df1016236c08e90170aa2039a00ac4b70027004c2638e49002a3d3401d80290022403c806800f2db9004e014900d0022403c00a8f4d001e404450588bf1016004c724803b18f5004e02581c100263b4400b8fe500a200448078029201a282c45b90fd2022176426084cb02924052028c0171fca404402880570202015202bc011201e00a48068a0b117e202c00b8fe500a200547a6800f2b4a01563318e488097005c7f2825f00a100a602585af002e3f940288015000229040148135026604ea025c5af002e3f94028820f0022403c00a8f4d001e070402a8e490076012c0968fc500ae196c3329013202208242f581011491015e00b82331fc901562d780171fca014410780111b22060cae081bb1f8a198c2f28a2b002e3f94008900f001e196c2659013202a17ac1ce8b3280a3403400b8fe500023e7402885b32026084c892405180a23e74008900f201a282c00a8f4d0242004480784410a6a003c0008d91116e22ec461909d09b2514c5f1870320263f14046909327c617d420a87d70295014600a8f4d1f3a0484008900f201a14d400b8fe5001e000427d80512022015480581312026151432e857280ab3e7402884bb2021014627d8011201e005c7f2800109fe13f4768900b00ae330c9c88c9f03823f14028810108e1014610380151e9a048480680171fca00448078051105a20bc41e847d034e) (ReplayFast.packedGroup 6 0x58b40d0821701e2159c00a945b0442473c0338e47001600dc1f6842721ea00bc00e937d0526010c2028b8116f62aac5cb40378bca3efc0088e9f0c66255c3ab80412c5a085c2b3945b00ce03c408886090bfe00a43fd8035004610ac20783ff1a721444111400b8052179401180411c8e019c01a8609001610ac56783ff1a71002e02086090c6600942ff84e50022440474f87571f7e58b410b856712ae516c8e787351082115c01485e50046391c03380f10222005407984fb0ff600d4354864924f63f8c054833b24d2136c73c8e83053a002c01b8f771e323d5c7a7853104160a8201bc52f01c649f476e400b9eea002c78e4025804a012c30480410f022b3c2c6858500221ebc7df856b015e516c8e08a41006d012e012804109f600a401a85e50046004474f87570c66255c7df8649009610bc078856728b6473c08880671c8e3da46fc8f6724fa5b42025c5850052179401180410c66004474f87392202109c9be80431c8e54b40c7812f009609ac7c3404b86fa28f4443889d2b8632ec4ca8cce80872d645b08b7716a22dd45b88b4906d209ac23540258022179401180290c660ffc21580411f7e06a421989571d3e1d5c22491cf22020f343c586f92bb612a40128493002a01fc16f8267077a391c2ba935b2a5a0414443888f113a2394a6e812f209a483a020c63300223a7c3ab910112ae3efc8b8821720d601047df801112ae3a7c3ab8633220245c410b80f1002a00a488583eb262e1ebc0e680350bca008c324945b239e04440338e4707fe02d47b28df91eaa3d747b3927d061e0bda020c01112ae18cc88091710f5e00a4885821723f2103c1f59317039a38f43fd80350bca008ca6280671c8e476469c402980223a7c3ab8fbf1f5200a43c78042805300d400887af1f7e255c0148a031f5218cc020804b0352143c05f404b808200447d480351d3e1d5c319910112ae1ebc7df917107d2085c3e4924e808300447df8fa90c663a7c3ab86090082180a01ac6090c665a1c01180111d3e00d4271804f00ea1fec0ac815d009a1e5c2bf804b044501d602780350c66004488087af1f52012c3c0878f0ad60fa2027c0350c1218ccb43802300221ebc6f8860302ba06cc9ba404b8046004474f87570c6644043d78fbf2c5a085c8fc8567275641b201ac0111d3e1d5c7df8433085641ac01a4037855e2eca01ac0230c660044a2d8fa924e20f040ae4015822e046ca2d40118bca0044a2d8fbf006a10cc3d9801520d500d6033802300ea00dc008945b1f7e18cc30483ff006a0d7c5c882b1003e00bc05985df20d612ec26384af0bb2173c529804b1c1a062c0608051035a0f4201ac01128b6131401183ff00ce01d4008945b009e00dc3198609013e03ac2ef84bb098e12bc2ec87590096378c0c587d5042e030402883d1006903067b58f691bf23d847b18f3702f24bda04fc0750022516c7df80c300460ffc00893b128b501d6008945b009e3efc3198609298240c48b5911300461e1c3be87850bfe58b4b1d8217262e019c1ff80b300ea032c1c883eb0e461f34060842d098e027a060d1130f0e58b47df80110082516a03acf9306ba01d488f40b380221314a2d404f8c6618242a08547233100de027801128b6131c3198609006e1e1c3be87a90f6658842ff962d0c6a008c2a081df0a1a490c04f84f30bbe4fc204fd45b004618cc30487112a7a3c6c227924506ba0ffc03cc4c505c500de008945b1f7e005401b80438c6a41aa01bc01128b600547df80370083085c83540378022516c2b887810c1218cc301911300220054183871129fe108c00a801128b618243198603223e15fc263839f084a00d6889801128b6383421980150bca131408c40119f7e18cc3048011006a08f40ea962d0c061e1c00a83a7005100d602780118c660044215860908663efc3d980370052460c3fd903101ce00548e78a8d006a179401186650bbe12fc25a804124f617f48c5802f003a1d1437f9147224e02cc3c887c9236a0a4c05c80b51c8e035469b8d3f1a7634b469a8d3d080a0fca020c0232c5a162c2c687810c6610ac3048433230640c47df914729121c443e88287084d00de00880352062199431983bd0c121924295854d0ea2154481d86030bfe03040e081d903ae1e0425f84cb287a148401b830b02ed00de01b80410086027c07d818900f2201c84e848b01f23c0207dc9091dba3ab207ccf07177e3be204fcde91bce375c3638dec8087010401b81351242027c40b88db008639ec70a8e730d8e3a02023c0fb0495010601b8005026a010201bd27d006e0014020cdfb1c0237bc6ff8ecf1bf900de02080471bc900d62f2802300221994818863308561ecc21983bd1f7e182432485e9023a07040d88029047a14ac2a680f90ea2154430185ff018207640eb87810b1650f4093925519020c2c40a8321006a04c409084c12d3600dc09d4131873a01540988133072104ee09d814d026a3bfc78186c71d5d053673b8e190d8e39fa09ac0f5267a3c2a01ac66500fa0ef43248005029a130401a83cd02920e7409a8054829b19ec64c8120826b0014332807d077a115c2608035079a04d40a4cf5b1ea2004c701413580fa04c4a5a837d025d00d60028f671eca00d46fc41278c1218cc2ff8781287a162c3c78603034218bc06081b1004640c439c842b1f7e))) (q (ReplayFast.packedGroup 6 0x8c4fa40298bd2000c0428105133e008c4f689c7114a212c014896e8007000c018ca6f0fca2b6a001c1350046000c20f8793006218640a64031806201bc011803700621f9c00e8aa7024e2aea037c7e7130100de01180030f2600da018c0030f2600c452a8023006f0c5c8a240318006008c4f6831702e6292c093896e802b143c980400380061e4c0e080bd019203140408085010e008c3d480152a7200c401b94c123a20e040638de11fa602b422a82ff01ce3edc0848f2500de4dfc27c8fd10bd215fc3268629157600745108a9b120e0e5409b41099bc20214043871106ae452c7e88fc90c9a296c4e78369157902b621980ac818f1c7487a40ad810203c403e83bd010a021c6f08fcb239e042408683cf079a24d201bc0310006005401b8de12a721ea401187930102087c05680c70c7a54ec9629095014e4bcc1cc40c7810a021c0188003002a00dc6f080ad00de3f443ec8fd7043e54e43d487930102191c30780c72c3e029c28b80f123560d4c7db8fc90eca194455e40c787061e4c04280870f22031c03e83cb1f95031e04380851fae21ac7e186f7156e58ec3598fcc815b00540018031006e1f6404380851fae008c05680c7062e1c8a063c085010e19f43428ab72c763f3435986ab1f863f5451282c300fa3f2a056c0371bc254e40118793010218f418b8723091a1a1430d91a5015a182c0f785c109cd00dea9c87a90f260214041833121ea1c7c38e821f2c9e47947d385f7014e191c7598ebf0b92507c3ba8eba806300543d480030f2600c487a871d298217d4b274031802a00dca9c87a90f26070405e80c9018e020c04380310bf60bc410c85f9037e0bb499783b707aa16bca148ea502561c0c30d91a50e3200140ec8ee31d8a2b040c38833105e241442887470fc625ca018c083010e474410b843500fa0fec76b401580461e4c00a80310006008c0428089010e3f3c87a835902320c5c4f54119811202140438fcf000642e4131826106623f1c87a80150f2641dc92c91ab22963eec7ec8119086e3f6c55b87a90f26021404484dd0f823f743578fe0823329a43f18a5a806f008c3c9803183c607940a64015810602240438edb1c56052498b40038f260224041808700060474090801500623b6c71594c123a2330401b802f027243241844031aa7204740018793006237843d48155006e0f52018c0150242047497294c0802b087c08e87a90242000c3c980850106055408c854b2aee58743238031280a0054176807d07963ae208cc7a90f2638ac99785f90f22046432385d7004604ea08cc0830112021c76d80ef0aa6153c54e8f051dfa2adc94286ab1da63c0c83182c3023104862c080030112020c04381211db61054715414d862e1f420a4c3fb0231048608e80032a72020427a8eeb05f637840d59046823b1094090411980fa3bc2001c4250f26008c08c80030046047405884250f260214044808702761864b58953d065254ec7e7413b810a022409d8aa700222aec00e92ab11f2271a09dc1490276052e3f38a5482770214044813b255505263f38a4a8277525447d88a7138e00363f38a328007047405280ab01620c2c05e800d0006031c04080850112021c0a081492a763f3c192831f02763f047ec868904e221648d8413b810204740a4813b0489052605280ab085e1c2431f842d01e104ee04080ab014a05040588793010a0224043953b1f9e0ca4b5891ab027505069748397085e03da09dc0850112021ca9d8fcf1f760c7c7ec8439148a2954525916f14c504760f284250f2604743e841358276109401181348277008c2f085db026a107c0a0813b13e90506504814101f2050c96e812f001628ea0a0c083010e25bc4af896b138e228c43b92b9131904ee0428087149625e454289c314720fbc4e3920d114209ac44b8a8f16d60fe450d4135862e4812019c133108e222c4708033028a165c3bc80f9074100ce01993dd13f504ce0428083258e07440a08032825f4bac4e3412782864b72090c793287a0476011831682330c5ca1e410594aa002c52d40fb9a7e34dc3b28d4281f301a43808066802b008c00a40eb8856052a071cd390fa103563ee8040817f02d401180550286039405f40cb980e1b9c1d440c181961b9c0608c068197032c1d4816b198d032e37186e5075203060b58cc8817f32cc65896bc816b05e459f8b3901671b9c1c84073825649c40ea8072815f008c0fe40a98686093c9a8409fa33e463203fc02307fd01d630a8f58809f0dec76f404d884a089a025c755025d010e103966280833ee45f34037842e111a01ac7a702dd00a609f9500804b00f456c847a803b06545ea40158732470a008cc311841002e2ef80290046002c16c8fbf002218cc880800b07d6124c0208449022210cc4ab8e9f0eae473c21583bd073a00d400280152c5a007487a82ad0df2052200ec4330022255c74f87571f7e010422491cf0f5e02bc79c8f3b095212fca734015801618cc008910107d60e7403e8f9112924384487802300523efc02084490866255c74f8757239e124c00a842b1c3618248c181a90ff600d43d785fd036e49ec7f19325005e0074012873501520cd442087910d6e49a473c826708ae19a48c983a50d262f32012c293080a2ed2005c041005200d42f2802300223a7c39c87570c6644044ab8fbf004a) (q (ReplayFast.packedGroup 6 0x504050c1af035603da00ec7bb18ea008c00e81331292029ca0588df21b230940a18fb8803b008c050801d084a022405e861507d603340e086490f761764033807f277636e46a880ad1ade12fc6d784cb1a0a00fca2140ad8c2a03343bf823b047a054494380ac817b18541f580cd02ae3d643dd8023019617645ec83e700fe02d49dd80a381823542044c61526f500763ee801d0016031200ec5d9003a0fac00580bd0fba502c05180d50112008c3dd83bb0ede1ae422b827e81ab502c00e80d5248d028e0118fb9003a0fac36f8163014600741f5800b0112096a05ec01d281602f43ee80d58f76008c7dc83bb25aa07a43f08bb516ba311c89e9272817b028400e83eb248e1e5439595ce803b10ac00e40a780161f74062401d80463ee43ee80bd003a04cc4a490e100fa04dc0da401d817a1e5421980a10e62007431b916b086221bc2b389f327ee15348d593c6803b1eec02580bd003a002c3b78133129243844a3807d0142015c8a1913f027a099c13780a70fc22eac6258318814f5bec3ca83b30cee4e8c06d80dd047a15bc053920b13e64bd40f940bd804604cc4a4839d00fa04d2050c0bd073a0a6405040bd8532008c00587dd0fc23ee45ae92b5281604ec63640a180460a3202bc05701421ea40a340a180461ea406a805780ae05343be816100ae02840b3800b0f6602f440a816d1c621f846348bf702762d6a02bc0570142053c0b381610f661ebc3d8877d028a546c05c82670fc205540a48bed17e22afc5fc41498fc20f9c1bd94b7129e223c62283b9029105565fb8c5d171e2c420a2c057017b028401187b30f5e028e92387dd0fc22ed45ae92c90656320a02bc0a1029e059c0b0800b00461ea43d987b10f361df439581b504ce02f4ae787dd0eaa028c26f83bb0b2a015c75b40bd814205840b3800b00461ea43d992b50fba1f845ae81450776297c63640a391ce2244a5b8b5c8143053c05189690f5205840058155029e028c39587b129d2059c01187b30efa099c14286990112115c15495cf05ce028428f82a3080e28fc1bd83e3017902862cd88e711220e941d183bb06f602820aac0a3029b1e140a640a38f521ecc051816702b61ea43d8816100161ebc1c887b3199619ac0aa414f8f660fac0b081670016008c3d487b30f5e1ec41c894e902b233c40208c1d19a219c4a67814e82b31ea401196f30f521ecc05087a90f6205643f28c6482b31ea40ac81678f520596a05958482c31ea463a415b8f5205661ca935a829f23740a74155a9d2329c60494cf11ba53749ad414fa8564d6a002c76105f200120a6c7312a89052e3d182968293317c3f28ccc8277051452f4139adb631543f185e5157504d67de8fb8803b04d433a801d085601f4099894921c204de133913f0ea904d60118fb882670e7403e8f90825f1e54144400380061132093c0030c5500b6001802c8243000c1b7411d8006482208cc003284904260018822820b000c48540eb800644da036c7e300d902b6212872f0c2a002ca7f9243015a1dfc3ed90bf0c724792070c89d21a6068c07092ba81cf5ad43e281bc819309ac9e194be810f021c0628cdd0bca33543f38c6c818f00e49d740c58fc231b2043c7dd010d02b606d80dd1699021e04380ac817b0a6c82e40ad8fca31ba044c2790dfe1cac33b869901763fc411740878bc6008c2ee960d0e023e2c1f087e5176e31646268bf327262c32042c1430931020e04183110626366a041cd7f061e3602040c85b0f2e2f92037cd251b3e0c3c6d34037aa1a0572019c20f243d00c642d83b123fd00a6723839d00a1007623481b480233a9c0ae80b12ba90036612935a8007000c3f080030fba29a2001c00d12de008c07c8003137a27b4043808300de04fcab58a5d00620044423888b1d7a0fe45094011801a25bc01189ed010601bc09f808503a1003600680030fca2772006c7e5001a1f9c55e400d801a1f944c6400d801a01bc01880850106021c11480f9027e1f94ab581cb108e222c75e8a2907f22b1a006c02300de00c42ed80330bc227d2001c003002200a4008800d01020044018801d0bae0214041803714b62944310857b280208ac4b74037802200c400e85d7010a022404187e7153615ec4788229130100760088023001a000c0428089010602b44ff89ed1332007401b8579045a23c2056c01100621ea4011800d0f26000c04280890106021c037824302ba02b45448abb149625e411680f9081604fc24d88f11e66286c51c857505f603aa056d4490103052c553406f8022000c0374029815a267a008c0310bc200c404280890022211c422888b21a6227401492ab0be615ec2ed8a848053008c0068003135629544ff8a89138e051451d907308562872008c023001a000c0428083005200444d589ff258e2a22014c003010a020c4cf89ed258e292a008c023000602140418011039e04cc11489788023008c4cc89a7024e256a006c00d0046002c502400d810602f40068011081625bc3f38011801a02f42f4808501060414008888f109602040e84011810241ca006c02900160034008842b14410036014800d08561f9c50940bd8006002c037c9af00061f9c4cf4029800600a4037800b015b1f9c4d7406f805201bc042802300160074040812f1cde01f451040818016008c00e813f130101be3f38028806f) (ReplayFast.packedGroup 6 0xad46cb40078312003c6d580ff2b4a200420d8dd1000e01b63ec8dd280d31dfc3be956080bf0b3c015404780560b3c688402b81f200ac25d8dae806f0d14728928e80571e4c015967f00bd00ae015800f1b4634146dd80371b724a4440088b5141e12bc6d840379a0a00ac15c80010962003c6d180ff1b7638146d8402b801e01e425785470f2a1dfc3e2879904a60d7c0158761064a00dc39380470eb100de287835700be1764332803701b900ae1af8253057212bc007802b00d22f2407c8da31a0a36e46918d9d061e0d0c3b48e3480d3003c3e487970f8a0b8419d94890e8a0074354842f0032003c3c987970aca41ac02f8da31a0a4a44404891d0dda01b4377405f8f2a1e4c3cb879900bd00ae01582b1008f1aa407c804680bf2be4276845b144d011e0078da31a0a36c46d9803f160100ae22b87c70f8a149c3ca879300fa0ab46dc8d231b66140464c401b81f236d200bc03f007a3612009c0f91a09003e3e487c5001e037c00980171d1a0b2c00cc0f91b71005e3cc800f003600ac3ca82930141004e007808f0f8a1dfc04887270f921e0cae580df01161e4c15d82d305aa0b1c6cb8d111b4234a4746828b00260ef41f5400f802e045c07c800f01960b5c16a82bf0596030c68280011b06006412340438fba4d6a00cc03d096a131425f865b018a36c46da8daf1b6e16cc080843d1aa2047408f8a40802f003c00b80f901961e4c16a82d7059634146c1803d00324d6c01bc0bd0085006607c8d051ade070406587c70f921f1401b80e300d2006201bc0f91ade070406587c70f9204f40fb95c1003335443f09654802f03e4007801705aa0b5c68240178f26035c03887970f32057400780cb0f26006400b85e680330b540c54017801e1f1c00b866701f2032c10e82d50085005e262800f81961e543c987970f32005c00782d301ba00dc00c815d005234bc67a818d231a033200cc017001e0b4c06e80370576032c3e387930f2e1f143cc81c1003233ec05195c119ee42b409581dd0bce138c679831d0c92017c68384cd1a1a199c02394030a5a342a051c00f05a60aec00c8cff002e037401b80cb0f8e1dfc3be87c90f261e5c3cc967d03f24fc4034810d19ee179c02f86670146424c36a40a38f261e649258d090d5e13241c8405f99fe1e543bf877d0f2612bc06d8d088033070400b800f05a6037401b82c70576032c3e387950efe1df43e487930f2e1e6400c8d671ad2017c0348d470146357ca8681f9005e029c0808d77095e35cc06dc6d90d5e03041c840a7824a081c01e879323ba200441d81a5080201fc1de91e11ad60c7cae240a381961e4c3cb85e70f324fc401e81c10f8e1f1409581dd09c6346418e8d711bee03d43469343100635d440784eb012e199c185811b2489017e3e387c91a5e07dc0c495c11a8d006600b80dd01961f1c3e4818d032600640fb95c11a59006600b800f01ba063407e81c105a600dc16382bb01961f243c987970f8a1e649f880691a92179c01e91dd1002200c41d880f014604ac0ee84e302be345c18e8d53003e025c3468a9326860c2c5268d591aae353432c949900be0064ae240a39a9603f40e087c70f921e4c3cb87992a1a07e46a2802f023e08040d2840100fe0ef48f083531a9a0c7c18040698f8e1f243cb87992b820a5201bc0cb0f8e1f243cb87c50f3235e468880db0326356c2c195c1006d003e00b879300d21e5c00780a3014e02f66828d6f0f8e1f243cb87c50f3202f40c9821501c600de094803681bb1e4c06bc797014d028e3c980691b721dfc3be8797057a000425b8db10d5e1b6400e8390801f1e4c0348db9002e032c00781350086044c15e800101460e4406e80d68147032c0348db9001e04d43ca839d0306028a09ac7950f2602d2007c0170f2601a40658797001e010c053c01d26b5003e007877f0efa0af49618e58808735bc3e387c90f8a341405e81931ce2038a00bc0690efe1df408b80170186035c02186a9093a36c436c94d905660af42a3854d1b0634146da903d1b65010e08b80170f2601a40618db9014e0a4406b839101ba000415e8d0501961f1c3ca87c90f261e5c3e2879900aa02fc65b80e3225601cca27815d1a46358c6a881c1040e04946fb880110760694727804281bb1abc3568db10aa236ea06bc35301e1030e0768a8c814f1dfc3e295c70f261e6403480171b72045c06587c70f2a1df43e4879701e21d3c09a80a7017e36dc6da80e3225601cca27815d1a46358c6a881c1024a035c1d38db2802f005c1088a86802f0aec061877f0efa08ec00b800f0db212748e54017818608ec3c980ad26b601fc16981170f3201a43e387950efa1f243cb87c508562a340058639010e005c91b90430ad249141d38551099a05c48ca84e301ba34446ad81890b0503763ca87930f32015405f8cb71c9e012a061c1172451029e07680dd01de1dfc3e280c3014d04d63bf87c52dc503de45f8108817b02f46a840db831a0b4c688400f8efe1df4077800e81ab063400640cd8f2a1e4c3cb87991ab600a469640cb8f2639d2062c4c5097e12d46d88db50fe236ba05ecd05031a35ba056c7970039029e88f872081431f243e28e8d09a9023617d841f0e5e029c19e8eeb06ea0a0c046825d01220502046c2fb083e1cbc053833d05063bac1ba808d0141029e04580a50156)))) (q (q (ReplayFast.packedGroup 6 0x24f4b6c4005800a001c00787950f261e640048da90032373402a80ad00360f8403c801504d633b41b48c7e802b003c0038005001200646e6801b056a1f243e280150105006e00380090032003c1728db500fa014200cc2c3003500260078019000a017c01e82c300de002418582c3003e023c01787950f261e5c3cc80b5017e34c4875805302be359c094818d1a9100be05687990f2a1e4c02a879704d633b43b5802f07a604c404580b4805f003c05687930f2a1e6402a826b19da1dac3ae8dad06be0ac4017800f0f2a1e4c3cb8799017e4f8469b408f801e36ac6c5830d1b4101be01e82c300be003c002800900dd022e00787971a6e353c54a81e7031a35b2037c03d0586003c00287c90f8a017c19b80830032362c00396e923ba2004434934700dd020e3ca8793015a2e92037c00f1b56362c6d09323010602a43818dd308020d7c9248434807b017c007800700325ba4002803d20c603e46d18d831b3a020c8ee91551b762004381835f10d21d6405480ed237900f63cb801d00fa360c0078da3007a01f4007876d1b4500f68ee880b11b62024441803d0f2a1e4c3cc804119da09ac5c9837101a25a2a02fc019000a001c00782b500a201f46d182b5057201f46dc80ad001e5ba43b5805f05ce1e643c9879500aa01f4133842b23fa30fa02fc2b5057201f46dc876b0f2602b41c88cb70f321e5402a825304ce36741a183d91aa21e4c3ca8ced0cd601f41de87c7085630fc89f9121110e0684103812521a6052c66880eb261214b42989253010d0146129800514490066002800f00be006412982b51a0a01f492e4019800a017c68880ad0f261e540078d03000e34343b58ced0f321f243e28cfd26ae005619b8009a68e418a002c0050012017c68840098df2003c0038009002a001435487c90f8a37340378dd30d9e37142668019056a0142037c0831b160ad400c4009854e005400280070f8e1e543e487930f2e1f143cc806f00121b0c3678dcd1ba60d1c29987650106362c15a8b790ec20be46dc81151b8234a429485831726140c03d92c90129020e01e87930f321d9402083470f2a2e4c947826b101633b446d87df1e5d0026007800700de5ba41538015000a1aa43ca87990df237346e294d9099a14bc39c845716f22a446c5803d251e200440188b510ae59346e589db001236840699155260609c2037c015000a001c3ca87930f32344468686bf05860ae46898d0519fa1d9414792c926ad014619f8d8b13b600f49478dcb230a45b200ac005001e1be46d54005802a003c00282b501f2368a00ac015001e001468180071b521b7c3548d811c722024172891d010500560078005000e1d9c6d440098e3a42da002c6a9000e0054002875f0ed6373c367801b07c2001c36f8dc3099a003cb7487950f921f1415a8079007a477494d88031b92203c2a6844513b6349c19f8aad232e13ec0e08bc700a2543a002c0150d52001c07c8005068e01bc15a8083001e5ba43548919123e22d4405807723ba002403c8d8d12661b3c6c3406f800a0d1c3548015000e03e46da808b1b76246448f86cf116a202c6d88e29001224ca002c6a9002a001c07c8793054e0ab43cc8041001e5ba436f879500de01e48ec82e50116246c48f888110160db47148df7061600ec002408b8d521e5c00e86ee81071bbc3cc84c880f3362415a8db480df00f49478b93101209ac37540158d521e5c00e80071a1a1dac00787950f921e4c3e287990dde33b448c88b501f2341415a8cfd002a4d5c254833f1a12276cb268d0a80db1b84059405181721c0c36f87950efa1e4c3cb879922aa0c4c24f8ba5284e34d2019c68d1acd005667e868d1a0d001e019806f0f261b7c0368015000e003c17282ad00fd007e00780831a42346c1868d1e802b0d7c2a380330dbe001c00787950efe1f243c987970f8a1d641728703003a0f3483182b1066e1c9c00f8ba5002a020c69080511a3501be03484af00da00cc36f8007001e1f64172835d0dbe1df43bf86d301be003c3ca87c90f261f141e684e920c6043c19b872305220e445d2808300de1aac695406d80661b7c003800f05bd00ce003800f095e12ec26280331b8234446d58dc5251e200445a80790b5e488429d853d00da374203cc4c51a22001c25d8033001e36ac9478801116a1e4c3cb80790cb2179a03cc4af098a371425d8dc1087a1f1c3e487930f2e1f146e8853b091e16cc6ad821b1ce2160c0348361003a4f5c83585e680d31df43ed405f8586004a028ccf322aa347a026c00f1b4a369c6c090e51b1d00ce00b8d07009233f2003c4bb000d00ae4e28a06800f001c36f802b0efe1df425795610056001c257804d0f261e5c3cc82b500a20e741c88033008d01468ec802a809b1b7c3ca879300d202fa023cd3d0d5e34ca019c15d073a037c36f87c70f2a1dfc3be87930f2e0ad442d80310db204ac0268391138a151c1b0843301e1001e257802b001e1f1c3e487c5008e017c6d58dc11b8a00fc21e80790b06001c6ad82b50066200c9474033801e36ac07f8dc50f8e1e543e487930f2e1e646cb8e051ba600cc6d091e10fda0ef408f81f5119e543402840338f261e5c019801d1af2064c9ad4079801e36ac07f87950f2e1e6415a803102ba365c42d830b03824a3c08f88030fda203c6d08097064a34a2003cdc5000e) (q (ReplayFast.packedGroup 6 0x80c07b4011896e0012004c0690003001400082cd000a132c00784c700121e543c980010efe13043be84b7159602fc6d580ad2d721db46e64009800e00040088799000a1e5cb1f812b00d60b0400784c7096e13040048dc11b56362c6e68d971ab635946e28049020e0d14126843d0a5e364a004c005096e001c008879700d61e4c00485e70fb2518a004c77f015a00043be8005098e130425b8acb000e00443cc87950f26015465b879702ba4d6c1f080130012021441b40138fb24fda008c00500020b0405687c70efe1df43e487930f8a160c26384b709822b2c023839080130014260800504420f8403887950efe1df43c984c7096e2b2c05f819f0169000607c8005001e1e4c3cb8da30002001c6dc84c7096e13046da8db11b5e041c3b5852f0bce16bc70888bd2262220c46a898b0ac213ec2818d232bd60c2c017400789960012000c0050002132c6dc4001801e368c0038db50c9200143ca87930ed612dc2608db11b5e28c400082b71b061a340568cec800f131c002c011000e004c00a8793001200143b68d770326010a002c009002e0044007800700265ba400a8005059e00643b48dcc80331f1c3ca87c90f2e1f143cc876b0eca35e42c18dd302ba4d24018937b2baa04a419280a51ab636840c6809d21263742002c0170022001c0098015000a1db43c9801b1b29002600b8013002a001400387930f2e1e6400c8d95001234fc0ae801f0382079c6c48a471a4d00260048015000e001400c8d95002e004c3ca8793017e3734167801b9b1200f40124009800e001400c8d95002e004c00a86a90012007c00d8d3e803f003cb7487950f2e1e640ae80310382079c18580291a4d006e3c9803b007a00da00cc0150eda004200bc011001e001c00996e9002a001417180f91b6a00043b283451b76006c400801f002e14c400c401f803620040038005002a004c00880f91b6a1d946dd8001068a01846b7802d002d006e00380050026003c07c801b1b69006607c80610f8e1f243cb87c51d9a04146b1820b00e6354407195c1007616bc06240178fb236da008c015002e00443cc8793077635bc21c87930f2e00746454011802a0014009801700320d141f087930f3201043cb91d9077a00940088439191604e458b813302861b6a008c7c70f2a1f243cb87991ace0b3c6bc839d2d7234bc9f880310616004471a8a011ae100666b4879323b20f3c06a8d4a802f0064007800700265ba400a800500420b7c36f801f002e01dc9d78b931012202c6ca80d11106236c2b0802f8fce0dc200bc4bf002d007e3ca87930f320c2c01780ad19da4d5c00f402f8f261e6402087951afa09ac7194021803200143ca8797059e00846cb802f06164764018839d2d7234ca017c019059e00140108d97000e003c00996e90f2e1e648ec839d2d7234cc0ae81c103ce3474014c0392359008600c800f000e004cb748015068a00841b68881100a21840178742804300541a280190f261e6400980070f2a1df43c0830b00420efc01480df015a322c01f80812d7234fc3f38a3119ca34f402286ef13460a7a022c6a90d5a515c6a1403f8f26006401ec3bd00fd00a61338797003a007e1f087930f3201043ca8ced1916007c014928f006e2004064910d0cde5b5a014c03b007e3c5a00fc7950f2633b43cc804107c24c3448b88912d720e9200cc7930f32003c0098015000a0b6c1dd80010f8e1f243cb87c5003e0064071401f8f2a1e5c3cc805902be05741df81e70616031c691401b85564e1c6d74013803633d400f80131a0e00540028cff068a01940038d0d020e1e5c3cc93f102ba07040148d0f008a344c299803d09f613f42818d0b19e6587427593e103ce17a467c811f02525a5c7644045800e34340028cff00ca00541a280131a0e007c00d8cf50f2e1e640ae80290fb2343a01ec0f91a0a006c67a801f002a001467f8345000e343408387950f2e3c4c2af830b11aa00c44308cfd08f600be1de91d880530704298812119f6079c6798503008a01ea00dc01f0f2e006600e96b88027001c686801500261dac25f8d108027005400c805d002633cc00d800519fe0d140038d0d020e1e543cb836d110a236c0148275005e13ec27f9195245e342a017c7c9001e1f1400980071a1a0054083801919e6017400d800519fe0d141b6887f101e221446d802906763c4c04d8ac30a5a42946898d0b0d525222014c7930f321e543cb8b83175213ec3ef856280371e54185830f08da3402009c0190026006c0038d0d13b6342c2968019002a001467f8345020e1e543cb876b1e260db427d8881140244c42218d090d5e593200fc007002a1db4686401b93b6006402e87950f8a1e641858237077e001c68680150f2e1e6407c93491a0a33d41678d110ed60a44b5c4019800a003ca8240139a220b3c0094015801e001c6d48d032dd2037400a8803101e003c07c8da3003234dc0c981891ada353ca3a801b0216027a00dc00f1ac234dc3e387950f921e4c3cb87991a4207ec0e38029152636ac25f8da48033003c3ca87970f324fc40ae81c10032348401c8a930132369427d857c80331e5c3cc815d001e4f840f381291ada06346a74015801e1e543cb8799055636948ee8df700ee3604690803b01f234dc6d1803127e20574058857c80130014003800f1a1a36546d48d892dd2) (ReplayFast.packedGroup 6 0x446068067001a05940a1806280b710ac02d804f0baa01f40218c7507360eec2ea803300c7297c015405b8856013c1cd85d50fca31d40b2807300a600ac0338a5e804b184c0124049880200ac00193a900710046008872b0001009601180a7010e008c02b837b004a007402d80490072017409c84d30af201bc031808280df19c481593ec80c7168c039805d007e1f2cac8867502d252e40978088804b025c04381650af2008c2d1845b0fca009403980392bbe19b44728b870bb200b2024c7e50046168c02c805500660eec020808518ea021c54b8579009610ac021827708ae012422d801c80931f2c02d803927b2020c338809e8017009402d801d0b461f94019807b00150096011805b003a168c3e5805d00c201bc0318611010e015c03981390af2116c1d788e31226400404c808304d65ad41d5804905f60092037c7e300c1016e63a80358c2200d403787cb004619dc2d18057025e00fc039805d00ca016c8ac80899fd20122037c03500de016c025406f809e1f2c01186770b46184402b812f22b21f9402c805500fa3fa4026404f8046029a01ac023014e019c04386110b4600d402787e5007d013e0438611019e059201ac055019e00ca008c01118e9006e06c823b03564fca008c02300220294046801d003e107c015801b0856013c021805900820eec0378061010253341bd888d110e224473a887721a6224c03480350af61e9c43a877b0cde020c88089570c3e087c21680f10bda0f1407984d102320a8418a404f883e007405580890146004420f801f014a006c215808d003a03e405687e50056014c02780830e9a255c07393db12ba2962056c057085a1854046841f05ce1c4c3ed84150c7202d40fc8379012604f4ab540ab811a019c2e9800d0856028c3f2826b005a014c3d3816b299a0dec8b14091812200b2052c01f0e5a009a046c01f009a01fe3f280488003107c000401f8856001c63a80ab0fae10bc21680b3011a1c0c011841f0c2a00ac31b8639015a02d42ef808901e2029452b81f92432104c00f8659001a01fc0fe8191012d02d631c8f97239502ae2048023016631d407c8011005610bc216801d011a1c0c20f808900ae1f6c39c80b500fe02e411e91cb0cca172c2a88083012e2674492891111c202ac22b900128be00ca055c41f1d8e02ac64f832904a102e663a86150046107c044842f085a17c205bc02b18e902360468038816b153405440b3883e1ccc00040b1a7fe020a050d5df075e115c05040af8ece1da4072856b02ba3d7a056c54b015100964ab8e63004a2962054c5e909e9021e3048086814f0104051c7e51c950286569801c813f1e9428d409d827e003204dc75b0109001600280f9001a0116a1d804a8013020402083bb0e6a00248a1804481335294aef869511ce1ddca5640198e6a0062005cc750016021c2bc802300820eec0428055252609dc025842b0085025e02c87e500b9007600e8f86812b00747fc4091803a148a047c01d016d022e00e82a2810b007428f4083803a0e42040c01d26ad01f600e902c80f700741c24079803a3a0a03bc01d064501ce00e8a3e80e30074ab2406f803a2b72035c01d14e101a600e8cd080cb00746144063803a31da030c01d1915017e00e8c0080bb00746244059803a329202ac01d16ed014e00e8bfe80a30074601404d803a2ea2024c01d1719011e00e8ce4808b007461f4043803a307201fc01d16c100f600e8b58807700745b34027803a009ca848f868073475c00ec0e5003900de215807e80371cdc00d4033803a32f2018c26b074900be2ef8138805b318c0178139005a00c2017c02f18c61784018c7e318b500be63187dd18c900b62c8801d0bca3192015c00b010d000600083f480530004a8d402580020bfa010c0012a79007e000879e80370004a7f4019800241c200bc001139900560008ace802700048d540118002573a007c0010fa1002600092cc800f000440a4005800241f2001c3ab27a5000600284cb0006001400082cd000d00060008005096e536407c87c70f2a1f243c987970f8a36e405f806b01c5001e00284b70982000400480071ba500260008005096e536426084c7001e1e543c98797017e0b04035802b01f634c440f8d3a800f00146e28dc11b160b048728d968007002400080050f2a1e4c008800729b2131c26080f9000619242ec865b002602d400d80190ebe005400b8d708033003c3ca87931a9e369c06086ab0721005607c801b000a00546a88d551ab20b045188d4a802b1e4c3ca80b5017e030400a83910d5636f2009c001001e374c6ad8dab1b9a37146bc806304060d1c79781070a5e236c0844003800e00440028009098e13043c987970bce16bc00181110426091a001c0f90002536400780050f8e1e543e487930f2e1e6400980bf003600646df8d3b1b4a354c6b88dbd0eca14bc0ae834700c6080c00181fc80370004002800f1b5a373c6ae8dbb1af6371c083852f04060b04b3b8d98803303e4002800f0032368c16082cd009900663c98795016a02fc07c83470ebe005c08180151aaa1aac093822519c1005e0028d771ae635bc297843d0d560b340198e20802b018c3af8347000a1f1c3e487970f32040c10181271b8634f42998003015e0572009c001001e374c6ad8dab1b9a37146e08d79068e14cc03181071c22))) (q (q (ReplayFast.packedGroup 5 0x3c37f801a8023000c034800f009a011c015857b0002008c020837d00b2007407c8031111a2244493877b0092020a007c003008e00ac2bd8001004601041be80590776002c014807500720074269866d001e450c4468887124e434c3fb8b8927421e6c9d3400f8006011c0118041001a050c2ef80328017000c01183bb008e00ac000804100aa01dc54b40038016000c63a87e5001e39d4016400f800200e4007801d0046025c3f28e4b06fa01ac01584d30cda15ec00894fd02a61c1c029861f124a24ac3d9888b125a229c3ed87a30106007c743803e803f000421285a301f20a045648ed4802300ac01c84d30e721cec3b1875b0106255c9ff80a90c76411c37c9036801f025c03a80390112000401584d327da24ac45380230fca029c1c9803e8017000c63a807f0002002c01c82e9001a019c2ef8165028609b2005c0230145000e07c8c750006002c1d581568017008c0538083000600ac000837d1cf2002c03c800f003a01b43f2802b00ba00b43d1857b21f600ba007c7e5005a15ec0708887013a450a005c72f0042428400540038046028c63a800f00021004001801100371cac33b802b291e378c05d85b704b203bc31c875120864fda008c6ff000700041be84010005003e000837d0802008c2138c75001e000e00e800301063b7c03f400f806a40d2000c0b700960004007805b0122013c215804300be012c00f85df00ad0006025801f00ae013c007805b0fca00fc02e802d000200442bd801b0072134c01b842b00a60dec037808312ae02a4033800d03063e8a02fc165072a003202bc0730129007e025842b003d00963248c74803f008c0538063001e012c02d800d06f603e475e888707b60242007c07b009600e4007801f0856175401180a7083a31d404b8091005642842bd84d30e66007433680250fca014c1bd87a729fa495c03787390c3e02c2012c04300c21e9ca69401f8046007c01287e500ed009601180a7003e027401f400f816e31d400f8039001e1ccc00e809709a619b401180250e721c1c0b28925125215e422d8c6111c2233428283af0ece0212012c66d00ae008c8b587db00fa01c430f88f502a62444470816527f2026c1d7400f803e10ac01180a7083a00e4007805f09a605942bc8025010e24a4045873900fa23d447080a08117134c5c4899d003a02260b48082810f008c053801f08561074007802500be05942bc88e5014100960118085004a022a03ec05722d61f6c038955680bf0164012805e80f7008c397804b014e107403d800b001d01ee397841d214231d2039c011003e303202dc04f00b610ac031c0430fca014a02dc5d500b6) (ReplayFast.packedGroup 4 0x2fd2001cb350fce2c5a000c001000500265fa87e317f900061fd8000800f00042f290bc800b17940004003a7a200060728023014e000473a8090800331d4000800d0006001c00280088007008c0ae83c70002184c001856b0cce187c2d7802b00e20034776800b0012003c0b287cd000215ac0158613001a03e4011942b13424e9447188e7099e1ddc489889116fa3a249518525074a00740868457010202bc347400f80024df4215805300a2023c1c7400b8002184c2b586670c3e16bc015807101f2005400c8079173a04b4032822900163cf2004c0f9008a0592002c017004d000e11080010c26003407c802300060f1c002943b2856239c41c884d1122066c0b5801303a60e94049800f003a00240008613002200543f28064802700f42159646802300040e98093001e023c3f2842b00c9003e2b58122800b00ac07c803b2bf204b421580e900a1000e000856b0006007400281648017192407c84fb287650ac4d088dd11ce133c29690d3107221344488b7d2186066c0cf801d020200c42ae88d3107a203c9a2884903a5000e398801315d500060128003008e1764005800300460104000800d028600cc00185df008d00060018069001e0134000802300820df41dd9143110e227400895c300710046008800300d2000c00080470802)) (q (ReplayFast.packedGroup 1 0x78409c4009800a000400480e5000a0004005c7e700162aea001c003000a0f7a001c0050005001e01180068017002c3f28c0f072a3312005c02d072a) (ReplayFast.packedGroup 0 0x728005000239e400180070012002c072837b005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42756 : (runProg 6 (evenMask 217) (s42756,get4 s42756 0) p42756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h64 h76 h84 h95 h96 h100 h108 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u31 := (R u95 Z1553 95)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s42756 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,Z7520,(R u1 Z3 1)⟩,⟨(R u7 Z707 7),Z4284,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1447,Z5462,Z1447,Z1447⟩,⟨(R Z2344 u125 125),Z6745,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z194,Z3547,Z194,Z194⟩,⟨(R u84 Z901 84),Z4547,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1756,(R Z5643 u96 96),Z1756,Z1756⟩,⟨(R u121 Z2548 121),Z6875,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3753,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1070,(R (R Z4800 u76 76) u96 96),Z1070,Z1070⟩,⟨Z1931,Z5982,Z1931,Z1931⟩,⟨(R u100 (R u84 Z2712 84) 100),Z7024,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4023 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u57 Z1248 57),Z5233,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),Z6358,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2952 121),Z7170,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3388,Z7642,(R u65 Z23 65)⟩,⟨Z758,Z4343,Z758,Z758⟩,⟨(R u126 Z1544 126),(R Z5514 u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2402,Z6766,Z2402,Z2402⟩⟩,⟨⟨Z284,Z3593,Z284,Z284⟩,⟨Z943,Z4604,Z943,Z943⟩,⟨Z1805,Z5745,Z1805,Z1805⟩,⟨Z2608,Z6902,Z2608,Z2608⟩⟩,⟨⟨(R u1 Z389 1),Z3801,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1106,(R Z4857 u76 76),Z1106,Z1106⟩,⟨Z1972,Z6058,Z1972,Z1972⟩,⟨(R Z2766 u125 125),Z7051,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z599,(R Z4072 u96 96),Z599,Z599⟩,⟨(R (R Z1311 u30 30) u58 58),Z5296,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u108 Z2166 108),Z6486,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u57 Z3022 57),Z7228,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3446,Z7749,(R u1 Z40 1)⟩,⟨(R Z806 u76 76),(R Z4411 u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u1 Z1672 1),(R Z5601 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z2443 127),Z6803,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u7 Z305 7),Z3661,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1004 84),Z4666,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5794,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2647,Z6932,Z2647,Z2647⟩⟩,⟨⟨Z453,Z3840,Z453,Z453⟩,⟨Z1129,(R Z4896 u76 76),Z1129,Z1129⟩,⟨(R u71 Z2007 71),Z6162,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2846 u63 63),Z7080,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨Z652,Z4211,Z652,Z652⟩,⟨Z1361,(R (R Z5349 u96 96) u120 120),Z1361,Z1361⟩,⟨(R u108 Z2222 108),Z6622,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u108 Z3117 108),Z7314,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3501,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z854 65),(R Z4452 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1734 u36 36),(R Z5621 u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u108 Z2493 108),Z6834,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u71 Z325 71),Z3710,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1020 84),(R Z4736 u76 76),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1899,(R Z5844 u120 120),Z1899,Z1899⟩,⟨Z2667,Z6980,Z2667,Z2667⟩⟩,⟨⟨Z491,(R Z3984 u76 76),Z491,Z491⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z4989 u96 96),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R Z2055 u36 36),Z6250,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u64 Z2886 64),Z7129,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z685,Z4247,Z685,Z685⟩,⟨Z1394,Z5410,Z1394,Z1394⟩,⟨(R u108 Z2280 108),Z6719,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7386,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3357,Z7578,(R u1 Z7 1)⟩,⟨(R u7 Z720 7),(R Z4303 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5479,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u126 Z2377 126),Z6751,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3564,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z905 84),Z4559,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1765,(R Z5648 u96 96),Z1765,Z1765⟩,⟨Z2560,Z6887,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z361 71),Z3758,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1075,(R Z4824 u76 76),Z1075,Z1075⟩,⟨(R (R Z1949 u46 46) u54 54),Z6002,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7034,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z548,(R Z4032 u76 76),Z548,Z548⟩,⟨(R u121 Z1268 121),(R Z5243 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),Z6382,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2957 121),Z7191,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3415,Z7672,(R u65 Z28 65)⟩,⟨Z770,(R Z4359 u120 120),Z770,Z770⟩,⟨(R u95 Z1590 95),(R Z5519 u96 96),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R Z2425 u63 63),Z6773,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨Z289,Z3613,Z289,Z289⟩,⟨(R u84 Z948 84),Z4627,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5766,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2613,Z6909,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z415 65),Z3808,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1112,(R Z4869 u76 76),Z1112,Z1112⟩,⟨Z1976,Z6094,Z1976,Z1976⟩,⟨(R Z2771 u125 125),Z7056,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z625,Z4084,Z625,Z625⟩,⟨Z1316,(R Z5310 u120 120),Z1316,Z1316⟩,⟨(R u108 Z2175 108),Z6514,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7267,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3455,Z7761,(R u1 Z45 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4430 u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u65 Z1695 65),(R Z5606 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,Z6808,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z310 7),Z3671,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1008 84),Z4687,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u100 Z1863 100),(R Z5804 u120 120),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2655,Z6940,Z2655,Z2655⟩⟩,⟨⟨Z462,Z3859,Z462,Z462⟩,⟨(R u7 Z1141 7),Z4935,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z6178,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2850 u63 63),Z7089,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z663,Z4220,Z663,Z663⟩,⟨(R Z1366 u31 31),(R Z5379 u120 120),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2226,Z6654,Z2226,Z2226⟩,⟨(R u126 Z3206 126),Z7332,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3517,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z873,(R (R Z4459 u96 96) u120 120),Z873,Z873⟩,⟨(R u100 Z1739 100),(R Z5626 u96 96),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2507,Z6847,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z329 71),Z3716,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1032,(R Z4749 u76 76),Z1032,Z1032⟩,⟨Z1905,Z5855,Z1905,Z1905⟩,⟨(R Z2688 u20 20),Z6990,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨Z500,(R Z3994 u76 76),Z500,Z500⟩,⟨Z1197,Z5027,Z1197,Z1197⟩,⟨(R u100 Z2061 100),Z6298,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u64 Z2896 64),Z7134,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z690,Z4258,Z690,Z690⟩,⟨Z1400,Z5425,Z1400,Z1400⟩,⟨Z2295,Z6725,Z2295,Z2295⟩,⟨Z3317,Z7423,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3375,Z7592,(R u1 Z15 1)⟩,⟨(R u95 (R u71 Z739 71) 95),(R Z4318 u96 96),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u95 Z1484 95),Z5494,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u126 Z2386 126),Z6757,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3570,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z910,Z4570,Z910,Z910⟩,⟨(R Z1788 u36 36),Z5730,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6891,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z365 71),Z3778,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1082,(R (R Z4832 u76 76) u96 96),Z1082,Z1082⟩,⟨Z1956,Z6022,Z1956,Z1956⟩,⟨Z2748,Z7041,Z2748,Z2748⟩⟩,⟨⟨Z554,(R Z4042 u76 76),Z554,Z554⟩,⟨(R u121 Z1276 121),Z5259,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,Z6410,Z2136,Z2136⟩,⟨(R (R u121 Z2964 121) u125 125),Z7199,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3427,Z7692,(R u65 Z32 65)⟩,⟨Z777,(R Z4370 u96 96),Z777,Z777⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z5569 u120 120),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2429,Z6786,Z2429,Z2429⟩⟩,⟨⟨Z293,Z3635,Z293,Z293⟩,⟨Z969,Z4644,Z969,Z969⟩,⟨(R u100 Z1850 100),Z5774,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2629,Z6918,Z2629,Z2629⟩⟩,⟨⟨(R u65 Z424 65),Z3823,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1119,(R Z4878 u76 76),Z1119,Z1119⟩,⟨(R u7 Z1986 7),Z6114,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2815 126),Z7069,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z632,Z4100,Z632,Z632⟩,⟨Z1328,Z5338,Z1328,Z1328⟩,⟨Z2200,Z6542,Z2200,Z2200⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7285,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3471,Z7806,(R u65 Z65 65)⟩,⟨(R u1 Z823 1),(R Z4435 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),(R Z5612 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u64 Z2474 64),Z6817,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u7 Z316 7),Z3689,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1012 84),Z4704,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1873,(R Z5814 u120 120),Z1873,Z1873⟩,⟨Z2659,Z6961,Z2659,Z2659⟩⟩,⟨⟨Z483,Z3864,Z483,Z483⟩,⟨(R u71 Z1161 71),Z4950,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),Z6194,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z2865 127),Z7105,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4228,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u95 Z1374 95),Z5395,(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨Z2241,Z6702,Z2241,Z2241⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7338,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3524,Z141,Z141⟩,⟨(R Z887 u20 20),(R Z4464 u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1746,(R Z5632 u96 96),Z1746,Z1746⟩,⟨(R u57 Z2518 57),Z6863,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z333 71),Z3733,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1049,(R Z4785 u76 76),Z1049,Z1049⟩,⟨Z1919,(R Z5869 u120 120),Z1919,Z1919⟩,⟨Z2694,Z6995,Z2694,Z2694⟩⟩,⟨⟨Z514,(R (R Z4000 u76 76) u96 96),Z514,Z514⟩,⟨(R Z1208 u20 20),Z5045,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u100 Z2074 100),Z6318,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z2940 57),Z7147,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z696,Z4272,Z696,Z696⟩,⟨Z1407,(R Z5434 u96 96),Z1407,Z1407⟩,⟨(R (R Z2319 u46 46) u61 61),Z6732,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3322,Z7443,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3382,Z7636,(R u65 Z19 65)⟩,⟨(R u71 Z746 71),Z4330,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1498 u125 125),Z5501,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2393 126),Z6762,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z269,Z3578,Z269,Z269⟩,⟨(R Z938 u20 20),Z4594,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z1792 100),Z5738,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2596,Z6896,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z369 71),Z3793,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4836 u76 76) u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1963,Z6042,Z1963,Z1963⟩,⟨Z2757,Z7046,Z2757,Z2757⟩⟩,⟨⟨Z563,Z4059,Z563,Z563⟩,⟨Z1282,Z5283,Z1282,Z1282⟩,⟨(R (R Z2160 u44 44) u58 58),Z6446,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7204,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3439,Z7742,(R u1 Z36 1)⟩,⟨Z783,Z4383,Z783,Z783⟩,⟨(R u64 Z1626 64),(R Z5578 u120 120),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u127 Z2435 127),Z6794,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨Z297,Z3645,Z297,Z297⟩,⟨(R u84 Z1000 84),Z4659,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u100 Z1854 100),Z5781,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2642,Z6922,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z431 65),Z3833,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1125,(R Z4889 u76 76),Z1125,Z1125⟩,⟨(R u7 Z1993 7),Z6130,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2825,Z7075,Z2825,Z2825⟩⟩,⟨⟨Z647,Z4192,Z647,Z647⟩,⟨Z1339,(R Z5345 u96 96),Z1339,Z1339⟩,⟨(R Z2213 u44 44),Z6562,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u121 Z3060 121),Z7300,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,Z7840,(R u65 Z69 65)⟩,⟨(R u65 Z847 65),(R Z4442 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1718,(R Z5617 u96 96),Z1718,Z1718⟩,⟨(R u108 Z2485 108),Z6826,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u71 Z320 71),Z3694,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1016 84),(R Z4722 u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1894,Z5830,Z1894,Z1894⟩,⟨Z2663,Z6975,Z2663,Z2663⟩⟩,⟨⟨(R Z487 u76 76),Z3881,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z4977,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2038,Z6214,Z2038,Z2038⟩,⟨(R Z2874 u120 120),Z7113,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z681,Z4239,Z681,Z681⟩,⟨(R u95 Z1384 95),Z5403,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6715,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7347,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3533,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z894 84),Z4531,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1752 100),(R Z5638 u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2541 121),Z6868,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3739,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1056,(R Z4793 u76 76),Z1056,Z1056⟩,⟨Z1923,Z5966,Z1923,Z1923⟩,⟨(R u100 (R u84 Z2702 84) 100),Z7013,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨Z519,(R Z4011 u76 76),Z519,Z519⟩,⟨Z1235,Z5197,Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z6342,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),Z7156,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z702,Z4278,Z702,Z702⟩,⟨Z1424,(R Z5438 u96 96),Z1424,Z1424⟩,⟨Z2334,Z6738,Z2334,Z2334⟩,⟨Z3328,Z7506,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3352,Z7521,(R u1 Z4 1)⟩,⟨(R u7 Z710 7),Z4286,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1464,Z5471,Z1464,Z1464⟩,⟨(R Z2345 u125 125),Z6746,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3550,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z902 84),Z4548,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1757,(R (R Z5644 u96 96) u120 120),Z1757,Z1757⟩,⟨(R u121 Z2550 121),Z6884,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3754,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1072,(R (R Z4810 u76 76) u120 120),Z1072,Z1072⟩,⟨Z1937,Z5986,Z1937,Z1937⟩,⟨Z2719,Z7025,Z2719,Z2719⟩⟩,⟨⟨(R Z544 u76 76),(R Z4024 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u57 Z1250 57),(R Z5236 u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2119 121),Z6362,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2953 121),Z7173,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3390,Z7645,(R u65 Z25 65)⟩,⟨Z764,Z4348,Z764,Z764⟩,⟨(R u126 Z1545 126),(R Z5515 u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2408,Z6767,Z2408,Z2408⟩⟩,⟨⟨Z285,Z3594,Z285,Z285⟩,⟨(R u84 Z944 84),(R Z4611 u120 120),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1808,Z5748,Z1808,Z1808⟩,⟨Z2610,Z6903,Z2610,Z2610⟩⟩,⟨⟨(R u1 Z392 1),Z3803,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1107,(R Z4862 u76 76),Z1107,Z1107⟩,⟨Z1973,Z6062,Z1973,Z1973⟩,⟨(R Z2767 u125 125),Z7053,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z609,Z4080,Z609,Z609⟩,⟨(R (R Z1313 u30 30) u58 58),Z5301,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2169,Z6494,Z2169,Z2169⟩,⟨(R u57 Z3032 57),Z7251,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3449,Z7752,(R u1 Z41 1)⟩,⟨(R (R Z807 u76 76) u96 96),Z4416,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u65 Z1689 65),(R Z5602 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2444 127),Z6805,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z306 7),Z3663,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1005 84),Z4667,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u100 Z1860 100),Z5798,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2649,Z6933,Z2649,Z2649⟩⟩,⟨⟨Z456,Z3841,Z456,Z456⟩,⟨(R u7 Z1132 7),(R (R Z4898 u76 76) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),Z6166,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2847 u63 63),Z7081,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z653,Z4215,Z653,Z653⟩,⟨(R Z1362 u31 31),(R Z5350 u96 96),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u108 Z2223 108),Z6634,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3119 u128 128),Z7320,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3503,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z856 65),(R Z4455 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1735 u36 36),(R (R Z5622 u96 96) u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2495,Z6838,Z2495,Z2495⟩⟩,⟨⟨(R u71 Z326 71),Z3712,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1021 84),(R (R Z4738 u76 76) u96 96),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1900,(R Z5847 u120 120),Z1900,Z1900⟩,⟨Z2668,Z6981,Z2668,Z2668⟩⟩,⟨⟨(R Z492 u76 76),(R Z3986 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1182,Z5015,Z1182,Z1182⟩,⟨(R Z2056 u36 36),Z6254,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u64 Z2887 64),Z7130,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z686,Z4248,Z686,Z686⟩,⟨Z1395,(R Z5412 u120 120),Z1395,Z1395⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6720,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7387,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3359,Z7589,(R u1 Z12 1)⟩,⟨(R u7 Z723 7),Z4306,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5486,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),Z6752,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3566,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z906 84),Z4562,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1779,(R (R Z5650 u96 96) u120 120),Z1779,Z1779⟩,⟨Z2563,Z6888,Z2563,Z2563⟩⟩,⟨⟨(R u71 Z362 71),Z3763,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1076,(R (R Z4827 u76 76) u96 96),Z1076,Z1076⟩,⟨Z1951,Z6006,Z1951,Z1951⟩,⟨(R (R Z2743 u54 54) u61 61),Z7037,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z549,(R (R Z4038 u76 76) u120 120),Z549,Z549⟩,⟨(R u121 Z1270 121),(R (R Z5244 u96 96) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),Z6394,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2961 121),Z7192,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3422,Z7673,(R u65 Z29 65)⟩,⟨Z771,(R Z4360 u120 120),Z771,Z771⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5540,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R Z2426 u63 63),Z6780,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z290,Z3620,Z290,Z290⟩,⟨(R u84 Z950 84),Z4635,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u100 Z1847 100),Z5770,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2619,Z6911,Z2619,Z2619⟩⟩,⟨⟨(R u65 Z418 65),Z3809,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1114,(R Z4870 u76 76),Z1114,Z1114⟩,⟨Z1977,Z6098,Z1977,Z1977⟩,⟨(R u126 Z2803 126),Z7061,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z628,Z4091,Z628,Z628⟩,⟨Z1317,(R Z5314 u96 96),Z1317,Z1317⟩,⟨(R u108 Z2177 108),Z6526,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u121 Z3046 121),Z7270,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3456,Z7766,(R u65 Z62 65)⟩,⟨Z811,(R Z4431 u96 96),Z811,Z811⟩,⟨(R u65 Z1698 65),(R Z5608 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2462 64),Z6811,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u7 Z312 7),Z3675,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1009 84),Z4688,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5805,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2656,Z6953,Z2656,Z2656⟩⟩,⟨⟨Z472,Z3861,Z472,Z472⟩,⟨(R u7 Z1145 7),(R Z4939 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),Z6182,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2851 u63 63),Z7090,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z673 u30 30),Z4223,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u95 Z1368 95),Z5380,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2230,Z6666,Z2230,Z2230⟩,⟨(R u126 Z3207 126),Z7333,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3519,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z882,(R (R Z4460 u96 96) u120 120),Z882,Z882⟩,⟨(R u100 Z1740 100),(R Z5628 u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2509 57),Z6856,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z330 71),Z3718,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1034,(R Z4773 u76 76),Z1034,Z1034⟩,⟨Z1909,Z5858,Z1909,Z1909⟩,⟨(R (R Z2689 u20 20) u36 36),Z6991,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z503,(R Z3995 u76 76),Z503,Z503⟩,⟨(R Z1203 u20 20),Z5031,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u100 Z2067 100),Z6302,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2897,Z7135,Z2897,Z2897⟩⟩,⟨⟨Z692,(R Z4262 u96 96),Z692,Z692⟩,⟨Z1401,Z5429,Z1401,Z1401⟩,⟨Z2310,Z6726,Z2310,Z2310⟩,⟨Z3318,Z7428,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3376,Z7594,(R u1 Z16 1)⟩,⟨(R u71 Z740 71),(R Z4319 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u95 Z1485 95),(R Z5496 u120 120),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u126 Z2388 126),Z6758,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z247,Z3572,Z247,Z247⟩,⟨Z915,(R Z4579 u120 120),Z915,Z915⟩,⟨(R Z1789 u36 36),Z5734,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2584 u58 58),Z6893,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z366 71),Z3780,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1088,(R (R Z4833 u76 76) u96 96),Z1088,Z1088⟩,⟨Z1957,Z6026,Z1957,Z1957⟩,⟨Z2749,Z7042,Z2749,Z2749⟩⟩,⟨⟨Z557,(R Z4044 u76 76),Z557,Z557⟩,⟨(R u121 Z1277 121),Z5261,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2145,Z6422,Z2145,Z2145⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7200,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3428,Z7695,(R u65 Z33 65)⟩,⟨Z779,(R Z4371 u96 96),Z779,Z779⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5572,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R u127 Z2430 127),Z6787,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨Z294,Z3641,Z294,Z294⟩,⟨(R u84 Z997 84),Z4651,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u100 Z1851 100),(R Z5776 u120 120),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2632,Z6919,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z427 65),Z3824,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1121,(R Z4881 u76 76),Z1121,Z1121⟩,⟨(R u7 Z1987 7),Z6118,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2816 126),Z7070,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z635,Z4107,Z635,Z635⟩,⟨Z1336,(R Z5341 u96 96),Z1336,Z1336⟩,⟨Z2207,Z6546,Z2207,Z2207⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7293,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3472,Z7815,(R u65 Z66 65)⟩,⟨(R u65 Z840 65),(R Z4436 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1704 65),(R Z5613 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2476 u44 44) u46 46),Z6818,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩⟩,⟨⟨(R u7 Z317 7),Z3690,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1013 84),(R Z4711 u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1879,Z5819,Z1879,Z1879⟩,⟨Z2660,Z6965,Z2660,Z2660⟩⟩,⟨⟨Z484,Z3866,Z484,Z484⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z4963 u120 120),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u71 Z2023 71),Z6202,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2866 127),Z7107,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4231,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1375,Z5399,Z1375,Z1375⟩,⟨(R u108 Z2269 108),Z6710,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3254 127),Z7340,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3527,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z888 u20 20),Z4515,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u100 Z1749 100),(R Z5634 u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2522 57),Z6864,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z334,Z3735,Z334,Z334⟩,⟨Z1051,(R (R Z4786 u76 76) u96 96),Z1051,Z1051⟩,⟨Z1920,Z5954,Z1920,Z1920⟩,⟨(R u100 Z2695 100),Z6996,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z515,(R Z4007 u76 76),Z515,Z515⟩,⟨(R u84 Z1209 84),Z5049,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2080 u120 120),Z6322,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2941 57),Z7150,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z699,Z4274,Z699,Z699⟩,⟨Z1410,(R Z5435 u96 96),Z1410,Z1410⟩,⟨(R (R Z2320 u46 46) u61 61),Z6733,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3325,Z7451,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3384,Z7637,(R u65 Z20 65)⟩,⟨(R u95 (R u71 Z748 71) 95),Z4331,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u126 Z1533 126),Z5504,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2394 126),Z6763,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z270,Z3579,Z270,Z270⟩,⟨(R Z940 u20 20),Z4595,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z1794 100),(R Z5740 u120 120),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2598,Z6898,Z2598,Z2598⟩⟩,⟨⟨(R u71 Z370 71),Z3795,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1103,(R Z4850 u76 76),Z1103,Z1103⟩,⟨Z1966,Z6046,Z1966,Z1966⟩,⟨Z2758,Z7047,Z2758,Z2758⟩⟩,⟨⟨(R Z569 u44 44),Z4060,(R Z569 u44 44),(R Z569 u44 44)⟩,⟨Z1288,Z5290,Z1288,Z1288⟩,⟨(R (R Z2161 u46 46) u58 58),Z6450,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3018,Z7209,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3441,Z7743,(R u1 Z37 1)⟩,⟨Z788,Z4391,Z788,Z788⟩,⟨Z1659,Z5579,Z1659,Z1659⟩,⟨(R u127 Z2437 127),Z6795,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨Z298,Z3647,Z298,Z298⟩,⟨(R u84 Z1001 84),(R Z4662 u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5784,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2644,Z6925,Z2644,Z2644⟩⟩,⟨⟨Z436,Z3835,Z436,Z436⟩,⟨Z1126,(R (R Z4891 u76 76) u120 120),Z1126,Z1126⟩,⟨(R u7 Z1995 7),Z6138,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2826,Z7076,Z2826,Z2826⟩⟩,⟨⟨Z649,Z4196,Z649,Z649⟩,⟨Z1340,(R Z5346 u96 96),Z1340,Z1340⟩,⟨(R u108 Z2217 108),Z6566,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3071,Z7301,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3495,Z7846,(R u65 Z70 65)⟩,⟨(R u65 Z849 65),(R Z4443 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,(R Z5618 u96 96),Z1729,Z1729⟩,⟨(R u108 Z2487 108),Z6828,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u71 Z321 71),Z3696,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1017 84),(R Z4723 u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1895,Z5833,Z1895,Z1895⟩,⟨Z2664,Z6976,Z2664,Z2664⟩⟩,⟨⟨(R Z488 u76 76),(R Z3975 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u71 Z1171 71),(R Z4985 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2044,Z6226,Z2044,Z2044⟩,⟨(R u64 Z2883 64),Z7116,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨Z682,Z4240,Z682,Z682⟩,⟨(R u95 Z1385 95),(R Z5405 u120 120),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R u108 Z2274 108),Z6716,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7356,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3534,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z895,Z4539,Z895,Z895⟩,⟨(R u100 Z1753 100),(R Z5639 u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2542 121),Z6869,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3741,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1058,(R Z4794 u76 76),Z1058,Z1058⟩,⟨Z1924,Z5970,Z1924,Z1924⟩,⟨(R u100 Z2706 100),Z7014,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨Z535,(R Z4012 u76 76),Z535,Z535⟩,⟨(R u57 Z1239 57),Z5206,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),Z6346,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7158,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z703,Z4279,Z703,Z703⟩,⟨(R u84 Z1429 84),(R Z5439 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2336,Z6740,Z2336,Z2336⟩,⟨Z3331,Z7509,Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,Z7568,(R u1 Z5 1)⟩,⟨(R u7 Z714 7),Z4287,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5476,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R Z2346 u125 125),Z6749,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3551,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z903 84),Z4555,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1758,(R Z5645 u96 96),Z1758,Z1758⟩,⟨(R u121 Z2551 121),Z6885,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3756,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1073,(R Z4811 u76 76),Z1073,Z1073⟩,⟨(R (R Z1945 u46 46) u54 54),Z5990,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2735,Z7026,Z2735,Z2735⟩⟩,⟨⟨Z545,(R Z4028 u76 76),Z545,Z545⟩,⟨(R u57 Z1251 57),(R Z5237 u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2121 121),Z6370,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2955 121),Z7176,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3410,Z7650,(R u65 Z26 65)⟩,⟨Z765,Z4350,Z765,Z765⟩,⟨(R u126 Z1546 126),(R Z5517 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2422 u63 63),Z6768,(R Z2422 u63 63),(R Z2422 u63 63)⟩⟩,⟨⟨Z287,Z3595,Z287,Z287⟩,⟨(R u84 Z945 84),(R Z4612 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1817,(R Z5750 u120 120),Z1817,Z1817⟩,⟨Z2611,Z6905,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z398 1),Z3805,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1108,(R (R Z4865 u76 76) u120 120),Z1108,Z1108⟩,⟨Z1974,Z6074,Z1974,Z1974⟩,⟨(R Z2769 u125 125),Z7054,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z620,Z4082,Z620,Z620⟩,⟨(R (R Z1314 u30 30) u58 58),Z5305,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2171,Z6502,Z2171,Z2171⟩,⟨(R u57 Z3033 57),Z7255,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3451,Z7753,(R u1 Z42 1)⟩,⟨(R Z808 u96 96),(R Z4427 u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u65 Z1692 65),(R Z5603 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2446 127),Z6806,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 Z308 7),Z3665,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1006 84),Z4679,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5799 u120 120),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2651,Z6934,Z2651,Z2651⟩⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,⟨(R u7 Z1135 7),(R Z4899 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),Z6170,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2848,Z7083,Z2848,Z2848⟩⟩,⟨⟨Z654,Z4216,Z654,Z654⟩,⟨(R Z1363 u31 31),Z5371,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u108 Z2224 108),Z6646,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u126 Z3204 126),Z7322,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3505,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z859,(R Z4456 u96 96),Z859,Z859⟩,⟨(R Z1736 u36 36),(R Z5623 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u108 Z2498 108),Z6841,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u71 Z327 71),Z3713,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1022 84),(R Z4745 u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1902,(R Z5850 u120 120),Z1902,Z1902⟩,⟨Z2671,Z6982,Z2671,Z2671⟩⟩,⟨⟨Z493,(R Z3988 u76 76),Z493,Z493⟩,⟨Z1184,(R Z5018 u120 120),Z1184,Z1184⟩,⟨(R u100 Z2057 100),Z6286,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2888,Z7131,Z2888,Z2888⟩⟩,⟨⟨Z687,Z4254,Z687,Z687⟩,⟨Z1397,Z5413,Z1397,Z1397⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6723,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7413,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3372,Z7590,(R u1 Z13 1)⟩,⟨(R u71 Z733 71),Z4307,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u95 Z1475 95),Z5490,(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u126 Z2382 126),Z6753,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3568,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z907,Z4563,Z907,Z907⟩,⟨Z1782,Z5715,Z1782,Z1782⟩,⟨Z2576,Z6889,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z363 71),Z3775,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1077,(R (R Z4830 u76 76) u96 96),Z1077,Z1077⟩,⟨Z1953,Z6010,Z1953,Z1953⟩,⟨(R (R Z2744 u54 54) u61 61),Z7038,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z551,(R (R Z4039 u76 76) u120 120),Z551,Z551⟩,⟨(R u121 Z1271 121),(R Z5245 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2128 121),Z6398,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2962 121),Z7195,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3424,Z7676,(R u65 Z30 65)⟩,⟨Z774,Z4362,Z774,Z774⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5549,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R Z2427 u63 63),Z6782,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨Z291,Z3632,Z291,Z291⟩,⟨(R u84 Z952 84),(R Z4639 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u100 Z1848 100),(R Z5771 u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2620,Z6912,Z2620,Z2620⟩⟩,⟨⟨(R u65 Z421 65),Z3818,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1116,(R (R Z4873 u76 76) u120 120),Z1116,Z1116⟩,⟨(R u7 Z1981 7),Z6102,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2806 126),Z7067,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z629,Z4092,Z629,Z629⟩,⟨Z1322,Z5317,Z1322,Z1322⟩,⟨Z2187,Z6530,Z2187,Z2187⟩,⟨(R u121 Z3048 121),Z7278,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3458,Z7768,(R u65 Z63 65)⟩,⟨(R u1 Z814 1),(R Z4432 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R Z5609 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2463,Z6812,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z314 7),Z3677,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1010 84),(R Z4699 u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u100 Z1867 100),(R Z5808 u120 120),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2657,Z6957,Z2657,Z2657⟩⟩,⟨⟨Z473,Z3862,Z473,Z473⟩,⟨(R u7 Z1148 7),Z4946,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z6186,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z2862 127),Z7097,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4224,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u95 Z1372 95),Z5384,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2232,Z6682,Z2232,Z2232⟩,⟨(R u126 Z3208 126),Z7336,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3521,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z883,(R Z4462 u96 96),Z883,Z883⟩,⟨(R u100 Z1741 100),(R (R Z5629 u96 96) u120 120),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2512 57),Z6857,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z331 71),Z3719,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1044,(R Z4782 u76 76),Z1044,Z1044⟩,⟨Z1911,(R Z5860 u120 120),Z1911,Z1911⟩,⟨(R (R Z2690 u20 20) u36 36),Z6993,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨Z509,(R (R Z3998 u76 76) u96 96),Z509,Z509⟩,⟨(R Z1205 u20 20),Z5034,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u100 Z2069 100),Z6306,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u64 Z2898 64),Z7136,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z693,(R Z4263 u96 96),Z693,Z693⟩,⟨Z1404,(R Z5432 u96 96),Z1404,Z1404⟩,⟨(R (R Z2316 u46 46) u61 61),Z6728,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3319,Z7438,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3378,Z7595,(R u1 Z17 1)⟩,⟨(R u71 Z742 71),(R Z4320 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u95 Z1487 95),Z5497,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u126 Z2390 126),Z6759,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z267,Z3574,Z267,Z267⟩,⟨Z917,Z4583,Z917,Z917⟩,⟨(R Z1790 u36 36),(R Z5735 u120 120),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6894,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z367 71),Z3782,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4834 u76 76) u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1959,Z6030,Z1959,Z1959⟩,⟨Z2752,Z7043,Z2752,Z2752⟩⟩,⟨⟨Z558,Z4056,Z558,Z558⟩,⟨(R u121 Z1279 121),Z5266,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6430,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7201,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3430,Z7696,(R u65 Z34 65)⟩,⟨Z780,(R Z4372 u96 96),Z780,Z780⟩,⟨(R (R u95 Z1600 95) u96 96),(R Z5574 u120 120),(R (R u95 Z1600 95) u96 96),(R (R u95 Z1600 95) u96 96)⟩,⟨Z2431,Z6790,Z2431,Z2431⟩⟩,⟨⟨Z295,Z3642,Z295,Z295⟩,⟨(R u84 Z998 84),Z4654,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5777,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2633,Z6920,Z2633,Z2633⟩⟩,⟨⟨(R u65 Z428 65),Z3825,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1123,(R (R Z4886 u76 76) u120 120),Z1123,Z1123⟩,⟨(R u7 Z1990 7),Z6122,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2818 126),Z7071,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z644,(R Z4111 u120 120),Z644,Z644⟩,⟨Z1337,(R Z5342 u96 96),Z1337,Z1337⟩,⟨(R Z2210 u44 44),Z6550,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z3058 121),Z7294,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3475,Z7821,(R u65 Z67 65)⟩,⟨(R u65 Z843 65),(R Z4439 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,(R (R Z5614 u96 96) u120 120),Z1706,Z1706⟩,⟨(R u108 Z2481 108),Z6822,(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨(R u71 Z318 71),Z3691,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1014 84),Z4715,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1885,(R Z5820 u120 120),Z1885,Z1885⟩,⟨Z2661,Z6971,Z2661,Z2661⟩⟩,⟨⟨Z485,Z3868,Z485,Z485⟩,⟨(R u71 Z1165 71),Z4964,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2024,Z6206,Z2024,Z2024⟩,⟨(R u127 Z2868 127),Z7108,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z679,Z4232,Z679,Z679⟩,⟨(R u95 Z1378 95),(R Z5400 u120 120),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6713,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u127 (R u95 Z3255 95) 127),Z7341,(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3530,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z891 84),Z4519,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1750 100),(R (R Z5635 u96 96) u120 120),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2535 121),Z6866,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3737,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1053,(R Z4788 u76 76),Z1053,Z1053⟩,⟨Z1921,Z5958,Z1921,Z1921⟩,⟨(R u84 Z2696 84),Z6999,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z517,(R Z4008 u76 76),Z517,Z517⟩,⟨(R u84 Z1220 84),Z5052,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2083,Z6326,Z2083,Z2083⟩,⟨(R u57 Z2945 57),Z7153,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z700,Z4275,Z700,Z700⟩,⟨Z1413,(R Z5436 u96 96),Z1413,Z1413⟩,⟨Z2323,Z6735,Z2323,Z2323⟩,⟨Z3326,Z7482,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,Z7640,(R u65 Z21 65)⟩,⟨(R u71 Z749 71),Z4339,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1535 126),(R Z5506 u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2396,Z6764,Z2396,Z2396⟩⟩,⟨⟨Z271,Z3589,Z271,Z271⟩,⟨(R Z941 u20 20),Z4600,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u100 Z1797 100),Z5741,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2602,Z6899,Z2602,Z2602⟩⟩,⟨⟨Z386,Z3799,Z386,Z386⟩,⟨Z1104,(R Z4852 u76 76),Z1104,Z1104⟩,⟨Z1969,Z6050,Z1969,Z1969⟩,⟨Z2761,Z7048,Z2761,Z2761⟩⟩,⟨⟨(R Z570 u44 44),Z4064,(R Z570 u44 44),(R Z570 u44 44)⟩,⟨Z1290,Z5294,Z1290,Z1290⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6454,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3020 57),Z7217,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3443,Z7746,(R u1 Z38 1)⟩,⟨Z799,Z4396,Z799,Z799⟩,⟨(R u1 Z1663 1),Z5582,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2439 127),Z6799,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u7 Z302 7),Z3649,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1002 84),(R Z4663 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u100 Z1856 100),(R Z5786 u120 120),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2645,Z6926,Z2645,Z2645⟩⟩,⟨⟨Z440,Z3837,Z440,Z440⟩,⟨Z1127,(R Z4892 u76 76),Z1127,Z1127⟩,⟨(R u7 Z1996 7),Z6142,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2832,Z7077,Z2832,Z2832⟩⟩,⟨⟨Z650,(R Z4203 u96 96),Z650,Z650⟩,⟨Z1341,(R Z5347 u96 96),Z1341,Z1341⟩,⟨(R u108 Z2219 108),Z6602,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u64 Z3089 64),Z7308,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3498,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z851 65),(R Z4447 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1730,(R Z5619 u96 96),Z1730,Z1730⟩,⟨Z2489,Z6832,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z322 71),Z3707,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1018 84),(R Z4724 u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1897,(R Z5835 u120 120),Z1897,Z1897⟩,⟨Z2665,Z6977,Z2665,Z2665⟩⟩,⟨⟨(R Z489 u76 76),(R Z3976 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z4987 u96 96),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R Z2052 u36 36),Z6230,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2884,Z7118,Z2884,Z2884⟩⟩,⟨⟨Z683,(R Z4243 u120 120),Z683,Z683⟩,⟨(R u95 Z1386 95),Z5406,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6717,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7377,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3545,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z897,(R Z4543 u120 120),Z897,Z897⟩,⟨(R u100 Z1754 100),(R (R Z5640 u96 96) u120 120),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2544 121),Z6871,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3750,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1062,(R (R Z4796 u76 76) u120 120),Z1062,Z1062⟩,⟨Z1925,Z5974,Z1925,Z1925⟩,⟨(R u84 Z2707 84),Z7016,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4020 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u57 Z1242 57),Z5211,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2112 121),Z6350,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2949 121),Z7164,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z704,Z4280,Z704,Z704⟩,⟨(R u84 Z1435 84),(R (R Z5440 u96 96) u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2339,Z6741,Z2339,Z2339⟩,⟨Z3337,Z7510,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3355,Z7577,(R u1 Z6 1)⟩,⟨(R u7 Z716 7),Z4288,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5478 u120 120),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R Z2347 u125 125),Z6750,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3563,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z904 84),Z4558,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1763,(R (R Z5647 u96 96) u120 120),Z1763,Z1763⟩,⟨Z2556,Z6886,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z344 7),Z3757,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1074,(R (R Z4813 u76 76) u96 96),Z1074,Z1074⟩,⟨(R (R Z1948 u46 46) u54 54),Z5998,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7028,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z547,(R Z4030 u76 76),Z547,Z547⟩,⟨(R u121 Z1265 121),(R Z5240 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2123 121),Z6374,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2956 121),Z7189,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3413,Z7651,(R u65 Z27 65)⟩,⟨Z769,Z4352,Z769,Z769⟩,⟨(R Z1547 u96 96),(R (R Z5518 u96 96) u120 120),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2423,Z6772,Z2423,Z2423⟩⟩,⟨⟨Z288,Z3596,Z288,Z288⟩,⟨(R u84 Z947 84),Z4623,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u100 Z1845 100),Z5759,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2612,Z6906,Z2612,Z2612⟩⟩,⟨⟨Z410,Z3806,Z410,Z410⟩,⟨Z1109,(R Z4866 u76 76),Z1109,Z1109⟩,⟨Z1975,Z6082,Z1975,Z1975⟩,⟨(R Z2770 u125 125),Z7055,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z621,Z4083,Z621,Z621⟩,⟨Z1315,Z5308,Z1315,Z1315⟩,⟨(R u108 Z2173 108),Z6506,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u57 Z3034 57),Z7266,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3454,Z7754,(R u1 Z44 1)⟩,⟨(R (R Z809 u76 76) u96 96),(R Z4428 u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u65 Z1694 65),(R (R Z5605 u96 96) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2449,Z6807,Z2449,Z2449⟩⟩,⟨⟨(R u7 Z309 7),Z3670,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1007 84),(R Z4683 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5802,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2652,Z6939,Z2652,Z2652⟩⟩,⟨⟨Z461,Z3858,Z461,Z461⟩,⟨(R u7 Z1139 7),(R (R Z4901 u76 76) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),Z6174,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2849 u63 63),Z7084,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z657,Z4219,Z657,Z657⟩,⟨(R Z1364 u31 31),Z5376,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u108 Z2225 108),Z6650,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u126 Z3205 126),Z7326,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3506,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z864,(R (R Z4458 u96 96) u120 120),Z864,Z864⟩,⟨(R Z1738 u36 36),(R Z5625 u96 96),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R Z2504 u128 128),Z6846,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z3715,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1023,(R (R Z4748 u76 76) u120 120),Z1023,Z1023⟩,⟨Z1903,(R Z5854 u120 120),Z1903,Z1903⟩,⟨Z2677,Z6986,Z2677,Z2677⟩⟩,⟨⟨Z499,(R Z3990 u76 76),Z499,Z499⟩,⟨Z1191,Z5019,Z1191,Z1191⟩,⟨Z2058,Z6294,Z2058,Z2058⟩,⟨(R u64 Z2895 64),Z7132,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z689,Z4256,Z689,Z689⟩,⟨Z1398,(R Z5415 u120 120),Z1398,Z1398⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6724,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7418,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3373,Z7591,(R u1 Z14 1)⟩,⟨(R u71 Z736 71),Z4308,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u95 Z1476 95),(R Z5491 u120 120),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u126 Z2384 126),Z6754,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3569,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z908,Z4567,Z908,Z908⟩,⟨(R Z1787 u36 36),Z5723,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6890,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z364 71),Z3776,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1079,(R (R Z4831 u76 76) u96 96),Z1079,Z1079⟩,⟨Z1954,Z6018,Z1954,Z1954⟩,⟨Z2746,Z7040,Z2746,Z2746⟩⟩,⟨⟨Z552,(R (R Z4040 u76 76) u120 120),Z552,Z552⟩,⟨(R u121 Z1274 121),Z5258,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2131,Z6406,Z2131,Z2131⟩,⟨(R u121 Z2963 121),Z7196,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3425,Z7690,(R u65 Z31 65)⟩,⟨Z775,Z4364,Z775,Z775⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5557,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨Z2428,Z6783,Z2428,Z2428⟩⟩,⟨⟨Z292,Z3633,Z292,Z292⟩,⟨Z958,(R Z4640 u120 120),Z958,Z958⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5772,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2623,Z6915,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z422 65),Z3821,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1118,(R Z4874 u76 76),Z1118,Z1118⟩,⟨(R u7 Z1984 7),Z6110,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2807 126),Z7068,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z631,Z4095,Z631,Z631⟩,⟨Z1326,Z5325,Z1326,Z1326⟩,⟨Z2189,Z6538,Z2189,Z2189⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7281,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3469,Z7801,(R u65 Z64 65)⟩,⟨(R u1 Z817 1),(R Z4434 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),(R Z5610 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u64 Z2464 64),Z6815,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u7 Z315 7),Z3679,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1011 84),Z4703,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1871,Z5812,Z1871,Z1871⟩,⟨Z2658,Z6959,Z2658,Z2658⟩⟩,⟨⟨Z476,Z3863,Z476,Z476⟩,⟨(R u71 Z1158 71),(R Z4949 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),Z6190,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2863,Z7100,Z2863,Z2863⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4227,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u95 Z1373 95),Z5388,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2233,Z6686,Z2233,Z2233⟩,⟨(R u126 Z3209 126),Z7337,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3522,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z885 u20 20),(R Z4463 u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1743,(R Z5630 u96 96),Z1743,Z1743⟩,⟨(R u57 Z2516 57),Z6858,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z332 71),Z3722,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1046,(R Z4784 u76 76),Z1046,Z1046⟩,⟨Z1914,(R Z5866 u120 120),Z1914,Z1914⟩,⟨(R (R Z2691 u20 20) u36 36),Z6994,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z512,(R (R Z3999 u76 76) u96 96),Z512,Z512⟩,⟨(R Z1207 u20 20),Z5040,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2071,Z6310,Z2071,Z2071⟩,⟨(R u57 Z2939 57),Z7146,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z695,(R Z4264 u96 96),Z695,Z695⟩,⟨Z1406,(R Z5433 u96 96),Z1406,Z1406⟩,⟨(R (R Z2318 u46 46) u61 61),Z6731,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3321,Z7439,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3380,Z7596,(R u1 Z18 1)⟩,⟨(R u95 (R u71 Z745 71) 95),Z4328,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1490,(R Z5500 u120 120),Z1490,Z1490⟩,⟨(R u126 Z2391 126),Z6761,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z268,Z3575,Z268,Z268⟩,⟨Z935,Z4584,Z935,Z935⟩,⟨Z1791,Z5736,Z1791,Z1791⟩,⟨(R (R Z2586 u54 54) u58 58),Z6895,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z368 71),Z3783,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z4835 u76 76) u96 96) u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1960,Z6034,Z1960,Z1960⟩,⟨Z2755,Z7045,Z2755,Z2755⟩⟩,⟨⟨Z560,Z4058,Z560,Z560⟩,⟨(R u121 Z1280 121),Z5275,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6442,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7203,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3433,Z7721,Z35⟩,⟨Z782,Z4382,Z782,Z782⟩,⟨Z1623,Z5575,Z1623,Z1623⟩,⟨(R u127 Z2433 127),Z6791,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨Z296,Z3644,Z296,Z296⟩,⟨(R u84 Z999 84),Z4655,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5780 u120 120),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2640,Z6921,Z2640,Z2640⟩⟩,⟨⟨(R u65 Z430 65),Z3830,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1124,(R Z4887 u76 76),Z1124,Z1124⟩,⟨(R u7 Z1992 7),Z6126,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2821 u120 120),Z7072,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z646,Z4116,Z646,Z646⟩,⟨Z1338,(R Z5344 u96 96),Z1338,Z1338⟩,⟨(R Z2212 u44 44),Z6558,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z3059 121),Z7295,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3489,Z7825,(R u65 Z68 65)⟩,⟨(R u65 Z845 65),(R Z4440 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R Z5615 u96 96),Z1712,Z1712⟩,⟨Z2482,Z6823,Z2482,Z2482⟩⟩,⟨⟨(R u71 Z319 71),Z3692,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1015 84),Z4716,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1893,Z5826,Z1893,Z1893⟩,⟨Z2662,Z6972,Z2662,Z2662⟩⟩,⟨⟨Z486,Z3875,Z486,Z486⟩,⟨(R u71 Z1167 71),(R Z4966 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,Z6210,Z2030,Z2030⟩,⟨(R u127 Z2869 127),Z7111,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z680,Z4236,Z680,Z680⟩,⟨(R u95 Z1379 95),Z5401,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u108 Z2271 108),Z6714,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 (R u95 Z3256 95) 127),Z7342,(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3531,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z892 84),Z4520,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1751 100),(R Z5636 u96 96),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2538 121),Z6867,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3738,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1054,(R Z4792 u76 76),Z1054,Z1054⟩,⟨Z1922,Z5962,Z1922,Z1922⟩,⟨(R u100 Z2700 100),Z7000,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z518,(R Z4010 u76 76),Z518,Z518⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5054 u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u57 Z2086 57),Z6330,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2946 57),Z7155,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z701,Z4276,Z701,Z701⟩,⟨(R u84 Z1422 84),(R Z5437 u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2332,Z6737,Z2332,Z2332⟩,⟨Z3327,Z7491,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3386,Z7641,(R u65 Z22 65)⟩,⟨(R u95 (R u71 Z751 71) 95),Z4342,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u126 Z1536 126),(R Z5511 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2401,Z6765,Z2401,Z2401⟩⟩,⟨⟨Z272,Z3591,Z272,Z272⟩,⟨(R Z942 u20 20),Z4602,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u100 Z1799 100),(R Z5744 u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2607,Z6900,Z2607,Z2607⟩⟩,⟨⟨Z387,Z3800,Z387,Z387⟩,⟨Z1105,(R (R Z4856 u76 76) u120 120),Z1105,Z1105⟩,⟨Z1971,Z6054,Z1971,Z1971⟩,⟨Z2764,Z7050,Z2764,Z2764⟩⟩,⟨⟨(R Z572 u44 44),(R Z4071 u96 96),(R Z572 u44 44),(R Z572 u44 44)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5295 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u108 Z2164 108),Z6466,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z3021 57),Z7227,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3445,Z7747,(R u1 Z39 1)⟩,⟨(R (R Z805 u76 76) u96 96),Z4408,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u1 Z1666 1),(R Z5584 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2441 127),Z6800,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 Z304 7),Z3651,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1003 84),(R Z4664 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5793 u120 120),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2646,Z6931,Z2646,Z2646⟩⟩,⟨⟨Z452,Z3839,Z452,Z452⟩,⟨Z1128,(R (R Z4895 u76 76) u120 120),Z1128,Z1128⟩,⟨(R u7 Z1997 7),Z6150,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2838,Z7079,Z2838,Z2838⟩⟩,⟨⟨Z651,(R Z4204 u96 96),Z651,Z651⟩,⟨Z1349,(R Z5348 u96 96),Z1349,Z1349⟩,⟨(R u108 Z2220 108),Z6610,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R Z3095 u44 44) u58 58),Z7309,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩⟩,⟨⟨⟨Z87,Z3500,Z87,Z87⟩,⟨(R u65 Z853 65),(R Z4450 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1731,(R Z5620 u96 96),Z1731,Z1731⟩,⟨(R u108 Z2491 108),Z6833,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u71 Z324 71),Z3708,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1019 84),(R Z4735 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1898,(R Z5840 u120 120),Z1898,Z1898⟩,⟨Z2666,Z6979,Z2666,Z2666⟩⟩,⟨⟨(R Z490 u76 76),(R Z3983 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u71 Z1174 71),(R (R Z4988 u96 96) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2053 u36 36),Z6234,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2885,Z7123,Z2885,Z2885⟩⟩,⟨⟨Z684,(R Z4244 u120 120),Z684,Z684⟩,⟨Z1391,(R Z5409 u120 120),Z1391,Z1391⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6718,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7383,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3546,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z899,(R Z4544 u120 120),Z899,Z899⟩,⟨Z1755,(R Z5641 u96 96),Z1755,Z1755⟩,⟨(R u121 Z2547 121),Z6872,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3752,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1067,(R Z4797 u76 76),Z1067,Z1067⟩,⟨Z1928,Z5978,Z1928,Z1928⟩,⟨(R u100 (R u84 Z2708 84) 100),Z7020,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4022 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u57 Z1244 57),Z5220,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2115 121),Z6354,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2951 121),Z7165,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z705,Z4283,Z705,Z705⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5441 u96 96),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R Z2342 u125 125),Z6743,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3339,Z7512,Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42756 ok42756)
