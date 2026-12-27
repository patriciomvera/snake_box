import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s33899 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522869) (lf 8781541966586139164680) (lf 155653)) (node (lf 15369281699) (lf 116557561364552) (lf 7674737344151785357360) (lf 15369281699)) (node (lf 56630151012419) (lf 1116987273641672748) (lf 56630151012419) (lf 56630151012419)) (node (lf 125909316706469) (lf 8855401037858544992332) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1400971) (lf 3441009) (lf 8560181039900245147660) (lf 1400971)) (node (lf 1351104630041640972) (lf 1053959969877868630) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130306155323589) (lf 8855401024664405458996) (lf 130306155323589) (lf 130306155323589)) (node (lf 129207851638955) (lf 1080990361923141722) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10134659219) (lf 94567328858156) (lf 8560181045397803286550) (lf 10134659219)) (node (lf 12282388627) (lf 7896017197248293535772) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 1026920777310224438) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 134704133701664) (lf 811091) (lf 811091))) (node (node (lf 6862900449933387776138) (lf 1008906381149601846) (lf 1071971067906097184) (lf 6862900449933387776138)) (node (lf 106115691405471) (lf 1035913683048022044) (lf 106115691405471) (lf 106115691405471)) (node (lf 52232909840411) (lf 8412679173491640680512) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 8781280757807751200776) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3547567) (lf 5682272791614206427148) (lf 1335443)) (node (lf 10847144907794593103878) (lf 954875276826345483) (lf 8560226103384309628990) (lf 10847144907794593103878)) (node (lf 44535120453701) (lf 8486322028001467220020) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118798886) (lf 9150639015030982262860) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7527046280383705464964) (lf 3187075) (lf 7453232284685629177876) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 131950455947354) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 9150611980239078457396) (lf 6375989323) (lf 6375989323)) (node (lf 8855504637150434525356) (lf 9150666050922397696102) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10182981059645083369476) (lf 98965106786356) (lf 6272640667264605274138) (lf 10182981059645083369476)) (node (lf 4228309031) (lf 8633895967397272535068) (lf 4228309031) (lf 4228309031)) (node (lf 1761367) (lf 8855491097756464660534) (lf 1761367) (lf 1761367)) (node (lf 2007253) (lf 1103492970520854566) (lf 2007253) (lf 2007253))) (node (node (lf 86321998758028) (lf 1116992772475125814) (lf 7969903257133114802212) (lf 86321998758028)) (node (lf 4362592289) (lf 9150666010240467468316) (lf 4362592289) (lf 4362592289)) (node (lf 52232909938767) (lf 8486529200181396406336) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195157) (lf 6125012661583527231496) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074084997) (lf 3408215) (lf 738667307118886924) (lf 11074084997)) (node (lf 11879620745) (lf 1080976070084001868) (lf 8191291226307494019142) (lf 11879620745)) (node (lf 57730333810761) (lf 8855301945472603127860) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500755045) (lf 9150593983432754987092) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302667) (lf 954848891969896476) (lf 8191048005539336503318) (lf 1302667)) (node (lf 16040583343) (lf 1035953267681312868) (lf 16040583343) (lf 16040583343)) (node (lf 53331750412365) (lf 8855301946572114755638) (lf 53331750412365) (lf 53331750412365)) (node (lf 131407411994831) (lf 1103509461182251016) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 117110136283269) (lf 1026919677798285323) (lf 8560199061995336056858) (lf 117110136283269)) (node (lf 1107989974220062870) (lf 8633941003393546321948) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798002144061571270) (lf 9150548933142830039098) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 1103490773108179006) (lf 16577781975) (lf 16577781975))) (node (node (lf 14966579351) (lf 105557948629003) (lf 7969885243834116915238) (lf 14966579351)) (node (lf 14161584323) (lf 8264979109117012951084) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738332016672) (lf 116554273030216) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211553) (lf 7305649318299359805448) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1630343) (lf 3506533) (lf 6494019602851450667020) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 1035944469373550603) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 927853687049044106) (lf 8633995059783214399540) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175145189) (lf 8855446079352376918102) (lf 16175145189) (lf 16175145189))) (node (node (lf 3288473609) (lf 1116978478823964700) (lf 6494019608349008805910) (lf 3288473609)) (node (lf 132503030833297) (lf 1080992562758418538) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080987069898670284) (lf 9150503894947532996662) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192107241) (lf 1103489670912180246) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10067542152) (lf 864791193073483830) (lf 891820483057057824) (lf 10067542152)) (node (lf 11584834533905444192282) (lf 8855355975473992138780) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526963769417) (lf 7822338327135587500096) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577716415) (lf 1103500669920936016) (lf 16577716415) (lf 16577716415))) (node (node (lf 6644129827) (lf 1026926277217255488) (lf 8560172049193664806954) (lf 6644129827)) (node (lf 55531042086981) (lf 8412634126500250615852) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772475619) (lf 1080987063388209224) (lf 15772475619) (lf 15772475619)) (node (lf 3244331) (lf 7305703361494888349704) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 8560199052099731406856) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 123154631229512) (lf 8191264192615101841456) (lf 12148121765)) (node (lf 98531217785703672605851654) (lf 8486529189186280128556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229124) (lf 1035940071327088716) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 42334217805837) (lf 3359091) (lf 8560199054298754662412) (lf 42334217805837)) (node (lf 130304007577771) (lf 1117010364392734806) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062963875027697860) (lf 1035926877187555380) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1062978719843958954) (lf 8486529217773582450784) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10403111059) (lf 1053936877918584843) (lf 8560199059796312801302) (lf 10403111059)) (node (lf 1482805) (lf 8486313007608072929308) (lf 1482805) (lf 1482805)) (node (lf 5973385237) (lf 1116992771199811638) (lf 5973385237) (lf 5973385237)) (node (lf 2007267) (lf 1103473179177041956) (lf 2007267) (lf 2007267))) (node (node (lf 837756402512576650) (lf 1026920777309929483) (lf 7674593222366639472676) (lf 837756402512576650)) (node (lf 12953575607) (lf 8412724189696705167388) (lf 12953575607) (lf 12953575607)) (node (lf 745549) (lf 9150548936441364922432) (lf 745549) (lf 745549)) (node (lf 3326217) (lf 6051207670890045292552) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3342663) (lf 7305586270103599759372) (lf 1089541)) (node (lf 15503515811) (lf 112156226453515) (lf 7674755369545411149892) (lf 15503515811)) (node (lf 48933703852103) (lf 8264979113515059462196) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805324288199) (lf 8855401042256591503444) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 253969) (lf 98965106622475) (lf 7453367392674450538516) (lf 253969)) (node (lf 4228243499) (lf 136347495645195) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 8855491096656953032756) (lf 7449862223) (lf 7449862223)) (node (lf 110620845065368920025317422) (lf 1103464381204840456) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 99516339626131) (lf 918833289358835764) (lf 7453250302382673575962) (lf 99516339626131)) (node (lf 7986405399) (lf 837755298638151708) (lf 7986405399) (lf 7986405399)) (node (lf 47834326425623) (lf 8265006138411358617658) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147479) (lf 1103489672254357546) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214846487) (lf 102263910105146) (lf 7453250308979743342630) (lf 2214846487)) (node (lf 12953567408) (lf 810742496966901804) (lf 12953567408) (lf 12953567408)) (node (lf 15101321431) (lf 8855473088855513284672) (lf 15101321431) (lf 15101321431)) (node (lf 3162391) (lf 8559982879317617229832) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221601413) (lf 3277145) (lf 909804095509102604) (lf 13221601413)) (node (lf 96768164659336) (lf 1117004867103031372) (lf 7969930299621600002122) (lf 96768164659336)) (node (lf 99135754527527676485877828) (lf 963869282075738164) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500755017) (lf 9150611997831264501844) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433735) (lf 85770967400476) (lf 909809593067241494) (lf 1433735)) (node (lf 11216124826914795126800) (lf 1080989263955099748) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53331750395977) (lf 100061598515254) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911055) (lf 1103489670241091596) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256777031044682629126) (lf 1035926879670681652) (lf 891802890870751264) (lf 10256777031044682629126)) (node (lf 8120705079) (lf 954848888547246108) (lf 8120705079) (lf 8120705079)) (node (lf 9076798002144061472918) (lf 9150611983537613340730) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121032793) (lf 1103496271069052996) (lf 8121032793) (lf 8121032793))) (node (node (lf 53330676293661) (lf 954868683179196480) (lf 7969903258232626429990) (lf 53330676293661)) (node (lf 15235342531) (lf 864785692495446060) (lf 15235342531) (lf 15235342531)) (node (lf 15101313232) (lf 1053958868151468104) (lf 15101313232) (lf 15101313232)) (node (lf 3195173) (lf 6272640657369000624136) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205138888510980100) (lf 3424615) (lf 7674611223571009454092) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 1080980468130512980) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1053955576127045770) (lf 954862083089530932) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1925227) (lf 9150621006130030886998) (lf 1925227) (lf 1925227))) (node (node (lf 5436219409) (lf 819749693805658123) (lf 7305766419586253045782) (lf 5436219409)) (node (lf 132504104607889) (lf 6715389547731715719196) (lf 132504104607889) (lf 132504104607889)) (node (lf 1080987069898670224) (lf 8412670160794827784246) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192074417) (lf 1103509462121775126) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14496727176) (lf 918834388602028086) (lf 909835981346619424) (lf 14496727176)) (node (lf 104466155454634) (lf 8265096193911231774748) (lf 104466155454634) (lf 104466155454634)) (node (lf 136903762043093) (lf 8633995066380284166208) (lf 136903762043093) (lf 136903762043093)) (node (lf 16510599358) (lf 1103509466550960216) (lf 16510599358) (lf 16510599358))) (node (node (lf 15235063971) (lf 1035933476740448320) (lf 7969903260431649685546) (lf 15235063971)) (node (lf 125908377247941) (lf 9150503889449974857772) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772442787) (lf 1117018059967332424) (lf 15772442787) (lf 15772442787)) (node (lf 3391789) (lf 7305793433487435923464) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 8560226073697495678984) (lf 1335429)) (node (lf 15369412773) (lf 126450682888203) (lf 7453367415764194721854) (lf 15369412773)) (node (lf 127007486173379) (lf 7084369478396991160372) (lf 127007486173379) (lf 127007486173379)) (node (lf 9003074085041038983332) (lf 8412724216084984234060) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95118293082253) (lf 3506547) (lf 7453160227091591118868) (lf 95118293082253)) (node (lf 130304007577741) (lf 125353386082394) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062962225558880396) (lf 8412724202890844700724) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906726093) (lf 9150621011627589025888) (lf 15906726093) (lf 15906726093))) (node (node (lf 14161240211) (lf 819754091852234759) (lf 8560262110191096102934) (lf 14161240211)) (node (lf 1387137825643986964) (lf 7084369465202851627036) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311307530437) (lf 8855446061760190873654) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023635) (lf 1103490771363348516) (lf 2023635) (lf 2023635))) (node (node (lf 2214830107) (lf 1053942377423388726) (lf 7453277329477995986980) (lf 2214830107)) (node (lf 12819325111) (lf 9150593952646429409308) (lf 12819325111) (lf 12819325111)) (node (lf 794653) (lf 1053947873035239488) (lf 794653) (lf 794653)) (node (lf 3260685) (lf 7231799291609604079624) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630585349) (lf 3375437) (lf 6051225687487578062860) (lf 4630585349)) (node (lf 127005875298467) (lf 1026932871938015243) (lf 8191291225207982391364) (lf 127005875298467)) (node (lf 48933166964745) (lf 7527136372163099492404) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266394310) (lf 1035944469373599828) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 647199) (lf 819740903148535836) (lf 8191264177221939052564) (lf 647199)) (node (lf 11879702699) (lf 1035951068658057312) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 7527136373262611120182) (lf 16040730831) (lf 16040730831)) (node (lf 16175194347) (lf 1103475376321282056) (lf 16175194347) (lf 16175194347))) (node (node (lf 12147990677) (lf 963869285364187188) (lf 7453340374375221149722) (lf 12147990677)) (node (lf 105015642841239) (lf 864776895194464284) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511405016791359471638) (lf 9150503897146556252218) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986667575) (lf 1103509463463952426) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228112411) (lf 102263910252602) (lf 7453340380972290916390) (lf 4228112411)) (node (lf 1581232) (lf 9150395803058917769260) (lf 1581232) (lf 1581232)) (node (lf 14967038159) (lf 9150666030031676768320) (lf 14967038159) (lf 14967038159)) (node (lf 3293463) (lf 882780298318970888) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 6272631652368769122316) (lf 7231862348606289805445)) (node (lf 127555161325704) (lf 116554273030155) (lf 8191327257303536304202) (lf 127555161325704)) (node (lf 58829174317131) (lf 1035926877187407924) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528037642313) (lf 8855491114249139077204) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1695919) (lf 1008892084880637963) (lf 7453223278585886048278) (lf 1695919)) (node (lf 132503030849709) (lf 1117018061242564708) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901283135817486237712) (lf 1053942375476953142) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856913489) (lf 1103509461450686476) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14429708439) (lf 1053941278180196404) (lf 891803990382395424) (lf 14429708439)) (node (lf 171531867521076) (lf 1035913683047874588) (lf 171531867521076) (lf 171531867521076)) (node (lf 48934106603593) (lf 954868679756546112) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905708437736) (lf 1103512763743715396) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 87046201075363972919820304) (lf 963875879145439243) (lf 8560226090190170095654) (lf 87046201075363972919820304)) (node (lf 1613893) (lf 9150449846254446313516) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 1008923970718318664) (lf 6913040483) (lf 6913040483)) (node (lf 3162407) (lf 7453232278088559411208) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1187977) (lf 3441003) (lf 7969786150348663422988) (lf 1187977)) (node (lf 8633913991695749628042) (lf 117656804606038) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 42336231399437) (lf 8634031088580233429044) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630363545428901930) (lf 1026943867054456922) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 11879456905) (lf 864785695783780396) (lf 8781505945485701529622) (lf 11879456905)) (node (lf 3959857203) (lf 8486276978811053899804) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 9150539923744552026166) (lf 6107603027) (lf 6107603027)) (node (lf 132506789224625) (lf 134701180551200) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 50031738724379) (lf 954863182198259723) (lf 1071965570347876384) (lf 50031738724379)) (node (lf 1564735) (lf 8855392004271011168284) (lf 1564735) (lf 1564735)) (node (lf 16711885015) (lf 8265096213702441074752) (lf 16711885015) (lf 16711885015)) (node (lf 3187075) (lf 5682227753418909384712) (lf 3187075) (lf 3187075))) (node (node (lf 8338730055520019054755) (lf 1080969473014235200) (lf 8560226092389193351210) (lf 8338730055520019054755)) (node (lf 1026937276964839618) (lf 8412670155297269645356) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 57731139018789) (lf 954875277229064268) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178801) (lf 8191237149027105013768) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597575) (lf 3277119) (lf 8781695088973470040072) (lf 1597575)) (node (lf 125906229436549) (lf 131950724382792) (lf 7969903271426765963326) (lf 125906229436549)) (node (lf 1035941177349128326) (lf 7896026217641687826484) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731273252903) (lf 8855464088253328293964) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112710479093893) (lf 3424633) (lf 765693303332274196) (lf 112710479093893)) (node (lf 1062946280693907596) (lf 126450683035659) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436465223) (lf 9150593965840568942644) (lf 5436465223) (lf 5436465223)) (node (lf 16175177901) (lf 9150621013826612281444) (lf 16175177901) (lf 16175177901))) (node (node (lf 46732801187861) (lf 837768496066019380) (lf 909811792090497050) (lf 46732801187861)) (node (lf 1098977826827436180) (lf 7896026204447548293148) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1098997070630109380) (lf 9150611981338590085174) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1728691) (lf 1103509463061299236) (lf 1728691) (lf 1728691))) (node (node (lf 86322065875085) (lf 1080963973643681803) (lf 7453367401470543560740) (lf 86322065875085)) (node (lf 12819292319) (lf 8855473069064303984668) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 8486511185782886891584) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 8559964864919107715080) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 7453178237092054122508) (lf 4630683653)) (node (lf 15637733541) (lf 1053954472051294284) (lf 8781695121958818873412) (lf 15637733541)) (node (lf 44535120437257) (lf 8265006135112823734324) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 8412724220483030745172) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187975) (lf 864776899690758172) (lf 6125012669280108625942) (lf 1187975)) (node (lf 11745452199) (lf 1080987063388209163) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 8265006136212335362102) (lf 14966972615) (lf 14966972615)) (node (lf 132507192058031) (lf 1103490769484300296) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14295670933) (lf 98965375369268) (lf 8560181047596826542106) (lf 14295670933)) (node (lf 855784546461073558) (lf 864776896402423836) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 119311441649815) (lf 8412670162993851039802) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130743) (lf 1103496269726875696) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671579287) (lf 1116994971229945914) (lf 7674728331454972461094) (lf 10671579287)) (node (lf 5033746499) (lf 8264961094718503436332) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018385) (lf 1035940071326974024) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244315) (lf 1044909887320227848) (lf 3244315) (lf 3244315)))) (node (node (node (lf 581639) (lf 3375461) (lf 8560027917512914272268) (lf 581639)) (node (lf 58827831877675) (lf 1026937272333533268) (lf 8781695128555888640080) (lf 58827831877675)) (node (lf 113813212455107) (lf 7822338320538517733428) (lf 113813212455107) (lf 113813212455107)) (node (lf 136905372803303) (lf 1035945568885227606) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2214731789) (lf 1035913683047514123) (lf 7453232285785140805654) (lf 2214731789)) (node (lf 12953460909) (lf 1080990363735162982) (lf 12953460909) (lf 12953460909)) (node (lf 132506252353741) (lf 7896125297933001785398) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792662138960) (lf 134700240994326) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10134659209) (lf 1116991671687872523) (lf 909820588183601184) (lf 10134659209)) (node (lf 1414164371814629418) (lf 918820091930968092) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426882121) (lf 1026926274868215872) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007277) (lf 1103512763877933126) (lf 2007277) (lf 2007277))) (node (node (lf 2617548835) (lf 105562445135936) (lf 7969786166841337839658) (lf 2617548835)) (node (lf 46734412161093) (lf 7822338316140471222316) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504023779) (lf 126450683035720) (lf 15504023779) (lf 15504023779)) (node (lf 3309863) (lf 7305676339897124077576) (lf 3309863) (lf 3309863)))) (node (node (node (lf 352267) (lf 3309935) (lf 7674728317161321299980) (lf 352267)) (node (lf 24741897609229) (lf 1008923973604081750) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 8265105214304626065460) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407546245291) (lf 1117015860944044122) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1204243) (lf 954857688062918700) (lf 7453376400973216923670) (lf 1204243)) (node (lf 12148170915) (lf 7084360458003596869660) (lf 12148170915) (lf 12148170915)) (node (lf 14430150867) (lf 8634040096878999814198) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367650955440) (lf 134702925594656) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 85232590957989897477251082) (lf 963870385144250422) (lf 1044946171204288544) (lf 85232590957989897477251082)) (node (lf 11732417495893935505438) (lf 8855401011470265925660) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 16711950553) (lf 8855392024062220468288) (lf 16711950553) (lf 16711950553)) (node (lf 3260675) (lf 7305541231908302716936) (lf 3260675) (lf 3260675))) (node (node (lf 10773348927598900822020) (lf 112155286896651) (lf 7305793455477668479024) (lf 10773348927598900822020)) (node (lf 1026937276964839556) (lf 8412679162496524402732) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1603338648727093284) (lf 8634031101774372962380) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3309873) (lf 7674737322161552801800) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 286725) (lf 3178809) (lf 7674755336560062316552) (lf 286725)) (node (lf 99517413499043) (lf 6040387595) (lf 8560181059691454447664) (lf 99517413499043)) (node (lf 56630687883331) (lf 8486511174787770613804) (lf 56630687883331) (lf 56630687883331)) (node (lf 130307766132933) (lf 9150548943038434689100) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1663115) (lf 3457393) (lf 7674755338759085572108) (lf 1663115)) (node (lf 1351106279510409228) (lf 1080981567373705302) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912724033677) (lf 9150548929844295155764) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071986469458690250) (lf 1117019159478976602) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10403094675) (lf 1008900880973791243) (lf 7674755344256643710998) (lf 10403094675)) (node (lf 12550824099) (lf 810733700873879580) (lf 12550824099) (lf 12550824099)) (node (lf 963886882651390098) (lf 1035927976699183158) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 811059) (lf 134704670638112) (lf 811059) (lf 811059))) (node (node (lf 711654513434574986) (lf 1008906378532012043) (lf 1044953867785797664) (lf 711654513434574986)) (node (lf 12953575611) (lf 1053928081825939484) (lf 12953575611) (lf 12953575611)) (node (lf 12765570287405265141786) (lf 8486466149786613104704) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227913) (lf 7453151213295266594824) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3457347) (lf 675616912067182604) (lf 1597587)) (node (lf 10847144912192639614982) (lf 954875280517398604) (lf 7674737355146901635140) (lf 10847144912192639614982)) (node (lf 48933166964805) (lf 8633895980591412068404) (lf 48933166964805) (lf 48933166964805)) (node (lf 108203214755541699262988326) (lf 963886874530332756) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7527046286980976582794) (lf 3219847) (lf 7453250299084138692628) (lf 7527046286980976582794)) (node (lf 4228259887) (lf 131948912263179) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 8634112153373526245428) (lf 7449731147) (lf 7449731147)) (node (lf 1957999) (lf 9150666053121420951658) (lf 1957999) (lf 1957999))) (node (node (lf 10537312403) (lf 98960878764043) (lf 7453232287984164061210) (lf 10537312403)) (node (lf 4228309015) (lf 8855256896282189807644) (lf 4228309015) (lf 4228309015)) (node (lf 48934106587159) (lf 9150639002936354357302) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007221) (lf 1103496269055787046) (lf 2007221) (lf 2007221))) (node (node (lf 10537304204) (lf 864793392096739386) (lf 8560199067492894195748) (lf 10537304204)) (node (lf 35738356162593) (lf 810742495758942252) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913153249393756520526) (lf 8855464081656258527296) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3227925) (lf 6272586614173472079880) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 747674506507845644) (lf 13221568645)) (node (lf 15637815461) (lf 1117004865827602439) (lf 8560226107782356140102) (lf 15637815461)) (node (lf 48933703852041) (lf 9150449850652492824628) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731273498697) (lf 8486529211176512684116) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433739) (lf 954848888546885643) (lf 738672804677025814) (lf 1433739)) (node (lf 1450033) (lf 1035953265466703883) (lf 1450033) (lf 1450033)) (node (lf 62127843434573) (lf 918834384642572342) (lf 62127843434573) (lf 62127843434573)) (node (lf 131407411994799) (lf 1103512759717183496) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7822230220957683957892) (lf 1026919680415924276) (lf 8781559990880253329434) (lf 7822230220957683957892)) (node (lf 9076653868811560468630) (lf 8855301932278463594524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 1008908577555562554) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781943) (lf 1103492972131467326) (lf 16577781943) (lf 16577781943))) (node (node (lf 14966841503) (lf 105562444988480) (lf 8191246172719034187814) (lf 14966841503)) (node (lf 15235326147) (lf 864785691287486508) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179345) (lf 1008922871206674504) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244321) (lf 7453223270889304653832) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1122313) (lf 3539301) (lf 7231889365801174908940) (lf 1122313)) (node (lf 129204361732267) (lf 1053958868151468043) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634004080183119200394) (lf 8855355988668131672116) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712016101) (lf 9150593984532266614870) (lf 16712016101) (lf 16712016101))) (node (node (lf 5435957257) (lf 810742494416699403) (lf 7453250300183650320406) (lf 5435957257)) (node (lf 12953460881) (lf 1117021358502264843) (lf 12953460881) (lf 12953460881)) (node (lf 1008921229322190992) (lf 7896161326730020814902) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132507192107217) (lf 1103490770423824406) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14496743572) (lf 864791188308672523) (lf 909834881834975264) (lf 14496743572)) (node (lf 105015911276715) (lf 9150503880653881835548) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691900403601495457864) (lf 918839883140268096) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16040845503) (lf 1103509466014089296) (lf 16040845503) (lf 16040845503))) (node (node (lf 11208532131) (lf 1026926274868150283) (lf 7453376411968333201450) (lf 11208532131)) (node (lf 117111747289283) (lf 8486421102795223040044) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 1117015860944044104) (lf 15504007363) (lf 15504007363)) (node (lf 3260715) (lf 7453277314084833198088) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 8781559980984648679432) (lf 1106053)) (node (lf 11611185285) (lf 125353386082376) (lf 8560199074089963962416) (lf 11611185285)) (node (lf 98531217821732469624815622) (lf 9150611975841031946284) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041039229092) (lf 1053954470105006156) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 80999653353768227677749252) (lf 3391859) (lf 8781559983183671934988) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 1117010364661170262) (lf 95119232770189) (lf 95119232770189)) (node (lf 936861435992506508) (lf 1053941275965472820) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1071985919098699946) (lf 8855464099248444571744) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12013723795) (lf 1080958477897957420) (lf 8781559988681230073878) (lf 12013723795)) (node (lf 3557187621) (lf 8633886960198017777692) (lf 3557187621) (lf 3557187621)) (node (lf 48933972254741) (lf 8412724203990356328502) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007251) (lf 1103478676735262756) (lf 2007251) (lf 2007251))) (node (node (lf 1286173) (lf 1026920779927552054) (lf 7453250307880231714852) (lf 1286173)) (node (lf 12953575599) (lf 8486511165991677591580) (lf 12953575599) (lf 12953575599)) (node (lf 745501) (lf 1008911876090445888) (lf 745501) (lf 745501)) (node (lf 3178765) (lf 6124994647185017716744) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3457353) (lf 7453160222693544607756) (lf 872488965)) (node (lf 12282355879) (lf 112159514902604) (lf 7969903274725300846660) (lf 12282355879)) (node (lf 57729796874311) (lf 8486340042399976734772) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143526599) (lf 9150548947436481200212) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385041) (lf 774704907143184412) (lf 7453376399873705295892) (lf 385041)) (node (lf 7449468971) (lf 136348770959450) (lf 7449468971) (lf 7449468971)) (node (lf 14027448523) (lf 9150639001836842729524) (lf 14027448523) (lf 14027448523)) (node (lf 13503521126143666798638) (lf 134699301470216) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 117108525670547) (lf 954862086109429812) (lf 7674611231267590848538) (lf 117108525670547)) (node (lf 30239992635415) (lf 8264979100320919928860) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641372183) (lf 8486367067296275890234) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147447) (lf 1103490771766001706) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228128799) (lf 918836583665713163) (lf 7453277330577507614758) (lf 4228128799)) (node (lf 12953567408) (lf 8264952087519248678956) (lf 12953567408) (lf 12953567408)) (node (lf 123710025162911) (lf 9150620994035402981440) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211543) (lf 738665108095631368) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074183301) (lf 3359067) (lf 936825693675978764) (lf 11074183301)) (node (lf 127555161342116) (lf 963886877550231636) (lf 8191291228506517274698) (lf 127555161342116)) (node (lf 99135754527527676485877768) (lf 98962086887476) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642341) (lf 8634112170965712289876) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695879) (lf 85767946993675) (lf 936831191234117654) (lf 1695879)) (node (lf 11216124835161333678096) (lf 1080989262411497483) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62127843418185) (lf 1008906378532159542) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040911023) (lf 1103490769752735756) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777044239291965446) (lf 1053941275965161479) (lf 909817289648668704) (lf 10256777044239291965446)) (node (lf 8120705077) (lf 85767947354140) (lf 8120705077) (lf 8120705077)) (node (lf 9076798001593970114710) (lf 9150620990736868098106) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693419988264484952) (lf 1103500669115629636) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10625612834976808796176) (lf 954868679756480523) (lf 8191264187117543702566) (lf 10625612834976808796176)) (node (lf 14161633475) (lf 8265006130714777223212) (lf 14161633475) (lf 14161633475)) (node (lf 123709958062288) (lf 1080980466318344264) (lf 123709958062288) (lf 123709958062288)) (node (lf 3227941) (lf 7010510420318724866056) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1188989884648439812) (lf 3457383) (lf 7969759128750899150860) (lf 1188989884648439812)) (node (lf 8633859947400709554314) (lf 1117009264881107028) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 8265096207105371308084) (lf 1679437) (lf 1679437)) (node (lf 61030076604459) (lf 8855491115348650704982) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9731940489) (lf 819749699509993516) (lf 7453340372176197894166) (lf 9731940489)) (node (lf 8855301943827497320592) (lf 7822194192156302082076) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1080987069898653840) (lf 8486457137089800208438) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507191877809) (lf 134700509429786) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269787) (lf 918834384642424843) (lf 936857579513495584) (lf 1269787)) (node (lf 104466155454618) (lf 8412670146501176623132) (lf 104466155454618) (lf 104466155454618)) (node (lf 14564384981) (lf 9150503900445091135552) (lf 14564384981) (lf 14564384981)) (node (lf 15973728446) (lf 1103509466953613406) (lf 15973728446) (lf 15973728446))) (node (node (lf 11476983971) (lf 1053947874981527616) (lf 8191264189316566958122) (lf 11476983971)) (node (lf 117111747289221) (lf 7896161321232462676012) (lf 117111747289221) (lf 117111747289221)) (node (lf 8634112179769926238370) (lf 1080990361923141704) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3440941) (lf 7453367386077380771848) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1597573) (lf 3162431) (lf 8781587002582412951560) (lf 1597573)) (node (lf 15369281669) (lf 126453166161992) (lf 7453376422963449479230) (lf 15369281669)) (node (lf 127008023044291) (lf 819754093060210740) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 8855446073854818779212) (lf 1892455) (lf 1892455))) (node (node (lf 112710479126669) (lf 3252619) (lf 6272586620770541846548) (lf 112710479126669)) (node (lf 130303739076749) (lf 125351037190155) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027648652) (lf 8486511179185817124916) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 15906726061) (lf 9150639026026098540640) (lf 15906726061) (lf 15906726061))) (node (node (lf 7748434236364146507923) (lf 819754097288069172) (lf 8781650060673777647638) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 819740898920677404) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530389) (lf 9150593966940080570422) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023603) (lf 1103496268921569316) (lf 2023603) (lf 2023603))) (node (node (lf 15944730714125) (lf 1053942375476805643) (lf 7969786163542802956324) (lf 15944730714125)) (node (lf 12819325103) (lf 8486529180390187106332) (lf 12819325103) (lf 12819325103)) (node (lf 696397) (lf 1080969471202115648) (lf 696397) (lf 696397)) (node (lf 3293453) (lf 7305586267904576503816) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409392645) (lf 3178833) (lf 6125012663782550487052) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 1035940073541779532) (lf 8560226106682844512324) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 7822284277342989189172) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266394278) (lf 1053958868151517268) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 647215) (lf 819740903416971292) (lf 8560199058696801173524) (lf 647215)) (node (lf 11879702695) (lf 1035951066443415563) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 7822284278442500816950) (lf 13893198023) (lf 13893198023)) (node (lf 132507192090831) (lf 1103478674856214536) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14295474325) (lf 963869285632622644) (lf 7453367395972985421850) (lf 14295474325)) (node (lf 100617327796375) (lf 7527136358968959959068) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881991) (lf 7896161328929044070458) (lf 122610110881991) (lf 122610110881991)) (node (lf 2040055) (lf 1103486374122078256) (lf 2040055) (lf 2040055))) (node (node (lf 6375596059) (lf 1026922976333217803) (lf 8560145025396877279270) (lf 6375596059)) (node (lf 1597507) (lf 819749695013699628) (lf 1597507) (lf 1597507)) (node (lf 14967038111) (lf 954875276826345544) (lf 14967038111) (lf 14967038111)) (node (lf 3326231) (lf 891787497707929608) (lf 3326231) (lf 3326231)))) (node (node (node (lf 73735) (lf 3342687) (lf 7231862344203410636812) (lf 73735)) (node (lf 1400875) (lf 116557561413716) (lf 8560289160376162697290) (lf 1400875)) (node (lf 58829979623499) (lf 1053941275965325364) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789404901) (lf 9150639019429028773972) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7600842271574581133446) (lf 1008892087766876188) (lf 7674584207470803320854) (lf 7600842271574581133446)) (node (lf 12953460911) (lf 1053968763756265483) (lf 12953460911) (lf 12953460911)) (node (lf 101553901350691461298487312) (lf 1080963973643829302) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856913457) (lf 1103489670777962516) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14429905047) (lf 1080962874132037643) (lf 909818389160312864) (lf 14429905047)) (node (lf 1531963) (lf 1080949679992668188) (lf 1531963) (lf 1531963)) (node (lf 66526426882133) (lf 963875879145504832) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905708437720) (lf 1103496271203270726) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10625756967207516225552) (lf 963875882702389312) (lf 8560262118987189125158) (lf 10625756967207516225552)) (node (lf 55530236715075) (lf 918828887084433452) (lf 55530236715075) (lf 55530236715075)) (node (lf 7181475939) (lf 1117010363385823304) (lf 7181475939) (lf 7181475939)) (node (lf 3211559) (lf 7674593206973476683784) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1138699) (lf 3457387) (lf 8560081960708442816524) (lf 1138699)) (node (lf 1417261) (lf 117653784674315) (lf 1417261) (lf 1417261)) (node (lf 5436448837) (lf 8855392017465150701620) (lf 5436448837) (lf 5436448837)) (node (lf 1630361895557480490) (lf 1035951066443415642) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14026940553) (lf 94567060275244) (lf 7305793441184017317910) (lf 14026940553)) (node (lf 3959873587) (lf 8855211860285916020764) (lf 3959873587) (lf 3959873587)) (node (lf 5704933443) (lf 963870381855916086) (lf 5704933443) (lf 5704933443)) (node (lf 1085498367919587536) (lf 134701314785312) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 32437673615379) (lf 954863185889493046) (lf 936859778536783904) (lf 32437673615379)) (node (lf 35738356244535) (lf 9150539909450900865052) (lf 35738356244535) (lf 35738356244535)) (node (lf 136904298930389) (lf 8412670166292385923136) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195139) (lf 630578716770140168) (lf 3195139) (lf 3195139))) (node (node (lf 1351717) (lf 1116998269764829248) (lf 8560262121186212380714) (lf 1351717)) (node (lf 954875284410613892) (lf 8486457131592242069548) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1603338648727339076) (lf 8265096220299510841420) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3211569) (lf 8560172030501967134728) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204363) (lf 3309887) (lf 6272559594774731063308) (lf 1204363)) (node (lf 8412526040113556504708) (lf 136348502523976) (lf 8191264200311683235902) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 819754094268170292) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 56631493189671) (lf 9150611993433217990732) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 112711552966797) (lf 3449251) (lf 909808493555613716) (lf 112711552966797)) (node (lf 1062944631225090188) (lf 126453166162010) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6376005711) (lf 8486529193584326639668) (lf 6376005711) (lf 6376005711)) (node (lf 15906676941) (lf 9150639028225121796196) (lf 15906676941) (lf 15906676941))) (node (node (lf 46732801122309) (lf 864790093561856052) (lf 972862187813208090) (lf 46732801122309)) (node (lf 134152566636692) (lf 819740900128636956) (lf 134152566636692) (lf 134152566636692)) (node (lf 1098997070630109332) (lf 8634112154473037873206) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1108019663920054450) (lf 1103486373450989606) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 86321998758028) (lf 1080963975456096310) (lf 7453376408669798318116) (lf 86321998758028)) (node (lf 7084410014100092207262) (lf 9150620974244193681436) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332690034775) (lf 8634085138372831739968) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260687) (lf 8781325793804024987656) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 7969687071156861091852) (lf 4630814725)) (node (lf 11879637129) (lf 1053954470104891403) (lf 7674755370644922777670) (lf 11879637129)) (node (lf 57730333745221) (lf 8412580087702768582708) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870067985174806694) (lf 8486511196778003169364) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302673) (lf 85770967253020) (lf 6272586621870053474326) (lf 1302673)) (node (lf 12819226795) (lf 1117015861950873696) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 8412580088802280210486) (lf 16040714439) (lf 16040714439)) (node (lf 16175194319) (lf 1103492968507588616) (lf 16175194319) (lf 16175194319))) (node (node (lf 99516339626117) (lf 1008905281637974068) (lf 7674755346455666966554) (lf 99516339626117)) (node (lf 1107989974220161190) (lf 8265006121918684200988) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122609976631495) (lf 9150539925943575281722) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023655) (lf 1103500667773452336) (lf 2023655) (lf 2023655))) (node (node (lf 12819095707) (lf 1116994970222805003) (lf 8560172046994641551398) (lf 12819095707)) (node (lf 97322144410151951708749891) (lf 8412535047308448284716) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 53332690018337) (lf 1080976068271767624) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277083) (lf 1071931485487104008) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122439) (lf 3391845) (lf 6272640659568023879692) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 1026937269984591883) (lf 8560289168072744091736) (lf 90068884478223274941366282)) (node (lf 129206509478091) (lf 918833286070501428) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175145191) (lf 1080981565830021206) (lf 16175145191) (lf 16175145191))) (node (node (lf 3288473613) (lf 1080949681804935196) (lf 7674593214670058078230) (lf 3288473613)) (node (lf 11879686289) (lf 1117019160485757030) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556881) (lf 918834385582129206) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657386792662138928) (lf 1103472078725873686) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 14563860629) (lf 1116991672963498036) (lf 909823886718533664) (lf 14563860629)) (node (lf 1414164371814629402) (lf 8265060165114212745244) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332287332425) (lf 1035933474257174592) (lf 53332287332425) (lf 53332287332425)) (node (lf 1999084) (lf 1103496271471706186) (lf 1999084) (lf 1999084))) (node (node (lf 2885984291) (lf 1008911878707740736) (lf 8560081977201117233194) (lf 2885984291)) (node (lf 55530505183301) (lf 7896125292435443646508) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772459235) (lf 136347495645256) (lf 15772459235) (lf 15772459235)) (node (lf 3326247) (lf 7453250292487068925960) (lf 3326247) (lf 3326247)))) (node (node (node (lf 614411) (lf 3342703) (lf 8560172032700990390284) (lf 614411)) (node (lf 26941055082509) (lf 1026938371845161046) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323595) (lf 8412679166894570913844) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407411962059) (lf 1080989262411497562) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1543675923) (lf 954857684640038923) (lf 7674737329858134196246) (lf 1543675923)) (node (lf 12148170899) (lf 810733699665920028) (lf 12148170899) (lf 12148170899)) (node (lf 14295916739) (lf 8855401025763917086774) (lf 14295916739) (lf 14295916739)) (node (lf 1085497268139327664) (lf 134703328296992) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 85232590957989897410068490) (lf 100064618561590) (lf 1071967769371164704) (lf 85232590957989897410068490)) (node (lf 11732417495893667069982) (lf 9150548916650155622428) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1117015867454570708) (lf 9150539929242110165056) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3318163) (lf 7453115184498247565320) (lf 3318163) (lf 3318163))) (node (node (lf 10773348927599370608644) (lf 112159514787912) (lf 7453367408067613327408) (lf 10773348927599370608644)) (node (lf 1630279) (lf 8855401020266358947884) (lf 1630279) (lf 1630279)) (node (lf 130307766132963) (lf 8855392030659290234956) (lf 130307766132963) (lf 130307766132963)) (node (lf 3375413) (lf 7969885227341442498568) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 548869) (lf 3227961) (lf 7969903241739952013320) (lf 548869)) (node (lf 125905692565667) (lf 9328869448) (lf 7674755358550294872112) (lf 125905692565667)) (node (lf 56630687948871) (lf 8855446056262632734764) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108474179749) (lf 1008918473160212556) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1155085) (lf 3482023) (lf 7969903243938975268876) (lf 1155085)) (node (lf 97318390292645) (lf 1080981565829988363) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323533) (lf 1008905279020679220) (lf 130306155323533) (lf 130306155323533)) (node (lf 1071986469458690218) (lf 1117021358502264922) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 12013707411) (lf 1026915279751708683) (lf 7969903249436533407766) (lf 12013707411)) (node (lf 12550824083) (lf 8264952078723155656732) (lf 12550824083) (lf 12550824083)) (node (lf 5704933445) (lf 1053942375477100598) (lf 5704933445) (lf 5704933445)) (node (lf 1666396739890462770) (lf 134705073340448) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 837756402579759242) (lf 1008906381418037302) (lf 7305658340891777351716) (lf 837756402579759242)) (node (lf 106115691372719) (lf 1080949679992815644) (lf 106115691372719) (lf 106115691372719)) (node (lf 794715) (lf 8634040102376557953088) (lf 794715) (lf 794715)) (node (lf 3260681) (lf 5682272789415183171592) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597603) (lf 3211591) (lf 6051207673089068548108) (lf 1597603)) (node (lf 10847144912193109417990) (lf 963882479503720524) (lf 7969885260326791331908) (lf 10847144912193109417990)) (node (lf 57729259987013) (lf 8855256909476329340980) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608643271) (lf 8265105231896812109908) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 7527046286980775231620) (lf 3416479) (lf 7453277320681902964756) (lf 7527046286980775231620)) (node (lf 7449485359) (lf 131950724382810) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 8855473082258443518004) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929895) (lf 1103458883646619656) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12147925139) (lf 98965375221812) (lf 8191102050933888303130) (lf 12147925139)) (node (lf 3691307031) (lf 9150404801462079504412) (lf 3691307031) (lf 3691307031)) (node (lf 52232775720983) (lf 9150666024534118629430) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023543) (lf 1103509463195516966) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 864793392365174842) (lf 8560226089090658467876) (lf 1302559)) (node (lf 4362477601) (lf 7822230229749414133804) (lf 4362477601) (lf 4362477601)) (node (lf 105784551419033653416149022) (lf 9150611986836148224064) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277077) (lf 7453178234893030866952) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3473751) (lf 765688905285763084) (lf 10000375941)) (node (lf 15637717129) (lf 1117004866834595916) (lf 8560262136579375169606) (lf 15637717129)) (node (lf 57729796874249) (lf 918833285130944564) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642343) (lf 8634103163766457532500) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695883) (lf 954848892238331932) (lf 747680004065984534) (lf 1695883)) (node (lf 62126769446957) (lf 1035953267949748324) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434569) (lf 954863182198407222) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040943823) (lf 1103466580496564236) (lf 16040943823) (lf 16040943823))) (node (node (lf 1237015) (lf 1035926879402246196) (lf 8560262112390119358490) (lf 1237015)) (node (lf 4362526773) (lf 9150449837458353291292) (lf 4362526773) (lf 4362526773)) (node (lf 9076798002144061571222) (lf 1116994970223067194) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577650871) (lf 1103490773510832196) (lf 16577650871) (lf 16577650871))) (node (node (lf 53328528793629) (lf 918839882200645643) (lf 8560181054193896308774) (lf 53328528793629)) (node (lf 13624729795) (lf 7822284272944942678060) (lf 13624729795) (lf 13624729795)) (node (lf 123709958062288) (lf 1026937269984591944) (lf 123709958062288) (lf 123709958062288)) (node (lf 3277089) (lf 7674584199774221926408) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1188959098322862084) (lf 3359079) (lf 7305676342096147333132) (lf 1188959098322862084)) (node (lf 129204361715875) (lf 1080980467862077524) (lf 129204361715875) (lf 129204361715875)) (node (lf 1053955576194228362) (lf 9150503893848021368884) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16712081641) (lf 9150611998930776129622) (lf 16712081641) (lf 16712081641))) (node (node (lf 3288604689) (lf 810742500255236140) (lf 7453277321781414592534) (lf 3288604689)) (node (lf 16174817457) (lf 1117021359777448042) (lf 16174817457) (lf 16174817457)) (node (lf 1080978823360118928) (lf 954863182601158710) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507192107185) (lf 1103492969447112726) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 118757323341960) (lf 100064618414134) (lf 936856480001851424) (lf 118757323341960)) (node (lf 105015911276699) (lf 7896161312436369653788) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691900407449987498056) (lf 8265060184905422045248) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16510730462) (lf 1103512764549021776) (lf 16510730462) (lf 16510730462))) (node (node (lf 11476967587) (lf 1026926277485690944) (lf 8560181056392919564330) (lf 11476967587)) (node (lf 125907840311491) (lf 8633995055385167888428) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 1035953265466703944) (lf 15504007331) (lf 15504007331)) (node (lf 3309867) (lf 7674638242969750470664) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 7969930263337716285448) (lf 1138821)) (node (lf 15369347237) (lf 125351037042699) (lf 8781560002974881234992) (lf 15369347237)) (node (lf 98531217821735768159698950) (lf 9150620983040286703660) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003056068993060733092) (lf 1080976068271882316) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 81000833945388945089052676) (lf 3424627) (lf 8560226075896518934540) (lf 81000833945388945089052676)) (node (lf 130303739125925) (lf 123151745499147) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707800064226900869260) (lf 1080962874132348980) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177963) (lf 9150612004428334268512) (lf 16175177963) (lf 16175177963))) (node (node (lf 14161207443) (lf 1116987273641295883) (lf 8560226081394077073430) (lf 14161207443)) (node (lf 3557187605) (lf 8855247889082935050268) (lf 3557187605) (lf 3557187605)) (node (lf 5704818709) (lf 8486511180285328752694) (lf 5704818709) (lf 5704818709)) (node (lf 2007219) (lf 1103486373316771876) (lf 2007219) (lf 2007219))) (node (node (lf 18143888236565) (lf 1035927978913873974) (lf 7969759141945038684196) (lf 18143888236565)) (node (lf 12953575583) (lf 8634085118581622439964) (lf 12953575583) (lf 12953575583)) (node (lf 794709) (lf 1026926274868363328) (lf 794709) (lf 794709)) (node (lf 3195149) (lf 6272568599774962565128) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3490121) (lf 7674521151578461880332) (lf 1409359877)) (node (lf 15503581351) (lf 1008918473160097803) (lf 8560199085085080240196) (lf 15503581351)) (node (lf 44535120453641) (lf 9150422829054728552500) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726941383) (lf 1008922871206723668) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647185) (lf 810733703893778460) (lf 7674755343157132083220) (lf 647185)) (node (lf 4228243495) (lf 1026943869403299936) (lf 4228243495) (lf 4228243495)) (node (lf 14027448519) (lf 9150666023434607001652) (lf 14027448519) (lf 14027448519)) (node (lf 13503516619794991923246) (lf 1103472077786349576) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117110136283283) (lf 954862082686615563) (lf 8191120065332397817882) (lf 117110136283283)) (node (lf 34638307581975) (lf 8855274910680699322396) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151174) (lf 954865381221662778) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798679) (lf 1103492970789290026) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375612447) (lf 954865381221548043) (lf 7231979452087373643814) (lf 6375612447)) (node (lf 1581246) (lf 8412526040109193527340) (lf 1581246) (lf 1581246)) (node (lf 15101321423) (lf 8855491103254022799424) (lf 15101321423) (lf 15101321423)) (node (lf 3227927) (lf 747672307484590088) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221666949) (lf 3473755) (lf 972854491231813644) (lf 13221666949)) (node (lf 127554490237064) (lf 963886877818667092) (lf 8560226109981379395658) (lf 127554490237064)) (node (lf 99135754527527676485861384) (lf 1008905279020531764) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129454227529) (lf 8855473099850629562452) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1433759) (lf 85771235835932) (lf 1044917583901622294) (lf 1433759)) (node (lf 11879702701) (lf 1080989264223535204) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192777) (lf 1026920777310076982) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855513644349823500462) (lf 1103496267310956556) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12282159251) (lf 1053941277911760948) (lf 936838887815544864) (lf 12282159251)) (node (lf 171528109342772) (lf 1008892084880998428) (lf 171528109342772) (lf 171528109342772)) (node (lf 1777753) (lf 8855491099955487916090) (lf 1777753) (lf 1777753)) (node (lf 136905775456473) (lf 1103503967650562116) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10625756950164884652048) (lf 954868683447631936) (lf 8560199068592405823526) (lf 10625756950164884652048)) (node (lf 15235375299) (lf 8412580083304722071596) (lf 15235375299) (lf 15235375299)) (node (lf 15101264080) (lf 1117009263874179144) (lf 15101264080) (lf 15101264080)) (node (lf 3260709) (lf 7231871349203642138632) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1188989885118226438) (lf 3359083) (lf 8560054939110678544396) (lf 1188989885118226438)) (node (lf 8633913991695816810634) (lf 1117009263874179083) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388921925) (lf 8412670159695316156468) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630363545429098570) (lf 9150639020528540401750) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 11879456909) (lf 837764092583575563) (lf 8191210135125922136086) (lf 11879456909)) (node (lf 1466419) (lf 774704903854850076) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 8634031089679745056822) (lf 1728595) (lf 1728595)) (node (lf 132507057856721) (lf 1103490770692259866) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 32437673631771) (lf 918834388870463542) (lf 972886377069330464) (lf 32437673631771)) (node (lf 104466155389082) (lf 8486457122796149047324) (lf 104466155389082) (lf 104466155389082)) (node (lf 136904298930391) (lf 7896161332227578953792) (lf 136904298930391) (lf 136904298930391)) (node (lf 135255903944894) (lf 1103512766159634536) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 12013887651) (lf 1053947875249963072) (lf 8560199070791429079082) (lf 12013887651)) (node (lf 125907840311429) (lf 954857685043019820) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 1117019159478976584) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 7674728314962298044424) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3211583) (lf 8560262102494514708488) (lf 1204359)) (node (lf 99517413499013) (lf 128652189450312) (lf 8560181067388035842110) (lf 99517413499013)) (node (lf 127008023109831) (lf 7527091336166825705524) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029942616135) (lf 9150593979034708475980) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112711552868493) (lf 3375481) (lf 7453178241490100633620) (lf 112711552868493)) (node (lf 792728653582860428) (lf 125353654517850) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695823) (lf 8634085131775761973300) (lf 1695823) (lf 1695823)) (node (lf 16175177957) (lf 9150666047623862812768) (lf 16175177957) (lf 16175177957))) (node (node (lf 1220629) (lf 819754091852234763) (lf 747682203089240090) (lf 1220629)) (node (lf 134152566751396) (lf 7527091322972686172188) (lf 134152566751396) (lf 134152566751396)) (node (lf 117112149942421) (lf 8486529194683838267446) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859795) (lf 1103500666968145956) (lf 1859795) (lf 1859795))) (node (node (lf 18143888187405) (lf 1053942377691824182) (lf 8560081973902582349860) (lf 18143888187405)) (node (lf 12819325087) (lf 8855464061865049227292) (lf 12819325087) (lf 12819325087)) (node (lf 696349) (lf 1116998268757950528) (lf 696349) (lf 696349)) (node (lf 3162383) (lf 7453160220494521352200) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 6272586616372495335436) (lf 2483134469)) (node (lf 11879637157) (lf 1035940071326973963) (lf 8560262135479863541828) (lf 11879637157)) (node (lf 48933703852101) (lf 7896071253637961613364) (lf 48933703852101) (lf 48933703852101)) (node (lf 8781695141208057757862) (lf 1080980466318393428) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81605370723245044590002182) (lf 837755301926486044) (lf 8781559987581718446100) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 1035951068926492768) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 7896071254737473241142) (lf 14966972619) (lf 14966972619)) (node (lf 16175194343) (lf 1103486371437723656) (lf 16175194343) (lf 16175194343))) (node (node (lf 12147925125) (lf 98965106933812) (lf 8560172040397571784730) (lf 12147925125)) (node (lf 105015642742935) (lf 7822284264148849655836) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881943) (lf 954865381624414266) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130791) (lf 1103489672657010736) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228112407) (lf 1053944576715079738) (lf 7305793449980110340134) (lf 4228112407)) (node (lf 4765294659) (lf 7822239236948668891180) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926440472734) (lf 112156226453576) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162395) (lf 909801896485847048) (lf 3162395) (lf 3162395)))) (node (node (node (lf 188423) (lf 3490145) (lf 7453223273088327909388) (lf 188423)) (node (lf 32438747504683) (lf 1008922873824018516) (lf 8560262142076933308496) (lf 32438747504683)) (node (lf 58829979639883) (lf 1080962874132201524) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835916005) (lf 9150666041026793046100) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1187857) (lf 1026906486007955484) (lf 6272640665065582018582) (lf 1187857)) (node (lf 16174686383) (lf 1080990363466727526) (lf 16174686383) (lf 16174686383)) (node (lf 123709085573325) (lf 1116992771199664182) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856716849) (lf 1103490770289606676) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118209782145171) (lf 1080962875944468532) (lf 936839987327189024) (lf 118209782145171)) (node (lf 34638576050203) (lf 1116978477548503068) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348809) (lf 105559156654144) (lf 53332287348809) (lf 53332287348809)) (node (lf 1121531563521933528) (lf 1103500669249847366) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10625756967207516209168) (lf 105562176700480) (lf 7010555475006696325162) (lf 10625756967207516209168)) (node (lf 46734412128323) (lf 954857684640268332) (lf 46734412128323) (lf 46734412128323)) (node (lf 7181492323) (lf 123151745499208) (lf 7181492323) (lf 7181492323)) (node (lf 3227943) (lf 8191102041038283653128) (lf 3227943) (lf 3227943)))) (node (node (node (lf 106507) (lf 3539307) (lf 7453340366678639755276) (lf 106507)) (node (lf 26941055131685) (lf 117657073041494) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 9150539922645040398388) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407546245347) (lf 1053965465221333082) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 14027202705) (lf 94567328710700) (lf 7453367393773962166294) (lf 14027202705)) (node (lf 12282405043) (lf 9150359765465805717532) (lf 12282405043) (lf 12282405043)) (node (lf 6107619411) (lf 8265105215404137693238) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367919587504) (lf 134701583253536) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 85231410240267290920763402) (lf 963870384875814966) (lf 972888576092618784) (lf 85231410240267290920763402)) (node (lf 35738356244527) (lf 963856088204754972) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101272277) (lf 8486457142587358347328) (lf 15101272277) (lf 15101272277)) (node (lf 3219847) (lf 6124949611188743929864) (lf 3219847) (lf 3219847))) (node (node (lf 55528894341157) (lf 1116998268757737483) (lf 8560289142783976652842) (lf 55528894341157)) (node (lf 1026932878448541828) (lf 9150539918246993887276) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1603338648727339044) (lf 8412670172889455689804) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244337) (lf 8781532959386884407304) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335435) (lf 3350935) (lf 7453151215494289850380) (lf 1335435)) (node (lf 1368103) (lf 136348770959432) (lf 8560199081786545356862) (lf 1368103)) (node (lf 1035945575865442438) (lf 8264961099116549947444) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 61029808136231) (lf 8855473095452583051340) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 6346382602072256233604) (lf 3473785) (lf 972858889278324756) (lf 6346382602072256233604)) (node (lf 1062946280693858444) (lf 128649974726667) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449747535) (lf 8634103146174271488052) (lf 7449747535) (lf 7449747535)) (node (lf 15906676909) (lf 9150666049822886068324) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182836931262867980292) (lf 864790088797028363) (lf 6125057707475405668378) (lf 10182836931262867980292)) (node (lf 1499191) (lf 8264961085922410414108) (lf 1499191) (lf 1499191)) (node (lf 1098995421161226388) (lf 8855473083357955145782) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2040053) (lf 1103489671985922086) (lf 2040053) (lf 2040053))) (node (node (lf 10537353364) (lf 1116992772206690358) (lf 8560181053094384680996) (lf 10537353364)) (node (lf 1581121) (lf 8855491083462813499420) (lf 1581121) (lf 1581121)) (node (lf 53332690034767) (lf 8855446067257749012544) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293455) (lf 693629111553441800) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9463472261) (lf 3490133) (lf 8559982881516640485388) (lf 9463472261)) (node (lf 15637815463) (lf 1080976069815566412) (lf 7969903275824812474438) (lf 15637815463)) (node (lf 48933166948361) (lf 8486367063997741006900) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 8634085149367948017748) (lf 1908841) (lf 1908841))) (node (node (lf 1433745) (lf 85771235688476) (lf 7305604289999667413014) (lf 1433745)) (node (lf 16040452267) (lf 1117015860944044043) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 8486367065097252634678) (lf 16040845519) (lf 16040845519)) (node (lf 16175194287) (lf 1103496267042521096) (lf 16175194287) (lf 16175194287))) (node (node (lf 117108525670533) (lf 1008905279020367883) (lf 7969903251635556663322) (lf 117108525670533)) (node (lf 1107989974220161174) (lf 8412580074508629049372) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 118211661586583) (lf 963872580879171642) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023639) (lf 1103509463866605616) (lf 2023639) (lf 2023639))) (node (node (lf 14966579355) (lf 1116994971498381370) (lf 7453376409769309945894) (lf 14966579355)) (node (lf 13356277955) (lf 8633895976193365557292) (lf 13356277955) (lf 13356277955)) (node (lf 53332689952801) (lf 1117004865827602504) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293467) (lf 6125057697579801018376) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1237127) (lf 3424613) (lf 7453232280287582666764) (lf 1237127)) (node (lf 90068884532267570048622602) (lf 1026937272601968724) (lf 8781695136252470034526) (lf 90068884532267570048622602)) (node (lf 129206375243971) (lf 8265060178308352278580) (lf 129206375243971) (lf 129206375243971)) (node (lf 16712016103) (lf 1117010363385856086) (lf 16712016103) (lf 16712016103))) (node (node (lf 5435957261) (lf 1116978478555529244) (lf 8560036930209727168534) (lf 5435957261)) (node (lf 16174686381) (lf 1117019159478976523) (lf 16174686381) (lf 16174686381)) (node (lf 132505178579089) (lf 8265060179407863906358) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488242360368) (lf 1103473178237517846) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14563860617) (lf 837769590141796363) (lf 909831583300042784) (lf 14563860617)) (node (lf 1414164371814563866) (lf 8412634117704157593628) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 66526963769429) (lf 1080969471201968192) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577847519) (lf 1103503968053215306) (lf 16577847519) (lf 16577847519))) (node (node (lf 2886000675) (lf 1008911876090232843) (lf 7453340383171314171946) (lf 2886000675)) (node (lf 55531042054213) (lf 918828888023990316) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 1026943867054456904) (lf 15369789635) (lf 15369789635)) (node (lf 3162411) (lf 8560054936911655288840) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1155211) (lf 3375473) (lf 7453376395475658784780) (lf 1155211)) (node (lf 1351106279510458404) (lf 1026938369496236043) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912724082829) (lf 8486466143189543338036) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411962027) (lf 1117018059967332442) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1812111379) (lf 963864887586111532) (lf 7969885235038023893014) (lf 1812111379)) (node (lf 12550856883) (lf 7527082315773431414812) (lf 12550856883) (lf 12550856883)) (node (lf 14295916691) (lf 9150548930943806783542) (lf 14295916691) (lf 14295916691)) (node (lf 974947) (lf 134703462531104) (lf 974947) (lf 974947))) (node (node (lf 102815008792731) (lf 100061598367755) (lf 972891874627551264) (lf 102815008792731)) (node (lf 106115691405495) (lf 1008892084881145884) (lf 106115691405495) (lf 106115691405495)) (node (lf 6376087627) (lf 963875879414054976) (lf 6376087627) (lf 6376087627)) (node (lf 3482023) (lf 7674476113383164837896) (lf 3482023) (lf 3482023))) (node (node (lf 11611185315) (lf 116557292929096) (lf 7674728336952530599984) (lf 11611185315)) (node (lf 56630151028807) (lf 9150548925446248644652) (lf 56630151028807) (lf 56630151028807)) (node (lf 130307497681093) (lf 9150539935839179931724) (lf 130307497681093) (lf 130307497681093)) (node (lf 3391797) (lf 8191246156226359771144) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 286739) (lf 3277113) (lf 8191264170624869285896) (lf 286739)) (node (lf 125906229436579) (lf 123154362794056) (lf 7969903263730184568880) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 9150593961442522431532) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307497435301) (lf 1026932871938129996) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 42334217707533) (lf 3539313) (lf 8191264172823892541452) (lf 42334217707533)) (node (lf 97318390292621) (lf 1080981567642140758) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 1026919677798596660) (lf 130305886822541) (lf 130305886822541)) (node (lf 1071986469458493610) (lf 1117024657037197402) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14161191059) (lf 1035922479140667403) (lf 8191264178321450680342) (lf 14161191059)) (node (lf 6863008549520194945170) (lf 8412526031313100505116) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5704933397) (lf 1080963973643976758) (lf 5704933397) (lf 5704933397)) (node (lf 2023669) (lf 134705744511008) (lf 2023669) (lf 2023669))) (node (node (lf 837755303000948874) (lf 1026920779659116598) (lf 7453232293481722200100) (lf 837755303000948874)) (node (lf 106115691372703) (lf 1116978477548650524) (lf 106115691372703) (lf 106115691372703)) (node (lf 745557) (lf 8855401031261475225664) (lf 745557) (lf 745557)) (node (lf 3293449) (lf 675614713043927048) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7231799293808627335180) (lf 7158066364012550996100)) (node (lf 12282290339) (lf 963882479772155980) (lf 8560181070686570725444) (lf 12282290339)) (node (lf 40136939708425) (lf 9150404814656219037748) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407277777095) (lf 8486466160781729382484) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 139275) (lf 3383707) (lf 7453340371076686266388) (lf 139275)) (node (lf 3154468903) (lf 136348502523994) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 9150620987438333214772) (lf 7449731143) (lf 7449731143)) (node (lf 62129856897103) (lf 1103463281693196296) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14295408787) (lf 918833285130780683) (lf 6494019610548032061466) (lf 14295408787)) (node (lf 7986405415) (lf 7822257242551085383708) (lf 7986405415) (lf 7986405415)) (node (lf 52232641470487) (lf 7822284280641524072506) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121147495) (lf 1103512761730449446) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214846491) (lf 102259413696523) (lf 8560262117887677497380) (lf 2214846491)) (node (lf 1441187619047604256) (lf 7896017206044386557996) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025162959) (lf 8634112159970596012096) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293461) (lf 7674539163777948139528) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074117765) (lf 3490135) (lf 891789696731185164) (lf 11074117765)) (node (lf 15637815433) (lf 1117004865827602443) (lf 8560289158177139441734) (lf 15637815433)) (node (lf 57730333745161) (lf 954862082686779444) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454243913) (lf 8855464092651374805076) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1302663) (lf 963856091493089308) (lf 891795194289324054) (lf 1302663)) (node (lf 11215908654132681342992) (lf 1053967664244621323) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62128917192783) (lf 963870381587365942) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943791) (lf 134699569905676) (lf 16040943791) (lf 16040943791))) (node (node (lf 10256632915856606773254) (lf 1035926877187244043) (lf 747687700647411744) (lf 10256632915856606773254)) (node (lf 8120623157) (lf 918820090991411228) (lf 8120623157) (lf 8120623157)) (node (lf 9076770979996205891734) (lf 9150593969139103825978) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2039929) (lf 1103492972534120516) (lf 2039929) (lf 2039929))) (node (node (lf 35736342732817) (lf 918839886428602432) (lf 7674755353052736733222) (lf 35736342732817)) (node (lf 14161600707) (lf 7896071249239915102252) (lf 14161600707) (lf 14161600707)) (node (lf 15101313240) (lf 1035944469373550664) (lf 15101313240) (lf 15101313240)) (node (lf 3293473) (lf 8560027915313891016712) (lf 3293473) (lf 3293473)))) (node (node (node (lf 9740205138888510980100) (lf 3408231) (lf 7453250294686092181516) (lf 9740205138888510980100)) (node (lf 129205167022243) (lf 1080980466318344203) (lf 129205167022243) (lf 129205167022243)) (node (lf 1053954476615417994) (lf 7896161325630509187124) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1117024664621465828) (lf 8855473100950141190230) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5436088337) (lf 819749699241558060) (lf 7231979443291280621590) (lf 5436088337)) (node (lf 16174686353) (lf 1117024658312331376) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609906966672) (lf 8265096208204882935862) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192074449) (lf 1103496267982045206) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14496743560) (lf 100064886849590) (lf 1044942872669356064) (lf 14496743560)) (node (lf 105015911211163) (lf 954848888949997596) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709622509781) (lf 8412634137495366893632) (lf 123709622509781) (lf 123709622509781)) (node (lf 16510730430) (lf 1103503968992739416) (lf 16510730430) (lf 16510730430))) (node (node (lf 12013838499) (lf 1035933476472012864) (lf 7674755355251759988778) (lf 12013838499)) (node (lf 125908377182403) (lf 8855355984270085161004) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442819) (lf 1080989262411497544) (lf 15772442819) (lf 15772442819)) (node (lf 3375405) (lf 7453340364479616499720) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 8191291192222633558024) (lf 1204357)) (node (lf 12148056197) (lf 125353654517832) (lf 8560262124484747264048) (lf 12148056197)) (node (lf 118211393151171) (lf 9150638997438796218412) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074083391570215076) (lf 1117004865827717196) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000834017446539126980612) (lf 3473779) (lf 8560262104693537964044) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 123154631229530) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062963875027697804) (lf 1116991671688183860) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906726117) (lf 8855473106447699329120) (lf 15906726117) (lf 15906726117))) (node (node (lf 12013756563) (lf 1116987274916986924) (lf 8781587010278994346006) (lf 12013756563)) (node (lf 3557072917) (lf 9150395794262824747036) (lf 3557072917) (lf 3557072917)) (node (lf 12544182333624451366932) (lf 8634085132875273601078) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023651) (lf 1103489671851704356) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236557) (lf 1035927976698888203) (lf 8560054952304818077732) (lf 18143888236557)) (node (lf 105015911309471) (lf 8855446047466539712540) (lf 105015911309471) (lf 105015911309471)) (node (lf 794701) (lf 1035933474257322048) (lf 794701) (lf 794701)) (node (lf 3244301) (lf 7010438362724686807048) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3195211) (lf 8559964867118130970636) (lf 2483101701)) (node (lf 15503646887) (lf 1008918476045942860) (lf 7969930296323065118788) (lf 15503646887)) (node (lf 57730333745223) (lf 864790089333997620) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143297191) (lf 1026937269984641108) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385055) (lf 810733704162213916) (lf 7969903248337021779988) (lf 385055)) (node (lf 7449468967) (lf 1026943869671735392) (lf 7449468967) (lf 7449468967)) (node (lf 14966989007) (lf 864791188845625398) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090855) (lf 1103473177297993736) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10537312389) (lf 954862086377865268) (lf 7453277323980437848090) (lf 10537312389)) (node (lf 105015642841255) (lf 9150422815860589019164) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215151126) (lf 918836584605384762) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798647) (lf 1103500667370799146) (lf 7986798647) (lf 7986798647))) (node (node (lf 2080595991) (lf 963872580610506763) (lf 7305766428382346068006) (lf 2080595991)) (node (lf 12953567408) (lf 8486313016404165951532) (lf 12953567408) (lf 12953567408)) (node (lf 15101321375) (lf 9150639008433912496192) (lf 15101321375) (lf 15101321375)) (node (lf 3277079) (lf 765686706262507528) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221798021) (lf 3162463) (lf 6125057699778824273932) (lf 13221798021)) (node (lf 127555161342088) (lf 116557292978260) (lf 8781587038866296668234) (lf 127555161342088)) (node (lf 1663051) (lf 1026919677798449204) (lf 1663051) (lf 1663051)) (node (lf 66527500738633) (lf 9150621005030519259220) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695903) (lf 1008892087498440732) (lf 7305649325995941199894) (lf 1695903)) (node (lf 106114751783085) (lf 1117018059967332363) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553310987325458780586000) (lf 1035927976699035702) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1974385) (lf 1103500665357533196) (lf 1974385) (lf 1974385))) (node (node (lf 12282224791) (lf 1053941275965161483) (lf 765703198936973344) (lf 12282224791)) (node (lf 171531867521078) (lf 1026906483658915868) (lf 171531867521078) (lf 171531867521078)) (node (lf 53332287348821) (lf 918839882200711232) (lf 53332287348821) (lf 53332287348821)) (node (lf 1121531563521933528) (lf 1103509465208782916) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10625756967207516225564) (lf 963875882433953856) (lf 8781559997477323096102) (lf 10625756967207516225564)) (node (lf 8338874188302428700867) (lf 8486367059599694495788) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 117653784674376) (lf 1859683) (lf 1859683)) (node (lf 3309861) (lf 7305658325498614562824) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122437) (lf 3391851) (lf 7453277316283856453644) (lf 1122437)) (node (lf 8633913990596238000266) (lf 1117009265149542484) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388921869) (lf 8486457135990288580660) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630363545429098538) (lf 9150666042126304673878) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14026940557) (lf 864785695515344940) (lf 8560145016600784257046) (lf 14026940557)) (node (lf 3691421747) (lf 8264916049926136627228) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 8855392018564662329398) (lf 5839167571) (lf 5839167571)) (node (lf 132507057660081) (lf 1103492969715548186) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 32437539397651) (lf 954863185621057590) (lf 1044943972181000224) (lf 32437539397651)) (node (lf 102816283967642) (lf 8634031075386093895708) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101272279) (lf 954868680159297600) (lf 15101272279) (lf 15101272279)) (node (lf 3162371) (lf 5534653800828964536328) (lf 3162371) (lf 3162371))) (node (node (lf 15235113123) (lf 1080969472745799744) (lf 8781559999676346351658) (lf 15235113123)) (node (lf 125908377182341) (lf 8265096202707324796972) (lf 125908377182341) (lf 125908377182341)) (node (lf 55531981545509) (lf 1117024657037197384) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522861) (lf 7969876220142187741192) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335431) (lf 3244351) (lf 8560289124092278980616) (lf 1335431)) (node (lf 125906229502117) (lf 131950455947336) (lf 7674755366246876266558) (lf 125906229502117)) (node (lf 963883583311200390) (lf 7822239241346715402292) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 61029942616103) (lf 8486529206778466173004) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 95118293049477) (lf 3408249) (lf 7969687075554907602964) (lf 95118293049477)) (node (lf 1062946280693907620) (lf 126452897726554) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465227) (lf 8855446060660679245876) (lf 5436465227) (lf 5436465227)) (node (lf 16175177933) (lf 8855473108646722584676) (lf 16175177933) (lf 16175177933))) (node (node (lf 46732801122323) (lf 837768490630152203) (lf 765696601867157530) (lf 46732801122323)) (node (lf 134152566751380) (lf 7822239228152575868956) (lf 134152566751380) (lf 134152566751380)) (node (lf 119311307415701) (lf 8855464076158700388406) (lf 119311307415701) (lf 119311307415701)) (node (lf 1859763) (lf 1103503965503078436) (lf 1859763) (lf 1859763))) (node (node (lf 2214830093) (lf 1080963975187660854) (lf 7453340379872779288612) (lf 2214830093)) (node (lf 12819292335) (lf 9150611967044938924060) (lf 12819292335) (lf 12819292335)) (node (lf 630813) (lf 8412724209487914467392) (lf 630813) (lf 630813)) (node (lf 3211535) (lf 7674521149379438624776) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483200005) (lf 3342673) (lf 7305604284502109274124) (lf 2483200005)) (node (lf 11208532105) (lf 1035940073810214988) (lf 8560289157077627813956) (lf 11208532105)) (node (lf 57729796874309) (lf 864790090541957172) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076843046387410583718) (lf 1117009263874228308) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1187979) (lf 864776899422322716) (lf 6051225692985136201750) (lf 1187979)) (node (lf 16040468655) (lf 1080987064931844192) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 864791190053584950) (lf 16040714443) (lf 16040714443)) (node (lf 132507192058063) (lf 1103489669972656136) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14295408773) (lf 98962086723595) (lf 7453376403172240179226) (lf 14295408773)) (node (lf 135802505322647) (lf 7896071240443822080028) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415303) (lf 8265096210403906191418) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130775) (lf 1103490772168654896) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375596055) (lf 1080966174479351866) (lf 7453367402570055188518) (lf 6375596055)) (node (lf 5033730115) (lf 819749696221659180) (lf 5033730115) (lf 5033730115)) (node (lf 1843297) (lf 1008918473160097864) (lf 1843297) (lf 1843297)) (node (lf 3195163) (lf 936823494652723208) (lf 3195163) (lf 3195163)))) (node (node (node (lf 319495) (lf 3514795) (lf 7969732107153134878732) (lf 319495)) (node (lf 58826892337187) (lf 1008922874092453972) (lf 8560289163674697580624) (lf 58826892337187)) (node (lf 99740291179273090748661770) (lf 1116991671688036404) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257893) (lf 1008923970718351446) (lf 15638257893) (lf 15638257893))) (node (node (lf 1140957193) (lf 1026906486276390940) (lf 7305658333195195957270) (lf 1140957193)) (node (lf 132504104607919) (lf 1080990361923141643) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178595533) (lf 7822338321638029361206) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129454063665) (lf 1103509461987557396) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7896026205551422750854) (lf 1116991672695062580) (lf 1071947978161569824) (lf 7896026205551422750854)) (node (lf 32439015923739) (lf 7822338307344378200092) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769431) (lf 1008911876090298432) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905574121688) (lf 1103509465343000646) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1335331) (lf 105559156588555) (lf 7453277332776530870314) (lf 1335331)) (node (lf 55531042021443) (lf 1008900880974020652) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913024067) (lf 125351037190216) (lf 6913024067) (lf 6913024067)) (node (lf 3260711) (lf 8560036922513145774088) (lf 3260711) (lf 3260711)))) (node (node (node (lf 221195) (lf 3285391) (lf 7453367388276404027404) (lf 221195)) (node (lf 26941055131661) (lf 1008923973335646294) (lf 26941055131661) (lf 26941055131661)) (node (lf 12248998395249496195084) (lf 963869282344288308) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 131407546245323) (lf 1080987063388209242) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 936845489248239752) (lf 918828887084204043) (lf 7674728322658879438870) (lf 936845489248239752)) (node (lf 12550840499) (lf 6715425576528734748700) (lf 12550840499) (lf 12550840499)) (node (lf 6107586627) (lf 8486466144289054965814) (lf 6107586627) (lf 6107586627)) (node (lf 1085498367919390896) (lf 134701985955872) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 85232590831888008332066826) (lf 963870381587218443) (lf 999910174259494944) (lf 85232590831888008332066826)) (node (lf 96111964126363120197550110) (lf 8265105201110486532124) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16711885013) (lf 8634031095177303195712) (lf 16711885013) (lf 16711885013)) (node (lf 3252619) (lf 7231754255613330292744) (lf 3252619) (lf 3252619))) (node (node (lf 10773132750418740527108) (lf 1116998270033264704) (lf 7453340386469849055280) (lf 10773132750418740527108)) (node (lf 1026937276495052932) (lf 8265105209906579554348) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1603336999258325028) (lf 8486457149184428113996) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260721) (lf 7453376393276635529224) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1597579) (lf 3522881) (lf 7969660049559096819724) (lf 1597579)) (node (lf 10846928735012479320070) (lf 954875280248963148) (lf 8781560010671462629438) (lf 10846928735012479320070)) (node (lf 8486466157489704943750) (lf 8412535051706494795828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798918) (lf 9150621000632472748108) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7526974222789667537028) (lf 3506553) (lf 7453223277486374420500) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 128652189450330) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 8855464075059188760628) (lf 5302214727) (lf 5302214727)) (node (lf 15906480301) (lf 9150639029324633423974) (lf 15906480301) (lf 15906480301))) (node (node (lf 10182981046450943836164) (lf 864790093830291508) (lf 7453223280784909303834) (lf 10182981046450943836164)) (node (lf 3691405351) (lf 8412535038512355262492) (lf 3691405351) (lf 3691405351)) (node (lf 1098997070629994644) (lf 9150620988537844842550) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2007269) (lf 1103490771497566246) (lf 2007269) (lf 2007269))) (node (node (lf 10537353356) (lf 1116992771199516683) (lf 7674755351953225105444) (lf 10537353356)) (node (lf 4362592305) (lf 9150638988642703196188) (lf 4362592305) (lf 4362592305)) (node (lf 53332690001999) (lf 9150593972437638709312) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178773) (lf 6051225685288554807304) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000343173) (lf 3359063) (lf 8781343810401557757964) (lf 10000343173)) (node (lf 15637733513) (lf 1080976068271767563) (lf 7969930297422576746566) (lf 15637733513)) (node (lf 57729259970569) (lf 8633941016587685855284) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454243941) (lf 8855446078252865290324) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695889) (lf 918820095219302428) (lf 7453178242589612261398) (lf 1695889)) (node (lf 12819226791) (lf 1117015862219309152) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 8633941017687197483062) (lf 1712209) (lf 1712209)) (node (lf 16040943847) (lf 1103500665089097736) (lf 16040943847) (lf 16040943847))) (node (node (lf 117110136348821) (lf 1008905281906409524) (lf 8191264180520473935898) (lf 117110136348821)) (node (lf 1107986125593821334) (lf 8486367050803601473564) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122609976533143) (lf 8855401027962940342330) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023607) (lf 1103489673596534846) (lf 2023607) (lf 2023607))) (node (node (lf 12819095703) (lf 105562176553024) (lf 7674737338654227218470) (lf 12819095703)) (node (lf 13624713411) (lf 9150404810258172526636) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 963886874261880904) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178785) (lf 6272631650169745866760) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1368199) (lf 3457381) (lf 8560036924712169029644) (lf 1368199)) (node (lf 90068884532266470469812234) (lf 1035944471588290644) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129206509461699) (lf 8412634130898297126964) (lf 129206509461699) (lf 129206509461699)) (node (lf 136905372803301) (lf 8486511197877514797142) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2214731785) (lf 1116978477548142603) (lf 8781397859094644441110) (lf 2214731785)) (node (lf 132504104607917) (lf 1117019160754192486) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353681) (lf 8633995060882726027318) (lf 132506252353681) (lf 132506252353681)) (node (lf 1657386792259289136) (lf 1103486372377247766) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 14563844233) (lf 837769595577647158) (lf 936853181466918944) (lf 14563844233)) (node (lf 1414162721943142426) (lf 8633995046589074866204) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426865737) (lf 1116998268757803072) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577847487) (lf 1103509465611436106) (lf 16577847487) (lf 16577847487))) (node (node (lf 3422904355) (lf 1008911878976176192) (lf 7453367404769078444074) (lf 3422904355)) (node (lf 46734143692805) (lf 8265060173910305767468) (lf 46734143692805) (lf 46734143692805)) (node (lf 15369789603) (lf 1035951066443415624) (lf 15369789603) (lf 15369789603)) (node (lf 3195179) (lf 7231916385199915925512) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1269899) (lf 3408241) (lf 7674737324360576057356) (lf 1269899)) (node (lf 1351106279510458380) (lf 1035945568885194763) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 112713566560397) (lf 8634040095779488186420) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411765419) (lf 1053968763756265562) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1812127763) (lf 94564040146955) (lf 8191246163922941165590) (lf 1812127763)) (node (lf 12282388643) (lf 7822230220953321111580) (lf 12282388643) (lf 12282388643)) (node (lf 14430134467) (lf 1008906378532306998) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 134703730999328) (lf 974899) (lf 974899))) (node (node (lf 102814874558611) (lf 100064886997046) (lf 1044949469739221024) (lf 102814874558611)) (node (lf 106115691405487) (lf 1026906483659063324) (lf 106115691405487) (lf 106115691405487)) (node (lf 6376087579) (lf 8265105220901695832128) (lf 6376087579) (lf 6376087579)) (node (lf 3178761) (lf 8559919828922833928200) (lf 3178761) (lf 3178761))) (node (node (lf 12148056227) (lf 116553870278667) (lf 7453376415266868084784) (lf 12148056227)) (node (lf 56630687899719) (lf 1008900880974168108) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307497681061) (lf 963882476483821644) (lf 130307497681061) (lf 130307497681061)) (node (lf 3424565) (lf 8560181037701221892104) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p33899 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d9c3d488a10efe014c03c933310a21f949c68260a6ff4ebc156937f1f4a44bc85f80e127594dfe156805700ee4dfc1aa81dd277709849dcc7e1276f224c3ea92f8a6ff4dfc8eb441f80c2107a9bfc2ad0362438c9bf8fdaa6c309843ddd3610f75206e428881aa7670ab402b81b126f64ecc97c53b5a36247dc7f390eb05420384986c1af064a4c329d9c7d51126205a9d8c39f0742456a9d7c321064643629d6c1b526191ed645087b4828f03ec0a353ab8046003c1fb4bc9975230041a58bc8a7530534089527f810249fa9d3c0e9093602d23cdc79b01694dce02b9372a74b03d425680d2a74703d425780d28f4b21dc3d253a181a603b40d1539fa63220929cec61f1116219a9cdd36303a54e66029806ca72f0a9c97c482f914620ba232c08308c90b8617080d2a65302d49948148a72b15bc2e64469810611a29c9c439099d4e46036934503a54e3e19092f8a71b000c032538b84c2001c0ba408f8056023a9c4d3430fc14e1e0298148a70b053c19e4835a68620d29c1c3a106f14e063ca80b4a5fb4bf4110488b914a222c382537f81c24c329bec053005e01929bdc35506ed4de61de8416a6ef037c150930ca6eb0e8c165530d80a64ccc42887d9043e001c001930ca667014c3c387b126654c9699292f8903321dc40c537381fe06bc03c8355065a05d49b39371a6561ee29b7c8510fc94db60d8807726d920a640e8828a6db0ddc0ba881b10a21ef23cbc79701694dae9a281caa6d34d0c3c7536781fe051a405c8a510154d9602980df0352072c0a39363a6561f0a9b0c8770fc54d7e045935d8fca21443c9535b80fa03b4147933c992b161464a4899913622623cec79d016920e64528838a6b30bc41ad52ad8fba4ab4163535784560cea9aac22f06754d4e676858d1a1d4d4625880d2a69f03ac3bd488381760304441531784b602d498b87dea69b22843ee534b8386034a9a4c39d05954d1e44987d4a68b1f0c9a1c8930f054c7602b931c9013229c404532f877e124a164c7df265e0b223c6c8a30f194d062fa93078e0a4c1c42c533f81de4cf6023809ca67301e402b81dd2672096c3e98af191461f7a3ccc05726711dee03e803d01391dc65788b0903ea2e4a002c7d10fb21dc43bd877f104e0012034c799016900160028068a6771f644288826a67307741105325a64a1f5a99bc3b90a56103299ac02b01ae4bda993c055264d4cce0328001028d4cc604582c70f1a4cbe45187f2a65b020c25580d2a64f4c9c05a532b91261eb2994c7ad11261e62993c79b264b18a40a347f98ef61fe2002c00508114c8e45087a88eeb01543ba52f780ca02d497b877ea64321dc3dd530ba6161f4298fc1af028d4c760168064a63722843e8531991461eda98bc8a30f2d4c5603c829f074a0394987531380ae0e9410f81cb26231f4445087bea61f072c05a92f70f7d1dde0ac819c830b01fc0c2477581fe02d43ca87970f321dc43ba87770f7e1edc3d681cd02ee166c0a447af8f5e21dc3eb530d828e01943d4930b91421dfa984c8a30f414c1e4538888a5f7020497d52a181064a82982c055028d4c0e187803703ed4c063bd87d890df229443752ff81ce072a97ec7d9016a1dec3ce52fb857609b20c4c07f03114be60ee821e831304240c452f791421e52441c04501391df63be8882a5eb084418a52f380fe0622978c6b50ecd1d4e39085690ea54bbe39992ed8aee4b2a975c7210eb54ba60388166a5cf054c19f52e58126124a971c7270c921d2a3fec8a50ff94b8609892dd8e464b7296fc72d07fe14b296ec2f5062d4b6e39c92ca8e9f1c743a74bad86962eb296cc1e7004d4b5e39b871d0ae21d4a96ac1310e3a0bdc18b52d382660672968c72109f215ac099851aa59f0d1c5d652cd8e420bdc09c8316a5971c743a9488d911a1c1241dc89b10754b2639987668cb31c7432c87350ea1212e453884a8e9f19643a7483f914e20fa963c36b06da0c0c13547ff91361ffa962c3af05af0ba416b80d2a587008401185eaa58307bc15e826aa57f024c0cf52bd8e121d6a95dc2bb04d14ae615c826a89d71a6c1f4848889c3138405f84eaa56f1c7c28c52b5801e008c1f952b386d60dbc958c08103ca0aec135517d87060daa2a4c3c50a910c563918314a2db4ac48b6842b22f94ac6220842f22d54abe957900d08563fea957d2a9202210bc7fc52ad91421fc2955c4b9038214fc2da52a9888210a47ff52a780c210643a084168c5321dc3d746258c4a18a438d52a585ee0c520f4c0c50196009a0f3c1e703d21c6a951c0610966105a950c4b508d14a7e030874f0e6a1cdc20f529d8de61bec15b929b897a034a94cc7150a894a5e39a8754909f228442747578e3a1d5a94ac71d0e661d4a949c4af09d14a46399873b0ccd152604184b308c1150e2a487110a854a3e39182110c214a36256928b80c20ef420c528980b612b420c5287895a105a942c219040e009a941c70b0eb54a0633c927f857a09b293ec1eb04d149ee44b885b914a216a93cc69f0eb549de38c8711045e0cfa93ac10702220672939c111030549c627d84fd004d49be16286dea4db0bcc1b98358a4d707ac15c8232a4d31554264925ea4cf499c2ab85591aad499e6a985611afd331e9328cc70ac233d2932c5570ab2332a931cd891b3e15546af5261858a09f292fc3ff0891) (ReplayFast.packedGroup 6 0x20b642b882c877722141dd4873910a21ca435c88510d520ae442882a90bf221442f4779914e1de2436c8a710d921964538864903b207443d4853903a214a41bc81d106d214642888788f9f21443e7484990ee2122403c877100d1f1643b87c48ee7228c3b947c991461f22382c8910e09208e44787048ef3222438243bb90460eea004c77900111dce3b980088edf1dbc004481381be014c409531d86aa06c41548376a583014c0d380e1005a063440952bb80ae4e5a95cc0ff00aa4c7a3ecc1a70fb11d4e39b8752a55b020496052a581024ae2951c08125754a5e38e9296a50f0184943446181061182052c07d0149028603e80a08c171c7c30543198e460c62231c08308c5119e04184668467017c1194271810209c2134c08104d109ae040826a84db0204136527d810249f2137c08104dd146e390851aa5030204940441980c210620abc05d02ad027e03e809e813b01f404e40a380fa028a304c71f0c11184638f86108c1b1c7c306460f8e3e183a28fc7210a3d146639085188a3b1c8428e43178e460c5a18dc72306351d4638e87508eab1c743aa527380fe49ca0c1c07f0305060603f8180830f01fc0c3441b80c2106a20ec0610839105e03084168e9f1cd43a7526b8e464a923f9c3c525451e0e02f926a8da71b4c12291cc8da71b4c36b91cf238e1dee160935080db1ea403691b123ee44c48ee82a100ee07748ae80e50ef641d413b83a50f791dee8fb915d01ca44c40d391dd03ba01dc150805700fa1dec7f387a1214e01140ad9219074a1ef4139933f242e03bc9c6809d0f06062c44987c303951ef6956825a8f4303940d380fd031a00b498e87810f06228c44987a10f86047c2c681cc8ef747dc8ae80e52262069c8ee81dd00ee0a840758159214e0e940c681cb0f8a21dc3f1825b04e606743bd47ad8d361d6a036c7bd00da4dec15187ad224640e4894911900ea09dc0ee87f28f5b06c43d6805727163f6c833915901c200ac1d1818f10274dac03247ad80ee0a8c8d48fd122a641741aa80e1031e00ac13b87ac8fdb3e0c0c98f7a80db01b49bd47d980ee03f40c6817480db1ef43d4805d054601b489491a91fb606c402b80e122b20e8c3ec90a3008a04040ad91e907520c8465f82490fda204c07791e7267f16fc2219390902701f404e80a103161a44989868903ae1f7a3f6c07d052607f434487df8bce009a3eec48309c91f66070818d26d64c723e8c6910eb50de644287ec80db0a8c3de87a906f2015c9c58fa5223203840d583a3016a42540ad913d06424e3c3ec87d110a222843c387c7100601b40e987958ac20d3a1bccfd12246454c15180e103620d541d1805300f21e54130800300ca1dfc450881306f11e561d182a30fbe228c9e040b5874606ac07081dd00ae01e4151807d263a1dfc3c188a111261e543ee87c30fea02d412d81d303964dd41398275098e062c88f933f22754f0640a8378a77f06349af538f80ae4e3a9ddc0e126394ed6242875a8f7b1ef49bdd12f23561f568eb82ad00ee07741aa82610fbe228c40a81b106424ec49bd47bd8f521ef49da91590746039489481b100ae0a8c1d4832102b2428c657818d2626072c0ec87c30f8a462c4498877048a1f543fb91ed044a191c16553b5854601e40ee93b5271640e488c82770fe7096c3ef88a30fe64dfa9dcd3b9031e063480e53b9a092064c84d537f85464dfa9dac1dd00ae0a8c9c59119035603941d1832127694ece3ea889327594e2e0ee807900ae0a8c1aa82610fc2224c3ea938ea6ff03941d182c6a6c30c849d947e580f206c41aa936102e91ef615191a9224601e40d8835522a6039497c905d04ee063c12e87e510a21e4c3de93baa5f30e8c072835503620a8c07592f904e61dec0c5935f8f6e072a992c5bd23951ede03c87c50f8221dc45187e30f6e4e2a97cc2a306aa03941d181b100f209743ef88a30f8205640e5818d21411eb69af825c8f534dfc3d491b123ee4774875913101fe06bc1508057064a4c923d4c7a9225e46ac8eb90e500ee0d5415681dd04c21f8444987ad26cd1ea63d493bf25f244a4871906701b645641d1818f03624d9c9b181caa5f30a8c03c81dd27724be485f53bb811600040ba53b983ba01e402b82a3065a4ee419681dd00f2015c151835527754ee681c82772772096a9dfc2a32352448c86c905d00f206c41aa80ff04ee09743f288510f7a05d49d3c18f22a51ea63dc93a722521ea487153bd8d3e12223d4c1b101d60a8c9b387a911421efc3f8915901ca0e8c0e5818b0ef609cc16353b78596191412291eca74f4e9c85f93b701ca44629dbc32d036a077402b82a322320e8c9dad3b7275b01e407587c30fc2072c12d818b04e61dea9d3c1dd00f20a8c97cc35504c21f8444987d500ae0a8c9d792f8a6cf06c402b832d26cd1ee689190d900aa06c48d4835501d60a8c3dc818b267a4e9c3f047b9a1b203fc02a81b106aa01e40ba87b9274f224c3d693af26cd4dfe9bf93b522614e36070806500624844036807d04e602842358483242e134c21684432436484c90c8061097214cc4195379804a008c10d84eb028520ce032803126f24842269d3a7093616f43ca88a10f7e20cc0e982c509a54dfe9bf91ab23523f4489190d9275e4cca99ec07900fa098412e81db04e64cf48c353338362038402983550546)) (q (ReplayFast.packedGroup 6 0x9842eb872f04e60d5c0b6811f023a13cc1a2888b0596219c9d980ef22e61b5436b917b0c3e161c2c687630932100c2d19176a767067404e416d831605b404e882101de4ec68b9849d093645ec3b19176a74b079c10d5397a6164aea268c0e1088613429c9c48321594e4607093bb00ca00c4854538f81c20a7c13a85a0a6ef0b043b241d7a6ee036c0eb9048a71b09cc9da80a0a717121405051b7a66246da9c4d33122054e1e39e8764a6ef077c0ee829f03ae41247da827704b64dbc3c9937520924ee49bb909a8fdb3dec3f693771f054e063eb880706994dee998902aa6f30b0425d80d2a6ef00cc04541d783be075c7da937582b24d720ebc1d71f690b2614f82c904b5075e369909b03ae452c1498eff0eb54dae24a86a701a60b048bd535da662432299fd28921f14ce677293b522054cc619292bb0f5e4ae298fc2c101a546f6160839aa36f3b943ad48478c0a0fda382c8470e091f7699192b886530e741cd41dfa2a603940ef8fd10652014c07281a7053e01e41d291f7230e011c97e90a1263e09cc9988031236e1f740c5809d01de471c8de9399266f1dfc3c2878710421f143fc933383a6131c16547dd874a014c072829f262a072c24a87c30f8e1fe416586cf0fba4d0c9cc47dd808e46f43ee533180a6039414f807900ca204c3bf87850f0e062c41087c50ff202740e982cb01de131c8e3531f853e01e416387bd0fea000c989d34300c94bf60d3818d005a204a97cc0ef239b120c05051bd8886111421691c9239a46f4957c5170c0a22861de83f68fbb471c07787dc8b43076c017852384b64e2403241dfa2a6039403681df065341740c783a504ee0a7c03c88a100061ef20f0c03503b6022c9ae825a83bf454c07281a7053e01f407583a523ee461c957811502be05648e490d901fe077c139934f0316072c3e087c726321fe40bb85a10595077e07f80e5074a47dc0d3829f00f20b1c3de87f50fee077c0f0932b100a1f14982814903a60ca429185570ef20d443fd8310a55f454c1d280e5034e0a7c850818d03961f1c3fc82c7255309cc369c19d269d168607283a503961f0c995805b00aa052498a85a12396070c369526384e6062c9a751f780f209d40ed87bc914743641a292b890f746dc40bc8170eb520ce1e183c10e35205e0238293090e028240ac4870eb5134636a849d09a11fc61cd82c10f431cf42d4876483af0a7c13a8037016b076c187825b03ee1f2c3f0406d80da075c05a912f23ae47dc0ee82a906aa0c741a0c7a104c109760c987b8816b02d40eb806d063a0d0489491dd20ce45640d883a3031e0ce412e8fdb0056204a12ed06722b20e8c894818f0fe2462c06d81b102ba072c8f487c3100a091412e91ec8fe30a8406d803504f622823eac1770b1202321a0c1d7054202d4036831d03ba0d0481c82770f531e8412d434183ba0a841a087a18fc21e569a3821e86ef4d1c95d434184c2096c1aa827720e902d60eb80b523ee1f5489740b58682075c036831d016a44a48ee8fdb036203848ac83a310f64b0487190a3008a056c8f488a523ce03bc1bb8003102601940c587870f2a02721bbc2a1043e229c98d818b0fe20ddc04e47958ff20dde139937e816b075c150834100ae01b418e8079016a3f9c898915d01c221ec0d387a1257643ac853930100ba1e1c3ce849502a6056c9cc8833243210c490940b583ba0a8418e92bb0fa61f5c9808af10f8a201c3c3826106aa3e9488c80e1016a0e8c43d81ab212a42fc0ad939903a61e5489e434183ae01b418e834123ee44bc8eb82a906aa06c40ee82610fc620649d883768683075c036831d0f520d048ac91dd01ca44a40d383a305420564851818d114e072c0ec87c30f8e462c9a388050ff208949db834e86830a840ee8341226244641d181ab01ca4ecc95d47b981fa1f921a0c1dd05424aec3e98af104c2096c1aa827322ba4d3c0d3818b114d0ce619c8713068109763a4834e83af01b418e9123236246a48d583550552075c82e827704ba1f8c40c839f2639075e89191b1036246a41548355235601b418e807d0f723f44070933321b201748a983a306ee498c40b88152142201457880450202098412e81d7000e076c139802726da461c0c5933d014a03bc451830906994a7e3f1881906ed1ee689191b1235246ac3dc92f922a5134e07484d2a4c7069c9df48a781ca4c4a3bac1b30ee92296029933e8f7b0a7c3de48a380264de2450c0752661226e02b92fc800b016400247e585521f92449c0e327251286250933691231c7494f488f8c7a4aba446d26724c5051e0d48146911301849d2488583524e1a43dc1a926ed023e03a808e90f30a9c99c487788864aa2032c05300c901ae029806a80cf014c033417580ee05d210fc057043d097e03c825e84b701e412d417780ee05da0bdc07702f5102e02c840a88130164204408b80ea022a22bc07b08ad101e02c8406881b0164206417980ee05e2111c0570445088602b8220844b015c112414980aa05220a5c0550295023603a808c84c301e4130425d80f20972434c89b1119217644d88689087226c4214857913621723f4c8a50fd1201644988048f97224c3e547a391261e8a410c8a127011dbe450876e903f208440f481190422042400c82110011fbe41087ee90ab215c42a484790ae211a41ec8571079) (q (ReplayFast.packedGroup 6 0x13cc1ddc3bb1045133e160929a898f12e426944c58bb61a2214fc07700ae00a4022804700920194851918b23be1e0407e81d9061e4c243e4877302420f5c0fc41c5864a4ae43d7822482db016c24a80d3058209148f7861723d902960ef81dd014a09dc06d807902da1ef41d2911882db077c0ee82a1014a09dc12d87e30f8a036c0b681a7031e0e940e540a583be0a7c81c81dd00f201b428a80e5074a47dc3de911f04e6011c26280b1035242fc2638fa50c0a3d6c077913b0daa062c0e280a508d6056c89e8443273220d42674f5b9dde0274050818b0daa4ed489d46d582b644f42df844303aa4d149cc4605898a06b489f81dd01ca01e41d287bd04e647dc88f82a1212a4eec3c387f905961814077913b0ec61b548a14605808e4eca263c15900f24aa43de44c581ca0e948fb911f008e077403c87bd04e618147d284c7212a131405e80bb01de44ec9a490af114a45040329399227a00c42169133255e44da263c0e50542015c01693bb10261dfc3c28787031620843e287f9013a074c16580ef098e44ea302c1dd01ca01e41d287bd04e601f4150805700b603ac9a793ad03164d1c98a88a703961e6424a83250f8e42fc3fc81bf0596034c35382c12285145614f911886ef1f84192837689a714fc20e429f83be01b40b6829f034e4dec0df819101ca0e941508057262a072c3e187c70f7e4d1c3fc879905961a9c84582c107621eea14fc16d03be01b49db936b00fa069c07281dd00f20a849c784d3008a4cc41d287bd04e6131405c80bd017602fc077851526924f34857829f00ca4e64018842d0c0a056c9159251247a0ef49ec4605a1a243d487c9109255e441228ac3a52206040428a815b249114567ad938f233e03949258065273200c422384312452493491d8605077a4a9c45080270a2a079a925c0e500f20a8402b877f0f0a1e1c98d88210f8a1fe43cc81d3059616ec353924b0ec6493a262c3a5008a03941508057013a02840c593150396204c24a87c30f8e00c49a193470ff24e643cc82cb07fa184c2629333090612147a3875aa66748a4945923aa63f110c2df939921634d140e650af81ca01e415080572665427e25c841689a74e3c0d380e503ba01e41508057074a4cc496087bd2122427c139805d008e4c7c07790ad114a42bc14f90b1266e4e4214fc1dd01ca01e43de82a100ae134c2de829f03a54c7e1d2807d013a02840c5931510264c7c018848321514dae07283a523ee3f0c02381dd00f21ef413981a70542015c9988f9500ba06fc9df818b031a02740528f8301de11ac80184d3200e056c80285bf03a64dac36a876320154e069c092baa77f0e9403e80e50542015c98a81cb092a1f0c3e393470ff21e6416586a720160b04069876301de401c24d9002a76f05b40ef806d27be4efc9f0803d01d6069c07281dd0542015c9db815904e609d4868934f01420e9498a8131275a072c24a93470f8e1e643fc861305961b3c353910b05824f2436653e1a662077a9efc16d03be062c9a78273276d4f7619292b8a77f03ac9df41e184f20782202c2f106b10b260ee805700ca1dfc991931b10421dbc4428799092a0ecc290840505914f6e1fb869b091d077e89181df23514f6629f8416a7af03bc15381dd00ae00a401891fb09060284139825b10f21f84578861326861e5c946939907fa47fa9e8c02d01be069c03b82a725fa01941ce877f27a202f43dd53d5829200263148008a7a712b427153c58dda1d6a24cd3c5093201848ff53d181c60a9c02b80650efe1eec41080c927894cce3bf87850f0e20843dd87c50ff20e7499953cd914a110c1ce93cd27314f3e1ce93cd8f761dfa9c8c0d5017e4e649c8842d21564f2e1de8533082d130e01283f4853f035402b829f00f21efc9b584c310414d2606a80bb017a0a7c22286d727321dfc9a48786a7931a4429153c78e3a1d6a9b1c5bb0a4a07349b18148a78b126c9e281c324114f1624a849d2787034c160920ca6f3185c30c920d26f247fa9dfc16d03be077401e93bf278309cc9d953b781ca07749db53bf81ca4ede03c83a50f794dc62cf859d02924dc40bb531f892a42b424d849d216242d40e1931ea6ef126c8058763200d4dae05d80bd053e1f1c3df93498ff24d243dd484f8fc21f8c9a387c5043e072c194c31d065120de9bb839a8a471a242ed85e90435075e13980a082db077c0ee829f03ae03840b6852320911eee0ee931b269a1e2610f8261063a0d4c1cd452384ee00ac29145a38c260ecc24a8401093641f484384d18a7e107a164c613083e41f20b6c1d701c2077c0ee829f00da05b499890c9037e0b2405e80ef22e6056c8ba844327321dfc98d934d043e098418e83530f750b2699890c902024e3c8a5804700fa03840ad9175059209cc05084d1063a4aec980878700ca4e6401884430b4513469c7914b008e01f499890c9059209cc050846b037e3bfc0ee84d1276a45ca268c0e1053e110c9cc877f0f124d3441b826109a20d4c8bd82c10f770ec41cd42c9837e017407081dd00ae0a7c03c887904b60b243f0936f26d64d0c9a3879d2732087c0d98431063a45dc8b4853f02ad168e8b9848322c5100e0ba87bb04c105b60eb938f2296011c07081df03ba015c14f807900da426c07e93bb005a1dfc3c0878726364d34427876f26121fe410f879904b6) (ReplayFast.packedGroup 6 0x4d1c790c3212575229e9d792ba91474f748754891a0ea4ee41aa82610fc24cac9b38159205522160d881a722b921ee0c5934f013a3ed4022818d1f0505d61aa81b106424a7c13040a5a24602947e8817520ba4e9c8a981a701ae00ac03287810f0a1e343e28853811a20a62c781cc8feb0e74409416d8f1a4c240b647cb81ae00ac03247b38dde1d6a3c7c6f109d105d601c80ed00fa02947e8912323523c848a980df0f1e1dec8d882b502ea00bc018887b230d05d606f81a700a601dc4098065073a1dfc3c2934326461ed43e281cd0f66436407f8885257205d40bb859b063a0d4c8e587bd83860e6a3d9c05d037e034c24a80690556473c05684cf264a471a3bdc2a90efe019400080030fc90aa61aa82a90f6a4d343bd800704c11e3e076818b031a4284022809d05223c843ad477b86aa06c40ba449985221d6a204c2a906aa0e843bd43818d320a6a12fc38101a5029689191a922a6029482e8039093203640c781a703b600d413c81e10116097c3c7879121424cac3e587c502b207dc45181ca814b00e489191a922a610248d881a701e2016c790807d007a09048c381db014a02ac07391c70166472c3d9815902be43648e480ff0a4a05243d58af1271a096a3d9c241230e4284194c037255202d2059c2b503864e8a052c241230e01f40d380f100b602cc05282ab239e097c850815902be43648e480ff26c61eca12fc1db01fa00dc18781d70f3e1e9c3da87cf0fb209540fb40a5816601f415a81a701e2016c0ed825f214205640af90d9239203fc1949363092a029212fc1a701fa075c3cf93090f6a1f040bb8585039902ce03e82b5034e03c402d8077031606349a7935b214209cc8c3815902be076c86c91c901fe1ef405982ab239e097c3d9d1cb0b4b070c267425f81fe069c29285bb02921eac3d98af110a6097c0b885a48f7b015412d87e115e24cac3cb8149092a1494052c0a501a51dd62f086888653069c03b805501fe1dd4410879b0806472c3df862906a6070c0e583292571102615483550742102482e818f01b21dea204c3a106aa0aa407887bd081242840ac90d9275e03fc9b64409881212623dec3a106aa0aa40c5818d267a42843f1815910324ebc98e477b834e4d7a36ac75715c9077e01981de89e70bac271c6970eb5126612091868813076c15480fd006e1f9493180b4814b070c8e5406d8da21e64354881d0fb500e6052912f00ee475c8d582a700ae01b401c8fe3266243940df915b034e037c204906f0056063c03288130efe1e043c2839d10421e343e287bb092a02340e680bd08d616dc26084e32409102606f81a7037e0a9c03e8409017a03bc90293d1279a42940ad9206881301f406f81a7037e017403b82a700ae10248ff84f310421dfc032939927ae10b4902440980fa037c0d38077054e015c24c920527ae02b4032920d0efe1024410449981be069c0df8077054e015c9e88499214a1e74410810126021dfc95d9399063a110c0ab8539240d1816080815688130a9c05884a927ae482403284c70efe184c98d8798815b06fc02e877a807302948ad805b2356475c0ee912f00ee0a9c02b806d266243940df803901aa02b406c80e720de481403e803d02b20574852920701fa063430291ff0f7a4644122920b26f210bc43c879904e61f6c050882909061b5420447bd806e02d40eb82730f3e02843b784830dab0ed48fd4605a25e456c852818d01fa00f403e91d7266243940df805b00ee12b428a9191048a482c9bc93c110f114560ee82a700ae00dc0eb879f26361dbc3cc83b30c26106201cd1ab225e4cc4872915b034e077403b82a702b20574852920701fa063420183530a2a41bc0cd81e1232201c40ac90a502ba481c28a906f006606fc02d81dd054e09149058605007247fc21788bd09e5181602b87971042226c98487bf26f2047c0e6855b117900e6903920b0e92125401c801f1122238228ac1bf00b60774153805700fa03ac28a91ff0072208444d87bf0c26073426385bb241100e60df81dd054e015c24a849901a64814160920d09524824263853f0c264a1c3cc83b3077a1f4c3b9803923f514560ee82a700ae13cc3ce882111364c043df861d2576072c906831d073a46f2279c495094e4f0a269c1cd011a13463c687c083bf09e405a41d7806e0c3c08e412190660fda052c1df014a44a40369159034e0e940908fdb03ae419c163c02b031e204a0ebc2a101ca069c1d2930d21c64b0485182c723ce0a7c0eb42c7914a056c8f441d781ca03bc268818b0396204c3e380310ff2477c163848303ad1346077809d013e09cc24182c723be1fd401893128243456489481212252456407282a1074a13449ee90e3034e063c0e587c30f461f043c6818f02b2428c07e803302db02342c9811e82430a841d284d127ba438c0df81a701ca01dc02b906700fa03ac0908159214606340e588a70f861efc0ec93471042462c0b682248243419c075807d05420e9426893dd21c606fc02d81a701ca01dc02b8371063e056485180fd031a072c3e187c10f8e1efc9a393190ff220843ec82c7092a0d64069880f05820de48f78281006e0482268c1a701ca1ec499187f90f7e0b1c0e582730316063c9a7906687af0ef420b432789721342090c31f064e1f24984805703b20c3c0fc82210ee604842e883d70c3a)))) (q (q (ReplayFast.packedGroup 6 0x51e03681470072029412e9131207200ac032877f26363c8212ed13104ba06ac88c425da262446407682a703ba0e8419092bb0fa61f5c9808af10f8a1e1c12d81cb00ca09cc0c580290139078639e85a90ed1051e03680a50072051c07680f5110a078483a915d242e063c998811d263e43ac853815b2431078644282a703ba0d540bc8260828f221401c80a500da0a9c0ee807900ae051c0bc826106aa41d401580650efe1e043c2931b10421e343e28799092a45740c7808d039a11ac2db84c1242e139c37586f1243e185c90e411f8f6a047a0bcc2a700f2015c3f08af126864d1c3cb806527321e6424a803100560ff43099077251641f20a3c039014a01b40f08147054e01e402b825d1e8605e48ae811d214e0114050837b07761dfc98d88210f32184c1ea921f0952129c90d84c724250f5615b84f287773d0c0328031102e48421bdc039014a01b412e81e1054e05e48ae811d214e011404e818b00f2015c8cb937d0efe1e1441087c5039a16dc24a8045013a062c031824d02b6486498f878f242d047607e92fd005a0634032877f0f024c6c98492bb068a04721bbc6910d11051e1ce814726c241d4163915c828f0e74153825d22ba4bf48538179028d097615381dd00f2015c1aa877b04c2062c3f08af126b64d0c9a3879726fa01949cc8799092a00c41fe861323324a2c8cd411f81fa064c3b78177011a047c2eb840109ee0f541dd41e1854e077412e90eb06aa1dec130818b0fc24d0c9be806521a200ac0f0425d854e4c320f0d35b205505e6139828f0b42465a0a3cf43008a0274050818b10261d6c0188487242101b60528039028e05e47d281e1217e01b412e416d8d8a1d92036c0b1223206b489f80f1037e016c1538241048e447c8a0816d099e02cc8a1913b0c2e01b212ed11901e206fc02d82b5054e077403c80570482447c0b680d30f1212540c5879704ba2bc481c827904b505b603e903903be05b20f0c1e1035244620f0c0f100b60ad415381dd00f2015c0f09119064a4aec3e987d726022bc431487c50f3a096c0a581cd0b3e44fc12081c3223e1e2413c807d207107860c581e120720c942ce8241223d078615381dd269e09cc1bb825a82f30ad40bc80bb01e203b407a8f7b1f6a400c0c781a706f60e740f082a886f7069c153807900ae072c3df882103c312749bb417986f63ed40d381dd054e4cc47ca81bf00ba0ad40bc8f7b031e07843c48fc3003e031412190090806148c1ce87bb05d61efc28a81cd02b640143a485bf20061bbc37586870da9148e0d382a703961f0c9a387990c26186420c8ff68807063c0d382b5054e077413982d904b61eec427878b06a6022c000840282f3069c15381dd00f2015c03e878901a605e443d4515801a00743cf878b1ef607847e181bf056a3e0c3f680fd006609cc201811d05d60d4c184839b04360cdc34a87510a462b941a589ec86f70a9c1bd80850a2a1aa40f082412296069c0df805b056a452c3c4815902ba066c8d08247234622f43a48441087610bc470919f2332466c94b928c8d5302143544515854e14540f087a28f53176c30447a384821e6e99890d08a2b063c9ae449ba7ba42421bdc37b093641240d381bf00b60ad403c86a90f1203140ac815d0336407484280fd0482091c82a9089117a1454217907c8da31a34355c6b10d0d1aa60ac93b88937016c0df82b500fa034c24a82a70936069c0d99177099e02cc25c917b22e645a430e87990fb6207435486d1048e45e224dc05b037e0ad403e82a703ba015c12e818b0f124dd40ce437ba6f601f4196805b056a0a9c0ee807900ae0dec99890c90f12070c883849b0f3a1e6c9b788510f8a096c0e581cd04e60e742de82eb27121b3c37586ab2215126e0e19107019e12a424d910b27121bac99c84e48f130a9c03c805701a61254154839d261d0dee43d8291236d0cb60d381af21910aa615381dd00f2015c034879d268e4dbc3c4425d80b601e403e934f01a605e61398495262d051e05282a703ba01e402b8039028e03c407680f51f4a3f9c7da8f7b110a400c1aa818f0f6e100c13082a9039a0004578878b0f2e13040464147814a0a9c0bc91311f4a44640d5837b2072051c85f825d032a05b60ac9094828f0dec81c911900ae0cb43d19095006606540a380fb02da1eaa3d1c32d223206ac0af913d07424aec3eb86290f8a201c0a581d30aae0d3a2cec2a703ba09e43d4437ba23206ac1538f5b031609761d0832103961f1c40d837a82f3029415381dd007205e4442840904ba3f9c7da83550fca0aa43db80010f16214a12ec2a703c242940ee825d26e63f42204c085054e07740c793b91f6a45741aa82610fc24cac9b38159219105e605282a703ba01e402b8039112222142048fe71ef63ed41aa937300fa1edc1308f95039a1f8c578805d0b6e4c843cb8179092a167480381c12556034c7fb82b7094e402a204c7a320ea102482447a3814a00e485081591fc60a9c0ee90a701fa1e8c954825a8f471f843d181d7214b09048cb50a19fc64cc48754fe383ba1f949b980fd1fa33f440ac840921353f4620490c89123029415381dd110a22447f38fb506aa09843f188192705224615381dd1122062c15381dd269e09cc12d87e126563f448ae818d214e228e0ac88a29fa3062c7add34f04e60774153825b0fc2) (ReplayFast.packedGroup 6 0x2ac85682410652467a0bad0b50c3a42aa0b9d09b04820ca48a5402983ba029c055805726ba039c9c482410f3600a412393312122442405880fd006e1e7c98d876f0f320ecc3098619267d00a69988028800b05d400280a503ba000c055817302f24cc40ac90ea82f30774055835526e609843f1881902b243249d783a1263905d605281dd000602ac2048179209241d40e3817482f3029400180ab000a05e40ee80ab01aa21ec139825b0fc24cac45181dd04b61f849a38159114d001605281dd0006029c05580d5007200140cb829f0552429c8ae80fd01ce485c1209197007a077402b8037016a075c139879f01424c6c3b784830f320ecc908861325120ed490942a983ba0d543f2826101fa1f8c84d881907420c8498e429f84ba03f43f2907501b2457212ed09b01b240720fbc1dd0239065e7f387b91f0500160ee811d000905e60ee81739fce04761aa8321068101a67c1818d1f6900a6864818d21210016853818d22b9000e0528039000a44a40148003023a01a4833802b00ca1e043c2878d0f8a02348ac81a7105105be35d876480d3047415a91291e5a01f4076915900d24df4032918b0062205c8ef4069834e01dc02b877f0f0a4d0c99187c527ba0734871805d037e0dec24a8069055e47bc05684cf23ce16f48f5411da252062c0b7811d20cd05be8948f2d01da0a7c24c809c800700a40029129014a00e48ee82ad064206c40019067005601943bf87810f6a4c6c3c6821f000e1f5408ec18f22b1000e156832100da462c9ad818b22b20e8440981cb00061e543e1406d83b24df4985821e80530014052803900da3f6c894811d20ce0904123918b23da05bc8718029006a076403b805701fa0c3c0c980b10f3e1e9c3d2876f0f9e1e441d981f9011a17b42f8846b23be010c1fa416f8482462c01a81d9048e47b403b805701fe0c949ee87ab0f621dcc98083b3043e088c15786130c3247bc8f1811f8976106208ed129023a047c0d39158823f3f6c120918b00fa0ad4078811f06f605bc014849503b20ad403b805701fa00dc18781d70f3e1e9c41087cf055e07dc8f782730d760baa0b7d159031a00a20a3c2f50629047e7ed824723da09048c581d900fa0ad4078805b21c603fc19293dd0f561ec49849301043e088c15786130c3247bc8f184bb01a6070c8f59159023e075c9b190a302be47a208fc07d056a3f6c078805b0976034c8ac81c3031a21ec85182dd05221b340af875f0d124a6420e411d9fb603c4894839d05b2456443d934f034e072c3e1819d26564f740ac90e280db00148ee80391fb644a4052811d00da0e848ac411d8482462a058c0fd03ad01b619082ad03b2087c3eb8629100e4d9c1a690e3061e00a60ac90a2800b029401c806d028e0014014903900560ad415380650efe4c6c95d8799063a184c19290bf037e1eec1ce9119016206b489f87632286187489b853f0972055c011841e816300ac0cb8812805303b40028eef005202c43bf937d00ca447c0188817226502c6076807d056a0a9c98d92bb0f320c9488c90bf035a0dec89f84bd0972450c30e9136805303b403e82b501621dfc9be80652732447c0148031051e0284899848322761114121914081630a9c03c80572636208495d8495064a0dec85f4005823a06cc0d382a703ba01e402b8005065a41248bb802b00ca1dfc98d934d0f32098430981730ede1d8c1d9917b0c3a0c9c8b44005823a03b403e81b3034e02c40d282b5054e0cb48bb805d06f6133c05984b922f645cc8b4861d085a00143cc411d84ba0ad4153811d017603d408f816f005600b48249083203a4f340ad908482df0774153817904c201e402b80650efe1e1498d88210f761f143cc839d27620b1c0e5908302de168c3b7411f854e4dec1dd802b058e4f3c032411d83ba0a9c0bc825b056a01e402b82a90efe1e1498d88210f8a1e6430982c9037e1eec1ce811d006200ac0169077209240740e9815b210a22942dd9083210e4a343b1907d094e422a08ec2b503ba0a9c0bc825b05521dfc98d92bb063a098416481bf00ae01e4410849506f6006c0ab85210f760e743cc872f0f0a21243e2878126121e341ab811d058e09e408f909b02b645d48a5824322f2111c3a485630b1a159208ec2a726361e6402b807910420774824811d0396074c80e816f02b61dbc84284010b7641f429f908685930a9c13982a90efe4c6c3cc87850f8a1e043c6805700f220849bd83bb059200ac163818f0f360e740e6808d05d6130412193890dd64cc4884861722150aa60329399055200c4015907726f60f54121908887ab10cc223844520fa421484183bd0a724a1a164c2a700f200bc13c902b209203fc16442a9a6fa0194015905484bb0ad403e80ed054e015c03c825d0efe208424a837b03ba4d3412d827304c20d4c3c287c526364c8c95d831d07760aa408e849a85530ad403e80ed092a0dec022809d0316072c1ce82eb0736070c15443bba61a43221bdc05d037e034a154c045110602840c586970eb63bfc7728f5d039a03fc9b8425da6fa01949cc8029006200b407682b504ba4d6c147824303160284154837b245a3d7c40b437b80fa111c222837b00ba06fc3c4815b22e90dee153930d26710aa685990a9088a4e4a12ec0ed00fa0ad43cd914b00ba06fc0698789092a062c15482d90139)) (q (ReplayFast.packedGroup 6 0x2464529859511992466060801b02ae2b5c316895f1232030c4b3839b1566078453f49678182006c0ab8ad70c5a257c48c89670b163b940b44967916625cc0b88add0abe259a53fc8b314fe05c456ec07d00fe2b7484b4ee5868e22bc6f5c31b1bcf09041d84adda236065481d4ad78182006c0ab895f15a62b5c2c5858511a52b5e4bf88cd068e24e409c859514a52b4e2d485c6958713a42474ab38b160d2445c4a7f92e615744c2495f80fa01fc0cf4919803603040ab8a61116a29fc48c878f1379246653088b5156604c448c834712bd2ace53088b5153301f403f819a94ff01f403f815b033529862c589b0946b1ac437b4a11832641324c7c0490141251e0a984f90a3215142a384b92515241e0f681ef0e35103625183b90c3a1032424c0ff1091236609a831a914f12ec20e48a58de212b427248a385620a1444cc1e504d12246327864b1bd5221632286490c82379a2fbc5d30bed220e36d862b8efa2272299c4bb0ec90f2629983c90eca18ac20c487b8cd6115a045d369011521e604082bb01a5214e3488684909f12143cb484d821e4bca424c055265120c602780269053178c3a1871a903b06e40848156903714cc40cc4b908391e9e25987a6902f06ec1b382bb07351fb61b392a28fcb0a443f1c0ed01411f861be82fd06d11f7e04d81a28fb70ec405985cc8fb317442fa47d590ca21623e3c5d126811eee2bc85c68f7304c418b47b782720c5a3dac713062d1ec608181808f571a343ad47a7878a10623d2c5cd0b8e0ec405983ac8f471a743ad479f90ae21c22c1c1f3062911de34a86fa87f309842c1847687e30fc400983f88f3711f4270479988fe0fe23cbc0ef01411e5638b860e8f230f742f9478f8e6e4b2a3c5c2f706dd1e2610b83188ef70bdc18c476f85ee0c5a377c3e90a391b560a986d38e8a152a354c211063518b627c851a8c530bd418c45d790da1f9a2ddc3e90c1d168e3a2815306791686391875a8b3f176c341459d8e1a1d6a2c1c86d106115fe3a281530ad615122b2c5df004d158e391825c8a470b941d845158412051a27bc71f0f5913ce09e851c898b177c2ee8026853f2a6414f884d10e61314569826115861c7c3ad869b0b1228d2170c07b00f219c2168c2d105c10a7e14f8a610b0e2a62273c6bd0d76129e069840189be1722196c6bd01a50a7e200832d1566129c390829f0eca1724371875a853f1c4c3908401053e23643ad86970b2e28d214fc72100ea01e43ad86950d320a7c561890710ea1fbc14081f303ea251c268c13f0631133e099851a88030cb455984a70802131454c44c7858a09fa262c5890b0e28d453084c18d224baa254c379101d129e03b807b0b3216a454c8a7f093713d42c1440195a6126c51a8ad7094e1c4438387250e7e1ccc4c78add1532161c2008a60894f0cb455987690eca0b04204c6cd09621722201c2c10d9910062048403112e21bc200449b8b122a6224cc7ef050110263288a1088071d2c2a683470a3604e44a3440184c21eb456143fd8cee1d6a1ddc2df07610cb6196858d07750f5638f875a87a720241af43bba5d629821abc2f706d10d56178835e86830794135426180f601e4130432d80f601d403c858f0b22163451a88d914c21a7c348869b120e2b4c56185d30ce621d43f7828103e607d44a38329827e0c6a193c89910e10b2616c83aa855312bc26f80d2853f01ec03c86950d1a2b0c56982618ba619ca12ec6930eb507de03d84a31041077e95f80d300fa067a0e5c1cb09a2022a0ebc049013d0736232932f08d1071e2f08682832f422c30e907c82f30adc37584b10d9905de34f849082eb16d439e876682e70c8c982411d85d61ba412640fd811613440e640b5821e0bdc0c040b182ae14d40b440a78d1e1312052c7070eb500e62f487de805b18ac316871a80530ad4175400587920f1c38d4003800600140148fdb01be4562014c005000600e48ac80e723ce03648338f2d01aa00f40bb40058006001406f91190006001406b80df2092000c00280e301be035401c8029008a3bfc0bb91728053000c00280a5007200a415a807d01c6037c0ee80a70156035402b909b22e603f4016935d037e02b4444917b22d218743cc88790fa609cc3b983b522c601248e640a390660fca014c003000a038c05380ab01aa029401c8029023a03f40fb802d03ba015c05880470092465c908830f016a09cc051818b02e6075a051cf43276a028a0b9c79f0f4e4c243b787cf0f0207e41e9806a816302c47a1875a823b077408e90a680d312b420c402983ba047490b4005800600e40028fa500523bbc06a803d2232039c0bb913a805340e406c9118800b000c0528039000a00a40ba817302b201a20bac02902ea3aec02280d51f6a039c801817781621d6a0bac15901aa01149ae80e7271246dc058c291271500a601480b102e73dec06c8fb481630ad405480ab2772097407e8069037e09040b980d920aa02c43cf93090f6a1eec3e08177073a16140e74173a092077c8a54069a6f603649ae4029856a02a405580d500fa00a47c180fd00d23ed4073900326623e5402e81bf015a02cc444900b200e3fdc30e87990fa64c642bf817680530354055807d056a077401481bf02e6039c0bc80ad11121b4c139825b10f21f843f1934726424aec18e82d907360d4c3ec817482f3) (q (ReplayFast.packedGroup 6 0x42c49be50c9a192110c2229244a19348fc2239242a18310947f650bf8bb2182a44fc7150e1e151a226c44d105a227a0e4c8dd039227ca31cc5d10be518d631c870f0c6942be0d49114908f00640058846947b1c7c3ad869b0d2a28f2377c4f90ddd42a634f809b0925426e39d909a909306bc42450a78e7a42a27e8c1f50bf11d3685390bb0c7a4a542a68fd10cba1994331874d156e15dc2b88a83099a295453b8aad156213bc1ee8ad58ba24b7c2f9885b10812a0e00c800b07ee018402f805d14ca2b2456a8a8307ba0ffc879832523692ade85789808e9b4a542b885772176198c32e90a70e9a153402f805d067e0bb455b8a5514ee2ab455884ef217d2ade94a85771fa2429c85d8665156d42fe2e88704a14f429c94a50bb8e661d4285ac6950c1142ce27792de956f1334532858d156d42be2668996a15b1ce483e50ab8e6e42a6030805d09f2151a7e8cfd12529429e2bb9076a14b018402f805d21fe0c948e150a38e721d42850c00b002e1a6c34f821aa137018402f86b50c7142661c183aea12b017c02e839105fa0d0a849c69d042e1e563ca8314a1231a6c2d0507d80be017417a833e9fa31ccc030805b0032002c2bb85710ea241f43b28fd1201e490433183f72462109c83b508b8b1a25ba844c06100be421e2ec8636a1070f748da507d8196031c2da507793fa163450347058e5a1c1496f505587fe0f749114fd1819602e47e8504d80be01741c48338a08b1c5438c81f0a05b0764813c2af04413a060f484189ccf1784345458188fe0efc23042cb8e7e1d9a0dac39f059505ee2c0817a82e706d407d81729cb70f3438d4e2985660a1c0f5826a9c031c8c93c4d3f81a603bc5fdc19f1503068c08192f292e725cc3d081e10b521c9c3958a810acf159c5694a8185822a042c485871bf633bc5348a651c9a0e643648a878b92136c0694a818582341c7408aa11c6a2a941cc86c90b26034c8108e0c92e71ca472d87270e52399c3958cfb12e60e5c1cc839117f616b45438a8301a6162470085870b1638a45bc8093257e2a049794bfb950e2a0c39287650d92034c2c490211c0125ce39486fd0e4a1bfc39587271cce2a1c5418cfb0ed21d9c2d785ad0d461b2c35f80d312e62fec69f4e6b869632025fdc2fd150e2a0c1b48bfb0b1238025fdc0d309b62fec13580950d3e40b25fdc231067525ce73585891c02411434f8bfb204e25ca822c4db1cd6409c4b98bfb012a40b60e6848ea04f05ac0b892bf16f1408626d85c88dc31ccc96486e10ea9407635a901b8e761d92805c7270e95401e27c87450e35401627d83f49fcf0f747f1c5d30be53f0e39f83890ed13d760cf819d008a02827a1c2fb025a0c62540c12b034519b635285d50cd9298634f809b05311dd604180810ee9289e38e87a29343215c440495b80fa020434e8217053522d603e808105b2082414a40038006257c53088b48a5f20fc29748fda1e20c8486f400380063d6c47e4939810601f400f800d27b6122a47ec9390cd32aac4af858b11c1000e49c80030bf72afc2c28aaa8afb163453745218e764bc2246c95b02322382001c95f000614847e189a1123215f43a9848d118d15f62be8f4311a515f600185211f86268448c92d7091b0314060807f14ea16d47f340038a42268448c87330afa19a42fd92d71f864b2c041807f0102000c2c0857700fa3d743a88599003e003447e88c7150202240538a2707ee1a443b28fe3091919a62fd866925ae23f2334cfc3010201fc12c92d7118e05c48908325217517ee96b8a748afb1ccc96587510b3219a43b285fb0afa2a3c376c58d14a519a638e875b1f8603140618083010201fc00186690e661d943a892cb0dc21b342fd86550dda1a8233ac675205a11b4813467588de11c487b452192be1482163c1a7058d17ee38e808300fa006c00e807f03421d6c7f185130a2e04fc370848b060e1c6c33a85fb0d413f0e061801d04663f0c7d2c7350ea1148639992cb0aee1d447e18521018a03042da89a1123201fc7d288c514ae294c2cd8fe782e2430419291249fc7031405b8fd18dce13a27e1c0c3003a19741194fa58b1a3e92376c0c5016e020c03e801f001a3f0c1fb848b09221bb42744fc3818a02dc041807d0d36197c5614fa58b2a234a4d0c9a112fe16144c249a192723d6c4d04f838ae64a527adc7330f1f15e4965456d8ada1e3a49cc95f127222cc2c5897e92733d6c48c895f1f063f0c1a3858b151e3e9449c4fc39232234c1a388af1f4b15d409c81629f07257c7c185950b16294a790c0830102029c03e801f001a3c827c1cf8311893c863488f209f07161c46646ab8d1a1aaa7aed021064a40ca7adc07d00fe067c2c8858511993d0e2c688c482eb05d43b54f2d8e2e0c52772c6971dc93c861fb84909dff165c2c58a2a85bf01f404082df14fd3bbe2b3862c9dcb020c03e84d9091d2b762e985f492db02044b68add031e064c84c4add92da01f4040901b031a411248cc91912be006c060815725ae2b5e470858b15552ace03e808105b20a6253fc699053125ce12c835f0cde21ce439880e92db01f4040807f206a445c0ca909292cf0dcc4b646ab8106020435549198036030448c815712ce15ac4af89730b0e23124b9c58b12cf006c060891902ae15bc4af88cd0b222a3a48cc0c10036055c4af8ad70c5a) (ReplayFast.packedGroup 6 0x16545ad531596e6165c6fe53139ac2165c59a530f86963162986d23b18ea4c269548d7aa47748ec90d52a786964a9a97ec3451a254bc616e820d052d4b061a28ce0a5731764329860aa38f12ac8e352af87221cfc3b452ad8696359a231c3c50966118a955c34b19e14aa61a28cf0a54f0d1459252a5868a34223cfc64d0f3d4a7e2ac874aa5371cf438d5299895613a2946c0bf08d14a2e3a0863aa5130b7437b527d8256009a936c66d064e4812931c64b0c9e3152928c64b0c9e2d4a927c4690956124a925ccbb23454926011846889e70fac2795241868e345a42bc87110ae3f8a8dec6430ba246c2878d0f1237a48f64f9834712c148ee1a58cb3868e32ca65dc34b197548c66d183491a2d48ae1a38cb6a4530d2c6c6521f89fe009a90ec3491879486e6198349182d46668cc8c3aa43347ac61c52178692306a909c3d10c7a3f8a908c3cd08d11db61c8873f0ed9482625b82bd2411483639d863aa4170af43b5520984e2009423451e7a3ce31a2903c34b1b214816322900a9b530d2c6d451ff8aba157c6f051fb8ca21d2a8fbc5d90cae18c28f7c33d037204240c151ed869635d28f5c349183947a61a58da2a3cf161463551df871e0cf28e7c24f050a09328e6c5570ac236fa447c5010e351e7e2e9879f1fcd21de4478876a39714040aa86d2a393013c1fb51c7896e1bda8a1d14302cd46f61a591b7868a26723cfc79f0ce546c61ff861ea35721a44388672a353105c31d51a39b4a0d1468c50f9869643e28d0c3451a45467e59e8349163d466e1a58d809b0b0d2c6c251998692307a8cbc3451a2d4646720834b1ae1462e749834b1b35461e1a58d96a2f70d1c6855179868e343a8bbc8970e9545d63268fe699770d1c65d42b98ab6153c62441eb83d60ae413851738e661da27b3c55b0aba153c6e94cad988230941a48cac9e0b3c1c7b585bd1ec516fe535834712dd16e67b385b90b7e3c1287cc347197d43c648d89570692244a7b3cf030b7a3d9a860c55b0aba315a858cc130692315a29bc0df21610f2629b83c881fb036407e40b1838202c2269c0d909a506d615181b4928f15ac4a3503b8e5240ea6f6c4bf1bd9077602b81dca00f10cc86041b3a1e243e20bdc1b302f52296390900691231904448477381ea2292250c059094100ce0198772a2cb18fc3ec408f81ae023a8aec61d053d167e347859ea26f06f489b50ab8ad242aa7d2c67d25592b1e15c927c945316142c78a2888e71a5434b86cf08e628c2506c0470435126613081f509310d5603b807906a924f625e82bd01a524de25c93ca924f07d41404909924e24143478908924f1a743498ac68ce315cc50683e113fd126624c887488e711cc03a8079147e23dc34681f514760a042eb826088e71a6434f8a3e87f30bf419d435d924619c44a9847300f601d41ae8927099624dc48e82c511c61a743498941129e0f6c1fc493788e622a616183b086bb1a6c4a08691129e098443a881108e619c44a9869f11c60b1448e82c3075601dc03c837107060d7448b474f8e521d2a338c6710d2a250434b89270b26163c496893d1246193c3218959053e15cc3a746718d1a253c34a894104c221c442b85d30d2e4594493447380ea01e423989530d321a3434a88e3129e250413088750fde09fa239c8a900e601ec03a807922e6253c49b8fa5053e11cc33882610ce61a8c4a085cf0e76406c34e86570c6618c43b3822d227612e40e180d323b603b4836447390de21fc43a87ef10e2215c49b9173129e01d403c827f11c61a7434f8941124e174c23985f29f4b24dc8b9894f00f61a948ae866c926f3e944a0869b124e162449b4fa58c7a18fc325829f1f4a25628b9c69311c601d403c827f0d22249c34789410fde221c8b989590c961b7c2658922a2e71fac42b8691124e1a3c4a09169053e174431f9164a2d319747d251658be60f6c491447388e61b7a8b1c3830ecd45861c482caa2bb21bc43f86daa2b70c9410f51598e2e18da8a9c5db0d1e182a8a5c719067d450e3028168a23712dc15e867f0d99087e0ec821e96b3161c5ac503b8aa613bc2984b598b2a164c5ac4a11a076284488d50e58c9a191c3288e98a19303b414782ea9bdb10b488a488f9bda223a43bcded202221dc80a4deda1ca43226f2c63f0c9a192c6f648859bd222146f2408ba0f63fcc015808aa28317e489fc9a10db50ab60ec82ad043d44f62f2802683970ef494340af815e02ac0c78279006a072a89dc1eb2549022e06b808b00c944de08892f2a267037c032512f8d22179c22e8682a24b44946b885531b3d44962a785571af543de024809ca04f18748134f9180ba3e44213842d21ed448e38587070a95403e210900e89a700cc269511f81b2072a88cc93107fe251281dc195031a40ea88ad115087210fc9215115a4461114913510b887e3d123b9c1952215077603c81dd0ee5442e06c808c89a7065426951098c12441e38a851c9f633ec47db84211f653e4602e805b1f2210847cb50c188564302315c62b0db1005600a800b0aea050a858d0b100c9441612c926ca1ff10bc21d8fe8a1f343e49128447244d43e621e843f248943c62138433086248d2875cf5308723d12872c431085a10cc92a49478e8a251a871cfff08463fca86fc6990eb511c680184711ef9425639f9094a1b345842169164a1a3))))) (q (q (q (ReplayFast.packedGroup 6 0x52be33082130c2133ae395872719d552b62ef82010c1d52ae1a38cc4a94b344c2ad8cd4a6e752946b850c1a182315c64c855b18e94306a5590c126e552ae626855f18d552962b08d50a937339c2af8ccaa39b16347b3c5871b152b0e03e8083016e03145614dd19ba23d9c8e6949aa93b161471a525ba4aa460c2de925aa4fb49f41b44dd1a94a3744a4e54a98b0a38daa53c19d103a058aa52ce251c8215646e14dd18aa6157c6e854a3882e18d2a50c05d00b60592a4fc07f003a5072a4ecde30aa2398aa4dce2b0aaa3732a1cc1330aee50e428d54998aae3122a2dc733070651d496484bd0b6a0304a2d5497896a12dc99e54958baa1a943375493a43232623b6c76d29230bdca47c13f062d1db627b876d18b952362c28c4a98bb51f462e548b8ca23142a42cca90ca2314aa41cc4d0ca2325aa3ec58f0b0a316a1b6c36b06da020493e540b80fe02041b6476da8161db41f48133281a0e0c0d183af01da263aa05c76d0e3e502c3ad86032175518693e8027285b05fca0e540b8eda0fa41a59430a71702fc2da52978b0a300293ec303060a009a3b6d2d1290a1664a0587330e9a1db494b94610a3a04f409580c5096a12e40f4927d079d1db627b94850eda4e2ca3e83832905502ea05940ea58f0db41b580810e264b1aa05c4f7290a1db49c5947d0706502c1a5834528595216a42940ea9130e0c1d65487899a49baa42c76d27161c44a3a84f72907502ca40c345284150b6684858919c150862c7858519b5493e92784908edb1c7c17e83910e7e51441b4817d0eda09aca1689068edb0e4417e83692842034415e876d28fa16d429a8518a7174e2ca07547f856209aaa30c5b512be516e0de945aa7174e2ca3e8383285a51829c5d40f0e2251d49c59461a8c250cc97e547d89f251f2963c383258e0db4a3bc2bd0ecd33d6394872b19e951869689461281d508617e83910e7e50841a15461a8ee50b4a3e838328c151f638c871106d606f42da84bd0ecd51ee06885b4a85b1c643888391285951dea3b940ea8f30da47d2871aa8ef1c44a3a946127170e449c5547587061da2a39c58f1c414a5e38f83030bbe1c6a32ac655252d51c609981a2a8df1d0c11785d90cae18caa36c3471a0d51ae3a19354a8d30d1467f546786fa0fe293ec7150bbe177493e851c8eab1ce42bb8754a8cb13e42b48518a8c74bf4a30c347069632e2a2fc6370c66517625d8416a8b703340e192c6a8b30d14672545799fe162466e545585fa50b2a19c57728654cfe1be87e10e8a4cfaa29c65d252d514617e839106d5513e17e839106d120ee41d8880a89351242c6859116dd513617e83910e7e50b2a25c6a30db5512671e85951719510ea229442a88f0bf439c942ca88b16342c28e32a8874ee471e54419fa250fe4d0926ea87b198c85d543b86fa0eb2a1cc71125d950de1df8466a86b1fa444b4c95992a322a9ddc591277550ce099851ea40f462c2c29206a86350c42c485851c2950c673c858f1c1d50be3818310a85b4cfc1b4542b8e86179438d54299cfa161474652fda5fa367aa13c04501da0272952d2a51b295096a118e790b162e42a11c5850b222e1a62ecc5d0b123212a10d13b06d1500e38a87112805507e2c28c88a83b0dbc1b582bb04d5506e64385851921223644694198692331aa0bc34918255056a0a8b050b163212a0ac5850b222c0aa09c3472823342c2c28d00a81f04cc28e540da81635942c48d8aa81716142c78d62a813193c2b085f5280f49ec3a554059672161459d5403846218eaa00c72109c54ffe220843b085e488a9fec3d10a391e962ba87a4a7f7164446e53f98cc218429fbc5df0402182a9fac6950bb2194c30453f3826e009a9f8c345177d4fbe3a0871aa7d74fac5b1858f17214fae2cb85911c292d769f5858f0b222d729f6d3ed1aca165c59d53ed8b1e164459953eb9c22165c5c453e9a7d231742cb8b04a7d3163c2c88afca7cf38c42c48df6a63f1a5498f53e599ca161467353e397da16145f753e199ae16246724b69a7c216142c58b68a7c338b42c88b66a7bf35bc2c28d70a7b716246b053d98b1237f29ebce370b0a39029e8cc690b1231629e7c3451a094f362c38e84a7971a5c9e353c989de39729e1c69507a94f0631e90baa76f16549db4e078b0e164c70353bf8cb618c29ddc58517054ee62c3858d1ce94ede2c3858d16f94eb62c393aca76b0efc8e453b38b0e39f29d8c34717714ebe1a38cfea62f08bc98b53ad8b26316a9d3c58d0b0e39e29ccc5931c1d4e4e2c3858d190938162c385930b1a38129c8c7070e1218c29c7c3db188d4e362c98b6296bf164c5af538b8e221da29c4c58d16394e0e1a58b24a6f72274435861e8e5f0bbc39787788acb184430583ed0ac94de61a38ce6a6ef0b941d553758b2231aa9b9c561188d4dc633086faa6df1d0c19f536d8b1a2e429b5c2e701a54d9e2c68b04a6c71d140a98544a6c30b9437b535f89b217229aec73926394d3615e8368a6931364379534185ce0b54069533fa2760fe27f3c64f1fcd4cf63998764a673199485d53378b2e37d2999c59718b14cbe2c98b32a6530d2461d532586962cf2990c7130ea1396e1e58e5aa63f197c379531d8cca1d4298cc2fd06fa0daa98bc74307f146468c88c6a96b72d6c98b8b570b1e2da298bc5910b2e37ca5adc5930b1a) (ReplayFast.packedGroup 6 0x5f418185e528c202642e485ad2422068c02685f6a67f13c427a8e2aa58f20cc1e685f6a33304ec18b517d8cba1d428bdd4790ecd3d9e2fb949708d134460be87110a06006441983cb0bee1db61c9947706d117de181848b012617242d680d28607136c26a80d282eb05d43b683030bee3a34688876d02ea17dc1818e8d1ece32441a583471b2e50ec6854f67a91e4cfa688c2f705fa45ec6484303a2fa0bf417b830302ea1db465dd41328351f862c68d72860b32ec8cc430382ea17dc3b6942882eb05d43f0871306064b44963430386063d9c3f082fd0bee518a181c7e105ee3d9c18182fd29124862181c5f71ece1f8438c817515762afc18283031a2250c2a3ad12519cd47ae2c28d049ecf3d9c96891eaa7631df4a434f678fc21c4c9638f670fc20bf417b91798b0a485a7b3c5f70fc23d9c38c8305060645e2963c383258e51d4a698766a2f31614a188aab154e3446279802707c6503a3f0d49322fa3444a8685f71d261f848bc4d11a67e4b44a88917d267e5434a4987e1276207d41a395150c963444a009456aa2b33d4a80854d2a2704cca535511a67e4b44a49917d0bee301c0fa933f1cf2398c27a95131a261cc4a8855138fc25432a88c5d305de208ca18885f28022b74a87ce950c9a378aa86d49322fa17dca269462aa171d0438d913d8bc644f2114c5e5045218daa84d42b004d541e63c85591899524ea44933f22fa17dca47944d292553be1f1851ca2fb1614a44917c8a5f14bc44a517da89a45f43dc9216a2fb1614a83917d070653bc1b45507a89a1ee4a8385f72549541e2fb8c8eaa0b07fc1078026a9df0d9c1d652c1a58235aa9c9c74525cd4de634b8492a67f1db40ba8f67267e532c6489379068e1f84685537982ea1db499f8f672996461e8c38c90a67f1db40ba93cea5fb0d2c6364f6782ea17dc3b68e8d0a1b163472441758a1a47ac97e93791ece05d499f9392a75f4c1c3ec53938b0e4ebc9c94f67a3d6532c9bc92fd1ece0d2c9c95379a5fa14348f594ef02ea31ac99f937882eb0e0c963817d02e953be8f592fd1ae2532ca8254338c964fc6a199260a5fb47ac2fb93a71c8148ae97e8c98a3d716348f55217a4560d2c90b522ba45630da5e8cbd127e22ec28d0d1a1195552a635a901d0dea02cc37952c1a5823192a2ad2a5191d4aae2d88764a4373a1c2718e0ea3d714342fb91eb2996486c99f94e9068e53ba90dd21b0e7a5154659521b872232ce65983492556305a659ccb3186547ae2fb94a8a3230e44a2a51258b0e33fa286d4892996486c2fb9191224a14341a5944d0bee532c90d9191224a47ac286c5f71d26301c7318c9903ea1434a268d128a1b0bbc398850ca24b46446cf8bcb1b3635fc61c81f5224a1ca4a8086410c9636646ce8521072232e4177850caa0b0d2c635521b8b1a486aa81c6bb0b69486e2fb94cb2a0652a4a26834b2435540e6bd8d6d18662f146bb91250e5207d4a8086410c9635d46bc8521072232caa80c74b24f62b72a7fc83f1129516e1f0945aa9fb161c738545b87ba36da2fbd2d70bed1b8673b85871c7d17dea2d86e08a1b174c277877910b21fec2fb850d062150b6010942ca9f32ffc2c38bee8dc34bbc37054e58ef2216456e5469a2e653942da46e18dc2511c96a94f92726161ca3454f9a9f231aaa7dc099034553e667383451ae153de177873110d153d64168860a9e707cc18c54f18b0a39eaa77c58d27c953b62c2858d17d9537e09985770a3552762e9866ea87f07d4140943397522b72909c1f51fa20a045d4c7ef10c51b8638e876d0dc21d6c34b8ba9258e0e0c0be92c928b6537c351875329d2484c9f1c58d2939484e90993cf8b1a53b2909d197099a193436c887f0b1a4f8c42d81f515ba51128cbc58d0b0a37025d4c6e10e3a1d6c34b94470eda4b545d493cf2426465c6d15213a42616141a28d06a79f1db438e94470dc21d6c96a8ba9279e50cc1a29410a86716146c653cfa4264f3c2c28345176d4f3e0fa82c50b0a50cc266864d279e1b7a909c58d0b0a364465b8d6f0ba60bbc96881330aee484c6be851b10b21cc4276877897531a5c5d4858519192ea6a0d94e7287e16145d4543fa78216342c28c691896322c266943f24254f3e43f885b15ba4f3aa74c58d29d153b62c28e2ea9d7161471854e98b0a31a2a73c585186d539696484bd22e5520625b8e5b08d11b863b694810706516c6f9871d0ad21d6c37086a0a9bf0e0c0ba54818b0a163ca2394df2902358aa71c1f529c3190c3ec54df8b0a163ca6ed2d518b550ce1a28cc8a42715dca1992130ead5366a0e836f00425362a6dc005083d53660128503120d535e2aa8c46a9ab0ffc9224357869234420bac35702ea09ac0f2926a82eb034415e8174a9a705f4a68c4bd0b69533e39d8766a99b13fc94d54cb85ee1ee2232c4b508c95326108860ca98f13fc38d44ab89561192a62cc6b0b0e3212a61c2c50db5511e1c8944690fb219443e54c18b26384a3b6c76d09ee37caa34d4691b1552fe2c6858f18b152f6a5f94bca58f0e0c96354bf8b1a163c6fe54bd9c82164c70a54bb8d461d92a5cc3451b1152de2ec860ca5731a5495c4e058d2a18426f9ce051be552d61a28d5ea9674eb48f34e2d802200941f947e18fc244ec39f94669be737cc2c785851be137ce6f985891c5952c66d9858f1b85)) (q (ReplayFast.packedGroup 6 0x1b2c2d793a2997f0e34abb80f322852ef680e86b50a42194c05986f48dcf32fc7ad8d232b0212fc87c8d0518461b9c2a685c30aea15bc6768cd119f21ca45de95851a42227435a84d91056346c66f864907b2497a373cf5b1a4656045698cd1097e33e42ac8bbd1a421ad43738d1b114e1924a6a4d059a0a34843d08cf9197e560425f90f9184633445dec7290ca215643a5889d0efa49bc5de82090636544409c8b210b2a33b2682d58109b2337c2c48d04ab1701341f95581ab021732ac4c07101a556062ba958119d9561e2d785c8ab0b1d2c97186511a364074690558383e617e2ac0c5871a0955fe34a86610c1555f62ba851a865b1aec196557b841249aaabcc3ad2aef0e341c580d2aaeb0e2c3b382b7075d55ce2ba85c6aae30b4c1d4556f809201340cd556d8d0a2b1c31d556b80fa020c2484ffb83663fbc7fd90148f4f1e9c0348488aa4b5474a9255698af6058aab3d1792aa955960a6833eaac708dc19f556185aa1ae437c4d8f9b1e16146cc555f8d2a0fb4a57555d8bb2556a8f1c25923c5556e3a1822f28bd03ae07580a0aab317741f38608a7b74f6c6b185931add101612c8404aaaf161c2c98a2aaaab518c90c55538c22182c2ee83f2aaa31a541f794aeaa9f1c5c387833caa9b066c0b481610ade2072a58d4b10b1a164c6db554b8e8618daa4dc071049d4dcea4d9372aa370fbca8d554989fa4bcaaa3c133153155162ef82050c15550e013817f06d9531e3a294c6a753048c9d45541826615d42e3819b226e146a414c2f5105154d612c827ca91f523c2a9855f1aa54f6e2c393daa3b30f9c27d851c911f1d04447519380fe02041b7518d825e0142838c0832a6941ae0e1836aa0af415c8ec907104f2464a82bd05704ea09ec8355057a0ae09dc8c6553f978a16345e554a3856209b2a09d413294554f615882b70d0954ee1588268aa7309641ac553783764bcaa9ac3bf004d052607d8148aa670aec138425b8cd6096a1e5c3cb08c154c609f851d2a5f1c6418b552d826654ae2ba851ea937526c2b0952aa79313643cb520189721062424c52b109147f6979819c9fcb3f948fe842724013fee2128ffa823f01a408f86f8a67f4cfc9e48e36aa573314665855d19a954a63a1951d0e35549e15986329b3f35ec2c68d9e816302c40b0410d867e043438d4c2d985a096465555258e8a223a796cf2d0c1504a60948026aa472f5c2ae8bd4aa430be417d8026aa370f9ca8d551d85fe547297cc04925f1547e0e08166a9ff53fc96f551d8602009aa8dc13f1e860c6417c8026a9af1d1428083010e350ae615c94d718cd5466860834b0ab5545e0a993630a8613fc20c55158136123aa89c15306715446098831aaa1b1c6419d54a5a182156c1a5834526e75294678455ba6e6357c6bd855b1b3d4dce9b9855f0aba355aa72c4cb24bd537671f8e610aa23782a6cc3070e35524e3b19492a9a7161c6a24105820a041c38d549f837a067aa49c1c106710dfe069809117f5097e1bf825e97470d2c5d152c7a58e35e222cc34b1af9073624781cd08b24a82a47cd510ab235b2a09c7410c650c7ea09831f289a4b44a895479903a0672a30c58918c1516663085891915511e60681f5194d1b8e2e286e30ec950b638992caa82705d42ba831ea79b0ef420d4ea18c863a8218fd489063d4dae2c3923b8b26336a18fd23b26d60bf417b9399063d48ee18f936b05ee0bf491d4e0b8b0e164c7054d918b0e36429b5c31f279a4daa9ecd3d906920d2c61153d9a1f230fa9e6d44d0f724e662c39216a6d7513418f87b924750e4e80e85210cb64dac1c982a8a6d7407435a85210b5a1be41c9936aa71f161c646530987220b2a963c34b18e54a9671a85891bf5486ea8283149a0f0d2468344f189e213bc6be51999af20d2467743e187c2504a89fc5a920390c7e18f913f2331482e2b78ad2a363161c6475199a9120bf417b91912612161c9525191991e161c63a517d8b2631c28bdd3ad27a145d62c38c8aa27f05d4389878e9ecf1a948d8431f863e3d9c89f86e49ecf3d9c18f513f8ada05d27b3d49f02ea16a40be920b0ada3d9c9e68175293e16a40be920b03c20e0c957856d1ece44fc2c39454a27f05d40f0856d07061e84351846b0e46161c90d8d951802376c16291750c9a44fa7b3ca6b06061722719d38f18b1344668885870b1237e2688ce0b0b2638ca5d4cba9050517de2e981f505de539218fc31f0bee1b96372858727b11b969cc8e368bef05f4a4f93c70d4217dc1c183af0dca4b222fbc1750e664f1c35092a90bee161c2c48a1f09ce0aa4310c5790b9917dea2385f70b26358c66d834529b917dea238d6f28b24b54634431f8bee522418f85871af6344439f8cf1068a1882688cd7b1ece18863dc8c74863f11ac6ca8e851c6e300472e85d309de344438387250e7e1cec90d8d091d060b1431f86a50db621fc440888b10ba0c7c3104d11954e05f40ba942d293e46449528c8f0e464664a6c8d1122f61c6c1c992c728c2079c09883188bef05d4a16949f0e3a1ccca6c8d110e3617dc00b801922fa17aa2fbc71d0e6645ec1c985f70e3551de983916482fb0e540be836aa8270f746de52a987261af43b34f67a3224aa22fbc17d0e3a527c0ba92c70bee17ac00883f71ecd48462d6876a89cf139c3b2520b8726482c1b445f782ea) (q (ReplayFast.packedGroup 6 0x46459b43438e860d0a845c2f106bf09641af466d8d4a422c33655b58d7e1a12ad9c2db053956c6048829ca7e309649f855af820a009aad6c38905914d5617a9354ab570e4498b55a986e20d62ad3c6bf0c61130e00884c2ab4b0834ad1c69d0c1556861f48518aa4b54940134bbd8d6a194c34a8bbd0de5567e39e85b30ed141ae0de906a9ecf1cec35f86329b4f191c7b34d2b979e369c12c8d2a80ab014c02a4c2b975e30ac12c8ca280ab015402c8f92ab3b06bc0d38f86ab370e241d4559989f21d140a9854681d700f4075457f89f215fa7f3cfe70abe501aacbc15302c9337e34e8cdeab2b1abc0e3550d8e225432ac9c67f04d555c636684bd0ed1427615e8270a12f12b420e501f8cc2454a763c22f04953b16abb8768831b063477581951d8906360c9818d1d8d070687981c0870b0e14ab841c183820ec23fbd01f212e063c84e41c18b9a03cc2e381c1095e01743fb801b05a6034a3fbc5c703822b4c0ab41d183a21f143fb5591803e0fd2ac7c68f0eb556364838268ab0b241c9515345a68a0192ac0c0f509c9558605d80cf09c94ede00793b6aa8b0bcc1ad54af80f201dc81a53b780460fd29cdc0f107614d2e0d4939b26094cee01a808c9f230c947c853218092205405051c78d264f1a259c4b3078a107a8e1c2f500960c5a4abc68f12ad36ae2ec8daaa36f46dc658834b182946de1a48347186133462d48cd10b952f9e0a9816697c7444ca8e939297a7013c10d47358c7a2f9c5f4911917c21d4439a8be30c862f4a88cc21121db4c8418a4be78c7a43b45f186410c8a2f845f382110d2a3cb2876d11921d946bea908027024a0c5a88cc21125722f9c3288bd2a227178c2098636a1e70e241d650ed97c2193c5e943c38d2a08449fb928f0c160c641e1804d024a009a86ec4b508c1435e38c87130a8920a63918828a15704e418d50a58e260c52845c46d0db1420e32583dd0abe17e493d91fa8d67471c3598682a0fb13749a54dab8cae182a53bc211028d265e027907086db01741b68109004d127e68f8dab068a329a203c49f0772101a0f7c26d04d207bc34149578bb61a124a2c6b10de922b626689568e6f22b44a28736915b22b44cb852506960d1c53b8cbf8b0a2752558c6b10d0929de826861b197d265e4a2805d00b615ec0b349698b1a27224abc3ff21f60c948df49458a4a1d3494a85770b1a292c2cd8a4e8c37017402d861a9227163429248ad8a4a017402d8aad0b22186c45647378a4a1614553432b86561cdc47e873312ae1cfc8db48fd8e6627ca39bc32b0e6e0d2c1a4873f12251cde48d83470e7e258230dc13302c10cae2928a7706561cdc47e861a91cf16342c888c08c371cec39f861b112e216c383875b068e26344a288e70b1e25a434b869b132e261c0fa9164928b1a7c2c7896891fb1cfc292855711f9186e30d8ab091fb0d1c4ba461ba5c60d1c4b24529868e25ea195c5250e6e24c4195859b12690cae39f891314ee149439b806100be01741958529238641f486b45298e6e1cec88c892086571cfc489873b128a24c42ab872500ba420c30e86190e962254195832522261d7c19090ec86571cec4a2861b0e7e244c39288fd0a520cac3bc48fd8ec21d7439d89450c3a1cfc489805f00ba23f2841c73f1226018402e90a50ec20c9419090e8a0fb1d847c8c323235d2aee213923294ef1cdc29287330e761cfc5448a1b15b626741ff8a77214a1d841d64a778e66166c55347378a4a1cdc53b8abb25a24fea55dca770e8a2aec292834725a232fe2c888b095771494968859111592ac61a3898c94ef1cdc2928a770b1a29aa53bca77155b14942c6892a94ef14943a283472115295639f907c940f017c02e89818e2e1c3c19f493b85e21de2467c89707a232fa411c05d00b61b4e0b081390af514962928abb00ba016c36983471276233c0b046d380ba149455d805f13020ce441192dd12760d2c369482380be01744c083390a4a2aec411834b1276233e0988139119d208e4c086d38712276a293c05d00b6059a292ca070a4e149499d45278a4e018402f805d00b63e2c86b84331f224372292c5270e9a018402f852b0a4a47042bb943d14aa281c030805f0032002c55683f72105149e3a6859900c2017c02e90ab21e6260439c90a3067e18f432e86630e320bb45588aad140e1b4c2e88a770e5a0ffc293882310d6187c351933ca1e70c94855d0bb019602e4030805d00b6006400586650cc63e4450384e921f63e4c21c844321e643f42bb83f69f23199406580b909d2281c32e8ab10cc600640058f9107fe0fdc8558a76919f29542ca88cea6774b5c53b52098cb655820bbc09b02ed43e634a94ae96d34edc5b450d18cfe48222ddc69b0b751fe634e95448f1f1ce43c7411d856e04723cec0df21a10a8e19082ac836b0a8c3ce87f90369103630e840d267608920a4c1a90291019e21c803100cd346e02092d899db1ccc3b282c122e5337e10690be997f216c2fc499584120c524c8c73b0d961d9a373d581132a26443738cbf19a307843d0838d071612c468d80d2997f1b9cac08cbf0b8615d46768cd121f2135466f4cd1932a2644668838d07160c0c66fc59319bd43e64ca89911a0a55dc68dc0f5076134161d481790ed532fe3739581132a264467c8cbf075933e62d685c699a31cec3b387690752) (ReplayFast.packedGroup 6 0x4b9c19f8c7b26d23122004c349073a070438f871d0e421c8c9868c1f122a2444609864f07ba3da47928f071e323d3c0ae81d9006e0fdc77483b301f600240a444078382101c35c8ab3081e17243918c390e3e30ec1238c2f0c9e3c12207c0f100b61c1c38583ad056a01bc29182d9048e498c928807f01a6103c0ae85411ed21054285440f8b921c7c38387210eb21c8c385854b1cd2105420787a70a16479c7828f4f28b63242928c5c9022a1c7c391819d269e06345838b0524a23c12931c1150e0e1c843ac87230e1605440dd854b033a39a49a78493031a3bde57e8c438b262bfa559c5c90e4630d463c8ab3048e3c1235cc4070b92045438e872102d2058435c857a9567148c62146b980ba1c7c391853902a6054435c8ab3056a505c77b95cf189e148c93155cf8e3e1c8c32786510a46327a77bc5c90e46573c6268ef71e09573e77b8826ab8f1c7c38487070e3a199cae2c23d0c753bde3838ef70ec9209e76088271ec53bde38f871d0dd2199c17186c901a52ace3908723075a4e6461944078382045477b840702d214d40b044078e3e1c343918ab3075a168c61d8c110476091c617840726d3193c0ae8f68956703c402d8723056a070c559891f0b62034a559c7070e1a2acc11d92e6956703c402d83830b622accabb4ef7822a1c8c61a83ad26d2058c77b8160a6d31c8c08a9369033a570e580858b18ed4da61c4881c9def070c15a8723126224cc38e872101e2034c2d6857a873f0e841cf8ef69d673aac1d28eb29b3f1c846cf408fa6d2023aadfc5911c8108b621f844508663d241168f52a96b133461c54178e461c8461b8c32a60f30cc2c68c3895a71c8c7b084cd15a64862980c56f099a307276ecedd25cd49ee9cc930c9e371ac47f38c3e986f161c61b4edf88b61a0a76ec71f0e3a08bc3334e338c76199a559c7591566000a640cc81099a3122621c71f0e4631ec3258c80982f49ec8b24827885a3d5a412c34519a9142e38f87230a16313c3208c508a171c7c391864f0c92326a284c58d1afd101e2038f1b064a3b7a205c049091d101e19183211db90aa60ec822285431c843918c6702a6305a145d3070be508b60278e6883bb091c1d841c183ba08b42a681150e3a1c84391828b0762058c12082470382571478c428b8a9a04540b441dd845a1c7c39087232b8e01bc28583f11cd20fdc235802507660efc71982a11eae3d7c203882503ba08dc78c830f0a12311a0eec78d045a1c7c3918f251886505cadf830f1e0e046c08b8f190066077410d8ed105163cc2150c2a92b8e01bc2858e690e421c7c1fb8e3307661c743338245047e091c3099417061e3c2c7848f110542102c4139301044a0d1ca5a54178e1a1c7439194169c67571c037850b1cd238cc284854d0e0e1c74390870b2b7e151c7154e338a9a1c1c3858e330abe56fc2a34c439e4a1534383870d0e3a1c2c7748547067e0c947198cfc8a1708b42a6811518863d3c28595bf02c5310eae795c70e3a1c843918245047e091cae895c3061e30cc2af8c42aba31c1c386871d0e421c8c787850b2b7e0cfc98655c3aba20c3cae155d18e1a1c74390872327265744285930caba33cd41d28efaab9f571c116870d0e3a1c8cae78f4f048a08fc787830f282f570c62b8c2f2726505aae7c71d0e421c8c2858dcd2b9b311c1a58d50ab9310f42218f48ab8f153408a81650a1256faae2c30f2181570e38e87231c66320aadfc71d0e421c8c98681531c6638aa0ebc48303ad56ee08c8c64a6c71e3404651a38e3e1c743918ca102322e5a659c71f0e3a1c8c8d18ca08b5731e41a58d7e80cf038c033453f8e3a1c8cadf42a98a4616ac29f81e10b56153408a871d0e4632cc719848d19062a24add819d0b8e17340de82a89c671c84a4787232b8e0d2c2af8c66996714fc38e87210e4638cc9b18cb30abe571a9b1c71d0e4214247154e338e0e1c349ab453f8a9a14fc2d595c326c638cc1cb83912b8a16b4ae455cb869624caae4c11502c60dec0c4807d1532063446355c58a9a171a9b1c70b0b524d8aae1c54d0b5638cc29f871d0e421c8cae195c5196643c42af95bd2b8f1c84391948f06963122ae2c70d0186464c1cd4e338386171a636c71f0e421c8c7198c6cab8716ac2a685cd09b21c8438e86e4ab7f56ec64155bd865a1e82addc71d0e4238ac08c8b7a8b57153408a85ab02c5565e2d8816e8b571c8438e8dd102a61c8c2d5453f8a9a14fca52c4df0b9914fe29180710a9a045438e87210e463744acb94a4845b08b43a495bb0c7a56f42178441088e10ec2a6853f2b7d570638f87211e923af47a98043114156fe2a681150a46058c38e87210e46054ca524e698e3e1c8445045ab8a46529229fc53f00e2137c75e453f891a39a43ac853f0b56171229fc1150e3e1c8426c83f11e8a171c29f8162ab7b1c7439085091b9956eeadd85092b731c7c38e87212b7156ee38f87210a1256ec32786511c8d56ee38f87211b8a192c6e555b99c9239543268dcc9cdf1af437a448d822a1c7439087231532123453746b98e1a1ae2734c7070e16017403085468d73464c48c422d822a1c7439087230e92320c715811916f61c74544871f1cca2a2c31e854d0e121c1c3908dd11ba6190c32685c70b9a06747348e6f037a0aa411686b90c6516ae2d5929cab6f1c843918d6d186a)))) (q (q (ReplayFast.packedGroup 6 0x2332485c90b141928261179512939b2a6c3248a04936f0d2c4e6490b954a194450248c5941a12844db865113511e9e48587a7118a29024dac69b171925b603e807f0336236c3d3896c934b4b7445a48b9917227b44ec89c7134a234e12c88c5810601f4040807f0112419c81a845302e226d23fbca110fed22fe45f85950b2e16445118ee514ad22fe46285930b1a22fc77288d293f716242c289fb1dca28225c6c3e92ad528062c38a0096572834552864b152928ae5958a2f0b0a28aa595c5890b1e2a3a1c0c07d01020e02594c00d003a2ca2529d55714a616245114a13941a193c3208a1291af162c46b4b2985ba086a593c71f0d2a1bcc3d986f49603031400f86b50f42105a45ac4a1116a000a569c0830102399a559c38926ed2abe117824e94ff01f40408a7e941b4f0433449db8c7a10cc88a49378942000a3c5c78b07060b6400147b58e2645623a8c75702be1ed43a84931955e161454a491185fa464a40dc4251f99145e28b83f68f17502c16480028943020403f878a82f712849cf817a8f4f242c5708259136d1c2e39d85e12b4d159634d8564860f009401183068daf1a6c304453f8412544229cc699278d142e1f491070b7512a63278729076512366b885911669101e4ed8591116d0ecea038fe28743193c7f3439fa6da2dca14bc5910b1a2daa116c22d0b16161c593422d9652165469a4205840a350c2c88b28840b162c2c28b2a838350142c8858b1b15063609987de8293020404180a6813f03b404f41178bbe08142dd40e9a7762e342c58e74806f082414b4009822a1c74390872300120c3c01b8347069603a408b8149073e0634677852326190636390871f073e33a432593950e420e7c662818d19cd05263908d6d21e6338a08cc63b0fe61a0a08bc0e9001200dc1a58347022e04642c38d7c8233002401b834701d2045c879858719e5045e08a93950e420e7c2c6947481d304541d88009006e0d2c0e0830f068e0524adb81a30e4235b408c811702361c7c6c0871d1aa6193c1ee80e9045a3d3c77d8f3501ca3d2c122857b1d6e16dc150d34503a908b60d180470e3e1c8439183f107ee1f7c0128a0c81d31c743908f0b1de23c547898f0f01d215ec0248e690b6e3c449a5842d1db60574756414987621c7c3868759272a05249c982a10a1608bc37d8f191e163c4c36b88911b45052638e87210e464c342c68cb8806f1c7401b8149076236249ca8d9e829300dc004830f0e3a1c840a48e2b1af61c8438e93951c82148c6e68e552b7206362668f6304863c4a0a4c2c3006e002418781150e0e1c7408c8149046a09040b0818d0a7e36240d1819d075a0b64042816b103a0dc45fe94671a820a0c2549358831b0454120816102d2090c11a871f0e121c1c386871d0e421c8c9ca92e70a7214d431b818d03460a3c0238a0d004a0fdc1168f05104e378a116c71f0e3a08b46598de90a46439474e422d8e3a37941168d5f0a4637ba116c3dd045a401c7f4418d8e3a468c5c88b551736190c782414980120c3c0e08f150232046c01b81150742067429f814903190e867898ef101ce0e8418e834f100a1f0c2c681d487431c740c68cfd103a0e820c6cef1272a06341d0815d0a6a3ab478b81ad10250e860b08edb04760c94784418d8e3a063201bc11500120ecc01b8149033a101c1878ef107423c340dd82b50382123438e839f15124e8438e8f150e4215ec35cc5ad0b91101e01b8115076605240d180ed073a1234383870d0e3a1c843ac850b04822a240b48161046a090c2bd814f0676172415a929d2191052608a839f0a7d00de1d98009061e00dc20381c10292045438f871d0e42142c7158e650a7e374c0d183dd008e1ae4759842d0e160e9477d88a11df91c2e38f87211e6a228479b46b98e0e1c340ae95628a171c1c38692e702a6103e11b8160880f3c2c1d28ef0876700241a2839d0e3a1c843918cfd261a4e540c6c58d1a25002638e87230012320c391871d272a06321cfc7070e1a4b9c0a9823b02c1063664c87210e3a1c8c2c68c7482933cec1d28f028013070400481490e460ec461a8349183200dc1cf89310e3e31ec3908c6712661c7462483dd07660e947818efb1df215ec2e481c3126e063477e43b38e421c8c633871f18f631241ee83b1186a0d2460c8037073e24c4499871d1e763ccc79a857b0b92070c49b8f37031b10b42d683972b123aca0a4c0090762045438f87590e46052461d8349006e307c0a982a1189e058c37d856f193e13346484149801207043ac8723029218f4327864b0df631520a4c11507621d6439181490df63cf47838f631ed20e942b78c2f296a31020a4c3b10e3a1c8439182a1261a063461b8149006d06361d887210e3a1c8c98687590dee196c0c68c2f18221cac78d418d87620632150c7070e1a4b9c0a9823f02c106361a4871d0e421c8c9868c1318421c9c3588fe7184505261a487230292309460983490e464c0456941498e0e1c3476e40379e020e9479c4009822a1c8c203839d069200240b48161054200dc2b781530b1a486201bc40706921c8c60c871f18f60454004816102d21c1c386871d0e4231242bd864f0b9200dc19d822f047a206c4134037829e1c8c499805d022a0ad41c885ad27420dec0c48b0101da0632004c1c10e3e1c1c386872300de08ec12082470012) (ReplayFast.packedGroup 6 0x13e427d955a85ab0b547374459829e0bf48ef44018c1a1c5c18c43a787d614721add1c3028d06460c887a10e521cac67987250ece1d942d78a7514e216b41cb80d306b631dc970807116ea0e9c2ca8e22874f15d409c816886b706443d087290e5633cc392876707121162020c04b0082059213bc2f52725064635184a708021ad413b897b13b21cac67f83891b1606441628bff0a2a25fa0c8c72b19fe0e446a183891b160dc437f86db10fe221c405881f06b60e9c1a58191190a4b845be49d9880225ec4ec4a098d3e0a724ecc7291cae1cac5048cfe92ff0d2c6424215842a1dea4bdc6c90d961cac54b8a9b0b52159c0f089d912fe25ec6728cb7071a2a1c91d49d983c2159c2d48fc3073217244ea89d906064f6a54dca970e5235f4394872b21e633ca54bca9b1602078454b4b018e521cac9058cf3072234f254dc6c90d961ca4395872506a62a6c595920b19e629c453a839916012cae3b481e10b5e29c453a8b01860634fc6ff859716e92a6e2e485a90ec62a5e395872919e61c941a5935518ed255649c8a5288032c043948727153639cc54b8e5903c20b0420086cd017e12c42b7895488031c9c3958d030e5239642d481e107322a5c54d84012b79129e39487270e56021c59582770d6a1af435d8d031ce62a5c72c85a903c20e642534b2b8e4e19446ec8dd50e4a18f43258b8d0ca21cac59585af0ed20e646644b8da1122a42595c6c90d9619440438729165616a46e74b2b81a6172426d8db51b9e159c594c5931b812c9e2ca8b4a96031ca4393872b0d7e1b1c3628a9b1a0639cc54b8e590b52159c0f08e310732034c2e4872709b62b662c98e0884ef25cc73b427584ee41cc82c827520d91e8e38f87a2958b1a6434f84e4956b23d4a5280d2954b328c3228ca893e3017c4f84a9f87a20eca0c9c2f103ea422c12c892703260c421e1c66107852a5627c95a08c5b15ac3164a8f8d3a183a53cc3d12b0529a616c83b094af51e40b04a418c9e17e251bc21502820c62517d3fb0a490e7e1cf85952b7d2866013927129dd2856348869f02e9284e9d393d6942303bc04e4a0f8d3e5452448c7170e1e0cea13dc69d041a36aa13bc27723b609e48ca427784f609dc8c7487b856e1bac17543b7876e21ea442c885112237946f74a0d88b6280634881c693f711fc4c749f183c60e8a3e7c5570aba35b23c3c7cf0f0d26c62ed860e909303d44d844a5894a21224e6c763067904261808109066a0daa4e3c75f0cfa1c6a33dc67b08d126de17f9403285526c615b93509353091c11d863484b70aac12d499b86ca2132142c1e5050a09aa4c5c6eb09d1259e4838270844306fc0ab41db83b60a9c110483180b603c406943a3906620c20e8d37f074606ac0e849558b4a1712497c091034505be069832d02de12bc37b491985ce1bec0798250806f1a6416e803692171d142a249018c5e229a47ac5ad02dd23c69be930b20591e66024871f0e421e62475c04d02850a6e594829a8c2f1c1c386833e8c2b185430b86191eb1185679386151e3d236e0248e6891af209c21584451d710dbe1b781bb06d1233660e8bb903ea342a0c0c10f0301231621684211fe511461fb83bf091d0b7e21b923e810f021c22889fb010e0b7c31e88cd118a176435a873b160218c2462c8c5141a19242288589146d233651588c5941a192404382df08a218f477288bf0b0a2ad245fc6b5164d22ae27c93ee8f4f24a41a589c68e6b26dc49742df941a0b7c327808713f611421bac13f15310b7e506837512860b7c1a589e485bf0dd44a18087141a003400e863d05be0b9410d8a0f1d8e2a3a1bac08706ea269409c88be86eb114450689e506ea4b8446b43758692262a043c087143103064cd834913e1021e060808714d2161c22840c1810e114450686511401021e043895f136a1cd2043c0c1010e26d40a48451141a19441ba895513e21e9c4af88da8f4f01fc3d3931914211cd677f88bc86eb283431e86490ca2337c56c40c1941a021c492865106962552043c9b50292114406180c1016e020c03f84a112b604e44d28a7705d60e6c48c8375118a2a6445c80870e6a23ac455845306e605c489848b9917223c21bac149141a2b843288374810f020c0408259010e29044cd845306e64772228c0c3018202dc46684a108a204e44d889a513b223d44858b2b154a05244ad8a77153e2404175839b1232021a47aca0d152a233410889cc88a3233422888bf917e1bb60988a9888a31bb446684a1141a030c06080b71432256c50982eb14ee0e6c48c8a2f0ca20dd422889c311ea021e12c808300fa01cc040807f058a021c4b391d488a312844d4437582922852043c25923ae449c870906123aa11440d780ff010e0dd41b99326945f29a42c98a409427286453b88b48ddb1bb4485c8cd16561a6c108890a91cb23941a588f0924b0d2c4924a0f941a284c50786491589242e506863d16562a9485f864515352336466807f00fa003400d890b033e050a466c90b026623324e6ca0d25722732466cb8d1dfe23324efc34b13bd288e5178a570b1e288a517c58d0b2628ba526ca4d0aa6157453c4a4d949a155c52b4a19943228343278651159928665068a190c96283a547c347131528461a3899a9217242c50886ed9dca2a3c3768b8d941a26d454aca950c9e2812508ceff1532)) (q (ReplayFast.packedGroup 6 0x39d45b085911c250d96040893c830306ec1b281809bef36e46fb83dd1c2d3d9e1c18368864f481419394949eb348e48f0866b24592f5e2af855d17ad06de0d681b721993cf619290ee807f016c01f95ae9e77165c2c98b489e73048c0cd4f37866a350279ad3150b2a4e32799c0f509d13c9e03c807520c93c3626c86fb091e03b47864f1b8e3213ec27e950509a13c5e38987170c653c3624790f7091126461cb89909e1730ec31d4f09ab421c542dd4f058aaa13d42cd87049e0715340b144198e7a0ef429984189dff162c6ea4ef98cb631c2452d51d004e17a44524ef1801a564276ec20d05ba381465681d705393b6e011801302853ace9c18af69d4307f410580269d2f044c89e4e758b1e165c5c74b3b86e65512246c48d0b2a163459d4c5fa55a317a737c4d90df539a69db851c9ccf46dc9604e5986963672720c20d27f138c64008d889c133564627834b1bd137fe389870d0e32259a6ecd241193d14ce2d885329ba70d1c070410b821608826e7c7170e261c6448381eb213a18ca224d4f50891346e2b584170972106ca2e901a9983049c9f941c78bc2071a32cc7d10cb132b634a9370917f194c45f48c588562312455c72111551ace34686b2863f17b418f4c7198e214824a6c70912990ab607a82ac832316dc0c8487b81ea21ea655c5e11ecd32a62b5959899471d048894ab18d1a2ac23d4c68f0f51327639e9596992b1a34aca41b980ea52ba0c4c1b90311322e331911883af03bc0eb4c7f80b6346a086c30102191036157840c98e3426ca544c618d3a4bc261fc2ff2855308e1de83c70a392c2e3f981cb091d2a9690b9454952f012c96c447f80920efc23f83f492a31c448a5494f8ae617124a6c70f0e2e2a5a095c13d025644f24a5d01d186e1482427c1390c591f6e16184bf0dbd1d3e34c92ea8cb349e40ba444b85c60ec2070c0e119290b9e11881f081c3112c0708b0b05ce32ac96585730cb118ae27a92de88970b9c3998caa81c3038464582e719561c743ad862b033e2e443ed884f0b99038622580e1191616bc1738cab226e4bcc2c381030e9e31c2225cc8b05ce32ac38e875b0c56518434d844a8c5718ac64547db85ce32ac2b9858718e11d3e2b9851a8d4f1f6c1d642e781c225344a885af0b5a1a9c61f834918461d3c173839701a601c48ba8c710a5f15d4099816885cf1d3c3538c3f0692308c0708c8b0b5231fc27a87290b5a166417382cb129e543419c8145129626445528c5318e2154c297874a98a715d4267494b85ce03842d686a7187e0d24611874f1296322c2d7894d12a2034c2c4858718c231c40499540929f08ac11786cc92971cfc17e83910eda0b2c98b86cc8e9f1d3c64548458e7e514417e839123dd1d3e2c58b0a8d4f03842d6894d12a2197e1d683b105c655da315c5890b0e3184638852d8d3e4baa225c31f19390f7e3f993bc854b17642dd40e18b8e03842bc8caa81c3038425f85c881c3171c2a682e719520384611873f0eca1a8c2b78c7f0e52314c8fd889d0efa0f7a070c5c701c21a8c15243df85ce32a4a4286d8854b1cac1738ca90a9a314ca42862b23f5038639582e71952171c2a6894b129e1e8480d8c7f19462a94902889d112a20ac3be883f0aea314c63883ff24be13bc225852d20760f7c0db86d90dbe0a9435380e125ed0b9ea2c82e726bd150e2b785428cb3165463842e785ce1364630865f22f90b9e62982e70cb232ac2ac8cc085cf32b417386f30c7a1964655874f112e216c330865b193a314c65185d10be60f7432f8c7085cf17342a68659195632b42cc894d12a216a42d786b5065a322c63f8ca309ea211431e82e70df533062d48c7e908b1d3ca7f8c52908315d42e6465f995a4baa32cc56d0cb231fc660857318e213bc62985c30a9a32b42cc8ca30e5a0ffc96f8841108a216c435859318c2197c98f86f3193a18f43c8c5d10f21197e6518c530b8632b44a689510d46373c64e865f0df616bc19680ed0399373e2e886430c3d36c604a81cc998319943ab4cad8d2e51623a7c5a90e9e31fa205c3f108160fda4c5c1f50fb11ebe65687af19820d2c69247af868a0d1c6d8405380ea014c99a42ad8962262a0b9c32502e61ebc15641c78d7e071c3458693158d36ae2f085e504e1367e33095a48a2f013428b4d8985e20c426a9c6950c15350615f82329a7f50b418a4d3d81d60582689c37d05fa168a4d8c68f1361340e0f995108ffb07d442d87fd285e17d266fc5572a0133561e884a89973163474a4cb781b2035c7d74cb38352204a642c73b0b5a128e3648764876f128c1db4c819fda11bc7f54c418cea43d261dc005082d30de15f87bc8a6f06a429b4c2580420094716856507ed307e0268120983b19748514c118e761da241bc8370ed12ffe8a3904304f2453a5d4d033224209e488e4b91833e01140ce4b8d84b25252083c107243d169e2d385cb095a150a5bec55907fe4dec9714b758272146c38c84fb09fa541418c4b2b8cde21cc1ac482985ea20a4a844b01898a085c5474a9b8206060a54bc00508352a1eaaa922a93b3320463c4885910a43944ec864f0c923a5a4ecd0e513b23a72538cd5f19aa0d1462b4a418e0e49e24ecc5ed21ca3a824bfca410c9e501a4bdc02504d209bc15e912e910f0d9c89b481f975217d210ac13b04291bfe3588766894f) (q (ReplayFast.packedGroup 6 0x2e4203904d0a5223ba45bc8b70a4a02e4826858d11dd14a62c3852891df16fc49545298a5224d245bc4d10e6d22c634885a0915b42843ad488182721cda42ec3b10171211e47385248e0b017402d81608da715bc29344d18ad6429a0e4c13f03921342331d1750e95185e34b85a083ab017c02e8616839f075405481ce8cbb109c8b544078aea149a1b9d04d01710cae35294c283931c6428e41718d3a4baa064c09b141102e60b8888101720d2438280c912de032c2ca88b08197017402d813102c1032619185270e0a15d42b58406818f07cc4bf40b982e20c8c44085270e0a032c06480c701720064005899d143621741cd89b906e6198c3698433084e10b4195865d115a0ffc544856b0ade0fdc42385250cc254440e484e922bd22b602e805b00322b6c32b851702c1197602f805d0cba439a42ec2f7259a1ee442e488194aa1c1242ec8dd0e9b165453547058a4e0c8c87880610e0a1d3439b8ca915591d362ba892b0b0e24d2382c17106460d2c38285750e8329ac2c38aa68e0b0c8c0b8834b00c21cdc6548a1286470c8c85689608cc7018402f805d0e09197619291ac864742ec94a86650cc61974191898d12ca261c06580b900c2006400585710aee15e44ba83f712de13a455b9054864742ec32e86630cca4a5419187410ae215dc5414741a52a42ec33286630cba0c8c06580b900c2017c02e8741158215c42bc8a7b0a4a13a44564741a52a15e494a90bb0cba0c8c31e85250e9a13342cc933d0d46163436c888110ba15c42bb8a4b14be1cc48de47059f2243a2369c05f00ba016c7e583251f1d0c8e2bb857920ed05c60b890bb02e21b4c19180b90192017c02d824f05d608344f081f311de246c03089f3247a1c14503954b13cd05c6477891b137e017c02e863d11fa27cc91e833912a20dc44b489c9139e1ca42ac874b112e202c84a89a326b227540b888b718a61d024e4c05d00be254403085a90da925a6477891b247a01842928737195225a247ec8ef1eb623f24b0c78f11fb4b5c39b48ef91de08444f081f311fa52844b08cbf0a4925864df832313de15bc2bc8575139e27cc4e48729210523f609c813121f923bea8890ab21f91c1619189ef1236017402d916510c6217c1a38801113a2584902854d02ca04546c48cd88da7017c02d824c8657017c02e8f3d23650c8e382896111fa1b4c4f38747247a246c8be89a305e6031c064839b0656017c02e80170ece1bfc35189eb04e2175401b88ef04b22cac191832121a945f617b92cd0f7243f64e48595116d1c1636989e7065626fc47e805f00ba016c19f833912a2281c176870d05fa43f43b2870513d61a345589585239e0b749e286f68e0b01842ea8705195227543a0c58713911c162cc89cf0ab21d0438250fd80be0174195833f06720bb44a888fd0da6279c39389bf0c92018435186b10ec627ac2a585d5139e0ffc9ce874189ea2752369c32b00c2017c3698961140e1ad431d46d3865626fc47e806100be016c395865b0c6e09341278635210e17840f986eb13c227ac43b864f0a9a5402195c9bf11fa1d1c065805f00b60064389870f0e4a0cac4f387430e8248f44e7891b0ab2196c97a9413049a278435781f30c9e54044f5432ba1fa0caa203c05d00b61b4c0b3432b86561c4c3dc8406a1fb017402d90fd139e15bc0b350fd8e7e26fc1ff88fd0ab21c4c3a3806100be258491e891b0f7222dc87e917d238143f647e89bf07fe1564030805d064a43f48bec5750b2a272247ec9f311fa4c728acc6a50db1336684a89a298ff174431f85f2934b2c4c46ac34715f5064e42c886310121fbc4008192919f15ac39b47b78e421edc18d918f134a4b7438c87130e2e0bec0f9854d0aea15dc2b588cf2a0a31fc68d861b0a4a28bc02f8cd922ea1d2c8ac88d4a2eb1ca43958974a2b3225c42d93fd0bf123562c888d499b318f4127863705ca2212467d18f0aea1edc38c8e1329de45d4467852319b224f43258b5c99b3463c2bb85750f6e1c64a778e1322f9233e70987b70e3253bc8ba918f0aee15d49f58e130f6e1c64a779175231e15ac96e88cf0e521cac66c85971631233e18d820f1c261edc38c94ef22ea00648c785750a9a07cc4d2915916ba1d2c4679088957723148088abb2485269609c89a4a31f04e43db87190a3537fe3418689057a56326f6c2bb1bfd23166f688c51ffd45f69f5917582724b749688d3d833a068c40e8d3ca2b30be43db51098d360fa4884514f8732567a8a5c3910dfd44c60e1901aa2430d1c6695119990a374288ac7211ba23da2889c7ef2a69441e74a91ff1c7d440e0cd817525e543de1fb83f321eb1a6c85f50e5a1ca43be2c694eaa1cb39cc2c38e3aa1c33a542c28e86a19b376c2c28de285bf109416f50c5a46a49142109254a173427414c503980ea01ec81c50af896a0f2a1dbc82f076d41ce07283a52695227e3a28547113e1c64839509b80f201d403d9066a0cb41945b85089a4e21472839d4c72a49129603b84a4a05706140894e9789ea35ba66fc72919bd310638a8e968ceb19d4620902b08ea440a832cb590b2e37ea830c73925d9416633190a2a07732646c48d4681ef01c407b50359aba37bc7d7c34b18a906be7d781a7035e43127d7d0af217139d6ace8f9d03523e1270bc5c309c1384e104831a96c32b1c97d833a927b) (ReplayFast.packedGroup 6 0x1c542534a59849620c41264a558e2a1c647854a4f83760672525c0cf0d9916fe62981330aea171c89b819c85d313bc47341cd839a52242df42d785d20b5a522c6eb0ed50b5e16b832d242125862e385cd0b5e25821c9d01d0b5e0e4a32fc65f1b6528f679d8db28017002c844436580160d9244fc00b113d28e600595789467002c62048a580162292517c00b152d28960058f1a943f002c7504a1b80163302095c00b02551a9e00586a69433002c9a04a1780162dd2505c00b16010f0e00583c29413002c61241078016041a503c00b227927f6005950a93e7002c5f14829801620a24f7c00b156927ae005932c8747002c1d149978016265a424c00b1091279e0058a1882df002c0b749e1801654a2262c00b0989275600593a0939f002c76249c980162ef24dfc00b24f926e600595bc9347002cabb49a1801633424cec00b235d0cb6005832c931b002caa14987801641c212fc00b04bd0e4e005839292eb002ca90496f8016546a181c00b060525a6005951c86ff002c1bf4965801654122b2c00b0ac921e600588788f4b002c3d242d180160b420efc00b03bd169600585a48167002c059496180164e8a16bc00b05ad24ae005928481a7002c06940278016009a47cc00b24e123061a590b090d31a6463848478e7e0e4495795030ecd1ace4378866839b07346a886b31b8623e42df88470e3a21a2423cdcd108e532c2df46b3839a1acc7ad85bf039a35446e694cb108d21a632c94b08edb179ca6646798722513c33c92c88a2f0bf41c885a2839b2304434800b0e6e16fc49589450eb21c34383919302fa1db418185cd0a2e0c7c2e4809b0399145e00583030b9216b406992e50126068c247845d0a2d251693c87d1063d24d67d78d5c9257161c2c98db4924316545a7491b8b22370a489c5950b262d1a292d2e10a49139e005873f0ed20e6427348fd8e461eaa47cc591169123ce0f98adc91df16542c68b4c91cf1744396947691bb16346f148cf8b1a37821e5c3cb1a9d23262c98dbc90bb002c39d8c851d891d3639182f518751c160058ee509b21a5c2d782d10dee1ac46d8832c8b7f1d342df93cb0e091d362df87050e9a21746e686970b42311c1a38ab3198921762df87050e9a2174460c5870b1a375242ecee500161a5c3ad870709b223d42e485af05ae4b143b186f68e9b16fc38286970e9a373442e8d508d672d242c58dc084c749e438382dd019229840f2826304e2427415d876684c7002c93c82dd14fe298438487070d2e1ac437f86b304c61bdc83e87648e9b1c142df86170b0e1d3245dc5e12ad91d366ed874d1aa922de2928d5890471a44ada47058e0a208c6e085851eb6370a411c8230e0922b638e927890d3161c59348238b0e16347ad8dd48e171c2c56e47058b7e208c4348dc11b9a1c1462390f329551c166968dcd1b8a38045ea870511030dc41d64705a1e6331438288b11b911c1617985d304b22cac1ac85850d4620346e187a10e0a13d46df48698b7e208c0058587140a16346ea83b1075a0b8c169838d2aee0c0c35c48238b7e208c6e08d2d1b9637146e68d510b162d244348dc911022f5412c834b2866340c62348818d3e2172434c69110bb1684423c34b188d208e2c38ddb1aaa0d24664859516960d2c9708c4a8e9b0d2c62547418696314239bc5871bad1c2e88988628da30aec0f7816d2b090c8e368832315611c16179872b10d115262f08c950a924efa369c347188d198e005873f059602cc3b243cb869631120e3c70b195615240e3416d8e220f2c857816c8cbf16246e0464b8016197a30dc5e10d7e1a2a2dfc5bf1b6a161c6d9460381de13922dfc589165114a6a9e852781da0baa1f0cdcd07c237a2292c34b189d00e6005803889a30494203c00b24350dce36387668647179c86e41d5868e312a094c68d1289032e0bf8f3881731afc80d406187c6146202fc00b027604a202ecc811eed016e301875a80170c8c0054019884e46e200bc5d51b4d00564d091648017005400b800b10ba090c00c805b06361cda02dc5251102239a00cc015002e032c39b4015880e005406580190b0e165446440199182162c5274015801618f400a80170a4e153402d889d0efa225c42e80b905b20b943828115080e0b0c00c892b13fa299447c88ef0dbe1ff40ea84cb14b21d6c34d8a1e80b702e482686628033164c05c82e50c7a225c44e885b10721df402d850f0e0213bc2f98a2514f600643d6405b913a1df444b85930b0e02e416c863d00b60f7449087fd11e5016e1e880b904860b9431e82c300321d6c54886570d3628f44d88a330db61a9451c40198c7a0b0c030871f2b8e512c56440178da6134405c8913002e24ac82685be802f134429280cb11cd00563a083730a4e15d4467400b80ba016c0b3801900be016c126800b04221c7c00a861b14d6164c4568a44802b006402f805b049a002c1088a2f002a1c12005c01910ba02e416c805f00b60934005801704360dce06588dd00ba016c0b081390e9900662938529019600642b7856b108d00662a6852906e602e4065885d0586018402f805b0032208c382840705ca093410885170c96198c44e877d116e27f453288c50dbd22de030805b0b0e22dc46286df154122de2ca88ba8c97084445b86510c96282a45bc0b905ca285c32780b905ca08445644529916e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cdc6158bbc924330ac5c98649124131ee3248737116d2e4e6818c2b172616547214c519b4219246ac4c2b8c9e340c3208c7b18564b846284c7b8c9e340c3208dc70b2a2d42615c64f1a061cdc320834b1ab5168e1a58c2a85ab18f434b82d5010e453c64e8a1901a6137437d45259b92375c6ea8c7b0c9237242928c7b0c9237242d14dd798f619246ee4dd598f619246e487371ab131ee6e48d030e6e31ec56d8b4e98f737246818c7a98fb0d2c63e4dc99a0619043278ddf0c9e190468187371ab60d2c62892e10b222d426e2ce2f0b162daa6e0c00f014131ee63d8e888e6f148c39b4dbf8b2638e20f7c1ef0d0d278639088f913c136de0a783389b6b0e5c069414181661bca096c141025936ce6d8851b0a320f8c50d4db189f623e450d83eb0a3d369e2f28da682571c54095851a9b4f1c542f18a1b0a35350e2c3858d1a852d9e2cb858916cd34b634b93489a071cdc6968d02945f28bc28e4d2d845e18f49c986b51e2d340e39b822f0e8618f466cc6b5203a334631986350bc6427a279c13309e5332e6cb8591167933262ca936699833f0c25e9160997f0e247e191610752326c25e82b701a51cde39b864f02fd327e72c8c96956339ac6c3412d825a009a39bcab10e6e2e542c58e7a99370b8c1d44ab18ca21cdc55848298e8608bc5f1872306b620a2627c5950b0e2dfa5f1c3012ac91cde39b8be2977b36849708b4c8e6f1cdc5de90f31b452ef639b92e117792dd68f48c9e8e6f19445ba87370c7a37142538c528e6f194439b4b7596ea313ca784c818d961b240694c7b8b1a390a627c6510b0a375a625c58f0b1a37d2620d19b18f530969928b0697c71d1c4424bd583e604546c44bbd8696327a5bacddd0ca23a2a5aac2970b2a2e225a7cda1169b0d2c64d4b4b96962c4a4fec4d90192283c9da90a8820f1dbc17b831503fe083c3918107024a27f25a4d0c1068e4dca27fc4ff13f9246e2c38c4a9227244c51e4847908e333a477c8ef0b2a246a477c8ef16912d2e2cb8cc2942f15d450b4b478d2e39ba594c4d90b992c9e661858f19950fd63ef83f48da71b4c66249219242371254bc3490ab529fe38c87b894e3257c353c6a70b8d292e0ce818902c528162c38cc8920f0d24a4746c387e20f3a360c6c10d86034a191c90704dd073617e81bd06d505fe0e692ef02fd0686358868d06461bfa0bfc17f0a46068245ec34714fd211e1a38c508da309648d545a38b222d3a0d0c1a1039a376c0bf87210da106860d0817f140a22f4460873f07220bf422c85a3108d28160d0817f039a15d446a8a4b11821cfc4888a04949715d42508a16940b4aa44f748d58b5e171a0d0c1cd03422a5c2df8a70834322f40d088bd039a16fc46a47058b5a1c1246ac34b16022bea45ec8d5117a2c9a46ac8bd039a05fc39088d51aae1d6c34b8a4a91ab073445e830902fe0d24502872125c21d6c66586970b1e330a45ec17f039a1c8409c85752afa147c388871909fa138c2618ef107460c62368c58909c636f235ec6bd05950c8e368832282ff0734977817e83ab216c56e417f82fe2ca445e88d50b16376c2c581d491ab23545aa48bd917a1edc0e64b29917a05fc5944b2b85c60b4c0694b29a1e62b123dbc1390f6d2b26ab8876690db2164436949c95632d3c2c58dd6917b22f40bf8a70917b2ac494a817f159207340bf8ab1117928165898adb15f522f61a588bd06922c0409c851b0b162b1427e84fb140a25943144b018b16312a45ec8bd142e2bea564cac916a92ac6558817f16022c9e2c88efe96032d342c28b4a95b704e496e4ac98b16376a562cb130b16332255bcab70b2e16446db4ac1958a2b049644ac5838651ec1cd4ac18e661d8cab880cd28d12ade5a6858f168d2ad616682db01a529c6598858b1aa923064608a7083fb07f485c4ab18aea0732148c5b101a505fe148948902fd11c601c868a80bb0174238846d08ea3dea148c1cd052211fe099847e954f0e2400189a28ed716bc366876a94d754dc979898f8b5e1da23afc95f012612142e485ad147111fe390875b0ebe11fa251c73d0b62128a3afc71109fa29ac0ce447f8a3a121c0d1429182fe0734390875b05221a8409987210eb6068c55387110e1e1474261804908fe263c3f280bd075e09a43af868a954f06745538aad89fa29aa553c1a30a3a112c4c743f58a36147c27d83f5154301240d14291839a04cc1484a6baa6e44dc3b44a5faa6e567c979429182fe0734390875b03460a441d8477b990a192a10ac5ad0b5e0e2c1bf417d85fa0e440be946882ff073497781cd02fe080c54b817f14be073410190cd039a080c0d092cd0399080e09985750346173497c851e82ff07345358a97039a297c5358133154205fc86681a186962a0a0bfc09b034205fc54c82150ef6080c4f34aa194be073453590cd039a29ac099834b0ede29fa535c1330e421d6c2ba85c70b9a24bc2d68ac48fb71f6c8544a5f839a50e452f4a4b8b1e353a41bc733267a33b4525883694bf073452f89c3143a0dd449248c1918232bc1a38c2e89e713cc4f34a5f94d6297c54190cd06962a5e6ab85851aa92a462c28dda9513353c2c78d56950752346264a7f989a163c6224a7b837e152a535c1cd027e0c5c17c82fb0a7e04fca88820f13ce299653280bb0142068a532d2f325a5297e2df81cc894f) (ReplayFast.packedGroup 6 0x28c32785fd8bfa1b4e58f85911a151496051864f0a460c121c9c3930da60844a8886d30e9214941c9863d042242fc34d8a3c8da71d2429280a30da514961c987490a4a244c10895110ca218f410890bf0d364192489c7490a4a19440518cef068e31ca3a4c7490726084448995110e91244e3a483930422246c1c9863d217e1a6c489491b92361d241c989978422544248dc5250ca224662ca8587170921a610890f48fef1d1c54b93728f532ef42e6435786ae36723a4c7491236028c1a38a048e93149432880a3271e161ca3646bb8b1a2a1a35bceb31621183665a834b183118062ca93888a4b0e4c23bc08713910e4e051817f0c9e19441c98d17070a05fc328864f0726391c328864f010e16343bd8e8a872711dc0bf873b0146021c31e8c710d6a4074292869719a2148c4a5839302ea193c5ae45fd8692332a292c0870c7a21a223bc17f0ca2193c051808708ee345c1a485111b450cce1998ce88a23128c3254477810e18f4638913f0d2e37ca01bc723041255ec01b8dcf0629103e1a39328870b0d246d143338b0e34020f8ca070c65044e35b84150c69028e043863d0a4a1c7c39f80a30226176c34787a92ab20fbc4b4871b27ee23e20c2cc390b1e30c2089c5250146021c31e818503e2084c10088f9022617741f3860b256e503c2ba8ab68227084c10088f90e7e1c7c7358969022507c6051873f0a4a1c7c0438ec507de0f9c4b48e6f0d3a17f438d88f9044e07c419d839116c1061639f871f010e18f434a9551123255649fb8969169a23e4089ca1b029a1c6c19e81130c020e641c8940f03090cbe35e873f0e6e15d44f741558e3e180428840a38a4a021c31e80a30bb61a3c8a987a92b4a4fdc2ed871f0e7e0554082814d081e2f8a0aac68f0bb61c7c4cb40a38a4a29dc051411f81d6068a086d4ed29f1028e2928333065e13dc23b8213041a043439f871f1d42047c95a80a305fa2734086852508ee1cdc39f863d15921834115838501d64bcc19c815902ba1d240cd834b0fee05545a1411f8a4a0cbc1998477021a047c10984f70d7627361c48e888d771cfc043876915922064232822b06762244a8683cf12d111de39b873f010e18f435e88f508ee034a197c525123204341978ea0866b16b4069432f8a4a2464086873f065e0cd41158f391591183639f8ac90ece08ac15b824e8c170f9436b4333821a14943a3811f0af60ccc75090f313990cd6043863d17c6093403784c4865f1cfc38f863d2b4a182c306869b21e60cbc126824b00e20bac15b83970ecd0cbe39f822b15920cd419788331e350cce39f80871232084c19984c5029a2f8c331c23702cd0cce48c86950cc618f49fb873f0e3e021c85a8a2f07460ccc35d839929261da2517c30117851aee35d80870c7a0cb450c949a866708dc199816692331a5433186bb0d7a1cfc043863d1aa6246438b80d3078b0e649c2410d8a4a29dc292946f0d961b240438a2f0e6e034c31e873f045e421c4e485d90e3e56ac0388a59021a2abc65f8e6b219222241de83c5091629ac0cf891316b219448324a2f810e14944e4863d0e7e08bc8438a2f0bb21c7c0868e6b077a1b5c8798a89069652fca414a89951219446fd4a2f8a4a18f439f822f023e26e4a5b49e192ae029c36284608097011c02581a29373176484383bd28bd198e043863d0de6198c37a411f8a4a047c39f894709f21c7c043863d0bb230fca6b89e085ab33249ba8afe823f0b5477f8525023e29dc75042d58a4a047c34a914f05aa26e45d18c5c823f28bc4a3811e8833453c64e86bd1232034a08fca2f023e36a42d484190a8526e6043863d193a26e423bca1909be11da2a1c1530a8536a66d48a2f1bad3ce61c489cc9e370fccac5804302c12a5634d8a949b530b546f9411f8a4a43cc517811f139b0c241a58da902ab19143288d5a823f1cfc043863d0d2a453c64e90b521f2286438b85dd098a1bd408f8155139a472a35ec3970d7928be39f85250e3e021c31e85d929ae3bfc27c8c3f13c32784a5b8a2f045e328a4f0c3e713c13c2e1f486d69dff149438f85d929ae021c31e822f194639aca5b90f700860932750cea10c8a522a200c21108013bc627e8e6a9c3b165c70e4ec5810e18f430687150bba177c50d851c9d4332943248c549bf73a8471f858f1bf53a862c694c0932f39ac4cb83a307820bf46ff4dd79bae19143288ddf0b1a371a44fc3bd113d3a266d486450ca21d026ebcdd70c92465c6f04e6f87aa14926d4c747206a19246d44e6b842608040134e0d8b0e164c7064e59875a171c05985cc9c9b05644a84401810e18f430684011bbb17742ef812c9baf39342c68e8e9b5336a46524a2f8e3e021c5174ab7956e194449e49e18bb20fbc4f04dd58ac2441a6e4c8f91a07286cabe4c7b829e05821c3c3871b6d1f3e3e78d7f0aa635c25e1c14d067e08dc0828164974718f49fb808705ea0844947860b06321774096958a97270d2c9f445118a221c6a5a6c71f010e18f426283a321692a56043863d0c220f942b2498f97462f0a490c56b1529135e26e84d701a51cde39f8399131d14965c989210a4a1cdc6818087142e31443a38b4d0c923822615c721026615d428f85cd21be2ef697c81a29727340c39b85251242193c3208087142e1d063a08d5a924330ac4908b9325c231ea5c9c9211a06)) (q (ReplayFast.packedGroup 6 0x285a1abd2cd156e00dc51e92310e96225c42d880b06ae2bcca888a792a610d5e2c88356947b04e42a6851b14fe2c9a116c107109e46642c3822c92ff154c5af48c7806e2dc47f38b9c83ab00dc0ea482982ea2c42314ce470b2a2e52116cd071b2507564bf8add07ba3942083c723006e05fc39d810705ea08bc19d8397073208b453a8c8525c22f8c56d8ae903aa007c281871b0b9e051c0f986290bea217c44e91fb0e5206442c588c68c53313c52e41d5845e4b8417a833f06761c8c4148a550d461d8c2e385c902b612fc18186290db22d345ac8a3d03e6075443f4ae98ab2157c5b2858b1c4529d608392e116d22b6c0834395827218a40ff835b11f220a2116c10705ea08bc9c941078e76041c45a877b0f6e236422582191472178c36484110c7618c411c951116d1041e39d8723020e128417b839509a21ee493585e3256649cc38d42058126068a095c5850b222dfa083c1070e7604ac10287f7045a25e44c2c9850b2a161c58d498599ca162c58b422d845a25e63dc8131033a141617d8a6a845b00dc395874b112e202c4c2822d05e60d24591874b112e174c1d9850511151fde09c952f2af908160bf85590abe08143fb4907942e16fc463858b14e91fde4bc8a1719c50816483834913a6285a095c10702fe00dc5e1812b0c024d4c28895110fee07cc2c68cdf19c504ae0bf8bf1027200dca08820502560702102c13906ea5444a988a2500be07cc1e894ef12fe508467a412b82562c84574820511660b1438581f306321c64a77812c97872fc45e1834903825034608c37500be0f8ca984bf1a832499a58fcb1f0b1634023fbccf51fce339a288cce90b1a342a083c1070fee22d428841078942041a3fbd20b109e1fdc5e1c601026254440f98bb9806e2cb40d18b99021a02143958281286a1d2a574cae90b222ee2096c2f9025a0e9c4ba4b219a1e16445904bbda3e64e048e94ba386924f6a596c10d165a4ee412c8d42965b2cb412c8d350b0a34da5ccd3e50b1a44925bcd3cf1c712cb6a228e3c8d972cb46b6434185ee49ac959873b0c62060c3658340872b0e548358c10965b165459b4b23968216546bb45058a0a2a2674b8d6c930b2c8c544421992ea0862459c8b30b2226124cec73b0eca0eb41d886c905c62a9a203cc930b1a31ba10cc99d0042101a103c1391ddd072609f81c90a3a086410347e3851e1f8a591c595233d2bce5918b9d15e62d0c8828b2c89a313443b74b6f875a2dae8a181bf02cd2d7e67d83491b0d236610788d896ab0e0c6084b538b1637c25a8cef70b2a4cca5a6cb4d16be2dba5a6c5950b2e37e22aec55d0aa631e25a5c4af09621d92593cb27171e162c73b4b278aae16445bc4b1196222dc42c88e3e962316342ca8b8e8807078420187a0956f1ca43958cfa820305a4080816682f716cc9c340ff81fe05ea54bce071bea162471747e186921f846cb4a89951234e21a0c39506812a561ca959e951333a47228bf1220a35ca49ec727127929666258dbf1c210e163228349070928f699b8b6a87270e4c9f64a2f945e0d1c90e4a2f997a0d2c6104a0583860eb24edc18103761ec63d88316939b0d1ca5948bd8b2632c209dc8bd19ba164c673405f8276083c0ff805e917b163c2c68cd68d771aec986413b862a0c6c09d897480bf25d402f8316908f0d2c65a4393869204ae1c98591025519169898595265d18062468349080318046738591162d0d0617b926b06820da21c9cb150b1e2c721c2c38519ae165c58b43858b2a164c58a4297852e2d5471c4037806e22f41c98747110a265c4ed8645117a273401b8393108e36ec4e68393006e1d1c45e88850802164c1c249db806e273445e89db140a22f401b8393108f1d1c4238884939b22f401b83930e8e22144cb8651117a192401b8b9907261d1c4428e1d108f08444238a94917b22f44e646d185e61b42502c5971b7122f69e180370c92193c0518d150a4622f249ec7290e5633da423c2fb25e9190634c8edc87270e4c01b86411d42028c3a38523118119061c9893d014600dc1c988470c820d1c05193c319990e4e01b83931d4219240518c210692148c61e49ef87b237da4edcb510c8a2d4a4e6d3c302fd24f601b83470146333c3228cd287270d1c1c948bd8c9e00dc1a48c5087271924328864f006e028c68a93c31a390e166e386451b9500de01b827b0709081e10388f8806f0e4c01b817f08020e4c45e8203127922f601b863d072605fc48d88bd072624f431e8037014605fc48d8203164d269627e892a927b00dc1c9817f080200dc31e8393014605fc48d893d068e26942cb8c44927b18f41c98037014605fc48d8b4a870b05fc01bc3930146194401b893d070a021c50b87470f5d24f61c98385010e1e9248dc5d91e150e161c2827b1235100604384010d524bd41f382f90259246e01b863d070a0e4c2ec8f0b0ca2028c49e8525a5a204cc69e43858c9e00dc32880a31a2e0e1401b86510c9e028c1c987b71bb1044e32880a31bb100de089827b0226149431e80369227276c8038fe9086e3fe2316c56b09f2018450d862c8e93165c2c58cda88ef165c8db43c986962c42089c477022504ae2cb8cdc82271d241c98c2b0e92148c1c980a3010e18f40ba873b0d6a40744a5863319a218d408983c902551d261c985250e92021c50b47498a46) (q (ReplayFast.packedGroup 6 0x10044ad9372880324ac0c280370da61004288951103e6540439387e10b1a030468646d392560fbc0c28037109e04e42ad897f18221b4c4599501025a53ca4adc84f198d24ae3a395668fc30304675455b818224f21f7c18504c75084a2b422d936a04e41f74185869208b40c282630fc236446bb422d830a366c41481851b3608b42c88b40845b0614131855b027227b4116455b830a35a4131855b1256164c6bb492b830a1f864f68a168ab7163c6cd4263a7b206161a4855b030a098c427920b0919156e2ad899704c5156e0c2920b0ab606144ad82628ab7098c0c281310ab615bca658a4a8ab7098ca8881f3006e1cac0c2884f0e8e156ca8087e08f63165449540b5816a1ec24adc84f091923ce1e888f284c7098c35dc34712d9098e0c2920b030a4b4413142d1a61a0e84460429b8e8e49ea131c7470d75032e04d86970e7a098c64e92a9152a0b7416884d714c2012c06581e5141d0a6634c808100fa0a6c14c48b98b260f6c6a8472f8b2e162459c4381870235842c78d70870316342c98d6485a30e0416895b101a506161a481848c1f1c5c17d82f90c1e0f941f680268d972de49e794fc8abb39c42c58b888aa7154c2af855918cd154e6248553188d155e2c98bde89e32e942c68baa881f2bf42c48b0287e713d439743c38aba319c2ab8c6a864f2c342c58c8c842f286437b41858e56061420784f10786269410b821124d6523c06080370e96227445c886b0d960c9c2ca83f3166124ae2c38b389173256c7098995212604d44ba83e50c89030e05b80c305d5085e2ba8139042e146c8ec851f0e3213f41f488b912560c622c1c9b5022e36c4ad044778d3626d41f495a1295a36c21f9cb43002e2cfa1e1c583081e13c423b821107862894006801f1dca0fca2c1c9f308ef13c42078185068e2be41c78a7508ed13c60c28a2f09e22cf42ca8d7289e300dc39589a5145e13c42c18897291e1d2a2c1c5d310b6222c56e82ed0b0513c62788a88945f26944f9c7f7081d22e625088b8934b0d1c0c2896d95f21e262c592168a0b174c14543c38786084438b957e881f06140e043ef87d227cc4bf89a50a39085e4ad821712da1e248ec83ef12e906160c2840f02620c5c3b7819d0e261412193ca2f23320c9c6ba440f868e061439580370e8e30d46178a9f081e0f4c9cc8a8e953f15643a383a1261a04cc2ba8a9f0a3d2a9e4af8a16923f068c04b87df18a615d4802851e91e707cc3ed43d3826615d4a5341858e5600dc3a381850f9e247c3a5889710b60f4c479858d151f265c986491f806e1d1c6b88d7f150e13bc0988317063603044cb82ed03e636646cb85d5275d23ce3a3858d261a35cc479831a87a704c41a3858d186506169338133006e1d1c0c28a872a62072418b92cd1c2606741e88d9705da34a45e5816b1fc609641e98858830b0d1c01b872b02661d2c44b889d10562a3c8ec81c9123e06141f4850b1de2503a547c85b026600dc547897f156e0f447f189e5154d2adea989178954f103c0968316951f0d1c5478aa707a254c4a734aa7806e3f8c6c0840f1ace03049348da0951f353c2c48d5494ff2ddc2c58e5694f30f9c1f789750629283e8548987141d1f6e3ed80c894eb1a543308f0d1a5a182c25b846894bb2ed42c38bb6947b4b0c94d4a37899a4562517cd2704b22f122d9c4cd1c210a462d9829085670acc119432b86562f6a512c6611c09282e3a48b151413162458d41c9842207224f9c5bb136a3774285496d9e8625b45478717146d04b638c812c8c8315d453844d185ee13421c7c6610c8107361c781cc8d930e0c55341d1803a07422b2c60b0ac90726364837503911ede10887b6937f13649bc49a1805e44ca34ec69d1c8114ce39e85328c171774305436380ee40e2198c3631bd9042e198810a92ff13eca7749738e8a27ca33dc64916f90a8606f82a083a3004450440e581ca07421e6c3cd0cf512a62ac84a892df15bc4d0449f945e127a1b6d40b06d925b64ad8a0a9297502c4df40178e5a005a48dc6571235241e2c58c5a918f548c5eb856117dd21a632b94b6905316346bb46c986ea25ba1c2c65710d103060608e01070918a62b781e10b521fc40df90d6870b030453480c10a2a0824855853f0709148634f80952b650b3691b9247084e405a083c2cd0495030606086570bb20844a6490bf0d3629dc4cb90ab214a0c6cac5801f077a47dc083844b06831b2451c41078cae42fc34d83848183041c17a8743045e030432d939319b1041e06085230182196c08384a105ee13443dc85e300460bdc391873b000a0d02083c10701810e5638c84fd09f6259418c422d944a53bc02f41078cb61ad439d8521203a252c8988cd10fe2041a028c09900a105ee80e873b0d6a196c4a58cd0820f1ad40bd85210cb6252c001839b0c6a31c405e92090d2e4f4a060c0c125c2041cad5822d12e605fc1ca8629118e16542c58e34872b08bc17a939302720e542ba89070a3e2b8456683578ab23352116d2e1162256ac09c896d0729030606088b50ef603043db8107162254440f98131105205fc5dc87471ba907562d8864a8183041c01b822d156e03041ab874b112e216c405897f05ee49ac3dc81f30c5207540bf497f806e48c48cc859515e604c4a8881f3033a2b740b58d211a9a2cec6d6435792fe4662060c3570182) (ReplayFast.packedGroup 6 0x3fc48078ffc83a7167c0dbc2bd04d1063e3428687010600e20bcd235245e11147f7410b809a0fda06ed167226a41ec1638ff2816b28bc1d640af9fae206c7e740538a46014a054ce751006201499187c3134a230204fc8a7079d014e04f805301560ec412380a90d6d02ae4b68750813f027c02980ab0e0a0eb405a8147062a093417c8d41018202ba05ac0ab075a0ec4169844b14d21c8c10890f3116a0e343648a0f0d71006600c80dc813f29840a388b500a6236410c80ab0e0a0ec454a809f169902be35a8b9e8157014ca24406b88724a1c92a40538156014c0358de7062a051c17c80c101520ea46a0824a8153379c18d926b02be056401b8747073a0c2411d82d929460a1455b406b83ba014e0558053062a051c17c806b0182094412682d30465027e34d83e50f2901ae05580b50bda014c18d8135062a1c4c0a3839d061206dc2db83b1075a2dbc848810b066206043d1809f018208f422581790d9216b43b288a700d639d405480af035e0c947c28f871ede3e340c7803504f2447a0d7c34d2702200c7c687dd1f4502be7cf8fbf26623e22054c0af1f7901ae05481af03a600bc0ec806b0f0e07e20e9c481064a430c85b82c7204906be0d7824f005e01ac3c087850f921f140fd81d317fd093e8a3911d058e413a054c2570b9600bc0ec81f90f92093c3c080a900c9172e240832521a610b48674481869a4e0440390510f0a1f2a12bc1af14ea00bc12781f903f6095c5ff8ba9058e416a127c7cd0f921f143c081d3120d05e62e18178836f051c3a38a8880a7084405580b5006e1d1c18480c103fe014c0b3824f036e0a162e58dd0836f40540db9182849f093c79b83a8836f0e749ad823505a6423c14282c7177a451418e881c80a7082410780ab0e8e1c8c2bd83b1075a4d6c11a8a2f25620c4c02983f10242168424087610b91014e3a3857b075a28bc0ad83b105a6112c0608037016a1c8c879817f116a0e3436484950b5a283c48987f3114e247c7ac8831132e10e40db805323e20a9c8e84a0f8eb60c0c35040b58e8e030433340ab816a02ac5078a8f1e5a1a6c79a4a8f816a0c6c547815f0b9602d418a831b028e2a3c935939b116a057c0ac8a0f015637441d887130e320e74391830905a608ec4b38aa7110a2ade88891d3064a2ef2553c3411e2d2a3e05a8147141e0c5417c80ab04a209341698a8f046524ae45a877a816b084410781ff04122a9c1d883ad048208d495885cb073a0eb4517844b013a16dc1848351100e1e1440287c30156283c0ad8ab7110a52241c680b512561f2c81e905f205e4cc48364ab7875a28bc092844b156e007c3bd4ab783d21b22553ca0f073d27ce4f98636953f40543e5908e919323246e649db895a3cca055ca61141e0ec446c831505f20b4c1718247047a0b64135809d073a0c241a888070f0a20143e1831524d6051c54485b7075a276c085892b01561f2c0179031209e41449989024952b091c3338147151f22d43bd8a898af62dba530c243076127ce00281e918751d3617a87230e9a00140f4495b93e600ac017895a81bb29847e940af81ba3e847e48f75015e3eb253ad185085a4622530cfcd08423f3a517c3170216058200cc019087210b48da4019803246fa252cf771efa10847bc40dd9eea3f4c06e84a4944b3f7c2108fe0894b3e2c7d08fcf094a3f52373c7050dcd283e3828b6883a7037c0e9491392262aea055c3511006201c98d8785226601943e580ab2082408c8ad904293e70d4440387852266241e3e58906925739d41a888032646230449589a581b2074a027c04d009e0c6a4cbc9970872111483d4997a11a10fc83c496d848a34fc0af831a8dcf112c373929309624cf24adc03120a524ae7b78f7527ba3dc248fd0091fba19ac80c4907a09610b482348c19f0e3eb49ee8f9c916706cc8714831a4ba47d433592528fc32064453933c8b970ec41d682b521e60e345b78241062a1c4c45a877b106216b42e5817982f21d923dbc25917e91e262ca8587170d1cbe2ca8b968e0b0ec43c785791a7e09045b746e79e660ec2366c2b70d991ad635a86d38f6e42aa35bcb9f0d6b165472944e78b52139a306ce350b162dc2285ce0d2549045e08b850a89d7136438285c8822f26d41f4869b23b2493c023800b022e027405f80ef08d213aa2adcb6716a62d5a23bcd7d0b162cda207c40f0b2e241a200c72f1ac6162c59943ef87de2c0c2c38afe87df16542c58c6887a72cd42c58d6e86af04cc48f4333989e371214dcb8b0b1639ca116c7270e52360a103c73f045e407435a865b19a1061610381850dce061410391eb1a1d081e0c2822d130a0a6c4cb820685370a6c116c20707de06141688333045a282a199c3ef040e0b442ba81850e8e11dc35b85971ccd0b4696883d2840f0fbc905818507de0b441038985030a0fbc168820706660b4401b855b0801081e2ba82070272147c1e88aa7163e2b142548cf30b162c62168c305030a1d1c168835724f516ee9b593e086af1d1c96885ba85a30fbc0c287470c1a1ca4168874706ae16ee3c486b6880304c4a88819d03e62074781950086af1d1c2ba92d10266183428f835711810fbe0c2874707de10045cc822d07d226d42628a87042608042c888f9281e1ada288cb1d0b1633fa262c9b50a1616ec0938137098910060c287471256)))) (q (q (ReplayFast.packedGroup 6 0x2a4250926b0ede07fc107873f072251441fc833d020627c41b6800506250cc63a38dd0815304842a6805f028e02a413b81530cc502a602f812106b6051c0ff92dd024a4b8417a8723066229340548a5286631cfc252854d0146009c1d180391cb60c4c19d92a30d161d8c2e38b688627153411b8239116605fa0b2c14d17c608dc0b2412180be2b6c09042f9828e017a090c05f25c20482127c74b2a02225c42d87d91cfe161c725413fa7ce161c56c412180be0d6c17a87230e7e048411780c10d7e1784569863b000a0862096ca11091104860908b6900be028c805874b0322162c2c38b6c82432da4016805f06b6028c17a87470e4622743be87370e7e0acc096813f298649bc35184bf0f420b2c3b283970b5a536c0bf866702422314038895501a504fe48c860c825b19742ca858b17d9017e016812d00be524435a8470825b00b40c2872300be1f44238813f2a620dd4127831681bb1ee4189951080bf017c3fb802d0661031e39d86bf0bc2406ca67812d0f4216bc31d839b0fe60aec30d405f805a061417c80c701ba017c09d83490701017e376805e825b1afc39d80b9186e1d9a06ec02d0c02031e016818505f2031c09f83292a620dd418b804f08bd031e016818505f20e4c06386bf15a61a4c06e912f0259031e1c9802d030a1a4409c884f072a25fc0bf8ac3127a1adc1e8812d0bfa031c18c4393805a0e4a35bc747005a223235ac02d11620612349c6910e761afc50087f31175068635881a10ec91976575858715d90be639182f929221972342c5e70e761afc002920d047218c232ec7d11be519269f186e085f31c8c96682f886df50741b78a9a8b973ec486c84390cb90dbe066826b06dd17062569580849f2a84127459f914e425c379454f8cc2554a1cad56b07290b7e16382df0c9227ba2a5d51f22850e561ca851c86630cc415945419a92096460544ffa5321242252c00503d2536a189c20f04120bec1898481833a110e22181a288e32e8c2dd445f86260824127c2fb0346093c0ce8443814202ec97944118b0e3a1a1ecce1f0b1e3a421e9c5d10c3e1f542fa43a99ca61edc69d4351842226c202fc05f0bce25ec0ea4337856e0baa198c34913090b7e324864f1c850b3616f93ff059a48cc214922685bf431416f922f08564892166c4350846490a163c2c7059a392209ac185062902a63fb88d901523c8409a821903fe179c0db43158f1238dc2c58b7285671ec41e9429584a20acc126413586360c5409a87190e261c5c14a41b78d220ddc0db868285f31f445ad42cd87b20f7470d42c787b60f746fe42bf921e09644de42bd93621a3c4c38dfe852b1c8c05486911bfd093e17b897512f6093a142c0cd01760baa12bc72f1c91093e38b81d512e908ce5268a6f157e153c54541fb96c6162c70741f98e261c640e18a7a83ab11741bb4151852a0a743498966805b05440168de7028d00b653481511bce24dc18a8151063600b40af815903aa435a0eec4cd0b8105460ee87b903f20c4c17b82fb03ba00b40b0815123f907e6a8881dd83f20774016856f17cd07e645a81dd12de00b20eec6d316d1071e2a5815b0a8106ce2e685c701ea1ecc25784e4816b45fc216916e815f02bc05a8447087611047f641af9ff606cc87f88b283032e5c2c58e7c82f31e84258840282cf223c27f802681ff10e421691f881bb178445540af816a02bc21e8435202102be7f98443246500b60168deb015d00b6098802c816b05e405a84370872405205ad00d087e4952057c02d026202d2035d2351ff601ac80a40ab93463412016c6d30059014e34686af023100fe5cf858b1d0900b6391830900a600b40578147062a49ac18d88b50e321c4c38b82f902b200fc291939b0156057c53480ff02ce03746ff4167873a1a3c1d88e59110a199c11d953b1ba22ada07fc02d015e0c5407f87f30762091c11d87b481ff00b453480af0e460c5438b80530e2649ac38c8dff0d220ec412381c6815f379c01640a98106117410c402d8a460ec446c802d028e22d418a897505f20bec935805305c60b64a9d80a7015209348768b6f0af622c41d680ff015d02a6016814716de014c46c802d062a0bec17c926b05b254ec05380a90cce051c495857a815300b40548d3e814f26c44c380a681ff55840e185c8815300b418d815b047a0b6446c82e3013a49ac18a82f92a76051c45a897505f61c5c029839d06121d1c373916919160eb40c087e101fe169408080a902fd04061f8898706ed03fe34580dd88be28e2054c01912b60d442528fb103ba06bc05485bd064a3e5a016c0530e461eac01683b0815f179c15f8d4101a61b04208845f0c6244bc38886c2805b00b4080816705a60b8c10481ff11b2014c1d68b6b037e50ec95180af1162173427284b113d6031423840af805a05a418987230422059c1d68b6b066e307c0ff88d902021d340fc8a611ba23fec477402d842207e4169823505c629840ff88d900a61c8c2bd88b1075a02d41f881250626056c87988b5043205fc1ce802d110a02bc48988190b9102be01c935b09ca425c70b95610962117c1668a9b0d160374451835303f602bc7ff8f99201240647d4861d01fd07ee213916f22720b1c840402d807227cc38881fb12261fcc01684110d16097c45141fb89ca558444484b10c6907e653090ba83bb) (ReplayFast.packedGroup 6 0x15bc0a98be702c6010cac5801f113d0946173800506de09dc39f873711ea09421b7c381069652ca1afc09723190d6e204876486a3161c2c98bdd1c1a04fc7058b8d1a5d0d0e2c98589254a197ca728e22865b2e4c9f641f9a4ce0d2c0fc432985ce0c8e002831b88020d2c20743198e7e0bf41c882cb269a2b220e6c391255e0b2c0e694d0862f361407042fb880616a419642518d2a153c3308251001a2862116c7290e4e31f411642f98e8e546217bc64506962d42176c3e70a3104f609e81a285d337045fd42e785ce09dc1c487430cae08bc434951313710b9e17381c904ee0e2439f9161056e0b94ab842e7ab3609da137c6571d8d09b617f82e683db1d0c97d913b04de09b493f832303da03444db83430a7a295216bc1eb2b461fe4a99889085a3057c08f425184a2554c021861084ef1e8c107852505a204ec10782e905a200140df834705ae0bdc0ba834701c21cac0c2874b112e202ca3e834704ee112c0b58f5c85d30ba416882ed02750bde96881f885db0b5c174c68f25d50b5e00289cd05a3083c16881c9037e001410793c30b760b44395818514e215341d882c312be0b5c3a5889d0efa1b7c25f85c90b5a192a16bc34718c6164c63942bd8e222ab213bcbab02b630a2134c6b112ad093e57b858b183508e616b95870b5e2912108cc730b1a325a107c0050413282c1a3840e83ff0d1c62e41f9aa0e1584a4c408f811e1f2a0f0d48f0696154a0e4c68f07a906fe31e9153006d06be6fe808917e902e62f08823017206fa02fc05f04dd02ee18185cc817302e4857861a815f02ec9c5406982fe06bc03480af02fd04662f08118837f178435f8cab0c4a48320bdc86d15b905e66b58daf08a636520b3c6c70d8a034a0adc2f306bd04ae2c7858d17b1011e02387e282431a3451a40dd8b0e3422066c0cd019e0e343b540c782561572002c0dd000a0bdc25087232af613443dc926b0ede0094342836e800b03748b48004809f29bc2c38aaa800b001406e822f04ee031a002c0c7000a00b402787b925a218a4509404f800a0e4c0278005073e384c06380dd005a44fc3d081e10fe2000c0df82850376048417d81f90826189c31789650495048606e8723063207fc1078120809f1aa470980c7000a159ca128c112a6208e40278480824328cc0b340c781ba45a400280c7142604e4709812118221ee446c82fb14c904861a880c7818e1fdc970835a818f031c06e873b12f1031e0028315018e03747008693070a00b40bd8005142e42ac043890f137a27dc5688ae715ca07cc9f840c7800a031c104824f06521b92063c02d01ba05ec0028723018e04843ad86a103921b92090c005005a03740638269142e3cd206ec12125ae0372090c0dd02424b54090926b03fe0bdc4ca876f078a0dba098c57325b5048606e813102f2428c090815b01b905e696e8131878a0374016933902622b0441b41319eb6037207fcfe501fe2892092c303091d037606e82f70f72037417b8995078a037417b812481bb00141e2813101ba185c1d18a1302f24e52098c3730a7e0dcc97083730262001406e83730c2e0f1401683a31532084418b831b05da0bec0f983e106ea0af465c858d1d220ba473142bd9b4a0af443982f886eb34ec72783751af50f863898a6b03390846108869b0c1e0c621e2c8b101b90e8e06e8c1106e5085e34b86b10d56135c10b43958e7e0f121c9c13906290dd65fa8e491caa394c162863f0e150dce0028315000a1fdca12435b800a0c521a8c0052849037612794cb01b90cee70d858f1d19037606e824e8667132c2d9433187fe0f4a17ace1b0b2e2e5a163c2c707c1056e39c82f5067e056c96d432d8a66150a17cce9b1d3a3a6417c949486271cfc39b88f51432034c26f80f685f3150474d42bd9a323a6c6a491051815093e15e824f16b50af612780051eb63cd2127c7f725de093a13ac6890d061b1c44c426995ca23844de890f1492234c555424f800a4faa0fdc1fb0b2e16245c3423989f239a210cc5011479074e3218e9083234ecc72440c1a4fe4bec3b3405f84d24a8c1b94005805a001428a8563030900160028a7700bd029e5ac855a80bf0014016818502920d4402f83e507da086202fc005042249ac0028211005a06141a8814914f20014108802d030a0d4471692b500be0c6402680a7130e074a02fc02d030a001410883511c5a4ad42ed87230e321c4c02782bc800b001402f80c10d5e1a345698ef882cb00340b241218472051a054c7370659017e002861700be2b6c02f80050e7e02a46f985a10b5215bc37140a980be4b840bf8ae900be048405480a303e62d6c12787290e4e06442c38e26849f093c19942378b5215bca8b4165803e0fdcab5412191fa0012054c14700bf001401688fd0309001602f8adb0242017c05480c1045e1c8c17a87472726178411787430d7e48340029119082d0496935876f03fe0dba054c05f25c2211402f81210a9a1cfc09282f506da02a4051802d0e462d840b2801d003e01f405b80c50bd60bac38d850304ee100c5f3823f046e09d4463416580be0d6c0b280250431059602f81210a9a1cfc092835b05ea0db405187470e46009c419800505f20c4c9c9833f06760cc40df85c70b5a034c333817f00e206ba092c2f5024a059418c436d8e7e0e5c9ab40a98e46017c17a80a30242)) (q (ReplayFast.packedGroup 6 0x1d14065914f0d7a0fbc0b7884509ae025429081fd0ded086609e8153031a1a7c3a385ed0cce08bc2ce936e831b12dc0c692d102790636002832c827b29a42f68747027a0c8c34f818d043200140f0824509d612c62548666848b0634122809b08d609cc2bd92791d9e023c75f4245848e0914064413d94d204f21fac4b107ba0f6c98783f4896304fc1a588b91a9d04fe6228593188d04f6191813d12be04fc11795ab073232144c8837e87eb0f741ed8d60827b12dc09f83230bda551c04bc22f098612c43a1813317c632041fa84d1012e04f2268c133140e48346118d1a898704cc0a78a4f067112c6099892e827f00143a385ed0cce12c434c875b01460784116874b112e216c1c0813f27b618e41a58c6c896f00141b744b18bda1d1c3a78666864756b419144a9845e0e64642899107f30c0c0698ab5012a03da191c323000a0aca191c3f901770c8c34f80ba8583034416091a8894701bc4b443e3845e51aca8682ff1a0502ee11780050bda05fc1cc840307c615d44c880bb2ad60f44251834b01c212a449944a393da12a44e941c183820d2ca0a43f98e8e17b4333832307c63b9419743e387c60014a0a43e38696070204fc3e3225e117404f43ef8d62048437f87650386135a1ccc3991b6d0f0e11683410e96225c44e885b0efa0f0c20383ef0fb218e42c681f307a21f6c64b43c3912e216c44a834b078616346cc8d7f0ba21f64277830b0ef10f0e44e877d112e216c6ba83c31af10fbe6398c6f07871f64479863885670fbc1a582b286eb0e441fc42d5891a0d2c16a43418f9e0d2c1e1421980fe007c10c956a856b1a44247868306ee024c1b24219aade0fda108c15f0fbd01ae43b806b25f22a7a09dc02d009b12dc534824f0276013453882d10ade112c52b8f5d02460eb4a4495368277093c0268525009a52cc1a3813a809b0134390824f128a11fa0c4c7610ec612e4ae28630809b01340c441df8d22034422d81df03dd062612781b70311071ea7494c4836f522400181b68313148c12783ad071a0ec40ba800304321d1c2f681030126121c4d1875b257a029494181c7031206720e3c4c3022a093c0ba800313460b0c15a83410ec612ec0e38210856b0b0c3b28375097208449c8823d2419086612782190d2255ac0db41df8d22116c2588488836f1a44a4483ad07624af415a838d03be54dc0108123036e116c4ea41df8d224af495f850103bd0866291821887cb0964a1f4351a4924bca10cc24f02ea000c3a385ed075a0e341f281a3033a024c4d1818986a2128c0c4821887cb17b412783ad071a0ec43a384d107ca1cf40bf84a30a662d2c33382cd02be244a268c123098605d41d692fb071a0ec43a386050af62dbc123823b2222474c8f9933125e64512108c93d22ee1344070893d0e9622743be821089a30d1c3fe8a5c8423084436d86a5080d0e7e0ce95490a3906262d885330312448a1a8c81d2ad1086652f884d04310b3e09794fa824b024c540404d849e17b4026831f015616b42d78bfb012602f636483ac809b257c34887d10e0e0b3c2d685af06a202f404984db25ca068c092804d08ba0fda1a8c6c902ce0d42055c95f0b92408442e84d501550b3e4af85c9204213544e74215842a0b3c1cf421592be171c1d7909904291206240898c85d33d7417492f2896f193c2f6817e87cf305c805424f87ce001412783490d75093e1f38005049d0f9e016948909ca0d1ca0a83e709a212dc27245018d22059c76f44e588be52241f3898509a31c84ab98841095e136c93c80030b5e268c1e4c3e5075d093e90b824f0b160f22261c747169112de1a383ee894b539c61c44a189b24a22240c2671295117e288859108bd11c623885850b162e3a238ce770b222e1222fc58516350f9e2f6800508be0f9c1a38b15068e1d220c9c19315b9117e1f391b727d20f9c60a872b0a46318c494814703e61e9462c908318890f9e1f3834b07ce0d242cb8af687cf165c1f3441789862f4a1f3c3e7068e28221f3caf70e562be40a381f318860f9c07085d3082e2c14a04817e882f22bc3d243e795f2310c457814727d225bcab988410aea16b42d7854b07ca091409483e68827089c9c942098d621e820a3c14704120c6a207c7370e7e059c3b282cb0b5a36d20a3c147041d10266ad8c2f1316263a201c73f0d7e08bc08c440188020d1c4234401986a0d2460c4209a1e608221f6c3e70a950826016820887cf03cc27243e585c60b4c3c580d284db179413643cd896e0f320eac5e703a9018627d806087c32d544ce43c58d5e15221d1c00527490e7e4af896087271c7488a43858e5219ea081c103033d0dd639e92aa8207068c081953686a302943b343438e420972194c3071cb50946128827b04ef09dc173825104df4ae432b826f045e51bc12680f1066d09461288171000a0b9c128832904060caea06834b18b90946128832b05ce09dc00281e106ea0be2195c7a305ce00141b78251000a0b9c1a889b104ee06fc1ba822d06320d0c1c0874b112e2274688850b027e4f6c437886b0efa197c00b866d06550e069d6834b27b50dd60a9856f25d2169c27285cc86a31e8c00282e7039209dc0df825106a20dba1b9d1ed18dd0d4638f835106e607821a8d44d07a20d0e17d822d0e96225c44e813f27b621bc415834306960d4462c43739c5a) (q (ReplayFast.packedGroup 6 0x163439a41c180d2551c0e0421993be24fa108c38919821cdc59583ae80d343cc034420b881e0bea034c00500d2482c03485ed01160104103c207031b47349ef40bb85fe104a020c0410173251c31682ff04624e4a020c4f90ad64b4439081530e8a051c02083a280d30014034406b849203b42948029112101a6035808b014617b40f08069045a1d2c44b885b107202e41a5817f01761cfc051822d0e96225441f837318ce17441c286a30eca16643158c688173102405c8211187902e60c683dd017102ee1ee85870c723222034c0bb00d601a43a1822f17c61cdcad58991190a4bcc06992bf056502e605c85f8817701ac034808b014602ec10542118f2230ca105c1e1045a1d2c44b885b040e1024983885b031a0f747e8953e840f0d2c0e3418d86e6538c5e240bb840e022c0f080a30bda05fcad58693017606342848d6c831b1ca4a9f80f707ba30cc6b88d7703ea337a07bc74b112e216c1d98fd101c102ee1a580e10176319c2c68c7881770d2c394874b074222749638c6b27622e9205cc0b90be501ae035940100d101ae04580bb00d21d1c2f6818d0aea36cc113814f0cce07f40f981e5041603dc03541ed8aea36cc17f873706da07b207bc5ed02fe156423b406b80c2106c2f687470cce08b404580a3063a1d2c8e991f3112e4aec42d931b01ee17e43bf83d1042201aa105c1f30176028c1a5820b0bda05fc2ac95c284170c9c1f38b090b1632220fec24b049a07f4038851b005254320fec24b049a056403880290671053e2ba8db3044e0bfc030874307c6369c9b782c1029e07b61818840831b070405dc069017630ac0fc808b01460c740f1822d0e96225c42d81ed031a1f646c7418d83f208b43a5889d10d6225c42d87470812063461e8c35069a17441ff83851006188c157931b043d06360fa8bcf0ba206320f6cc2b03f208b43a5889710b60d2c0fe87d903d907f61a58c2b03f208b43a58895107e07f41a58c2b03f20f442f7940f09da1c4454182190b0a31e41058c92843331dc644820ba5be0e142cc94ba83fb1d2c44b885b0c7207b6a0f8c9283c704cc4bf8743045e196c253955b17c6179427940bb80d2022c0a281f9011601a40a280ba831b07d41858bcf178e2f2c7828bc8828b04cc2ba8c530a5e36cc28f871500e2292c0d189fb063e099c1bb40bb80d2022c05181fd01762b742fa87d90dfa1d2c44e877d028a04a407b818d1b1d05163a3920701c102ee034808b014607cc0f180bb07a217bc116940f0e9613b43888719112e227444a888b10d61df441f830b094a08b404580a30bda07b40bf818d07fe14c43118145043a0cfa0f6c1ed156107f604580a310be216c44e887f0e961ca455881ed1afe16146be41ed869627649378ba683c701a404580a303e602ec116874b112e227442d877d0c721d040c68bcf03ea30f20c6c34b19262ebca438ca4817704cc3908743017608bc1f58be313ce09b4094831f03d904a6348840280d3001403480ca81731c0405c40cba7b60e041a593d081730d2c0fa830f0a1e2f12034c0050196022c3a385ed023e051c2ba84170a32147c27d8a1b03c607944a88159065e146427d87190172199c03440b98e424bac05c86a0823f04cc08f852e81972b6c19540bb845e1d0c099940f0a3e1c5427d92772a1a057416081a30a4e0922045c0052b5a04a406585ed045e022c16e824b041602ec14c8972817704a4103808b82521d0c1178be30196028c2f6808b02a605bc651951327263c5c3da8415017601fc040800d00fa020c05b84e90ec615fc0c6848b0f4e0fd433a91bb23c24cc489a40bb943e07f2045c1290e8608bc5f180cb0bda086405d895f06ae022c1678a072a961fcc4508176811702ec2f6821906ae0fc4045820b00de0d7a045c129043202ec4af8743045e2f8c06581f10bda04a44af835707e2062c065827301461cdc64083f500e2022a05dc12901760aca10cc1290e8608bc5f180cb01461d1c0e082190d3e026c56182290af60e4c93c42298e86129ca0784f3161608a2094c129241604a4149869901960b7437d86f509be08ac4af80a8852704a41158293047f1f7c091809b033e02544af873f047e103c1b68ac9063254da149c0cb025208ac2f6835701460fc41fa81079e9e257c39f87370eb6097418c8bfb0526041c1ad85ad06fd08ae1168129019609cc05185ed063611ac34f822b00fa020c0b2956b091e15d41e884bf05aa05fc2ac908f0e96023c22642d5ab96274a115c31b04560aca07bc93522ca1d0204ac4db012a0b6c07b422b819604f409442118a32393428f413d8aea018439b85c70b5a0fe41b68107041625a2045c091011504a6094813d25a2032c13980a3045611ac04d82f924f23da47688211011e3b0211fc70d24f108ae094813d25a237ca0fed39309460932083c22b020d063645083f707821b5209ec129128e0b52093c02711f2049a094c22d0196028c3a3813d068206340fe82dd043203240f981292a0203841a58829231504a616e8128843304f41a080cb01461d1c2f6857b07e20fd491a41fd831a04f405183c306dd063616a813d8a5a0caa093c301029a049c1ca902a819704f4065818d0d3215bc2ce8be7047e4e4a0c6c5ed0e8e199c065813d02df1d142b7815324ee16a42a240cbab5a04f40c682190bda001414c82dd0d3e) (ReplayFast.packedGroup 6 0x3482c92ed0d95041e006829681df261c24740d58d3230ac04d84d9059e11444df406989fe138201cc6a502f50076a398e92802b07d43218330801b003400a80690f1e19a2006c015016e031400e935d09d2020c03e801f001a17b401c83f70916288a01cd061003b005403485fa80372afc00f801b001a00747408ca90af9005600a8211007102460fa8192807300543c7803900d2035417e873f072256ac0d0836d067a05341b480ef0e6e0bf41c88369255e16b406982270e7e1bfc189826b06d602440c140ef87220b2c95787370e7e55c488d867d062a1b9418182b481ab03540778015007201a416e878f0bda1b944fe831481df03bc06a8015007201a42f6878f020e08fc18a41078f1e221433383f1058e041c79a40ef802a03543c7803900d212a437240d5802a1e3c01c800500d217b406a873f0e6e05fc35e88f506262864069808501de01c40909395025a10740ef863d232204a40ee41df968e0fc448941298b0e04a45e441dd9c9e2fd41d48e530c8650fa0b5c5871d05046e0fa87c681ab00543c78039000a01a42f6817f01aa2214905811b18ea2ec464184ef0b0e05aa08dc039002a482c034800502360f743c780690b0e07747e888631002534c0fa85870f1e3624283816a83bb1e3c5e4411b8f1e393c72a8bf51a7607d4178920b1c564cfc47340d5802a1e3c0348039000a464400a816f0bda05fc3c78069007200140ee81df0f1e01a4a69864d07ba1cdc4c88c8501a60354309878f00d2164c2ca858703da2f240fa8fd103c6218c08d8e3083db1e3c6ca41e39fa2216c43f88630fde07d4162944127e24984a618283093a095404686ad10a21e4a0efc78f082107762f6817f1af639545fa8d3b0c9a07d49f88e530d260b1c6fe84cb28810056879801482fb08bc1c391610712051664d8c80825b196c55740ff813609140f89244802b00e400a935d03bd00560f192d703c604b4456817d0bda00541ee817e802b00e40be81dd03c607b41e88005042e00546e18c6b1ae238ec5f78e2507fe17440fa82c50e5a45941e9885910b61a8c432887f0c4649bc94a87e1267a4b2410e84bf015e0e5c0a282eb01fd00560f68005042e43bc0c681c70bda05fc266801529d9074e0e98a3683db07b41ee88ce802b07d400a926e83bb30740be803900d24f5c1ee88dc8383287c0ee417d807204b40f181c1183a22b496b8005040a16340be863f0c9a377a0bec5870b1a17b4115885910b620fc43f817f1ce617441248231091a30e46bf817d09de1cb449d8d2884634a542a68230849316342ca84f117ee2bbc277872d02fa24ec5e042318b0e1634a6186a3267a16648598e56845731fc2fc840703ea300a102c0050b1a30146f08e611d1e325ca6e864309de1cb431c81f50f8e2184186883d0a1d07c63f98b0b09210776125824d00de281c0f8945f0c6e0ab41de83de8383078c0968039040a22b400281ed042e07746358d711c762fbc0e081f5058a218c8a087ef0d461a949308e3d04a64a5499e92c90d2215c40e1868708b616d20eec21725ae077210bc63f0c9a371a0eec1dd057231bc6338c4718fe0ffc266844883bb17b40e0886110b620b442a887f252a05fc2a684cd0dbe1b64351933d0b3207741d28d7524be35b20e0cc7f0381081660e81e283db4f8c71f41e38072077e0348a1283a721f400b412b8256155c5f741c19fa22fca0d0c73f06e905161cc873f00de01c40ae833912a2260419f839712d2034ca4b83ce825b00e46f940f78fae201c1a7403980720cbc01c878f0bda03dc09684b1027904b6034803901ee1e3c2f6835703f503de01c81ed00d200e43c781fb028a047a05ec7ff2075022e0968490807301a401c9061284901ae39f914b034101460288e90807300e4296808a807343cc01c40518b0a3a0a01cc03900d2014405e858500d502f631e875525a2543c0f181d31bc501ae31e875525a2376c32686431d0e078c7414051807218f43aa8069286100e603492ef017a04cc045897f00d200e4028831f0722012c24040518bda04cc045873f00d200e4028871906da0e54977806b01ee0e7a094cd45191e0f9474240f780d2001427e871903e61c841e889f10bf2543442c8371101203dc2c28d47193210148c540f79a8a323c2028e8480d7226438a813310a608140b340518e420e9c1d14039826625fc0288039063e0e442404039826625fc028896906da0e5439f8039281e147c0058227208a2544060815d03461a440ef821700d500e6977813312fe01444b48395000a1cfc96883d1007213b447c8227208a0304094816b0b0a351c64c8e6301ee3a420b5cd45191e397474180f785e207d439687c6807304cc4bf805112d21c8400284cf0e36173c2f9885910c620243f780f709e600e4113898102ba440c1248085058609fc14181f5185903de0a693a9067a05ac1b880f70b0a351c9ac8c9881ef35149ac8c8e817b4a5c6034051826601bc1f58050811701a4a1c943080d3022c03480f7018a02dc05e40f78bda022c034800d003a001410d80a3038208ac39a80f70abe08a207bc73511ca17b4006801d043601f4040895f028e3b9479080c320ae15bc16a82290e520f7407b422b845605bc4a3422b80fa15d400288e50102257c0a38ee50186415c16a8559045324944e141c180d2001410c81c1043f))))) (q (q (q (ReplayFast.packedGroup 6 0x4241c8954e81ff025c9ae817a812f01043d18096818f0944a5e40978082025c534878f01fe031c00680e9024e164c62f40ff812e0104063878f14d20d5c0068183001a0bd204bc0c7001a025c52c40e983ba392204bc0c7001a025c745858f1c31025e063804101fe1384830800d14d238240658333012e03a207fc00d018e2d72074c0e91c12199c44281f907fe490c40c92570b36064a063c041018e03fc254823e81ff01040638a690f1e03fc0068121029e3092090c00d04ad03fe02080c709520104063878f0cce04f2063c00d0082031c0e6869f013607c40908e09019603a42aa824503ca15ec07f8743045e18dc5f185e3038103fe00680e9019638242aa869f110a03fc1ff81f9969e3a620f2c52d0081064e0c98e7c839b026c16c83af0fbe067c1be81232a6d0486456804081d3310473240cba30e3a32063c00d018d02f60068b5c808301049058041019603a406590f3017a0104006812118be079461581cc83cb003405e90f30307317c2cb8c24824302f487980cb00821cfc39b86bd11ea0cbc18980d301260aca065c121017a079487980410306078c06541e589ee04820f1c16b023d060e09090f3017a01040c181470426080417b81df8aea372447c82ec8307048487980bd00820acc0a6c575029904860c18120839b164c0ee4183817a43cc0c1800d03ba161c0c9418384060102090c00d017a43cc62088b70ab23094090859718bd048600680bd21e63094090814f8b2a0772090c0bd014600348798c410e522dd43a5889d0efa04843a380410aea053c6d98061169e199c20d8227248a474c30e83ff298635620becb070b16321a0b5c13307d254aa074c73f0e6e23d435e80d31432137c65640bd81d202f427b90590dc904a60b58e4e81e712cc84b93cd091103a60208131017a15d40a6811f03f502f6020920b017a03cc00680e91c91049e2c98e1a81d300349d940bd8082080c00680e926ba2e5c05e800d26ba2e5ca00812681d30034074825701e71e3c02040e9801a01040988b9701d2053c09340e98082003409880e90aea3a746058da5058a37a45cb8e651d32221433383ff01e6049e2cb8e1a81e70c740308db30836089c90191c503fa09049ad81e51ffe42048f293970f9503a61088040817b165472440718b26387a020c0bd00e20104626834b21e6355a05ec0e901e62acc03886610082163c1e580bd040d03a6038812901e643cc07481268253010403880f321e616142c8858d0b1e24d40fc83cb03c65732074c34b0b1a01040748947188d049e2c6804101d2251c6a84121975a2f32079c04102fd01c6020812100e2378a074c17d030501c60208121152101060748071008200348799187193e1af4079800d01d201c487991870082327c34a866127ee085ca26807101d243cc2d5800d230e010464f88bf0d2a198409481f927ee085c35e826b01460484093857b248a47cc0aac3ff02a903a603880e921e6073435e81df01e732748a78a1901a632b426e80f317ce15ac1b741df839a03a434a866127ee085ca2680e9039a272434a8661025201c487993f70d7a085c135856101460484093857b248a47cc0aa83ff062e1634699825917d505562d18d2a824f1a5433093f70e7e5544aac80bd024e055413b41cd80e2010487980e90e7e163496381df098a084c100815508e103a6038800d21e603a20d0c6950cc24fdcaaf860b004d064e6c6834b190d03a62c28192817b03a42ef8f0a80e30104090800d03423a547468c070d2a1af44e48e910cc24fdc0e68217229e327420c81530a2e3a4c0698a1903e6351c2ea80710dea0964351866f02c221c408a80bc839b068409080411d2a003474686bd180e1a5433093f7042e09ac0068e8d13923a4434a866127ee398c1ff8a131cf23a4c4e486950252556407481cd1c2a119c6a3845323c50876359866e840b1d0c9fa865304090686090804121c20034a1494310d2a068210bc73f0dfe09a41c892a2840b08bc4dc41ed8cae5572074c60b1436442204fc4c504a10106020800d042e027c87981ed230d027e10b90f3040e1cfc0068041042e43cc8c381df1236081434d814d07d2131404f854d295a084c8fd88f9113a503c4358a7f0536005c0744217808204840068e8d142650c439f869b07d21314a56821302aa509204fc5db07d21314a56821311f2002c04f8a1a840b1ca43938e5e8307195c137822f042625ca096c6ef17aa0a92020d0f30b1a060c096804103db081c3a2892103bf09dc196820104260552020c00d00820772096c18303be1cfc0968277065a0804109836f02ab04cc47c91d90016146c4b48154825b077c0c185610b2216140f1812d0cae1764305955a825b158405184cd045a1d2c44e877d025a1b7a0f1c69b07d252b4262821311f2002ca078a1b0116182c227845d0cae2e0c9368b8083bf060c2c2800d0325077697e8d72832748a4a0d4183824200342c8858d0306064c0ef94bd25a24faa0c9cb9725a239220c1c1210e7e064c0c1858f0242064c0ee81df07b200740e98e0283bf1a6c0d041d38c8e074a0eec121032650c434781a19426508c1f484c5026652b4109800a832704840bd41838cae176411789b92a96556c36b83c7297a503c9f5417b801a50a20a6c0611e123bc4ad0412d831a0b140864129929a4f3430441218e72) (ReplayFast.packedGroup 6 0x2540378247003226a401582e505c602cc02a82d10042008c087927500b61d6434d8691075a17ac3b0871a80b70b6404180b305a2008c1ea92eb010101564af82410eee01540af819c80ab058c1668123026607440f48f5d078229c43ab8565033e221424380a50a8e0e4c3ad402b875a070c05e4001800200664af8086800f016c1f84001875a070c16982e3001a257c0008291015100061d681c312be2cac24a82e30b4a0254059808303160b641ce8161019606a40038cb3000200bc015803126ca0c9400c8055088a0234062823523890236121823d23090176ae38f5680ab41fc7a99321244500662168433003208d412191d0803310b4064823d2311001e1ce8083012a0b9417180b3075a00344af85a503862cac24a8161019604cc0978123000e404c7fc900300f600647e280551fa608f448981d1052a281c0c4405583520764157861d1136071406c80b91f4d00667fc9013001a08d41218fd3202218d430c8325055e3474112865101ed001e1ce8083012a0b8c05983ad12be16940e18b2b092a058406581a900aa062c07392ff0f861efc9959347003201742158007011a08d411e8fc6800f0c940a5930507fe001c111408d9f7a090c7eb405da0023fdc7e081f7055e08d47e74019873a062c041809505c602cc1d6800d12be16940e18b2b092a058406581a925fe1efc073813300aa0b640f9801920023fdc0fb82af05563f3c7ec823d0f0644ec4899153141a0fc200cc39d0316020c04a82e301660eb44af85a503862cac24a8161019606a497f87c326561efc0738133025e015416c842b0032023402e819e811b000401a93051efe0c94046401985ca10ac06f842105b20b8c05080d500f620843ad8487118a3fd411e82af0031037eae38ec081ab3aec40a8fea811b08f47ba405d83164bfc3df80e7033201747bd8f7f1f0208f40fb82af1ee9017697f87c10f1a039c046911f08d611bc02e82791c5a1fb47ed40cb8316032c7cd8f951f2e3e4c03d80e708563e64121823d1f123e2c0ec82af204e187444d87d30fae39d43c687c50332073c7b784c92675032e0c580df01aa10b4065802f1342204c1508781034e13243c690bd011a066481440d5a21e43ec219910d048608f486990db134207649859026819710b422290cf04864402064c813086600bc8d240c5a5fe1f0c9a1844513424672059c3ad12be02ca05ec95f165502ee3b183ac817306647be40878972021a05bc5350153181452b4083810612d4043ca0516550136466804d099a021c666404d9a4a013468b40a385464c4497f4095801a02a404a80b7014605fc1a382e7198608342cb8b130a4a164c66240a3816e028c6de8a1d0152163c6f187a5119102de27b817e801713144da83e9059e04cc100800a812b02a405b800d014605fc27b802d18ae2bec04a8525027d02de054802d160102a600280a90146003405b834b104902de0068caf068e357a054c00d185e304c1a480a318ad026600680a919a6315404c802d1ab902a60518def001a4482051d43d02fd0266002834518a9025616c820d0129021e60981f517650206247848901320fda03fc13b030901f60068184809f003424f40498c4e229a020c49708da224a013ce5b08c1007e15480d726c61f4a00dc819114e1d92006c00521e60104006802702de031411b400d804e4b5c00680b9003e22fc00d401f804e003496b80b902a602dc03e807f003608bc32b946f04f649dca8983370ec62abc2bf890b02be066c5b4401b804e007c05e802725ae006a00fc01f0afe48046544041804e43cc020878f001a02e400f81ed004e003487980410f1e02e4024804f010e020c03e81e1045a08a416a87350e96227441585930f4e1a6c49c8491097e0f4492f8949069627a2024c0270f1e003405c89b512be009c18d8ad6808343cc0248027001a4d7405c8205004e00349ae80b90292020463086610082244411980c5003e107c04380810af649148f980a30452055416a40a3857e2b92020c027001a4d7402080b8809343cc013801f00921d0c11780bb004e003460e80b8809302a401380490292416405180bd843e086205dc5d90cae517a05cc94313ca0d2c56840a9804e010402440a395be2b945458ae7157e074c50e40978e524a7a024c027001a24c2020c9b51455009e00280270092139c0204049804e01042b7815302de4ba4105404180821e8c0068027012e4b440248a58812f02f4024c027017618b402487470082003405180a9012e461a054c09b05b2344c08183ae8147009c05d862d020d012602087a30091025e2c680e880930034024833b004e003496d856914b1012601392d7001a3a3405c850c804f010404b82dd004e0124106838f012b03241284049812e0124013935d001a028c04a8c5f065e164c0744095812e01040248699012a02a425040a394d20102024c0270146010404b869905ba4d7418e8049041a367c34e866118c2407c14e82510a42032438783bb04960b5c0eb81a107d207842bd84590df203e4084920f06ca44448c1925b20e50126013809726ba010400690f3019616342c781dd0a5a317a013c0972786009c04b935d008200340248e1b0b26165c7248c2b172d01269ae800d01aa0602013c0ff012e01046cf85df0d3a1a6416e820d053a01242ee8027203e19841258c6103d6)) (q (ReplayFast.packedGroup 6 0x28e2e3807500f6028c1b193c7051a0a2483782730b6e062c090907501ca4122090c71d110e0aec40b83670e720542051d1c70e3a49e423284ab129e04aa02ac051000a015204cc5cd19f2180a02ac1290ada15e49e3871d00aa0264051812108e6049c4a28a5b0b0e2a4a093c07500f228c451088f713f228fc1ee864d242504862c9858914a1028e9e393c309ee1a3c32a829f014601d403c812711ed02669e3871d00ea01e404c8121278613dc3478655053e028c093c9c5147e28ec26385d72929028e03c8589140629cc54e8aa307fe1cb435286470145048609089e314fa049c2c48a92824f01dc03d807500f211cc56584c70fce2a4c425849b0b32171a090c71d024e25140908a3b138a0d1433c896a824316244eb8345026225f204cc121120a251404c412189ee026647b858911fd01562bc93c70f1e18842df87bb0b3204840978355101a203c421837900aa25c41a289ca80ab01e403a859308e6514c14f809900aa27442638a84813301d403c89c1098e0262097c07b00ea26b44d389af0b2615444d5847b090a4212090c8fb0b0e23fa028c1211eb60142095d1c70e3a289c29c9279025627fc5318a5b14ce288413083db0c9a215a095c07b00f2164c4fc8a31147e1e7c51d412986ba4f1a028c0510247237c2c58aa880a3048c0288ae3068629b42c38aa880a300b44ac83ad00a22b3c130887510220d540944051824601445548589148d048e486812315c60eb403a8079000a256409587e7115209fa095c0771012422c094c3831375049e03a80790931048e48683ad024201cc03a807903922b3c002800d12b2267c49381f505de1fac3f387ff10120c441aa811513761a9c1d8844b0ade000452b825f0b9213541684121824202ec2c28aa8824302ec55e40c9801a267a037c06f000a03243a3858501b1032600280c8822f0eb41c682e881cf007c0738ca0818b001406240b397fa04ec5fc40618b0605ac030408789b62102030c061022e0fa434d8137010d02a610a80a90165043e16c8c08821b0134006813b009d04265dd813b177d041e012912f28fd04060068eb281ff26d40a640f98e520e8207bc00d242d03a6006946281cf003492540978ca2025a06fc1bb133503660068aa4818f4eac080400b801a00e400580c702e23242063c0d90276031a06cc0bb01ab003454340cb8ea600e2005c00b018f02ec64c400ba82a1d1c00680c7192200e4005852481931d1c063c00d02762a1a062c3070ed902f641d86da81771ccc9658577007102e676080b79eae109c7a740b5806e0132059c5c70b9a16bc3cb8bfa81531c841c1817503660eba044c1af011256ea052c18502f22a9473384532341028e2ea821d0c3d02361a2800d1a45022e0068e66810f493c04e928d0115020e00687ae80cf0094009821a8083019c41a804081031ccc99e87bd0ecd01c676b875a80b71c7432c40398072016a037c00d027501b617881f515ba0964385885905862024ad483aa807301b41398b691be600b40e380710d221a5c34d8a1528862cb432486cb03ea01bc509916921ca18fc01c4071805a071c9e38a1300df0d1c0068b9880db003402d806d021a01440378a1302761b2a037c10d115a01b602d8a690255017600680052619016e0c6805b001a0d145cc405b800a071a02ac5512165014638f9278809b01340068005093d01365348e83009a162c5cd404d80ba0144184806d09ee3a64a23806f0ff6202402a8c0d1d3e013402d8d4a80df003468f82ef15be0c4408a83ad0762293c169800106061722036c05100e21904727405d805a329a02dc2f104b222041ac4055898204a2026c4f7063e3a62015c00d2619007e0068304803300342008c83297233f2003c443030d000616982e3001a257c00c824700020a442a54001875a1d8c0e180b3001a257c0438019048e08f41218001016e001c8b591711f6645448a490c701c60abc192806c800f006412382d9075a070c00680b702c204cc04a82e505c602cc4af80870ec6571c00085cb047a090c0c5802b085a432c8c0914d22aa0c94003802f0c3a11ac00f9321209500ae00c824705b20eb40e1800d016e0584099895f1656125404a82e50166021c3b195c70002172c041823d0486062c7dd8fb51f563eb47c380070772076481382af0c3a11ac3d687d3038a1d6c085882f0f1a3e74243802508ae3dcc3f6866b196e4cea00cc019012a02cc000895f010e02ec8b6802b009a10cc2158fb6809b45ac2228fb280330254059800112be021c05d916f22fe02d42148fb90056460a000c0bb012a02cc00082470032090416c80550eae29c4166804d01d651c406383f0809b015400082470eae0b9400c89a9009a13dc442404d812a000412382e50166006402a82cd14e21d5c041823b135209040c5839d00b60204037805d011a10a40268f690f5902367b1808d244101361728095048e006453880b3059a0174214804c80bb485402e808d8eb619642438102809b025417280b3048e08ec00c80810482016c1668a710eae0b640028f69001a1d6c0268487064a068c0ac9110810347148e8842923a501be0379243249a496492a800d0642187420692651a3d01be0d580a280b7469c8d2842923390156000802b812a0b9417180b300de091c00c82d9135200ac02a805b2912033c979405b85b2) (q (ReplayFast.packedGroup 6 0xe405384d90d2e4d843ae935e81831ccc39f80930182005a064c7330e7a1cec39f801701264cfc02e80c9009a017c002872502fe039c1ee864305160bbc06e40c98126030600291b0814f1ccc39f86e50127001c0c2405d8e6613dc3724017800a1ccc39f873b0e7a1c9404993c300ba013499f8c751c5633c472a82ef014e394c2ea888b10ce005c6e640a781261c1cac740938e661c1c02e809324f21b92049c7330e7601740268e370e7e33c439e8e2b000a31d472485d107e621645fa81f529c2373202ec733000e017202fc5d10baa3a6a025c00501a9011e132818e800f024c3d1809309ee0304049871f000a0944a44800d000e1a3c2ed827502da0ca40f3805f13c1001ea44800d0006032c049825101821c7c02380a70eb6012c00381e70191029e006820e808f522402380bf019e0ba4053404781be0e3402380a681bf024c06593c32912003400180c10ed21d9c2d781450d9a0eba023c09304a252241d8804717f5032e0609489012609441008213075a0e24001803901931c7c00292eb11f2181c2ff851d020a5362060d48901960324060873f0e22000c06f80110026340c05340df81961cfc00180930192094406080a70402077a065c0930192094406093c30e761c7c0e4875b2912012c0668bfb0f2e1f942e48761075d032627b8092818b1cfc2e485ad0791030639f8093000a13dc0ff826281270014006813b012632ea057c125257d024e5348093071a0eb2049c0af01260eb41c1844b05d1024e05783ad12be0e2c1c1830317f617240498334815f003405740bba59e0422057c13b000a2c7c1a3817c815315ec1c9400180020ec2051c3830591027e15382ab22ad026e37a876702821d92028c00500a10266384871f1c65009e01393d480f7009c0da40799c422fa412c8d3080a717840294077aae615d442084af07d90056396801480eb0034a3640739eb602ea02dc0e707ba00aa02ac0050cb61994016c2e5009d001e38887192aea001c0088b9104d63d9c15e400789fa02a428981a3033a001c3f29098804f003402a802d004e0d2c03c4055804e0d2401640518e8e00aa016c055005a014202ac00d00aa009c00293c300ed01560288027001a04ec03a805512fa161c2c4858512e225ac07f898280ab009c1a3805500b60034028813b00ea001403d821304020254013807323f6157c2b0892d03be002a03dc005004e06fc04f874b1246157c496405b804e1cac02d800d00f3001448a405b804e1cac028805b001a52244ae405b801a0d5440687ff004e1c9c14f87290e56014409d897d12ee26242c389710b1204b44b5405580a2015403c802d805a0034013813b00b6262203cc02d001a4f0c013807792a60d1c4cc405580a20034013813b00aa01d64c48027000a016e1a3894080ab009c09d805504e6225c02d890907a9016e437807b00f219cca4a82e10e060a7c3518027101601dc03c80050e761d9c1b8838306c225741a3891680ab009c09d889710de202c03b807900aa5254170829f0d46016c4c4890502b61cec8b189b280b713dc013825103e6001443782e10d4601e4a4a829f1016016c471873b06aa1d9c1c188ec80b71fa403a8079050101560138055132600146e94055804e04ec02a890911d2009c2d0834711c50156013813b112e1fa403a8079050207cc02a8027152613dc1284055804e161c2c4805504a228c202ac69107aa130452d405180a2001448e4051804e00341a38962804f009c028805511961614468405580a2162c2c88a8c80a3009c02880551196161c46140558b160152028cf8300a101562ca8a5080a3048c013c0270192009c028800512b101460288027068a27d2013c05100aa016c013408188fa1e5a013c0990e3a01dc03c80050e660204a4b802701364cf41e680a3225a0034194911708d206e403b80790cee1ac43cd85292256449c2de89dd12060b1455c40a38cfe030204dc0810e661c7404d92c907fa00340029481060e4a8204dc0810132009c0e194970b6a026c0dc94970b02519401c409ba92e1ccc38e807700ea2b1c06086810cfe4b240e1958510f242bc04985b5206640fc29d928b22ba40da013c081292e1ccc38e809b037a21341a887d1004d026e8b98ced037600341cd4081814602040dd80392a92537a040c0a30132026c399807300ee01ec03c912901824a8c15d801100420094062933d03de020434880390142229405740c580f601dc03c912901321c7406240a381321c7403b807b00f24b240519129018b4a043ad40a3a2e644dca6f803881371ccc38e807b00ea01e483383630182026c8b992c9226e4a047d28dfe813701d403d807920ce0d8c006881681331c7403d807500f2026c02d80990146419c1b19173267a33b4a9b80df004204444e382708147525c04c809b0e3a028c0dc8733115a45cc06f80268147026402d90d12679026604d949f00b6026c38e88ad013212d423290dd0b6a003406240998e661c741b1884d226e1c6c04c80cb0b69026603a807b00f2419c06884bd097236ac051829e80b7016c04c40a3832e028c82e409b813602665148098814700343c14099945a162454640558e3a014402a853924f2028c072809881471c748e39279144e028c84d84631e4e01d403c8465286e12ac83190690b8a108433889f88147028c072c5730255) (ReplayFast.packedGroup 6 0xa416983ad16560dec0dd803a805303d4383802880e303d438382a1073a00a60148766806300c40178f0e80773bd4779809f1db20714775402d804e031404a871f0e3a00ec3788667005a571a01dc03b25f2016605c8057807a442c75c403d884a10cc75b403b9da23b2c2198ea4804f1c7c38487070e3a091c11d80450c6e009c01d8ed1110a1c7439182e50dd61854027403b807a0202013c7070e1218dc38f871d0eb2009c44286eb0c2a1a0c05a4027812a032438e87210eb23c647688f251eae3d7c97c805703b20ee47a784230076009a022c23b048e031406487090e0e425c319802d81ca21ea007c02504e603243ac803300e2003c123823b01d601647918f630e3e1c24383871d0e463d4c31b8619005a2212007c071004a00cc1398095008a3af47a9843308623d8c7b0823d001d01c6012803304e60254004804511ae09cc0128033001218f411e8071001f1c84064871d0af615341398025006603b40068089284e027400780b10b910226139802500660114076809501921c7c38487070e3a1c8439185c90b32000408e802b01ce006431d84ef07ba2b54086407181921c74391800d16de17342a585b901a9011607680c90eb21fcc46d84890142004c022909f01921c7439085c90af605a2004c0c90eb24d3c075800900b31fcc46d8488801308ec12380950e3e1c24383871d0e4618dc0048f57110a0b94027864301cd0026123809501921c7439087590e4610ac2148f690af6057c2e4807100020024021c3ff009d00ce04a80c90e3e1c843ac8ecd00663b241f881f1091e3b2c1df842d07ee010c7524033812a10dc21c8ed1048e3a92012c0a9010a09cc04a80c90e3e1c843ac80590066009403481f107e2022405380c11d6d029e21f84371d79022638f872101921d64042827301520164019802500d207c41f887f3012a1c74044843b086e0b1c7b0814702be068a044c2730e3a1c843918f491e8e11042378f4b05a2057c0a38b6301123b4a034c63d012a1c7c39087591ea610dc2228f45019e3ae2012c63d012a032438f87090e0e1c743908025017e3d1421f843b1d723d5411d857b0c6e22144df82de806701640428033004a3d5c06383d100d1009615880c501921d640f892870fe6222484b80252ac23254135406981ea0ac4062871f0e3a1d6437882eb0cce1dec034403380b2021404a80c90e3e1c74390875900663d8c7ab81f107e23d3c21c82c7086a3b040a382d11ed100ce02c8085012a032438f871d0e421d6439182470066124c0538ebd1d6e10d423a82c71d7e022c0a380d18af600042e440a7812a032438487070eb243ac3f980490d0651fc012909f0ec900ce04280c90e3e1c843ac83f108d607c42478eb91e220efc06b937d02161e0476a878d00663bf202cc2b1010a025438f87210eb20fec02c806301ae10cc213842d018e209c7a48f13047a0fc4247937d077e1dfc1fb931b0022564c05340c78562031438f871d01ea03bc05f8f4e80b301641fd8085012a032438e87210eb2031c06880df006a03dc76080bf04763d3c7928423076a0764013cf690af6057c2e1815d00e23dac7838ee9035a03ec295802681ef03d415880c50e3e1c74077c6f105d6571c33380e58ef60ab2068c3fb0562025438f87210eb203441238ebd08423adc1f8848f077e042c1fb8ea70022002413583ff0cfe0154ae340d1812a1c7c39087591ec63b0421080cf1e9d031e04280950e3e1c843ac863d084a10ac0638f491d7a033e1f893ab03a2010c07740c7812a10bc212863d07f6021438f87090e0e1c8c05f8eb71e1e3d2c11d815f0c6e3c7476981a31df618640ca8770817f03d415880c50e3e1c24390875907e2074423c953b04d61a0c05f887b04be0eb2054c085012a032438f87090e0e1c743908759019e0fc49d581f101a202a431e843303a2039411d80430c6e031c4c38885006e123c02686eb0c29039675882791d5902a604280a9019d0376015858701b102a606e871d0e3e1c840c880dd01ca1c7c39093ab07e209cc3ac8105077e123c05480f7063e067c5fd9537075a0a12054c0c90e3a1c8426c86f10151041638e87210192003438f810b07ee010c0b4857b2a9a03de38e87210629039638f872107e21c740ea810b03460c5206ec72100a1033e042809501921d6406780dd03e2034421280e481bb032438f87090e3a1c843ac82c701ba03443f98689001a01fc54b40e5819e025421380df04f23cc41238eb081bf3c641238eac81bb0254211842704e61c7c38e8721058e051c06e82791e2a0b4475640dd9e5e0b4475840d19e2209e479540cf9e1e09e479440c58e421c7c3ac816514a5029e79180a7205a3d9205fc0cf017e0344384875910920312066c47907e1032e38e872317a1030e14280c30e121c1c07a88492a4e0baa064c721241600e2062c9eb0d0503062228f48814f3c8c7b2861d1ea501767578eb90c3a3b0a028c007000a03dc2c3800700a1005e00b8005014e45ea00bc05d0e0e1f440608007002e1cfc1a3834b1179030639986e5014f017438387d080bb032c06080c90e661cfc049873b009a017401c873d267e005c392817f252222140538a41018a135426d90970d92037406685c31a09037667e8e6d1cca17dc5fe40cd8aa25352062c03901921cec06580cd0b921d8406240cb8192)))) (q (q (ReplayFast.packedGroup 6 0x1cc2cb8b86802701cc00985231d0e093c73d401380e6004c9e18e868027004c9e18074802700140398c8d191e093c9e18c86802315d46d985e90042004434888d5010e14040b3804701a5003e323865100990026004871d0e421c8c06e400987621c7c3ac872301920254062801300360adc011863d001e002425d945d07ae006475b80a711121bacab081f1049a0a3c03340198012006402282d900361bac01180950e3e1c7439180830c9a039a00cc2410012032400d84bb07ae229c3f983fb001e008c00980950e3e1c7439087590e46122400c95c11e2617c4163802502250066064801b001203c412084bb07ae003c01180c5012a1c743908441086e3d2c78e8f0f0af6057c0ae85c91da63b842d281731e7d002600780230c7a006c009871f0e121c1c38e8637110a0b7437580191d723d4c120800900d1006638f871d004622141728018801f008c00d8013001e031404a80c90e3e1c843918901047608d475c80571d5a10ac1f893ab1d7a11ac2418849055a3a940d285b71d5600d407e84d3031623ac7534023804608f4011801304763b02011c01b001e0254064871f0e3a1c8c01188a7004e3d5c006801905b202cc1ff810d1811006604a80c90e3a1c8c0218018804f006c38f871d0dd2199a011c01b0026003c06280c90e3e1c7439080230486091c32d8ead1d5e003401382d905c6042419283211d523ad40568b6b0b4a17242bd4027801a006c3518013012a0324161871f0e3a1c84391808301ce00ac00c84ef07ba154475b88832756025c0138c27061e02f42874027801a004c064832506423aa41108eb480470254064871f0e121c1c38e87210e4618dca2f8f2500460ef47a78025004e0b6402d4027801a004c76080f10036003c064871f0e3a0cdc0848325075a08847744025801a003c064870705ba0b9402981850195006e0148013012a1c8400d823d046a08ec0128ec100ae00340e88294803700a40648707003600a400780950e3e1c7401388850c2a0b74026864f1811009e01382470052003c38f871d0e463d5c7b68f250c3a013c086810e804f00a400980c90e3e1c2438e8759004e00b434187f300ba00bc76080550ccd00be00980c90fe63ae404a871f0e4210ac01e80cd1d79009e014801301921c743ac804d004e03cc02e40298026003c06487070e3a1d643098029048608f4123865b013204647618ead1d5e1fcc0ec902d1d761f4c578825b1d6200b401381f111b60a1c2448107250d00b6006800f0e3e1c74391818500fe0b6405d40298e121c1c31980252721009e009871f0e3a1c8401340258eb21c2406487f30d06004c38f871d0e4208ec11a8ec31d823ab401b802503e2009e1f882c71d6d009601b801301921fcc75d871f0e3a236c7148eb71d6217c43358e9a802700940648759004e07c446d87f3005205dc39182d9018a12242568ab5050e4a1c01187090d121c84009814300c61c7463d81348053009406487590fe6009c0f888db09124a1c042871f0e46019c0144027819200943f9871f0e121c7439087590e460fc40138243047a01243b98683005e3d1c006802d0c26199c9b080a4805f1c7c39083f1012a009401387732b9203243f987590e12012434182430e3a10e41638f61028e00340688184805b3d247878f1d1ea2038c47840278e3e1c841f880c9004a1fcc03180950e3a01c401d857b0b6e009c2e0802d088a029c7a440278e42032401287f3001e1c743ac82dd05ca167c64a802700fa164c5fa402d9ebe3d8c0208f4e804f003c04a80c90e3e1c743908bd917d22f845f280f917b5009600780c50e3e1c740128243047a009c7888f1f005e1bc433395c70c262124ab0846b1dfa023c4d0802d1d961dfc143931b03b63caa017c0250486009c788823d1e3e0764391800d005e003c04a80c90e3e1c843ac8f5321d6038c1f893ab00ca11ac3bf8781011e4c8c98d87c91d960a8c98187991e823b5420582211db6066477193dd1dd9009e0128243001e0254064871f0e3a1c843ac842d0862109c0138f131e923d8401783f1275600342bd846b011e16dc0198799081601640ab8ee700c61c843918f0102c200c429b40598b6e1c8c00680630e42069478085c90f3a02c4018c18b1db5009e04a8427086210b401282430c7a003c06280c905861c7c38e87210e461bc4ae386a310925584235808f005a0b6407380830056006436e888309de21fc04b885b107217e42878595022a0c3c3ef8b0e804b018c00780950e3e1c8401283f108d6009c4138483011e3b42013c71f0e420fc4235800f012a11142198f530906023c765402580c6015c05b400f812a032438f87090e0e1c843918273001e019c12091c9048608d4a2f841b00b1003e13980c9004a003c013802d250e1fcc0e590970026184c0148ea51d5a3adc75d879708d600c411e80491d5e3b0c083902d1d620edc3e94031818a0254064871d0e423b0421d8ebf0af64f243bd80c28053032401692870026425c0e580f5012a1c743908031005201c401d857b0b86022421f8ed11ed6020478340898e42032438e809500e200ec2bd85c301ea3b2477d8f4d010302749e481ad03161fd40614071888e10f47a7403b9e9610fc7b440298192425c3099287002612b407a8759047a1bc4024877313b6041c0f8809d031616dc07a80c500e2) (ReplayFast.packedGroup 5 0x3d6c9e180070012000401a8013000a1b3c02f8063002e159c02e801b00ea003402482f109ea07d402c85d300ca1cc4a7b86d10fd6203422a827d124e54e484580db036201ea00dcf5b006a005c002805f00d2006c02d8345065e019200dcf5b006a01a41c182392131005e7ad803500ce005c2ca8056802f3d6c01a800500be4f0c015400980361a3497580330d1a005c01e863d04123d6c03880352786001c002805f00ba0024031806503ea1cc417783c50f8e013201bd2a7008d001e0038036805b001c0164075800e01e2026c007009901ce00381fa80e3001c99f406f800e0c52036c007286101ae003942480d3001c5244067800e37f2032c00719c1018e0038be880bf001c632405d800e380a02dc0071ad501660038a4280af001c5b14055800e2e82029c00715e901460038c748093001c6984047800e2d12022c007165d010e0038b0e807f001c5bd4023800e2c9200ec007063e13dc01b4001800e00fc0038043000a03840068d23068a36bc1d8852314d200041618ea3181e0f84026801d09ee00dc02f81f51bca008c40f401d800e0074021c0070086011c02480451b5e13dc027c44b022d0126002802b01c1011e00280e10f4600aa021c0072912010c6d74045800e010e002808d01c100f635886ab0135001e0068006805700f4534803d0612010c1ab802a80870c2401e8019008500f6184803d2912080c06e40438b26022a01ec309007616fc06e403b92be0ec41d68043007a045a01bc03b006d010e0198203008302ac00b85ad0b5e55d405780d2807700ec0138b970066007ca44942901561d7c2d78bfa807b03b4081403b806a386a01bc00501cd00d62c4801280130024035403380121f42018c0090cb100be00490de805b2c943988b7a800f001c049401f80121d6a003c0092b1e0144003824f0266001c037824f0aea54b41ab87a8800f001c002801e8053161c00940278b16004a012c5850025006e004825c802701cc0098007000a0362009c01b0dca50c400280130c820362011c039010a51c200dc01b0046008474340238012008c93c8c008047025427b8e7d0c9a00146478d45002609cc00680d9036e01b4742401b8012004c4a284f71cf9004e00d8013000a3d6c06c40218012138a00dc013000a008400d8d8b068a002a00dc59100350086006845e80370034009800516062ce41a28b1a802700340094019801249e2009c095000e01cc00c8e7d0026193400d8b87155600146478021180207eca12801129123a140488d448043006c00380730a5a07ea00dc00700e60c5200cc00700e60064707801b1cf203fc18a401b800e01cca114019800e)) (q (ReplayFast.packedGroup 4 0x354004c01300120d4c00085890b0e16fc033401180120d4c0278000801f0044003c005000d002600480128017006c000400980160014004400b8b1600740059489000a003a005c01d0016006c2c48587023e019a005c00b003b00d40244007800e005c1018000802f00a4028400f801e011a006c00b0d220072005c00d0146004c002800b003e1a7c2c48016803700c40364017802e016a00ac00114d2522401d401180560002005c019001300d402f4007804a002a000c00d0002001c2cb8005002a01ac037808b0a4601da003c00700020054037806b001a01da003c0050086003401183450a46011a000c01300d601bc2ba800900c2001c00d8095002a162c01f804509ea003401182f3000219345948054800300040038015005a008c037806b0a0a0f44a958139008617dc1a2805314d2011a004c06f001201ac34887750021006e00280270012010ca4495ab006d0056035856700dd00260048072801f0d140804009805e0134037806b012a005400280090ace004c2c58053008a00fc02180550e5a13d41788021001e046c003401580de006c037806b0ace001c04a802f009a01ac00280090026162c029803f00aa010c27a81f5002a239c35182ef2612008a017c0730a5a01ba010c06f003703fc0354017868a0192004c021005e) (q (ReplayFast.packedGroup 2 0x2001d2ef0003003400280130002161400380090006078c06a4007801a001c0078009004a03a2004c0150016000c004847f0001000e0018000801b00640044003802200240068039003243cc001803300810036006801e8023004418480dc8023001400b4009802616140088a690012012a008c0050022) (ReplayFast.packedGroup 0 0x180391eb6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33899 : (runProg 6 (evenMask 217) (s33899,get4 s33899 0) p33899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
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
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h64 h76 h80 h84 h94 h100 h109 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33899 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,Z6868,(R u1 Z5 1)⟩,⟨(R u84 Z894 84),(R Z4476 u100 100),Z7713,(R u84 Z894 84)⟩,⟨Z1777,(R Z5290 u109 109),Z1777,Z1777⟩,⟨Z2596,Z5722,Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3828,Z7020,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4608,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1962,Z5387,Z1962,Z1962⟩,⟨Z2764,(R Z5829 u109 109),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z415 65),(R Z4224 u109 109),Z7276,(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),Z4943,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2125 121),(R Z5482 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2945 57),(R Z6330 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z646,Z4342,(R Z7482 u80 80),Z646⟩,⟨Z1582,(R Z5031 u109 109),Z1582,Z1582⟩,⟨Z2310,Z5619,Z2310,Z2310⟩,⟨Z3352,Z6730,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,Z6901,(R u65 Z31 65)⟩,⟨(R Z940 u20 20),Z4515,Z7789,(R Z940 u20 20)⟩,⟨Z1819,Z5322,Z1819,Z1819⟩,⟨Z2635,Z5748,Z2635,Z2635⟩⟩,⟨⟨Z296,Z3866,Z7101,Z296⟩,⟨(R u7 Z1135 7),(R Z4638 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),Z5406,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2821,Z5866,Z2821,Z2821⟩⟩,⟨⟨(R Z464 u12 12),(R Z4266 u100 100),Z7320,(R Z464 u12 12)⟩,⟨(R u28 Z1346 28),Z4962,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2189,Z5503,Z2189,Z2189⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6426,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4364,Z7553,(R (R Z703 u94 94) u110 110)⟩,⟨(R u28 Z1612 28),Z5054,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2412,Z5638,Z2412,Z2412⟩,⟨Z3413,Z6766,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3718,(R Z6932 u80 80),(R u65 Z64 65)⟩,⟨(R u84 Z1008 84),Z4544,Z7824,(R u84 Z1008 84)⟩,⟨Z1835,Z5349,Z1835,Z1835⟩,⟨Z2668,Z5772,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z324 71),Z4082,Z7185,(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),Z4674,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2032,Z5440,Z2032,Z2032⟩,⟨Z2863,Z6022,Z2863,Z2863⟩⟩,⟨⟨Z486,Z4291,Z7386,Z486⟩,⟨(R Z1392 u92 92),Z4987,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2236,Z5557,Z2236,Z2236⟩,⟨(R u121 Z3058 121),Z6574,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4423 u100 100),Z7614,(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),Z5228,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2479 u64 64),(R (R Z5664 u100 100) u109 109),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3470,Z6799,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3782,Z6971,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,Z4571,Z1049,Z1049⟩,⟨(R Z1919 u109 109),Z5369,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u84 Z2705 84),Z5799,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u7 Z340 7),Z4116,Z7227,(R u7 Z340 7)⟩,⟨Z1224,Z4712,Z1224,Z1224⟩,⟨(R Z2077 u100 100),Z5462,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2905,Z6202,Z2905,Z2905⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z4318,(R Z7461 u80 80),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R Z1473 u61 61),Z5009,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2259,Z5598,Z2259,Z2259⟩,⟨(R u127 Z3256 127),Z6674,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z830 1),Z4446,Z7665,(R u1 Z830 1)⟩,⟨Z1729,Z5262,Z1729,Z1729⟩,⟨(R u121 Z2544 121),(R Z5690 u100 100),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3521,Z6832,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,Z6872,(R u1 Z18 1)⟩,⟨(R u84 Z901 84),(R Z4488 u100 100),Z7720,(R u84 Z901 84)⟩,⟨Z1788,Z5298,Z1788,Z1788⟩,⟨Z2607,(R Z5727 u109 109),Z2607,Z2607⟩⟩,⟨⟨Z267,Z3833,Z7025,Z267⟩,⟨Z1106,Z4614,Z1106,Z1106⟩,⟨(R Z1971 u110 110),(R Z5392 u109 109),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2770 u125 125),Z5838,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4239,Z7281,(R u65 Z424 65)⟩,⟨Z1288,Z4947,Z1288,Z1288⟩,⟨(R u46 Z2149 46),(R Z5486 u109 109),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2951 121),Z6350,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z651 u109 109),Z4347,Z7496,(R Z651 u109 109)⟩,⟨(R u127 Z1586 127),Z5036,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5623,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3359,Z6750,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z6910,Z35⟩,⟨(R u84 Z947 84),(R Z4523 u109 109),Z7803,(R u84 Z947 84)⟩,⟨Z1823,Z5333,Z1823,Z1823⟩,⟨Z2647,Z5758,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z304 7),Z3911,Z7146,(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R Z4643 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),Z5412,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2848,Z5962,Z2848,Z2848⟩⟩,⟨⟨Z472,Z4272,Z7337,Z472⟩,⟨(R u28 Z1351 28),(R Z4971 u109 109),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2204,Z5514,Z2204,Z2204⟩,⟨(R u57 Z3021 57),Z6462,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4376 u100 100),Z7572,(R u7 Z710 7)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5200 u109 109),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u127 Z2433 127),Z5644,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3422,Z6777,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3729,(R Z6940 u80 80),(R u65 Z68 65)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4548,Z7833,(R (R u84 Z1017 84) u92 92)⟩,⟨Z1839,(R Z5354 u100 100),Z1839,Z1839⟩,⟨Z2674,Z5777,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z328 71),(R Z4090 u109 109),(R Z7196 u80 80),(R u71 Z328 71)⟩,⟨(R Z1205 u20 20),Z4682,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2041,(R (R Z5446 u100 100) u109 109),Z2041,Z2041⟩,⟨(R u127 Z2868 127),Z6070,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z515 u12 12),Z4296,(R Z7404 u80 80),(R Z515 u12 12)⟩,⟨(R u28 Z1401 28),(R Z4992 u100 100),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2240,Z5575,Z2240,Z2240⟩,⟨(R u28 Z3091 28),Z6610,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z774,Z4430,Z7619,Z774⟩,⟨(R u65 Z1701 65),(R Z5239 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),(R Z5668 u100 100),(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨Z3489,Z6806,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3787,Z6977,(R Z164 u20 20)⟩,⟨Z1070,Z4580,Z1070,Z1070⟩,⟨(R Z1923 u109 109),(R Z5374 u109 109),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2719,Z5809,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z344 7),Z4195,Z7258,(R u7 Z344 7)⟩,⟨Z1228,Z4922,Z1228,Z1228⟩,⟨(R Z2081 u100 100),Z5467,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2911,Z6226,Z2911,Z2911⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),Z4326,(R Z7468 u80 80),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5014,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2271,Z5604,Z2271,Z2271⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6694,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z847 65),Z4452,Z7674,(R u65 Z847 65)⟩,⟨Z1755,Z5266,Z1755,Z1755⟩,⟨(R u121 Z2551 121),(R Z5696 u100 100),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3528,Z6856,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,Z6876,(R u65 Z22 65)⟩,⟨(R u84 Z905 84),(R Z4495 u100 100),Z7770,(R u84 Z905 84)⟩,⟨Z1803,Z5314,Z1803,Z1803⟩,⟨Z2612,Z5732,Z2612,Z2612⟩⟩,⟨⟨Z287,Z3840,Z7047,Z287⟩,⟨Z1118,(R Z4626 u109 109),Z1118,Z1118⟩,⟨(R Z1975 u110 110),Z5397,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z2806 126),Z5845,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4253,Z7288,(R u65 Z431 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z4953,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2164,Z5491,Z2164,Z2164⟩,⟨(R u121 Z2956 121),Z6374,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u46 Z656 46),Z4354,Z7516,(R u46 Z656 46)⟩,⟨(R u127 Z1592 127),Z5040,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5628 u109 109),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3376,Z6756,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3671,Z6918,(R u1 Z39 1)⟩,⟨Z958,Z4531,Z7809,Z958⟩,⟨Z1827,Z5341,Z1827,Z1827⟩,⟨Z2660,(R Z5763 u109 109),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z315 7),Z4062,Z7160,(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),Z4654,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),Z5432,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z2853 127),Z5982,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u76 Z478 76),Z4278,Z7364,(R u76 Z478 76)⟩,⟨Z1379,(R Z4979 u100 100),Z1379,Z1379⟩,⟨Z2213,Z5540,Z2213,Z2213⟩,⟨(R u57 Z3034 57),Z6486,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4392 u109 109),Z7599,(R u7 Z719 7)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z5206,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u127 Z2444 127),Z5650,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3428,(R Z6785 u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z87,Z3756,Z6947,Z87⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z4559 u109 109),Z7837,(R (R u84 Z1022 84) u92 92)⟩,⟨Z1874,(R Z5358 u100 100),Z1874,Z1874⟩,⟨Z2683,Z5783,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z332 71),Z4095,Z7209,(R u71 Z332 71)⟩,⟨Z1212,Z4688,Z1212,Z1212⟩,⟨Z2053,(R Z5450 u100 100),Z2053,Z2053⟩,⟨Z2884,Z6094,Z2884,Z2884⟩⟩,⟨⟨(R u76 Z526 76),Z4300,(R Z7416 u80 80),(R u76 Z526 76)⟩,⟨(R u28 (R (R Z1420 u12 12) u20 20) 28),(R Z4997 u100 100),(R u28 (R (R Z1420 u12 12) u20 20) 28),(R u28 (R (R Z1420 u12 12) u20 20) 28)⟩,⟨Z2244,(R Z5588 u100 100),Z2244,Z2244⟩,⟨(R (R Z3119 u92 92) u128 128),Z6626,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z782,Z4435,Z7625,Z782⟩,⟨Z1712,Z5245,Z1712,Z1712⟩,⟨(R u57 Z2509 57),(R Z5673 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3498,Z6812,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3805,Z6988,(R u84 (R u76 Z184 76) 84)⟩,⟨Z1075,(R Z4590 u109 109),Z1075,Z1075⟩,⟨Z1931,Z5378,Z1931,Z1931⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5817 u109 109),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),Z4204,Z7264,(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),Z4932,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),Z5471,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2923,(R Z6294 u80 80),Z2923,Z2923⟩⟩,⟨⟨Z609,Z4331,(R Z7473 u80 80),Z609⟩,⟨Z1553,Z5018,Z1553,Z1553⟩,⟨(R u76 Z2278 76),Z5610,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3318,Z6715,Z3318,Z3318⟩⟩,⟨⟨Z859,Z4460,Z7680,Z859⟩,⟨(R Z1759 u100 100),Z5271,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2576,(R Z5709 u109 109),Z2576,Z2576⟩,⟨Z3545,Z6860,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3610,Z6883,(R u65 Z27 65)⟩,⟨Z910,(R Z4504 u100 100),Z7783,Z910⟩,⟨(R Z1814 u100 100),Z5318,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2623,Z5740,Z2623,Z2623⟩⟩,⟨⟨Z291,Z3860,(R Z7070 u80 80),Z291⟩,⟨(R Z1126 u94 94),(R Z4631 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1984 7),Z5401,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2813 126),Z5855,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z459,Z4260,(R Z7301 u80 80),Z459⟩,⟨(R Z1339 u94 94),Z4957,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2183 u110 110),Z5497,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z2963 121),Z6394,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z683,Z4359,Z7540,Z683⟩,⟨(R u127 Z1598 127),Z5048,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2401,Z5633,Z2401,Z2401⟩,⟨Z3385,Z6762,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,Z6926,(R u1 Z44 1)⟩,⟨(R u84 Z1000 84),Z4538,Z7817,(R u84 Z1000 84)⟩,⟨Z1831,Z5345,Z1831,Z1831⟩,⟨Z2664,Z5768,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z319 71),Z4072,Z7175,(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),Z4663,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),Z5436,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2858,Z6002,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z482 76),(R Z4284 u109 109),Z7381,(R u76 Z482 76)⟩,⟨(R Z1388 u92 92),(R Z4983 u109 109),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2224,Z5545,Z2224,Z2224⟩,⟨(R u121 Z3048 121),Z6514,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4414,Z7607,(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),Z5215,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2459,(R Z5658 u100 100),Z2459,Z2459⟩,⟨Z3445,(R Z6791 u80 80),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3775,Z6957,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z4566,Z7848,Z1032⟩,⟨Z1898,Z5363,Z1898,Z1898⟩,⟨Z2697,(R Z5791 u109 109),Z2697,Z2697⟩⟩,⟨⟨(R u7 Z336 7),Z4103,Z7221,(R u7 Z336 7)⟩,⟨(R u84 Z1219 84),Z4700,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2070,Z5455,Z2070,Z2070⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6174 u80 80),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),Z4307,(R Z7428 u80 80),(R u76 Z574 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5004 u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2250,(R Z5592 u100 100),Z2250,Z2250⟩,⟨(R u126 Z3204 126),Z6650,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4440 u109 109),Z7639,(R u1 Z814 1)⟩,⟨Z1723,Z5258,Z1723,Z1723⟩,⟨(R u121 Z2535 121),(R (R Z5682 u100 100) u109 109),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3505,Z6822,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3824,Z7011,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,Z4596,Z1082,Z1082⟩,⟨Z1951,Z5383,Z1951,Z1951⟩,⟨Z2749,(R Z5821 u109 109),Z2749,Z2749⟩⟩,⟨⟨Z387,Z4214,Z7272,Z387⟩,⟨(R u121 Z1270 121),Z4939,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2112 121),Z5477,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2929 u128 128),(R Z6314 u80 80),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z623,Z4336,(R Z7477 u80 80),Z623⟩,⟨(R Z1577 u63 63),Z5026,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u76 Z2287 76),Z5614,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3323,Z6724,Z3323,Z3323⟩⟩,⟨⟨(R Z888 u20 20),(R Z4471 u100 100),Z7705,(R Z888 u20 20)⟩,⟨(R Z1764 u100 100),Z5279,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2586 u54 54) u58 58),Z5713,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3550,Z6864,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3581,Z6869,(R u1 Z6 1)⟩,⟨Z895,(R (R Z4483 u100 100) u109 109),Z7716,Z895⟩,⟨Z1779,Z5293,Z1779,Z1779⟩,⟨Z2598,Z5723,Z2598,Z2598⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3829,Z7022,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4610,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1963,Z5388,Z1963,Z1963⟩,⟨(R Z2766 u125 125),(R Z5830 u109 109),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4227,Z7278,(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R Z4944 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2131 u109 109),(R Z5483 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2946 57),(R Z6334 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z647 u109 109),Z4343,(R Z7484 u80 80),(R Z647 u109 109)⟩,⟨(R u127 Z1583 127),(R Z5032 u109 109),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2321 u61 61),Z5620,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3353,Z6742,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3627,(R Z6902 u80 80),(R u65 Z32 65)⟩,⟨(R Z941 u20 20),Z4516,Z7798,(R Z941 u20 20)⟩,⟨Z1820,Z5323,Z1820,Z1820⟩,⟨Z2637,(R Z5753 u109 109),Z2637,Z2637⟩⟩,⟨⟨Z297,Z3868,Z7112,Z297⟩,⟨(R u7 Z1137 7),(R Z4639 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),Z5408,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2825,Z5869,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z467 76),(R Z4267 u100 100),Z7326,(R u76 Z467 76)⟩,⟨(R u28 Z1347 28),Z4963,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2193,Z5504,Z2193,Z2193⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6430,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z4370,Z7555,(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1614,(R Z5196 u100 100),Z1614,Z1614⟩,⟨(R Z2422 u63 63),Z5640,(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3415,Z6767,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R Z6933 u80 80),(R u65 Z65 65)⟩,⟨(R u84 Z1009 84),Z4545,Z7825,(R u84 Z1009 84)⟩,⟨Z1836,Z5350,Z1836,Z1836⟩,⟨Z2669,Z5774,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z325 71),Z4083,(R Z7188 u80 80),(R u71 Z325 71)⟩,⟨Z1182,Z4675,Z1182,Z1182⟩,⟨Z2033,(R Z5443 u100 100),Z2033,Z2033⟩,⟨Z2864,Z6026,Z2864,Z2864⟩⟩,⟨⟨Z491,Z4292,Z7387,Z491⟩,⟨Z1393,Z4988,Z1393,Z1393⟩,⟨Z2237,(R Z5559 u109 109),Z2237,Z2237⟩,⟨(R u121 Z3059 121),Z6578,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4424 u100 100),Z7615,(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),(R Z5235 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2485,(R Z5665 u100 100),Z2485,Z2485⟩,⟨Z3471,Z6800,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z141,Z3783,Z6974,Z141⟩,⟨Z1053,Z4575,Z1053,Z1053⟩,⟨Z1920,Z5370,Z1920,Z1920⟩,⟨(R u84 Z2707 84),Z5800,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z341 7),Z4191,Z7232,(R u7 Z341 7)⟩,⟨(R u84 Z1225 84),Z4715,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2078 u100 100),Z5464,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2907,Z6206,Z2907,Z2907⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),Z4319,(R Z7462 u80 80),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨Z1484,Z5010,Z1484,Z1484⟩,⟨(R Z2266 u12 12),(R Z5600 u109 109),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 Z3257 127),Z6682,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z840 65),Z4447,Z7667,(R u65 Z840 65)⟩,⟨Z1743,Z5263,Z1743,Z1743⟩,⟨(R u121 Z2547 121),(R Z5691 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3522,Z6833,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,Z6873,(R u65 Z19 65)⟩,⟨(R u84 Z902 84),(R Z4490 u100 100),Z7721,(R u84 Z902 84)⟩,⟨Z1789,Z5301,Z1789,Z1789⟩,⟨Z2608,(R Z5728 u109 109),Z2608,Z2608⟩⟩,⟨⟨Z268,Z3835,Z7026,Z268⟩,⟨Z1108,Z4616,Z1108,Z1108⟩,⟨(R Z1972 u110 110),(R Z5393 u109 109),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2771 u125 125),Z5840,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4244,Z7282,(R u65 Z427 65)⟩,⟨(R u28 Z1290 28),Z4948,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2151,Z5488,Z2151,Z2151⟩,⟨(R u121 Z2952 121),Z6358,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z652,Z4348,Z7506,Z652⟩,⟨(R u127 Z1588 127),Z5037,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5625 u109 109),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3372,Z6751,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3656,Z6911,(R u1 Z36 1)⟩,⟨(R u84 Z948 84),(R Z4524 u109 109),Z7804,(R u84 Z948 84)⟩,⟨Z1824,Z5335,Z1824,Z1824⟩,⟨Z2651,Z5759,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z305 7),Z4056,Z7152,(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),(R Z4644 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2007 71),Z5413,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2849 u63 63),(R Z5970 u80 80),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z473,Z4274,Z7338,Z473⟩,⟨Z1355,Z4972,Z1355,Z1355⟩,⟨Z2207,Z5516,Z2207,Z2207⟩,⟨(R u57 Z3022 57),Z6466,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4379,Z7582,(R u7 Z713 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5201,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2434,Z5645,Z2434,Z2434⟩,⟨Z3424,(R Z6779 u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,(R Z6941 u80 80),(R u65 Z69 65)⟩,⟨(R (R u84 Z1018 84) u92 92),Z4554,Z7834,(R (R u84 Z1018 84) u92 92)⟩,⟨Z1843,(R (R Z5355 u100 100) u109 109),Z1843,Z1843⟩,⟨Z2677,Z5779,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z329 71),(R Z4091 u109 109),(R Z7197 u80 80),(R u71 Z329 71)⟩,⟨(R Z1207 u20 20),Z4683,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2042,(R Z5447 u100 100),Z2042,Z2042⟩,⟨(R u127 Z2869 127),Z6074,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z518 u12 12),Z4297,(R Z7405 u80 80),(R Z518 u12 12)⟩,⟨(R u28 Z1407 28),(R (R Z4994 u100 100) u109 109),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2241,Z5579,Z2241,Z2241⟩,⟨(R (R Z3092 u58 58) u64 64),Z6614,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z779 u12 12),Z4431,Z7620,(R Z779 u12 12)⟩,⟨(R u65 Z1703 65),Z5240,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z5669 u100 100),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3491,Z6809,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3789,Z6978,(R (R Z165 u12 12) u20 20)⟩,⟨Z1072,Z4582,Z1072,Z1072⟩,⟨Z1924,Z5375,Z1924,Z1924⟩,⟨Z2735,Z5811,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z361 71),Z4196,Z7259,(R u71 Z361 71)⟩,⟨Z1232,Z4927,Z1232,Z1232⟩,⟨(R Z2082 u100 100),Z5468,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2914,(R Z6234 u80 80),Z2914,Z2914⟩⟩,⟨⟨Z599,Z4327,(R Z7469 u80 80),Z599⟩,⟨(R (R Z1496 u94 94) u125 125),Z5015,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u76 Z2272 76),Z5606,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6702,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4454,Z7675,(R u65 Z849 65)⟩,⟨Z1756,Z5268,Z1756,Z1756⟩,⟨Z2556,(R Z5699 u100 100),Z2556,Z2556⟩,⟨Z3530,Z6857,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3606,Z6877,(R u65 Z23 65)⟩,⟨(R u84 Z906 84),(R Z4496 u100 100),Z7776,(R u84 Z906 84)⟩,⟨Z1805,(R Z5315 u100 100),Z1805,Z1805⟩,⟨Z2613,Z5735,Z2613,Z2613⟩⟩,⟨⟨Z288,Z3854,Z7056,Z288⟩,⟨Z1121,(R Z4627 u109 109),Z1121,Z1121⟩,⟨(R Z1976 u110 110),Z5398,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z2807 126),Z5848,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z436,Z4254,Z7291,Z436⟩,⟨Z1322,(R Z4954 u100 100),Z1322,Z1322⟩,⟨Z2166,Z5492,Z2166,Z2166⟩,⟨(R u121 Z2957 121),Z6382,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z657,Z4355,Z7518,Z657⟩,⟨(R u127 Z1594 127),Z5042,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5629 u109 109),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3378,Z6757,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,Z6919,(R u1 Z40 1)⟩,⟨Z969,Z4534,Z7810,Z969⟩,⟨Z1828,Z5342,Z1828,Z1828⟩,⟨Z2661,(R Z5764 u109 109),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z316 7),Z4064,Z7161,(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),Z4655,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),Z5433,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2854,Z5986,Z2854,Z2854⟩⟩,⟨⟨(R u76 Z479 76),Z4280,Z7371,(R u76 Z479 76)⟩,⟨Z1381,Z4980,Z1381,Z1381⟩,⟨Z2220,Z5542,Z2220,Z2220⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6498,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4399,Z7603,(R u7 Z720 7)⟩,⟨Z1659,(R Z5210 u100 100),Z1659,Z1659⟩,⟨(R u127 Z2446 127),(R Z5653 u100 100),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3430,(R Z6786 u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3757,Z6951,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R Z4560 u109 109),Z7840,Z1023⟩,⟨Z1879,(R Z5359 u100 100),Z1879,Z1879⟩,⟨Z2693,Z5784,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z333 71),Z4096,Z7210,(R u71 Z333 71)⟩,⟨(R u84 Z1213 84),Z4695,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2054,(R Z5451 u100 100),Z2054,Z2054⟩,⟨Z2885,Z6138,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z529 76),Z4303,(R Z7417 u80 80),(R u76 Z529 76)⟩,⟨Z1447,(R Z4999 u100 100),Z1447,Z1447⟩,⟨Z2245,(R Z5589 u100 100),Z2245,Z2245⟩,⟨(R (R Z3120 u92 92) u128 128),Z6634,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R Z783 u12 12),Z4436,Z7628,(R Z783 u12 12)⟩,⟨Z1715,(R Z5247 u100 100),Z1715,Z1715⟩,⟨(R u57 Z2512 57),(R Z5678 u100 100),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3500,Z6813,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z194,Z3806,Z6990,Z194⟩,⟨Z1076,(R Z4591 u109 109),Z1076,Z1076⟩,⟨(R u46 Z1935 46),Z5379,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5818 u109 109),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4206 u100 100),Z7265,(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),Z4934,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2091 57),(R Z5473 u109 109),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2925 u128 128),(R Z6298 u80 80),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z611,Z4332,(R Z7474 u80 80),Z611⟩,⟨Z1554,Z5019,Z1554,Z1554⟩,⟨Z2280,Z5611,Z2280,Z2280⟩,⟨Z3319,(R Z6716 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z864,Z4462,Z7683,Z864⟩,⟨(R Z1760 u100 100),Z5272,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5710,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3546,Z6861,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3611,Z6889,(R u65 Z28 65)⟩,⟨Z915,(R Z4506 u100 100),Z7784,Z915⟩,⟨(R Z1815 u100 100),(R Z5319 u109 109),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2629,Z5741,Z2629,Z2629⟩⟩,⟨⟨Z293,Z3861,(R Z7076 u80 80),Z293⟩,⟨(R Z1127 u94 94),(R Z4632 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1986 7),Z5403,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2815 126),Z5858,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z460,Z4262,(R Z7303 u80 80),Z460⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z4958 u109 109),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2185 u110 110),Z5499,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6414,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4360,Z7546,(R (R Z699 u80 80) u94 94)⟩,⟨Z1600,Z5049,Z1600,Z1600⟩,⟨Z2402,Z5634,Z2402,Z2402⟩,⟨Z3386,Z6763,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,Z6928,(R u1 Z45 1)⟩,⟨(R u84 Z1002 84),Z4539,Z7818,(R u84 Z1002 84)⟩,⟨Z1832,Z5346,Z1832,Z1832⟩,⟨Z2665,Z5769,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z320 71),(R Z4074 u100 100),Z7176,(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),Z4666,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),Z5437,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z2859 127),Z6006,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z483,Z4286,Z7383,Z483⟩,⟨(R Z1389 u92 92),Z4984,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2226,Z5549,Z2226,Z2226⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6518,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z745 71),Z4415,Z7610,(R u71 Z745 71)⟩,⟨Z1680,Z5216,Z1680,Z1680⟩,⟨Z2461,(R Z5660 u100 100),Z2461,Z2461⟩,⟨Z3446,(R Z6792 u80 80),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3776,Z6959,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,Z4567,Z7849,Z1046⟩,⟨Z1900,(R Z5365 u109 109),Z1900,Z1900⟩,⟨(R u84 Z2699 84),(R Z5793 u109 109),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u7 Z337 7),Z4112,Z7222,(R u7 Z337 7)⟩,⟨(R u84 Z1220 84),Z4702,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2071,(R Z5456 u109 109),Z2071,Z2071⟩,⟨(R (R Z2900 u54 54) u64 64),Z6178,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),Z4308,(R Z7438 u80 80),(R u76 Z576 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5005,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2253,(R Z5593 u100 100),Z2253,Z2253⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z6654,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u1 Z817 1),Z4442,Z7641,(R u1 Z817 1)⟩,⟨Z1724,Z5259,Z1724,Z1724⟩,⟨(R u121 Z2538 121),(R (R Z5685 u100 100) u109 109),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3506,Z6823,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3825,Z7014,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,Z4598,Z1088,Z1088⟩,⟨Z1953,Z5384,Z1953,Z1953⟩,⟨Z2757,(R Z5825 u109 109),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z389 1),Z4215,Z7273,(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z4940 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2117 121),Z5478,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2930 u128 128),(R Z6318 u80 80),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z625,(R Z4338 u109 109),(R Z7478 u80 80),Z625⟩,⟨(R Z1578 u63 63),Z5027,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2289 u100 100),Z5615,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3326,Z6725,Z3326,Z3326⟩⟩,⟨⟨(R Z890 u20 20),(R Z4472 u100 100),Z7706,(R Z890 u20 20)⟩,⟨Z1765,Z5282,Z1765,Z1765⟩,⟨Z2587,Z5714,Z2587,Z2587⟩,⟨Z3563,Z6865,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3583,Z6870,(R u1 Z7 1)⟩,⟨Z897,(R (R Z4484 u100 100) u109 109),Z7718,Z897⟩,⟨Z1782,Z5295,Z1782,Z1782⟩,⟨Z2602,(R Z5725 u109 109),Z2602,Z2602⟩⟩,⟨⟨Z247,Z3830,Z7023,Z247⟩,⟨Z1103,Z4611,Z1103,Z1103⟩,⟨Z1966,(R Z5390 u109 109),Z1966,Z1966⟩,⟨(R Z2767 u125 125),(R Z5833 u109 109),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4231,Z7279,(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),Z4945,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2141 46),(R Z5484 u109 109),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6338 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z649 u109 109),Z4344,Z7494,(R Z649 u109 109)⟩,⟨Z1584,(R Z5033 u109 109),Z1584,Z1584⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5621,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3355,Z6748,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3644,Z6903,(R u65 Z33 65)⟩,⟨(R Z942 u20 20),Z4518,Z7799,(R Z942 u20 20)⟩,⟨Z1821,Z5324,Z1821,Z1821⟩,⟨Z2642,Z5754,Z2642,Z2642⟩⟩,⟨⟨Z298,Z3875,Z7122,Z298⟩,⟨(R u7 Z1139 7),(R Z4640 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),Z5409,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2826,Z5954,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z469 76),(R Z4268 u100 100),Z7329,(R u76 Z469 76)⟩,⟨(R u28 Z1349 28),Z4964,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2196,Z5506,Z2196,Z2196⟩,⟨Z3018,Z6442,Z3018,Z3018⟩⟩,⟨⟨Z705,Z4372,Z7559,Z705⟩,⟨(R u28 Z1623 28),Z5198,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2423,Z5641,Z2423,Z2423⟩,⟨Z3417,Z6773,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3721,(R Z6934 u80 80),(R u65 Z66 65)⟩,⟨(R u84 Z1012 84),Z4546,Z7828,(R u84 Z1012 84)⟩,⟨Z1837,(R Z5352 u100 100),Z1837,Z1837⟩,⟨Z2671,Z5775,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z326 71),Z4084,(R Z7189 u80 80),(R u71 Z326 71)⟩,⟨Z1197,Z4676,Z1197,Z1197⟩,⟨Z2036,(R Z5444 u100 100),Z2036,Z2036⟩,⟨(R u127 Z2865 127),Z6038,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z493,Z4294,Z7393,Z493⟩,⟨(R u28 Z1395 28),Z4989,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2238,(R Z5564 u109 109),Z2238,Z2238⟩,⟨(R u121 Z3060 121),Z6602,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z762,Z4427,Z7616,Z762⟩,⟨(R u65 Z1698 65),Z5237,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5666 u100 100),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3472,Z6801,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3784,Z6975,(R (R Z162 u12 12) u20 20)⟩,⟨Z1062,Z4578,Z1062,Z1062⟩,⟨(R Z1921 u109 109),Z5371,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u84 Z2710 84),Z5805,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u7 Z342 7),Z4192,Z7242,(R u7 Z342 7)⟩,⟨(R u84 Z1226 84),Z4716,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2079 u100 100),(R Z5465 u109 109),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2908,Z6210,Z2908,Z2908⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4322 u100 100),(R Z7463 u80 80),(R (R u76 Z596 76) u92 92)⟩,⟨Z1485,Z5012,Z1485,Z1485⟩,⟨(R Z2267 u12 12),Z5601,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6686,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4448,Z7671,(R u65 Z843 65)⟩,⟨Z1744,Z5264,Z1744,Z1744⟩,⟨(R u121 Z2548 121),(R Z5693 u100 100),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3524,Z6834,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,Z6874,(R u65 Z20 65)⟩,⟨(R u84 Z903 84),(R Z4491 u100 100),Z7722,(R u84 Z903 84)⟩,⟨Z1791,Z5305,Z1791,Z1791⟩,⟨Z2610,(R Z5729 u109 109),Z2610,Z2610⟩⟩,⟨⟨Z269,Z3837,Z7029,Z269⟩,⟨Z1109,(R Z4623 u109 109),Z1109,Z1109⟩,⟨Z1973,(R Z5394 u109 109),Z1973,Z1973⟩,⟨(R u126 Z2800 126),Z5841,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4247,Z7285,(R u65 Z428 65)⟩,⟨(R u28 Z1291 28),Z4949,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u46 Z2154 46),Z5489,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2953 121),Z6366,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z653,Z4350,Z7508,Z653⟩,⟨(R u127 Z1589 127),Z5038,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5626 u109 109),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3373,Z6752,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3658,Z6912,(R u1 Z37 1)⟩,⟨(R u84 Z950 84),Z4527,Z7806,(R u84 Z950 84)⟩,⟨Z1825,Z5338,Z1825,Z1825⟩,⟨Z2656,(R Z5761 u109 109),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z306 7),Z4058,Z7158,(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),Z4650,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2010 71),Z5415,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2851 u63 63),Z5974,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z476,Z4275,Z7340,Z476⟩,⟨Z1358,Z4976,Z1358,Z1358⟩,⟨Z2210,(R Z5522 u100 100),Z2210,Z2210⟩,⟨(R u57 Z3032 57),Z6470,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4383,Z7597,(R u7 Z714 7)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z5202,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u127 Z2435 127),Z5647,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3425,(R Z6780 u80 80),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,(R Z6942 u80 80),(R u65 Z70 65)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4556,Z7835,(R (R u84 Z1020 84) u92 92)⟩,⟨Z1844,(R Z5356 u100 100),Z1844,Z1844⟩,⟨Z2678,Z5780,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z330 71),(R Z4092 u109 109),(R Z7200 u80 80),(R u71 Z330 71)⟩,⟨(R u84 Z1209 84),Z4684,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2047,(R Z5448 u100 100),Z2047,Z2047⟩,⟨Z2874,Z6082,Z2874,Z2874⟩⟩,⟨⟨(R u76 Z522 76),Z4298,(R Z7406 u80 80),(R u76 Z522 76)⟩,⟨(R u28 (R (R Z1415 u12 12) u20 20) 28),(R Z4995 u100 100),(R u28 (R (R Z1415 u12 12) u20 20) 28),(R u28 (R (R Z1415 u12 12) u20 20) 28)⟩,⟨Z2242,Z5581,Z2242,Z2242⟩,⟨Z3105,Z6618,Z3105,Z3105⟩⟩,⟨⟨(R Z780 u12 12),Z4432,Z7621,(R Z780 u12 12)⟩,⟨(R u65 Z1704 65),Z5241,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),(R Z5670 u100 100),(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,⟨Z3493,Z6810,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3801,Z6980,(R (R Z166 u12 12) u20 20)⟩,⟨Z1073,Z4583,Z1073,Z1073⟩,⟨Z1925,Z5376,Z1925,Z1925⟩,⟨(R (R Z2740 u54 54) u61 61),Z5812,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z4199,Z7262,(R u71 Z363 71)⟩,⟨Z1235,(R Z4929 u109 109),Z1235,Z1235⟩,⟨Z2083,Z5469,Z2083,Z2083⟩,⟨Z2916,Z6266,Z2916,Z2916⟩⟩,⟨⟨Z602,Z4328,(R Z7470 u80 80),Z602⟩,⟨(R (R Z1497 u94 94) u125 125),Z5016,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2274,Z5608,Z2274,Z2274⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6710,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u65 Z854 65),Z4456,Z7676,(R u65 Z854 65)⟩,⟨Z1757,(R Z5269 u109 109),Z1757,Z1757⟩,⟨Z2560,(R Z5700 u100 100),Z2560,Z2560⟩,⟨Z3531,Z6858,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3608,Z6879,(R u65 Z25 65)⟩,⟨Z907,(R Z4500 u100 100),Z7780,Z907⟩,⟨Z1808,Z5316,Z1808,Z1808⟩,⟨Z2619,Z5736,Z2619,Z2619⟩⟩,⟨⟨Z289,Z3858,Z7062,Z289⟩,⟨(R Z1123 u94 94),(R Z4628 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1977,Z5399,Z1977,Z1977⟩,⟨(R u126 Z2809 126),Z5850,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z440,Z4255,(R Z7294 u80 80),Z440⟩,⟨(R (R Z1336 u92 92) u94 94),Z4955,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2171,Z5494,Z2171,Z2171⟩,⟨(R u121 Z2961 121),Z6386,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z663,Z4356,Z7520,Z663⟩,⟨(R u127 Z1595 127),Z5044,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5630 u109 109),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3382,Z6758,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,Z6920,(R u1 Z41 1)⟩,⟨(R u84 Z997 84),Z4535,Z7813,(R u84 Z997 84)⟩,⟨Z1829,Z5343,Z1829,Z1829⟩,⟨Z2662,(R Z5765 u109 109),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z317 7),Z4068,Z7162,(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),Z4656,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),Z5434,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z2856 127),Z5994,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4282 u109 109),Z7375,(R u76 Z480 76)⟩,⟨Z1384,Z4981,Z1384,Z1384⟩,⟨Z2222,(R Z5543 u109 109),Z2222,Z2222⟩,⟨(R u121 Z3046 121),Z6502,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4408,Z7605,(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),Z5212,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2449 u109 109),(R (R Z5655 u100 100) u109 109),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3441,(R Z6787 u80 80),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3762,Z6953,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1025,Z4562,Z7844,Z1025⟩,⟨Z1885,(R Z5360 u100 100),Z1885,Z1885⟩,⟨Z2694,Z5786,Z2694,Z2694⟩⟩,⟨⟨Z334,Z4098,Z7215,Z334⟩,⟨(R u84 Z1215 84),Z4698,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2058,(R Z5452 u100 100),Z2058,Z2058⟩,⟨Z2888,Z6142,Z2888,Z2888⟩⟩,⟨⟨Z535,Z4304,(R Z7418 u80 80),Z535⟩,⟨Z1461,(R Z5000 u100 100),Z1461,Z1461⟩,⟨Z2247,(R (R Z5590 u100 100) u109 109),Z2247,Z2247⟩,⟨(R Z3121 u92 92),Z6638,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R Z784 u12 12),(R Z4438 u109 109),Z7634,(R Z784 u12 12)⟩,⟨Z1717,(R Z5248 u100 100),Z1717,Z1717⟩,⟨(R u57 Z2518 57),(R (R Z5680 u100 100) u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3501,Z6815,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3809,Z7003,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z4592 u109 109),Z1077,Z1077⟩,⟨Z1937,Z5380,Z1937,Z1937⟩,⟨Z2746,(R Z5819 u109 109),Z2746,Z2746⟩⟩,⟨⟨(R u71 Z370 71),(R Z4208 u100 100),Z7266,(R u71 Z370 71)⟩,⟨(R u121 Z1265 121),Z4935,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2095 57),Z5474,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2926 u128 128),(R Z6302 u80 80),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z620,Z4334,(R Z7475 u80 80),Z620⟩,⟨Z1555,(R Z5021 u109 109),Z1555,Z1555⟩,⟨(R u76 Z2281 76),Z5612,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3320,Z6718,Z3320,Z3320⟩⟩,⟨⟨Z882,Z4463,Z7685,Z882⟩,⟨(R Z1761 u100 100),Z5275,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5711,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3547,Z6862,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3613,Z6895,(R u65 Z29 65)⟩,⟨Z917,(R Z4508 u100 100),Z7785,Z917⟩,⟨(R Z1816 u100 100),Z5320,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2632,Z5744,Z2632,Z2632⟩⟩,⟨⟨Z294,Z3862,(R Z7078 u80 80),Z294⟩,⟨(R Z1128 u94 94),(R Z4635 u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1987 7),Z5404,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2816 126),Z5860,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z461 u12 12),Z4263,Z7307,(R Z461 u12 12)⟩,⟨Z1341,Z4959,Z1341,Z1341⟩,⟨(R Z2187 u110 110),Z5500,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6418,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z4362,Z7550,(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1606,Z5051,Z1606,Z1606⟩,⟨Z2403,Z5635,Z2403,Z2403⟩,⟨Z3388,(R Z6764 u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,Z6930,(R u65 Z62 65)⟩,⟨(R u84 Z1003 84),Z4542,Z7819,(R u84 Z1003 84)⟩,⟨Z1833,Z5347,Z1833,Z1833⟩,⟨Z2666,Z5770,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z321 71),(R Z4076 u100 100),Z7181,(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),Z4667,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),Z5438,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2860 127),Z6010,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z484,Z4287,Z7384,Z484⟩,⟨(R Z1390 u92 92),Z4985,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2230,(R Z5551 u109 109),Z2230,Z2230⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6526,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u71 Z746 71),Z4416,Z7612,(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),Z5218,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2463,(R Z5661 u100 100),Z2463,Z2463⟩,⟨Z3447,Z6793,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3778,Z6965,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1047,Z4568,Z7852,Z1047⟩,⟨Z1903,Z5366,Z1903,Z1903⟩,⟨(R u84 Z2701 84),(R Z5794 u109 109),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z338 7),Z4114,Z7225,(R u7 Z338 7)⟩,⟨(R u84 Z1221 84),Z4703,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2072,Z5457,Z2072,Z2072⟩,⟨(R Z2903 u64 64),Z6182,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u76 Z581 76),Z4315,(R Z7455 u80 80),(R u76 Z581 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5006,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2254,(R Z5595 u100 100),Z2254,Z2254⟩,⟨(R u127 Z3254 127),Z6662,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z823 1),Z4443,Z7654,(R u1 Z823 1)⟩,⟨Z1726,(R Z5260 u109 109),Z1726,Z1726⟩,⟨(R u121 Z2541 121),(R Z5687 u100 100),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3517,Z6827,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3826,Z7016,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4599,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1954,Z5385,Z1954,Z1954⟩,⟨Z2758,(R Z5826 u109 109),Z2758,Z2758⟩⟩,⟨⟨(R u1 Z392 1),Z4220,Z7274,(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),Z4941,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2119 121),Z5479,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2939 57),(R Z6322 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z628,(R Z4339 u109 109),(R Z7479 u80 80),Z628⟩,⟨Z1580,(R Z5029 u109 109),Z1580,Z1580⟩,⟨(R u46 Z2297 46),(R Z5617 u109 109),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3335,Z6726,Z3335,Z3335⟩⟩,⟨⟨(R u84 Z891 84),(R Z4474 u100 100),Z7707,(R u84 Z891 84)⟩,⟨Z1771,Z5283,Z1771,Z1771⟩,⟨Z2592,Z5715,Z2592,Z2592⟩,⟨Z3564,Z6866,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3585,Z6871,(R u1 Z15 1)⟩,⟨Z899,(R Z4486 u100 100),Z7719,Z899⟩,⟨Z1787,Z5296,Z1787,Z1787⟩,⟨Z2605,(R Z5726 u109 109),Z2605,Z2605⟩⟩,⟨⟨Z263,Z3832,Z7024,Z263⟩,⟨Z1105,Z4612,Z1105,Z1105⟩,⟨Z1969,(R Z5391 u109 109),Z1969,Z1969⟩,⟨(R Z2769 u125 125),(R Z5835 u109 109),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4235,Z7280,(R u65 Z422 65)⟩,⟨Z1282,Z4946,Z1282,Z1282⟩,⟨(R u46 Z2143 46),(R Z5485 u109 109),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z2949 121),(R Z6342 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z650 u109 109),Z4346,Z7495,(R Z650 u109 109)⟩,⟨Z1585,(R Z5034 u109 109),Z1585,Z1585⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5622,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3357,(R Z6749 u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,Z6909,(R u65 Z34 65)⟩,⟨(R u84 Z945 84),Z4520,Z7801,(R u84 Z945 84)⟩,⟨Z1822,Z5325,Z1822,Z1822⟩,⟨Z2645,Z5756,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z302 7),Z3881,Z7139,(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),(R Z4642 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),Z5410,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2831,Z5958,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z470 76),Z4271,Z7332,(R u76 Z470 76)⟩,⟨(R u28 Z1350 28),Z4969,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2202,Z5511,Z2202,Z2202⟩,⟨(R u57 Z3020 57),Z6446,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4375 u100 100),Z7562,(R u7 Z707 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5199,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2432,Z5643,Z2432,Z2432⟩,⟨Z3418,Z6774,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,(R Z6939 u80 80),(R u65 Z67 65)⟩,⟨(R u84 Z1015 84),Z4547,Z7830,(R u84 Z1015 84)⟩,⟨Z1838,(R Z5353 u100 100),Z1838,Z1838⟩,⟨Z2672,Z5776,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z327 71),Z4088,(R Z7195 u80 80),(R u71 Z327 71)⟩,⟨(R Z1203 u20 20),Z4679,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2038,(R Z5445 u100 100),Z2038,Z2038⟩,⟨(R u127 Z2866 127),(R Z6042 u80 80),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z514 u12 12),Z4295,(R Z7398 u80 80),(R Z514 u12 12)⟩,⟨(R u28 Z1398 28),(R Z4991 u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2239,Z5570,Z2239,Z2239⟩,⟨Z3071,Z6606,Z3071,Z3071⟩⟩,⟨⟨Z772,Z4428,Z7618,Z772⟩,⟨(R u65 Z1700 65),Z5238,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z5667 u100 100),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3473,Z6804,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3786,Z6976,(R Z163 u12 12)⟩,⟨Z1067,Z4579,Z1067,Z1067⟩,⟨(R Z1922 u109 109),Z5373,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R Z2713 u100 100),Z5808,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u7 Z343 7),Z4194,Z7257,(R u7 Z343 7)⟩,⟨(R u84 Z1227 84),Z4724,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2080,Z5466,Z2080,Z2080⟩,⟨Z2910,Z6214,Z2910,Z2910⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R Z4324 u100 100),(R Z7466 u80 80),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨Z1487,(R Z5013 u109 109),Z1487,Z1487⟩,⟨Z2269,Z5602,Z2269,Z2269⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6690,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4450,Z7673,(R u65 Z845 65)⟩,⟨Z1746,Z5265,Z1746,Z1746⟩,⟨(R u121 Z2550 121),(R Z5695 u100 100),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3527,Z6850,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,Z6875,(R u65 Z21 65)⟩,⟨(R u84 Z904 84),(R Z4492 u100 100),Z7728,(R u84 Z904 84)⟩,⟨Z1802,Z5308,Z1802,Z1802⟩,⟨Z2611,(R Z5730 u109 109),Z2611,Z2611⟩⟩,⟨⟨Z270,Z3839,Z7032,Z270⟩,⟨Z1114,(R Z4624 u109 109),Z1114,Z1114⟩,⟨(R Z1974 u110 110),(R Z5395 u109 109),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z2803 126),Z5844,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4248,Z7286,(R u65 Z430 65)⟩,⟨(R u28 Z1302 28),Z4950,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2160 u58 58),Z5490,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2955 121),Z6370,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z654,Z4351,Z7510,Z654⟩,⟨Z1591,Z5039,Z1591,Z1591⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5627 u109 109),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3375,Z6755,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,Z6915,(R u1 Z38 1)⟩,⟨(R u84 Z952 84),Z4528,Z7808,(R u84 Z952 84)⟩,⟨Z1826,(R Z5340 u100 100),Z1826,Z1826⟩,⟨Z2658,(R Z5762 u109 109),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z314 7),Z4060,Z7159,(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),Z4652,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2012 71),(R Z5431 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2852,Z5978,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z477 76),Z4276,Z7347,(R u76 Z477 76)⟩,⟨Z1378,Z4977,Z1378,Z1378⟩,⟨Z2212,(R Z5534 u109 109),Z2212,Z2212⟩,⟨(R u57 Z3033 57),Z6478,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4387,Z7598,(R u7 Z716 7)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5203,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u127 Z2437 127),Z5648,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3427,(R Z6781 u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3750,Z6946,(R u65 Z71 65)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z4558 u109 109),Z7836,(R (R u84 Z1021 84) u92 92)⟩,⟨Z1871,(R Z5357 u100 100),Z1871,Z1871⟩,⟨Z2680,Z5781,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z331 71),Z4094,Z7208,(R u71 Z331 71)⟩,⟨Z1210,Z4687,Z1210,Z1210⟩,⟨Z2052,(R Z5449 u100 100),Z2052,Z2052⟩,⟨Z2878,Z6086,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z525 76),Z4299,(R Z7411 u80 80),(R u76 Z525 76)⟩,⟨(R u28 (R (R Z1419 u12 12) u20 20) 28),(R Z4996 u100 100),(R u28 (R (R Z1419 u12 12) u20 20) 28),(R u28 (R (R Z1419 u12 12) u20 20) 28)⟩,⟨Z2243,(R Z5587 u100 100),Z2243,Z2243⟩,⟨(R Z3118 u128 128),Z6622,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R Z781 u12 12),Z4434,Z7622,(R Z781 u12 12)⟩,⟨Z1706,Z5242,Z1706,Z1706⟩,⟨Z2507,(R (R Z5672 u100 100) u109 109),Z2507,Z2507⟩,⟨Z3495,Z6811,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3803,Z6986,(R u84 (R u76 Z181 76) 84)⟩,⟨Z1074,Z4584,Z1074,Z1074⟩,⟨Z1928,Z5377,Z1928,Z1928⟩,⟨(R (R Z2741 u54 54) u61 61),Z5814,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),Z4202,Z7263,(R u71 Z364 71)⟩,⟨(R u57 Z1239 57),Z4930,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2086 57),Z5470,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2920,Z6270,Z2920,Z2920⟩⟩,⟨⟨Z605,Z4330,(R Z7472 u80 80),Z605⟩,⟨(R (R Z1498 u94 94) u125 125),Z5017,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u76 Z2275 76),(R Z5609 u109 109),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3317,Z6714,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z856 65),Z4458,Z7677,(R u65 Z856 65)⟩,⟨Z1758,Z5270,Z1758,Z1758⟩,⟨Z2570,(R Z5705 u100 100),Z2570,Z2570⟩,⟨Z3534,Z6859,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3609,Z6881,(R u65 Z26 65)⟩,⟨Z908,(R Z4502 u100 100),Z7782,Z908⟩,⟨(R Z1813 u100 100),Z5317,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2620,Z5738,Z2620,Z2620⟩⟩,⟨⟨Z290,Z3859,Z7064,Z290⟩,⟨(R Z1124 u94 94),(R Z4630 u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1981 7),Z5400,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2812 126),Z5854,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z450,Z4259,(R Z7295 u80 80),Z450⟩,⟨(R (R Z1337 u92 92) u94 94),Z4956,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2177,Z5496,Z2177,Z2177⟩,⟨(R u121 Z2962 121),Z6390,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u46 Z667 46),Z4358,Z7533,(R u46 Z667 46)⟩,⟨(R u127 Z1597 127),Z5045,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5632,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3384,Z6759,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3696,Z6925,(R u1 Z43 1)⟩,⟨(R u84 Z999 84),Z4536,Z7815,(R u84 Z999 84)⟩,⟨Z1830,(R Z5344 u109 109),Z1830,Z1830⟩,⟨Z2663,(R Z5766 u109 109),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z318 71),Z4070,Z7174,(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),Z4662,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),(R Z5435 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2857,Z5998,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z481 76),(R Z4283 u109 109),Z7377,(R u76 Z481 76)⟩,⟨Z1386,Z4982,Z1386,Z1386⟩,⟨Z2223,Z5544,Z2223,Z2223⟩,⟨(R u121 Z3047 121),Z6506,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4412,Z7606,(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),(R Z5214 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2454,(R Z5656 u100 100),Z2454,Z2454⟩,⟨Z3443,(R Z6788 u80 80),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3763,Z6955,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1030,Z4564,Z7846,Z1030⟩,⟨Z1894,(R Z5361 u100 100),Z1894,Z1894⟩,⟨(R u84 Z2696 84),(R Z5789 u109 109),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z335 7),Z4100,Z7220,(R u7 Z335 7)⟩,⟨Z1217,Z4699,Z1217,Z1217⟩,⟨Z2059,Z5454,Z2059,Z2059⟩,⟨Z2897,Z6162,Z2897,Z2897⟩⟩,⟨⟨Z545,Z4306,(R Z7422 u80 80),Z545⟩,⟨Z1464,Z5002,Z1464,Z1464⟩,⟨Z2248,(R Z5591 u100 100),Z2248,Z2248⟩,⟨(R (R Z3123 u92 92) u128 128),Z6646,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z811,(R Z4439 u109 109),Z7637,Z811⟩,⟨Z1720,(R Z5251 u100 100),Z1720,Z1720⟩,⟨(R u57 Z2521 57),(R (R Z5681 u100 100) u109 109),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3503,Z6816,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3823,Z7010,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z4594,Z1079,Z1079⟩,⟨(R Z1947 u54 54),(R Z5382 u109 109),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2748,(R Z5820 u109 109),Z2748,Z2748⟩⟩,⟨⟨(R Z386 u80 80),Z4211,Z7267,(R Z386 u80 80)⟩,⟨(R u121 Z1268 121),Z4937,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2100 57),Z5476,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2928 u128 128),(R Z6306 u80 80),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z621,Z4335,(R Z7476 u80 80),Z621⟩,⟨Z1574,Z5022,Z1574,Z1574⟩,⟨(R u76 Z2284 76),Z5613,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3322,Z6723,Z3322,Z3322⟩⟩,⟨⟨(R Z885 u20 20),Z4464,Z7699,(R Z885 u20 20)⟩,⟨(R Z1762 u100 100),Z5278,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5712,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3548,Z6863,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3619,Z6897,(R u65 Z30 65)⟩,⟨(R Z938 u20 20),Z4514,Z7786,(R Z938 u20 20)⟩,⟨Z1817,Z5321,Z1817,Z1817⟩,⟨Z2634,Z5745,Z2634,Z2634⟩⟩,⟨⟨Z295,Z3863,Z7089,Z295⟩,⟨(R u7 Z1132 7),(R Z4636 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),Z5405,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2818 126),Z5864,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4264,Z7314,(R Z462 u12 12)⟩,⟨(R u28 Z1343 28),Z4960,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R Z2188 u110 110),Z5501,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6422,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z4363,Z7552,(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u28 Z1611 28),Z5052,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2406,Z5636,Z2406,Z2406⟩,⟨Z3412,Z6765,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,Z6931,(R u65 Z63 65)⟩,⟨(R u84 Z1006 84),Z4543,Z7823,(R u84 Z1006 84)⟩,⟨Z1834,Z5348,Z1834,Z1834⟩,⟨Z2667,Z5771,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z322 71),Z4080,Z7182,(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),Z4668,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,Z5439,Z2030,Z2030⟩,⟨(R u127 Z2862 127),Z6014,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z485,Z4288,Z7385,Z485⟩,⟨(R Z1391 u92 92),Z4986,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2233,Z5556,Z2233,Z2233⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6570,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4422 u100 100),Z7613,(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z5220,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,(R Z5663 u100 100),Z2472,Z2472⟩,⟨Z3469,Z6794,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3780,Z6969,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1048,Z4570,Z1048,Z1048⟩,⟨Z1909,Z5367,Z1909,Z1909⟩,⟨Z2703,Z5797,Z2703,Z2703⟩⟩,⟨⟨(R u7 Z339 7),Z4115,Z7226,(R u7 Z339 7)⟩,⟨Z1223,Z4704,Z1223,Z1223⟩,⟨Z2076,Z5460,Z2076,Z2076⟩,⟨(R (R Z2904 u54 54) u64 64),Z6198,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z587 76),Z4316,(R Z7456 u80 80),(R u76 Z587 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5008,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2256,(R Z5596 u100 100),Z2256,Z2256⟩,⟨(R u127 Z3255 127),Z6666,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z828 1),Z4444,Z7661,(R u1 Z828 1)⟩,⟨Z1727,Z5261,Z1727,Z1727⟩,⟨(R u121 Z2542 121),(R Z5688 u100 100),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3519,Z6831,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3827,Z7017,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4603,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1957,Z5386,Z1957,Z1957⟩,⟨Z2761,(R Z5828 u109 109),Z2761,Z2761⟩⟩,⟨⟨(R u1 Z398 1),(R Z4223 u109 109),Z7275,(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),Z4942,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2123 121),(R Z5481 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2941 57),(R Z6326 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z631,(R Z4340 u109 109),(R Z7481 u80 80),Z631⟩,⟨Z1581,(R Z5030 u109 109),Z1581,Z1581⟩,⟨(R u46 Z2299 46),Z5618,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3351,Z6729,Z3351,Z3351⟩⟩,⟨⟨(R u84 Z892 84),(R Z4475 u100 100),Z7712,(R u84 Z892 84)⟩,⟨Z1773,(R Z5285 u109 109),Z1773,Z1773⟩,⟨Z2593,(R Z5717 u109 109),Z2593,Z2593⟩,⟨Z3566,Z6867,Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33899 ok33899)
