import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s35444 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162407) (lf 7305703371390492999706) (lf 90117)) (node (lf 121506840682637) (lf 1117009264881107028) (lf 121506840682637) (lf 121506840682637)) (node (lf 175926021586976) (lf 9150593961442522431532) (lf 175926021586976) (lf 175926021586976)) (node (lf 69825364418591) (lf 1103472078725873686) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1138699) (lf 3277145) (lf 7969849215037097885734) (lf 1138699)) (node (lf 1026919682631049378) (lf 1116976278524985368) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1613961) (lf 7822257256844736544822) (lf 1613961) (lf 1613961)) (node (lf 16040911015) (lf 7969741112153366380552) (lf 16040911015) (lf 16040911015))) (node (node (lf 10805715081) (lf 83571944439832) (lf 8781560015069509140550) (lf 10805715081)) (node (lf 4228259887) (lf 8855274910680699322396) (lf 4228259887) (lf 4228259887)) (node (lf 132505178595533) (lf 8855491099955487916090) (lf 132505178595533) (lf 132505178595533)) (node (lf 131407411994799) (lf 7969759128750899150860) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 963853893275631750) (lf 954862086109429812) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015642841239) (lf 1080966172666970152) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571222) (lf 1080987064327864416) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007261) (lf 6272613643467817746454) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1204359) (lf 3309873) (lf 8191246166121964421146) (lf 1204359)) (node (lf 1318945) (lf 1053965467167572064) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 9150404814656219037748) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315872) (lf 1103475378200330276) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 112709673787525) (lf 3260783) (lf 8781532978078582079530) (lf 112709673787525)) (node (lf 1035927981061849222) (lf 819738703521300504) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15772278987) (lf 8855392018564662329398) (lf 15772278987) (lf 15772278987)) (node (lf 1974503) (lf 5903624713299868942348) (lf 1974503) (lf 1974503))) (node (node (lf 10403111059) (lf 1080949681536499740) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 1008892086894460956) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 9150639015030982262860) (lf 5839167571) (lf 5839167571)) (node (lf 132507191877809) (lf 7674737324360576057356) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 48929945329673) (lf 837769590141796363) (lf 48929945329673) (lf 48929945329673)) (node (lf 450601) (lf 1035945568885194792) (lf 450601) (lf 450601)) (node (lf 12691900407449987481624) (lf 1103458883646619656) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3260675) (lf 7231916392896497319958) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 7969786161343779700768) (lf 4630618117)) (node (lf 123156108116120) (lf 1080990363466727526) (lf 123156108116120) (lf 123156108116120)) (node (lf 125908377247941) (lf 8412670159695316156468) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859683) (lf 1103496270666399806) (lf 1859683) (lf 1859683))) (node (node (lf 253963) (lf 3187075) (lf 7674737344151785357360) (lf 253963)) (node (lf 90068884532267569981440010) (lf 9150593950447406153752) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 990906280989769868) (lf 1026920779055136822) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 131407411765419) (lf 6493929530858903093260) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 99516071190675) (lf 123154362794024) (lf 99516071190675) (lf 99516071190675)) (node (lf 131953275011216) (lf 954857684640038952) (lf 131953275011216) (lf 131953275011216)) (node (lf 1531272257522401300) (lf 9150611997831264501844) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1859795) (lf 7674521155976508391444) (lf 1859795) (lf 1859795))) (node (node (lf 720660063086346376) (lf 100064618856502) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638576050203) (lf 1080990361923141672) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930329) (lf 1103463281961631756) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211535) (lf 8781532967083465801750) (lf 3211535) (lf 3211535)))) (node (node (node (lf 188423) (lf 3342667) (lf 7674755349754201849888) (lf 188423)) (node (lf 12013887651) (lf 136348771008632) (lf 12013887651) (lf 12013887651)) (node (lf 15503909063) (lf 9150593965840568942644) (lf 15503909063) (lf 15503909063)) (node (lf 6778560549) (lf 7453115184498247565320) (lf 6778560549) (lf 6778560549))) (node (node (lf 927837190414745734) (lf 128651921014795) (lf 7969930293024530235454) (lf 927837190414745734)) (node (lf 26941055131661) (lf 6715425576528734748700) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 8634040099078023069754) (lf 14966989007) (lf 14966989007)) (node (lf 630829) (lf 6493974566855176880140) (lf 630829) (lf 630829))) (node (node (lf 7822122132367603810436) (lf 8456044555) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557187605) (lf 1080962874132037672) (lf 3557187605) (lf 3557187605)) (node (lf 119311441748167) (lf 1035945570495938646) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798679) (lf 8781505944386189901844) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888236565) (lf 1053954470104891403) (lf 18143888236565) (lf 18143888236565)) (node (lf 8523341883) (lf 8486322023603420708908) (lf 8523341883) (lf 8523341883)) (node (lf 1843421) (lf 1103464382010146836) (lf 1843421) (lf 1843421)) (node (lf 3195163) (lf 7305631313796454940698) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 155659) (lf 3309863) (lf 7305766421785276301338) (lf 155659)) (node (lf 990878240020267148) (lf 1008923970718318603) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033746499) (lf 9150611975841031946284) (lf 5033746499) (lf 5033746499)) (node (lf 12913288357382309134366) (lf 1103469879971020826) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 614411) (lf 3342687) (lf 7969930279830390702118) (lf 614411)) (node (lf 1368103) (lf 8412490000317058220056) (lf 1368103) (lf 1368103)) (node (lf 972891882010476680) (lf 8486340043499488362550) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 131407143526599) (lf 8191147077034557440008) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14027071633) (lf 810733698323546123) (lf 8191327255104513048646) (lf 14027071633)) (node (lf 7449468971) (lf 8412670146501176623132) (lf 7449468971) (lf 7449468971)) (node (lf 15101206733) (lf 8634031101774372962380) (lf 15101206733) (lf 15101206733)) (node (lf 1080995317913600174) (lf 7674638245168773726220) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 18143619768341) (lf 1026919680147488820) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802505322647) (lf 1053954470104891432) (lf 135802505322647) (lf 135802505322647)) (node (lf 1777753) (lf 1053967665586847844) (lf 1777753) (lf 1777753)) (node (lf 1720444884563640414) (lf 7674566193072293806102) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1335435) (lf 3277113) (lf 8191291202118238208026) (lf 1335435)) (node (lf 53328528777241) (lf 1117015861950873696) (lf 53328528777241) (lf 53328528777241)) (node (lf 11953940565911115702276) (lf 8412553066105004310580) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 123710025179345) (lf 1103490771363348516) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 95118293049477) (lf 3482023) (lf 7969930282029413957674) (lf 95118293049477)) (node (lf 2751782949) (lf 8633995044390051610648) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921925) (lf 8855401025763917086774) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040037) (lf 6493920523659648335884) (lf 2040037) (lf 2040037))) (node (node (lf 14161240211) (lf 1116978478823964700) (lf 14161240211) (lf 14161240211)) (node (lf 3288703017) (lf 9150611967044938924060) (lf 3288703017) (lf 3288703017)) (node (lf 14295916691) (lf 8265105231896812109908) (lf 14295916691) (lf 14295916691)) (node (lf 141303419117745) (lf 7969903243938975268876) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5972959257) (lf 963870384875814966) (lf 5972959257) (lf 5972959257)) (node (lf 434217) (lf 1026943867054456872) (lf 434217) (lf 434217)) (node (lf 136904298930391) (lf 1103469878763061256) (lf 136904298930391) (lf 136904298930391)) (node (lf 3383707) (lf 7969786155846221561878) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9463472261) (lf 3227973) (lf 7674701306558673305632) (lf 9463472261)) (node (lf 2617548835) (lf 1080992562489983082) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 9150539922645040398388) (lf 1630279) (lf 1630279)) (node (lf 15504023779) (lf 1103500669115629636) (lf 15504023779) (lf 15504023779))) (node (node (lf 647199) (lf 3383707) (lf 7969930285327948841008) (lf 647199)) (node (lf 102815948431523) (lf 9150638986443679940632) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 8855491097756464660534) (lf 5436465227) (lf 5436465227)) (node (lf 130857655943338) (lf 7453160222693544607756) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 117110136283283) (lf 125353654517800) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959873587) (lf 1053936877918584872) (lf 3959873587) (lf 3959873587)) (node (lf 9002984002601856041108) (lf 9150639019429028773972) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2040053) (lf 6051252713483388846100) (lf 2040053) (lf 2040053))) (node (node (lf 972865490711134344) (lf 954865381221548043) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1414162721943142426) (lf 1117021358502264872) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14967087259) (lf 1103472078054785036) (lf 14967087259) (lf 14967087259)) (node (lf 3326223) (lf 8781541974282720559126) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1237127) (lf 3260753) (lf 8781587015776552484896) (lf 1237127)) (node (lf 55528357437477) (lf 8855139800492854706200) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630405) (lf 8855464075059188760628) (lf 1630405) (lf 1630405)) (node (lf 15369543845) (lf 7010429355525432049672) (lf 15369543845) (lf 15369543845))) (node (node (lf 3288473613) (lf 83565568262155) (lf 8781623061066245931070) (lf 3288473613)) (node (lf 97318390292645) (lf 8855247889082935050268) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 8412724206189379584058) (lf 16040714443) (lf 16040714443)) (node (lf 69826572574823) (lf 7674566187574735667212) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 30238650343447) (lf 963864884028997643) (lf 30238650343447) (lf 30238650343447)) (node (lf 134152566751396) (lf 918834384642424872) (lf 134152566751396) (lf 134152566751396)) (node (lf 122610110881943) (lf 9150666042126304673878) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130743) (lf 7969930269934786052116) (lf 16712130743) (lf 16712130743))) (node (node (lf 10477894764999764770828) (lf 112158642372619) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 69823216705591) (lf 9150422824656682041388) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305045) (lf 1103473178103300116) (lf 15101305045) (lf 15101305045)) (node (lf 3326235) (lf 8781370839695903424538) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 548883) (lf 3244331) (lf 8191210137324945391642) (lf 548883)) (node (lf 4228128799) (lf 1053959969877868630) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 9150666019036560490540) (lf 14161584323) (lf 14161584323)) (node (lf 14967038159) (lf 1103500666297057306) (lf 14967038159) (lf 14967038159))) (node (node (lf 1663115) (lf 3490145) (lf 7305703380186586021930) (lf 1663115)) (node (lf 88859811120682653817520134) (lf 8633886957998994522136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175328513094859710474) (lf 8412634131997808754742) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 135805726941351) (lf 8781505937789120135176) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1543675923) (lf 954848888546885643) (lf 8191291228506517274698) (lf 1543675923)) (node (lf 11879702699) (lf 8634040082585348653084) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556881) (lf 9150548943038434689100) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584211025) (lf 7305766414088694906892) (lf 7584211025) (lf 7584211025))) (node (node (lf 18143619768329) (lf 1053941277911760948) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107989974220161174) (lf 1008922871206674472) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526963769431) (lf 9150639029324633423974) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249018081) (lf 7010510428015306260502) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597603) (lf 3473723) (lf 8781650062872800903194) (lf 1597603)) (node (lf 6509830161) (lf 1035953265466703883) (lf 6509830161) (lf 6509830161)) (node (lf 117111747289283) (lf 8412634130898297126964) (lf 117111747289283) (lf 117111747289283)) (node (lf 141302345490593) (lf 1103503965503078436) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 6346382602072256233604) (lf 3506547) (lf 7453340386469849055280) (lf 6346382602072256233604)) (node (lf 2751782921) (lf 8412670144302153367576) (lf 2751782921) (lf 2751782921)) (node (lf 5436448837) (lf 8486511180285328752694) (lf 5436448837) (lf 5436448837)) (node (lf 7449960547) (lf 7453151215494289850380) (lf 7449960547) (lf 7449960547))) (node (node (lf 46731190542357) (lf 98965375057960) (lf 46731190542357) (lf 46731190542357)) (node (lf 91882494582086001678942224) (lf 9150638988642703196188) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728707) (lf 8412724220483030745172) (lf 1728707) (lf 1728707)) (node (lf 1666396739890462770) (lf 8191291194421656813580) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 119307280507029) (lf 1026920777309929483) (lf 119307280507029) (lf 119307280507029)) (node (lf 8120606761) (lf 1117015860944044072) (lf 8120606761) (lf 8120606761)) (node (lf 136903762043033) (lf 1103486371437723656) (lf 136903762043033) (lf 136903762043033)) (node (lf 3260681) (lf 7305766419586253045782) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074117765) (lf 3227975) (lf 7453367399271520305184) (lf 11074117765)) (node (lf 2886000675) (lf 1117021359777448042) (lf 2886000675) (lf 2886000675)) (node (lf 12027736550504384708614) (lf 8486466143189543338036) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772475619) (lf 1103500669518282826) (lf 15772475619) (lf 15772475619))) (node (node (lf 1187975) (lf 3539327) (lf 8781623053369664536624) (lf 1187975)) (node (lf 129205167022243) (lf 819740897712603164) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 1080963974583681078) (lf 5302214727) (lf 5302214727)) (node (lf 876645) (lf 6125012663782550487052) (lf 876645) (lf 876645))) (node (node (lf 99516071190661) (lf 128652189450280) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148170899) (lf 819754091852234792) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 1117009264277127252) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023543) (lf 7674566191972782178324) (lf 2023543) (lf 2023543))) (node (node (lf 10404098780955983101962) (lf 1080966172666970123) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 102816351084699) (lf 136347898544168) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967005339) (lf 1103486371706159116) (lf 14967005339) (lf 14967005339)) (node (lf 3277077) (lf 8191291199919214952470) (lf 3277077) (lf 3277077)))) (node (node (node (lf 79790579942186610048679940) (lf 3391829) (lf 7969759141945038684196) (lf 79790579942186610048679940)) (node (lf 99517413499043) (lf 918817891967893528) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027382921) (lf 8855473082258443518004) (lf 14027382921) (lf 14027382921)) (node (lf 56631493189671) (lf 7969669054559328321544) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5435957257) (lf 819738698689216523) (lf 7969903274725300846660) (lf 5435957257)) (node (lf 792728653582860428) (lf 8412535038512355262492) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8781650092566125297862) (lf 9150593969139103825978) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110620845065368920025317422) (lf 6272640659568023879692) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 84023517546404981246148614) (lf 1080958476085461003) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 1026920777309929512) (lf 1499191) (lf 1499191)) (node (lf 122609976631447) (lf 8855464099248444571744) (lf 122609976631447) (lf 122609976631447)) (node (lf 2039929) (lf 8781623037976501747732) (lf 2039929) (lf 2039929))) (node (node (lf 1279039888305586188) (lf 1008922871206674443) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819316918) (lf 9150503889449974857772) (lf 12819316918) (lf 12819316918)) (node (lf 14832803997) (lf 1103489670777962516) (lf 14832803997) (lf 14832803997)) (node (lf 3473693) (lf 7969741122048971030554) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138821) (lf 3375405) (lf 8781532969282489057306) (lf 1138821)) (node (lf 6375596059) (lf 117656804900950) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 8412535051706494795828) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018337) (lf 1103496268653133856) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 81000834017446539126980612) (lf 3457383) (lf 7969849217236121141290) (lf 81000834017446539126980612)) (node (lf 127005875298467) (lf 7896026202248525037592) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980291) (lf 918834387998048310) (lf 13758980291) (lf 13758980291)) (node (lf 16175128805) (lf 8191327221019652587528) (lf 16175128805) (lf 16175128805))) (node (node (lf 10134659219) (lf 1026906486007955484) (lf 8781623070961850581072) (lf 10134659219)) (node (lf 11745452199) (lf 8486511165991677591580) (lf 11745452199) (lf 11745452199)) (node (lf 16174948497) (lf 8855464088253328293964) (lf 16174948497) (lf 16174948497)) (node (lf 16175194321) (lf 8191210129628363997196) (lf 16175194321) (lf 16175194321))) (node (node (lf 48929945346057) (lf 1116991672695062580) (lf 48929945346057) (lf 48929945346057)) (node (lf 450613) (lf 1117009263874179112) (lf 450613) (lf 450613)) (node (lf 53332287332377) (lf 9150666053121420951658) (lf 53332287332377) (lf 53332287332377)) (node (lf 3187075) (lf 6494019608349008805910) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 7010528447911373914144) (lf 1409359877)) (node (lf 123705863938193) (lf 1080989262411497483) (lf 123705863938193) (lf 123705863938193)) (node (lf 13758931077) (lf 9150503893848021368884) (lf 13758931077) (lf 13758931077)) (node (lf 8302034753247350751392) (lf 1103489672254357546) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 139275) (lf 3408249) (lf 8781505959779352690736) (lf 139275)) (node (lf 3288670217) (lf 8412679151501408124952) (lf 3288670217) (lf 3288670217)) (node (lf 114912724082829) (lf 8486529194683838267446) (lf 114912724082829) (lf 114912724082829)) (node (lf 58830516477995) (lf 8781316788803793485836) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 83417800140907063963435012) (lf 102258474024971) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131953275027628) (lf 1116978477951549468) (lf 131953275027628) (lf 131953275027628)) (node (lf 48933972254741) (lf 9150593983432754987092) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007219) (lf 8781650055176219508748) (lf 2007219) (lf 2007219))) (node (node (lf 88520954912905) (lf 1080963973643681803) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120508441) (lf 1080989262411497512) (lf 8120508441) (lf 8120508441)) (node (lf 14564368537) (lf 1103496267042521096) (lf 14564368537) (lf 14564368537)) (node (lf 3195149) (lf 8781505945485701529622) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221798021) (lf 3162443) (lf 8781532972581023940640) (lf 13221798021)) (node (lf 15235063971) (lf 1117024658043895920) (lf 15235063971) (lf 15235063971)) (node (lf 14430036163) (lf 8412724202890844700724) (lf 14430036163) (lf 14430036163)) (node (lf 15772442787) (lf 1103503968992739416) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695883) (lf 116557292929035) (lf 7969885257028256448574) (lf 1695883)) (node (lf 8633913990596238000266) (lf 1026906483658653724) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449731143) (lf 8634031091878768312378) (lf 7449731143) (lf 7449731143)) (node (lf 925773) (lf 7453178237092054122508) (lf 925773) (lf 925773))) (node (node (lf 117108525670533) (lf 136348502523944) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824099) (lf 1008905279020367912) (lf 12550824099) (lf 12550824099)) (node (lf 65427317907527) (lf 8634103164865969160278) (lf 65427317907527) (lf 65427317907527)) (node (lf 8121147447) (lf 7010528441314304147476) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550643867) (lf 102263037575179) (lf 12550643867) (lf 12550643867)) (node (lf 102816283967642) (lf 8855247897879028072492) (lf 102816283967642) (lf 102816283967642)) (node (lf 122060556353690) (lf 1103496267310956556) (lf 122060556353690) (lf 122060556353690)) (node (lf 3277079) (lf 8781650060673777647638) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9740061028098951421958) (lf 3359063) (lf 7969786164642314584102) (lf 9740061028098951421958)) (node (lf 125906229502117) (lf 1026904284635398168) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564335813) (lf 1053941277307781172) (lf 14564335813) (lf 14564335813)) (node (lf 15504007367) (lf 7674566185375712411656) (lf 15504007367) (lf 15504007367))) (node (node (lf 9731940489) (lf 1008889888475185176) (lf 8191327254005001420868) (lf 9731940489)) (node (lf 96768634421388) (lf 819740902544556060) (lf 96768634421388) (lf 96768634421388)) (node (lf 12396644407632502292496) (lf 9150611983537613340730) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 132507192090855) (lf 7010528436916257636364) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 118207768879251) (lf 819754097556504628) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691307031) (lf 1116992771199516712) (lf 3691307031) (lf 3691307031)) (node (lf 135804653068439) (lf 8855491120846208843872) (lf 135804653068439) (lf 135804653068439)) (node (lf 17249018073) (lf 7010456384819777716246) (lf 17249018073) (lf 17249018073))) (node (node (lf 86322065875085) (lf 1053958868151468043) (lf 86322065875085) (lf 86322065875085)) (node (lf 516145) (lf 9150539918246993887276) (lf 516145) (lf 516145)) (node (lf 69825498701911) (lf 1103500665894404116) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277089) (lf 7674611231267590848538) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 7674638252865355120666) (lf 155653)) (node (lf 720662262378037388) (lf 1117009265149542484) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1597507) (lf 1008900882987483180) (lf 1597507) (lf 1597507)) (node (lf 12913153249393488019486) (lf 1103475377260806166) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 106507) (lf 3162463) (lf 8191210143922015158310) (lf 106507)) (node (lf 1026915284114751620) (lf 83571339755544) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1777873) (lf 7896044233139708969014) (lf 1777873) (lf 1777873)) (node (lf 16577781959) (lf 8191102041038283653128) (lf 16577781959) (lf 16577781959))) (node (node (lf 11879456905) (lf 83571339624459) (lf 7969930297422576746566) (lf 11879456905)) (node (lf 7449485359) (lf 9150422815860589019164) (lf 7449485359) (lf 7449485359)) (node (lf 15101206735) (lf 9150639005135377612858) (lf 15101206735) (lf 15101206735)) (node (lf 1080995317913796814) (lf 8781415867995595816972) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 963870386017198214) (lf 963869285364187188) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 100617327796375) (lf 1116994970222805032) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 1117015861346893920) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17181868252) (lf 6493974572352735019030) (lf 17181868252) (lf 17181868252)))) (node (node (node (lf 1335431) (lf 3391797) (lf 8781541976481743814682) (lf 1335431)) (node (lf 2214846493) (lf 1053965465221333003) (lf 2214846493) (lf 2214846493)) (node (lf 55531042086981) (lf 819754096684089396) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457250336) (lf 1103478676735262756) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 95118293082253) (lf 3285391) (lf 7674737340853250474026) (lf 95118293082253)) (node (lf 1035927981531652230) (lf 837753102030815256) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15772246211) (lf 9150539923744552026166) (lf 15772246211) (lf 15772246211)) (node (lf 2040039) (lf 6051198665889813790732) (lf 2040039) (lf 2040039))) (node (node (lf 12013723795) (lf 1080949679992307723) (lf 12013723795) (lf 12013723795)) (node (lf 16040583343) (lf 8486529180390187106332) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 1053954471447314508) (lf 14430150867) (lf 14430150867)) (node (lf 17248952529) (lf 8191246158425383026700) (lf 17248952529) (lf 17248952529))) (node (node (lf 5972893717) (lf 837769595577647158) (lf 5972893717) (lf 5972893717)) (node (lf 450585) (lf 1080981565829988392) (lf 450585) (lf 450585)) (node (lf 14564384981) (lf 1103463281693196296) (lf 14564384981) (lf 14564384981)) (node (lf 3318163) (lf 7305703369191469744150) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 8191147090228696973344) (lf 2483200005)) (node (lf 123156108116112) (lf 1080990361923141643) (lf 123156108116112) (lf 123156108116112)) (node (lf 117111747289221) (lf 8486457135990288580660) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913040483) (lf 1103500668712976446) (lf 6913040483) (lf 6913040483))) (node (node (lf 385035) (lf 3219847) (lf 7969885249331675054128) (lf 385035)) (node (lf 96218878664867) (lf 8634103130781108699160) (lf 96218878664867) (lf 96218878664867)) (node (lf 990904631520952460) (lf 8855473083357955145782) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 129207851638955) (lf 7010438364923710062604) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 117108257235091) (lf 123151745089547) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466419) (lf 963864884028997672) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 8634112170965712289876) (lf 121510330671253) (lf 121510330671253)) (node (lf 1859763) (lf 7969669061156398088212) (lf 1859763) (lf 1859763))) (node (node (lf 7969714099905612644488) (lf 100064014286859) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1414164371814629418) (lf 1117019159478976552) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16711884953) (lf 1103464381473275916) (lf 16711884953) (lf 16711884953)) (node (lf 3244303) (lf 7453376400973216923670) (lf 3244303) (lf 3244303)))) (node (node (node (lf 319495) (lf 3178833) (lf 8781559994178788212768) (lf 319495)) (node (lf 15235113123) (lf 702645107438092312) (lf 15235113123) (lf 15235113123)) (node (lf 127008023044291) (lf 1008905281033994292) (lf 127008023044291) (lf 127008023044291)) (node (lf 1603336999258325028) (lf 7969624018563054534664) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1187857) (lf 136348502523915) (lf 8191291221909447508030) (lf 1187857)) (node (lf 24741897609229) (lf 7527082315773431414812) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 8855401027962940342330) (lf 16040730831) (lf 16040730831)) (node (lf 1957999) (lf 7010483400919983849484) (lf 1957999) (lf 1957999))) (node (node (lf 7822230218758660702340) (lf 819749693805658123) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557072917) (lf 1116991671687872552) (lf 3557072917) (lf 3557072917)) (node (lf 119311441748119) (lf 8855491115348650704982) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 8191246162823429537812) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888236557) (lf 1080976068271767563) (lf 18143888236557) (lf 18143888236557)) (node (lf 8523341879) (lf 8855256905078282829868) (lf 8523341879) (lf 8523341879)) (node (lf 1810645) (lf 1103466581033435156) (lf 1810645) (lf 1810645)) (node (lf 3244315) (lf 7674566195271317061658) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 286731) (lf 3326247) (lf 7453340374375221149722) (lf 286731)) (node (lf 990879889489035404) (lf 1026938371845161046) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5570617411) (lf 9150620983040286703660) (lf 5570617411) (lf 5570617411)) (node (lf 15101321431) (lf 1103472078994309146) (lf 15101321431) (lf 15101321431))) (node (node (lf 1155211) (lf 3375457) (lf 8191327237512327004198) (lf 1155211)) (node (lf 56628540153895) (lf 8855211858086892765208) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 8633913996089433210934) (lf 1663051) (lf 1663051)) (node (lf 131407143526567) (lf 8781442887394336833544) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14027202705) (lf 819740903148535836) (lf 8781623065464292442182) (lf 14027202705)) (node (lf 4228243495) (lf 8634031075386093895708) (lf 4228243495) (lf 4228243495)) (node (lf 16174948557) (lf 8855392030659290234956) (lf 16174948557) (lf 16174948557)) (node (lf 1080995317645164718) (lf 7969786150348663422988) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 13745439023113) (lf 1026919677798285323) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968320663) (lf 1080976068271767592) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 9150666049822886068324) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884563640382) (lf 7969714098252183502870) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1597579) (lf 3359035) (lf 8781587012478017601562) (lf 1597579)) (node (lf 53328528777233) (lf 1117015862219309152) (lf 53328528777233) (lf 53328528777233)) (node (lf 13758931139) (lf 8633913994989921583156) (lf 13758931139) (lf 13758931139)) (node (lf 141302345490649) (lf 1103492970386636836) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 112710479093893) (lf 3391859) (lf 8191291210914331230250) (lf 112710479093893)) (node (lf 22542605918217) (lf 9150503878454858579992) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436448843) (lf 9150548930943806783542) (lf 5436448843) (lf 5436448843)) (node (lf 2040049) (lf 7010429357724455305228) (lf 2040049) (lf 2040049))) (node (node (lf 7748434236364146507923) (lf 94560953106443) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583703085) (lf 1026906485403975708) (lf 7583703085) (lf 7583703085)) (node (lf 1761491) (lf 8634040113371674230868) (lf 1761491) (lf 1761491)) (node (lf 1153054011731607728) (lf 8191264172823892541452) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 5972893705) (lf 963870381587218443) (lf 5972893705) (lf 5972893705)) (node (lf 434201) (lf 1035951066443415592) (lf 434201) (lf 434201)) (node (lf 123709622509721) (lf 1103472077786349576) (lf 123709622509721) (lf 123709622509721)) (node (lf 3178761) (lf 8191147084731138834454) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3260741) (lf 7969849211738563002400) (lf 10000343173)) (node (lf 2885984291) (lf 1080992560946429963) (lf 2885984291) (lf 2885984291)) (node (lf 56630687883331) (lf 954862085505450036) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772459235) (lf 1103512763743715396) (lf 15772459235) (lf 15772459235))) (node (node (lf 647215) (lf 3408255) (lf 8191291214212866113584) (lf 647215)) (node (lf 129204227498147) (lf 9150666008041444212760) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465223) (lf 9150639002936354357302) (lf 5436465223) (lf 5436465223)) (node (lf 129207784521898) (lf 7674521151578461880332) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 86321931657349) (lf 126452897726504) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282405043) (lf 1080958476085461032) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 1053958869493825620) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007269) (lf 6272613642368306118676) (lf 2007269) (lf 2007269))) (node (node (lf 972865490711117960) (lf 963872580610506763) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105015911276715) (lf 128651317035048) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832787659) (lf 1103473177566429196) (lf 14832787659) (lf 14832787659)) (node (lf 3178773) (lf 7674755344256643710998) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1368199) (lf 3293521) (lf 8191327234213792120864) (lf 1368199)) (node (lf 55528894308389) (lf 774702701744554008) (lf 55528894308389) (lf 55528894308389)) (node (lf 13356277897) (lf 9150611980239078457396) (lf 13356277897) (lf 13356277897)) (node (lf 1099004218327990436) (lf 7969660047360073564168) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 5435957261) (lf 774702701744422923) (lf 8781650082664010203198) (lf 5435957261)) (node (lf 97318390292621) (lf 9150395794262824747036) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 8486511182484352008250) (lf 14966972615) (lf 14966972615)) (node (lf 69826438324327) (lf 7969714092754625363980) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 47832447000599) (lf 1008900880973791243) (lf 47832447000599) (lf 47832447000599)) (node (lf 134152566751380) (lf 954863182198259752) (lf 134152566751380) (lf 134152566751380)) (node (lf 135804250415303) (lf 1080981566769725526) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 8191291198819703324692) (lf 16577781975) (lf 16577781975))) (node (node (lf 1279039888305635348) (lf 963886877550231636) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 96114251522628260181950494) (lf 8412634126500250615852) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101305037) (lf 1103475377126588436) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 6494001596149522546714) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548899) (lf 3260715) (lf 8781505947684724785178) (lf 548899)) (node (lf 6375612447) (lf 1080981567373705302) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 1116987274044571692) (lf 15235326147) (lf 15235326147)) (node (lf 123160269340878) (lf 1103472079396962336) (lf 123160269340878) (lf 123160269340878))) (node (node (lf 1155085) (lf 3514795) (lf 7969786166841337839658) (lf 1155085)) (node (lf 88859811120685952419553286) (lf 8855247886883911794712) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12175328513094792527882) (lf 8486421108292781178934) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407143297191) (lf 8191246156226359771144) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812111379) (lf 963856091224653852) (lf 8781587038866296668234) (lf 1812111379)) (node (lf 11879702695) (lf 8855401011470265925660) (lf 11879702695) (lf 11879702695)) (node (lf 132505178579089) (lf 8855446073854818779212) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584210993) (lf 7453340366678639755276) (lf 7584210993) (lf 7584210993))) (node (node (lf 2214797335) (lf 1053941275965161483) (lf 2214797335) (lf 2214797335)) (node (lf 1107986125593821334) (lf 1026937269984591912) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287348761) (lf 9150666050922397696102) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248952545) (lf 7969741119849947774998) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 7010510433512864399392) (lf 7158066364012550996100)) (node (lf 87046200935750735069642768) (lf 1053967666190827620) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907840311491) (lf 8486421107193269551156) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709890896033) (lf 1103512761596231716) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 7526974222789667537028) (lf 3539315) (lf 7674701315354766327856) (lf 7526974222789667537028)) (node (lf 3288670245) (lf 8634031073187070640152) (lf 3288670245) (lf 3288670245)) (node (lf 44535388872717) (lf 8855446061760190873654) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960491) (lf 7674512144379207122956) (lf 7449960491) (lf 7449960491))) (node (node (lf 46732801155093) (lf 100064618266664) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030849709) (lf 1053928083168247836) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728659) (lf 8486511196778003169364) (lf 1728659) (lf 1728659)) (node (lf 2023669) (lf 8781587004781436207116) (lf 2023669) (lf 2023669))) (node (node (lf 88520954929289) (lf 1026920779927552054) (lf 88520954929289) (lf 88520954929289)) (node (lf 335897) (lf 123153758814248) (lf 335897) (lf 335897)) (node (lf 15101272277) (lf 1103489669972656136) (lf 15101272277) (lf 15101272277)) (node (lf 3293449) (lf 7674701301061115166742) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3260743) (lf 7674728328156437577760) (lf 13221601413)) (node (lf 11208532131) (lf 128651921178730) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504854511622) (lf 8634040095779488186420) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15504007363) (lf 1103500669920936016) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433745) (lf 85770966892555) (lf 7969876249829001691198) (lf 1433745)) (node (lf 6862972516324592599178) (lf 954848888546983964) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 1116992771602710582) (lf 6375989323) (lf 6375989323)) (node (lf 876621) (lf 6272586616372495335436) (lf 876621) (lf 876621))) (node (node (lf 117108257235077) (lf 131950455947304) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550856883) (lf 918833285130780712) (lf 12550856883) (lf 12550856883)) (node (lf 52232775720983) (lf 8855446079352376918102) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523817079) (lf 7969714097152671875092) (lf 8523817079) (lf 8523817079))) (node (node (lf 10404224882845061103626) (lf 1116994970222805003) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 104466155454634) (lf 6715425585324827770924) (lf 104466155454634) (lf 104466155454634)) (node (lf 14966939803) (lf 1103489670241091596) (lf 14966939803) (lf 14966939803)) (node (lf 3162391) (lf 8781587010278994346006) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9739988966106397196292) (lf 3424597) (lf 7969786163542802956324) (lf 9739988966106397196292)) (node (lf 125905692565667) (lf 954846689523728408) (lf 125905692565667) (lf 125905692565667)) (node (lf 1777863) (lf 9150620987438333214772) (lf 1777863) (lf 1777863)) (node (lf 61029808136231) (lf 8191029983444245594120) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288604689) (lf 918817896196046872) (lf 7969930296323065118788) (lf 3288604689)) (node (lf 96768634470564) (lf 8486322014807327686684) (lf 96768634470564) (lf 96768634470564)) (node (lf 1712209) (lf 1008908579568877626) (lf 1712209) (lf 1712209)) (node (lf 110621361578709332567638062) (lf 7010510422517748121612) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 84023517546408279848181766) (lf 1080958477897957420) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691405351) (lf 1035927976698888232) (lf 3691405351) (lf 3691405351)) (node (lf 118211661586583) (lf 9150612004428334268512) (lf 118211661586583) (lf 118211661586583)) (node (lf 206716307161176) (lf 8781650059574266019860) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 88521223397525) (lf 1026937272333533268) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819316910) (lf 8265096202707324796972) (lf 12819316910) (lf 12819316910)) (node (lf 14832738461) (lf 1103490770289606676) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 8191102050933888303130) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3506477) (lf 7453376403172240179226) (lf 1204357)) (node (lf 4228112407) (lf 117656200593419) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 8486322028001467220020) (lf 14161633475) (lf 14161633475)) (node (lf 53332689952801) (lf 1103500666699710496) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 81000834017453136398098442) (lf 3457387) (lf 8191210146121038413866) (lf 81000834017453136398098442)) (node (lf 127005875364007) (lf 8412535036313332006936) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206375243971) (lf 8265096208204882935862) (lf 129206375243971) (lf 129206375243971)) (node (lf 16711999717) (lf 8781623031379431981064) (lf 16711999717) (lf 16711999717))) (node (node (lf 10403094675) (lf 1026906483658555403) (lf 8781650092559614853200) (lf 10403094675)) (node (lf 12819226795) (lf 8634085118581622439964) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353681) (lf 9150611993433217990732) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194289) (lf 8781505939988143390732) (lf 16175194289) (lf 16175194289))) (node (node (lf 5972893719) (lf 1116991672963498036) (lf 5972893719) (lf 5972893719)) (node (lf 3691421737) (lf 116556688949288) (lf 3691421737) (lf 3691421737)) (node (lf 66526426865689) (lf 1080992561886003306) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195139) (lf 7674611229068567592982) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 7231916398394055458848) (lf 2483101701)) (node (lf 123705863905425) (lf 1117018060974129252) (lf 123705863905425) (lf 123705863905425)) (node (lf 15369674949) (lf 918833288486420532) (lf 15369674949) (lf 15369674949)) (node (lf 9445746397716005126304) (lf 1103496269324222506) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 253969) (lf 3424633) (lf 7969876242132420296752) (lf 253969)) (node (lf 1400875) (lf 9150548914451132366872) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 8634103147273783115830) (lf 112713566560397) (lf 112713566560397)) (node (lf 13355938164155175485482) (lf 5903633720499123699724) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 83418980732527781374738436) (lf 112159246352424) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1080961229026328720) (lf 810742494416699432) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1531272257522516036) (lf 1008922873220038740) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023651) (lf 5903633724897170210836) (lf 2023651) (lf 2023651))) (node (node (lf 119307817394325) (lf 1080963975456096310) (lf 119307817394325) (lf 119307817394325)) (node (lf 11511308763640348606488) (lf 1117018059967332392) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 136903762026649) (lf 1103500665089097736) (lf 136903762026649) (lf 136903762026649)) (node (lf 3244301) (lf 7305793441184017317910) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7231862348606289805445) (lf 3195211) (lf 7674737335355692335136) (lf 7231862348606289805445)) (node (lf 11476983971) (lf 131950456062064) (lf 11476983971) (lf 11476983971)) (node (lf 15503777987) (lf 8486511179185817124916) (lf 15503777987) (lf 15503777987)) (node (lf 8634112179769926238370) (lf 1103512765085892696) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1433735) (lf 117656804573195) (lf 8781541996272953114686) (lf 1433735)) (node (lf 8633913991695749628042) (lf 1116978477548240924) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449862223) (lf 8855392020763685584954) (lf 7449862223) (lf 7449862223)) (node (lf 925741) (lf 7674539165976971395084) (lf 925741) (lf 925741))) (node (node (lf 117110136348821) (lf 136347495235595) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550824083) (lf 1026919677798285352) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 8855464093750886432854) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800679) (lf 7010555462912068419604) (lf 8523800679) (lf 8523800679))) (node (node (lf 12550627475) (lf 963882476215304203) (lf 12550627475) (lf 12550627475)) (node (lf 855786745484361882) (lf 9150395803058917769260) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122060556288154) (lf 1103500665357533196) (lf 122060556288154) (lf 122060556288154)) (node (lf 3293463) (lf 6272613645666841002010) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10268778629) (lf 3408215) (lf 8191147093527231856678) (lf 10268778629)) (node (lf 125905692565637) (lf 1035911484024356888) (lf 125905692565637) (lf 125905692565637)) (node (lf 1712325) (lf 9150666023434607001652) (lf 1712325) (lf 1712325)) (node (lf 15504007335) (lf 7969714090555602108424) (lf 15504007335) (lf 15504007335))) (node (node (lf 10805715085) (lf 1026904287253135384) (lf 8781623064364780814404) (lf 10805715085)) (node (lf 1433647) (lf 8264979100320919928860) (lf 1433647) (lf 1433647)) (node (lf 12396716465226540220432) (lf 1026922978078392378) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507192090831) (lf 7231889365801174908940) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 118209782161559) (lf 837768490630152203) (lf 118209782161559) (lf 118209782161559)) (node (lf 7986405415) (lf 100064014286888) (lf 7986405415) (lf 7986405415)) (node (lf 135804116066455) (lf 9150639026026098540640) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315284696) (lf 7674539171474529533974) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 121506572230797) (lf 1053958870366240852) (lf 121506572230797) (lf 121506572230797)) (node (lf 516129) (lf 954857687458938924) (lf 516129) (lf 516129)) (node (lf 53332690001951) (lf 1103503964429336596) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195173) (lf 7969759136447480545306) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 286725) (lf 3227943) (lf 7969786158045244817434) (lf 286725)) (node (lf 990879889489084564) (lf 116557293273172) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4765294659) (lf 8634103141776224976940) (lf 4765294659) (lf 4765294659)) (node (lf 12913288357932668928030) (lf 1103496267982045206) (lf 12913288357932668928030) (lf 12913288357932668928030))) (node (node (lf 221195) (lf 3277151) (lf 8781505954281794551846) (lf 221195)) (node (lf 1026919682161262724) (lf 7822194189957278826520) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1712265) (lf 8264979114614571089974) (lf 1712265) (lf 1712265)) (node (lf 16577781927) (lf 7305703361494888349704) (lf 16577781927) (lf 16577781927))) (node (node (lf 14026940553) (lf 85764591550475) (lf 8191291226307494019142) (lf 14026940553)) (node (lf 3154468903) (lf 837755301054070812) (lf 3154468903) (lf 3154468903)) (node (lf 16174948559) (lf 9150666026733141884986) (lf 16174948559) (lf 16174948559)) (node (lf 1080995317913796782) (lf 7305703363693911605260) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 963870385950048390) (lf 1008905281637974068) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015642742935) (lf 102263037575208) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 8855491123045232099428) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975227967) (lf 7010483406417541988374) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1597575) (lf 3424565) (lf 7674755346455666966554) (lf 1597575)) (node (lf 6509830175) (lf 1080987064931844192) (lf 6509830175) (lf 6509830175)) (node (lf 11953940561512599404548) (lf 7822257255745224917044) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1585320401054597152) (lf 1103486373316771876) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 112710479126669) (lf 3309935) (lf 7969885246033140170794) (lf 112710479126669)) (node (lf 8486322024707295297670) (lf 7822338305145354944536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634004080183119200394) (lf 954863185017077814) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712081637) (lf 6124985642184786214924) (lf 16712081637) (lf 16712081637))) (node (node (lf 14161207443) (lf 1116978478555529244) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959783715651750) (lf 8634103132980131954716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1745107) (lf 9150666036628746534988) (lf 1745107) (lf 1745107)) (node (lf 17248952497) (lf 8781541968785162420236) (lf 17248952497) (lf 17248952497))) (node (node (lf 2214797321) (lf 918834384642424843) (lf 2214797321) (lf 2214797321)) (node (lf 991287) (lf 1117010363385823272) (lf 991287) (lf 991287)) (node (lf 119311441764505) (lf 1103464381204840456) (lf 119311441764505) (lf 119311441764505)) (node (lf 3350935) (lf 7453277321781414592534) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 8781442900588476366880) (lf 4630683653)) (node (lf 123156108083344) (lf 1117019160485757030) (lf 123156108083344) (lf 123156108083344)) (node (lf 125907840311429) (lf 8634031088580233429044) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181475939) (lf 1103492972534120516) (lf 7181475939) (lf 7181475939))) (node (node (lf 385031) (lf 3416479) (lf 8191246178216592326704) (lf 385031)) (node (lf 102816082665643) (lf 8855464059666025971736) (lf 102816082665643) (lf 102816082665643)) (node (lf 990906280989720716) (lf 9150620988537844842550) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 130857656139978) (lf 7231799293808627335180) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 99516339626131) (lf 125353386082344) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959857203) (lf 1008900880973791272) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834406084) (lf 8855473099850629562452) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1728691) (lf 8191029990041315360788) (lf 1728691) (lf 1728691))) (node (node (lf 972865490711134356) (lf 100064887291958) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1414164371814629402) (lf 126452293746728) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9150593986187843240088) (lf 1103466580496564236) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3260687) (lf 7674737329858134196246) (lf 3260687) (lf 3260687)))) (node (node (node (lf 581639) (lf 3211601) (lf 7969930276531855818784) (lf 581639)) (node (lf 8338730055520019054755) (lf 8412417942723020161048) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 8486529193584326639668) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369789605) (lf 5534689829625983565832) (lf 15369789605) (lf 15369789605))) (node (node (lf 1140957193) (lf 702645113813434392) (lf 8781587032269226901566) (lf 1140957193)) (node (lf 26941055082509) (lf 8412526031313100505116) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 9150548933142830039098) (lf 13893198023) (lf 13893198023)) (node (lf 62129856929895) (lf 7231844329804901122060) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7822230220957683957892) (lf 837764092583575563) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1387137825643986964) (lf 98964502642728) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610110881991) (lf 9150639020528540401750) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130791) (lf 8781541973183208931348) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944730714125) (lf 1117004866834595916) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341871) (lf 9150404810258172526636) (lf 8523341871) (lf 8523341871)) (node (lf 1810637) (lf 1103469879568367636) (lf 1810637) (lf 1810637)) (node (lf 3277083) (lf 7969714100451206758426) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548875) (lf 3162411) (lf 7674701303260138422298) (lf 548875)) (node (lf 2214846491) (lf 1035945571099918422) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 8855491092258906521644) (lf 13356277955) (lf 13356277955)) (node (lf 15101321423) (lf 1103475377529241626) (lf 15101321423) (lf 15101321423))) (node (node (lf 1269899) (lf 3408225) (lf 8781623047872106397734) (lf 1269899)) (node (lf 88858040197222780681601030) (lf 9150359763266782461976) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12175202411205714526218) (lf 8855274924974350483510) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 127008828350631) (lf 7231979435594699227144) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7674638256168252833928) (lf 819740897712504843) (lf 8781650087062056714310) (lf 7674638256168252833928)) (node (lf 7449468967) (lf 9150539909450900865052) (lf 7449468967) (lf 7449468967)) (node (lf 14027432081) (lf 9150539935839179931724) (lf 14027432081) (lf 14027432081)) (node (lf 1076488969238724782) (lf 8191147079233580695564) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1677910037) (lf 1026919680415924276) (lf 1677910037) (lf 1677910037)) (node (lf 855784546461073558) (lf 1117004865827602472) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526426882133) (lf 1080989263351119972) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884563509310) (lf 8191075027137100775446) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1335443) (lf 3391803) (lf 8191327230915257237530) (lf 1335443)) (node (lf 6509830173) (lf 123154363039840) (lf 6509830173) (lf 6509830173)) (node (lf 14295802051) (lf 9150422829054728552500) (lf 14295802051) (lf 14295802051)) (node (lf 123710025179297) (lf 1103496268921569316) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 112711552835717) (lf 3424627) (lf 8781623050071129653290) (lf 112711552835717)) (node (lf 3288670247) (lf 7896161310237346398232) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921869) (lf 963870384271835190) (lf 44535388921869) (lf 44535388921869)) (node (lf 136355549855972) (lf 7231790286609372577804) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1220629) (lf 98965106622504) (lf 1220629) (lf 1220629)) (node (lf 7583703081) (lf 8855473069064303984668) (lf 7583703081) (lf 7583703081)) (node (lf 14430134467) (lf 8855401042256591503444) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 8781559983183671934988) (lf 811091) (lf 811091))) (node (node (lf 88520954929301) (lf 1008906381149601846) (lf 88520954929301) (lf 88520954929301)) (node (lf 991285) (lf 1053965465221333032) (lf 991285) (lf 991285)) (node (lf 16711885015) (lf 1103473177297993736) (lf 16711885015) (lf 16711885015)) (node (lf 3211529) (lf 8781442895090918227990) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3162439) (lf 8191210140623480274976) (lf 11074084997)) (node (lf 3422855203) (lf 1080992562758418538) (lf 3422855203) (lf 3422855203)) (node (lf 12027664488512300269574) (lf 8265105214304626065460) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15369789635) (lf 1103500669249847366) (lf 15369789635) (lf 15369789635))) (node (node (lf 81605370723245044590002182) (lf 3441023) (lf 8781587024572645507120) (lf 81605370723245044590002182)) (node (lf 129205167038635) (lf 774704900767809564) (lf 129205167038635) (lf 129205167038635)) (node (lf 6376005711) (lf 1053942376819408950) (lf 6376005711) (lf 6376005711)) (node (lf 1071985919098699946) (lf 8781325796003048243212) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 99516339658901) (lf 126450682626059) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550840499) (lf 1116987273641295912) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834291348) (lf 9150666041026793046100) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007253) (lf 7010483405318030360596) (lf 2007253) (lf 2007253))) (node (node (lf 1269787) (lf 1026922976333217803) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 1117024657037197352) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832722075) (lf 1103475376589717516) (lf 14832722075) (lf 14832722075)) (node (lf 3195157) (lf 7969903249436533407766) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1630343) (lf 3342673) (lf 8781623044573571514400) (lf 1630343)) (node (lf 88253503491431971867082756) (lf 810731499300388888) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564335815) (lf 1026919679543509044) (lf 14564335815) (lf 14564335815)) (node (lf 1892455) (lf 5903633718300100444168) (lf 1892455) (lf 1892455))) (node (node (lf 2214731785) (lf 810731504870522904) (lf 7674737355146901635140) (lf 2214731785)) (node (lf 95119232770189) (lf 6863008536317934354460) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 8634085135074296856634) (lf 16040714439) (lf 16040714439)) (node (lf 61030076833839) (lf 8781370831999322030092) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 84022336846697872777953286) (lf 1026915279751708683) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098977826827436180) (lf 963870381587218472) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441649815) (lf 1117010363788755030) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 8781587009179482718228) (lf 16577781943) (lf 16577781943))) (node (node (lf 1279039888305635340) (lf 1008922871206674439) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015911309487) (lf 8633995055385167888428) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101304989) (lf 1103478675661520916) (lf 15101304989) (lf 15101304989)) (node (lf 3391773) (lf 7010510430214329516058) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309867) (lf 7305793443383040573466) (lf 77978150488493595035746308)) (node (lf 2080595991) (lf 1080981565829988363) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 7822239241346715402292) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 1103475377931894816) (lf 1843297) (lf 1843297))) (node (node (lf 80999653353768227677749252) (lf 3539297) (lf 7453340383171314171946) (lf 80999653353768227677749252)) (node (lf 88859811120685952352403462) (lf 9150395792063801491480) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893214411) (lf 8855355989767643299894) (lf 13893214411) (lf 13893214411)) (node (lf 135805189808295) (lf 7969930263337716285448) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812127763) (lf 1008892084880637959) (lf 8781623067663315697738) (lf 1812127763)) (node (lf 12819243183) (lf 9150548916650155622428) (lf 12819243183) (lf 12819243183)) (node (lf 16175079633) (lf 9150593979034708475980) (lf 16175079633) (lf 16175079633)) (node (lf 62129856716849) (lf 7674701295563557027852) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 48930482233367) (lf 1080962875676033076) (lf 48930482233367) (lf 48930482233367)) (node (lf 1107989974220062870) (lf 1053958868151468072) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526426882073) (lf 1080990362862747750) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303889133792) (lf 8191102048734865047574) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 1089541) (lf 3522875) (lf 7969741125347505913888) (lf 1089541)) (node (lf 88521223381137) (lf 1053967664244621323) (lf 88521223381137) (lf 88521223381137)) (node (lf 14295867589) (lf 8633995059783214399540) (lf 14295867589) (lf 14295867589)) (node (lf 141302345375905) (lf 1103496269055787046) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 7527046280383705464964) (lf 3252619) (lf 7969849220534656024624) (lf 7527046280383705464964)) (node (lf 26940786647049) (lf 9150539907251877609496) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436448781) (lf 9150593966940080570422) (lf 5436448781) (lf 5436448781)) (node (lf 7181262891) (lf 7969660049559096819724) (lf 7181262891) (lf 7181262891))) (node (node (lf 46732801187861) (lf 100059182333963) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030833297) (lf 9150666010240467468316) (lf 132503030833297) (lf 132503030833297)) (node (lf 1744981) (lf 8634085149367948017748) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 8191327223218675843084) (lf 2007267) (lf 2007267))) (node (node (lf 119307817394327) (lf 1035927978913873974) (lf 119307817394327) (lf 119307817394327)) (node (lf 991273) (lf 1035953265466703912) (lf 991273) (lf 991273)) (node (lf 123709622493337) (lf 1103490769484300296) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326217) (lf 7969849206241004863510) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 7969876233336327274528) (lf 11074183301)) (node (lf 11476967587) (lf 128651317035019) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 8855401024664405458996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007331) (lf 1103503968455868496) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695889) (lf 9060024331) (lf 8781532989073698357310) (lf 1695889)) (node (lf 8633859947400709554314) (lf 963856087935942684) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 8265096210403906191418) (lf 7449731147) (lf 7449731147)) (node (lf 876589) (lf 7010456379322219577356) (lf 876589) (lf 876589))) (node (node (lf 117110136316053) (lf 131948911853579) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388643) (lf 954862082686615592) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 9150593984532266614870) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 8191075026037589147668) (lf 8121147495) (lf 8121147495))) (node (node (lf 102814874558611) (lf 1116994971498381370) (lf 102814874558611) (lf 102814874558611)) (node (lf 104466155454618) (lf 8412526040109193527340) (lf 104466155454618) (lf 104466155454618)) (node (lf 14161633435) (lf 1103490769752735756) (lf 14161633435) (lf 14161633435)) (node (lf 3211543) (lf 8191327228716233981974) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9740061023700435124228) (lf 3490133) (lf 7969849213937586257956) (lf 9740061023700435124228)) (node (lf 125906229436579) (lf 963853888912687128) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564253833) (lf 8855491096656953032756) (lf 14564253833) (lf 14564253833)) (node (lf 13208400242012121219110) (lf 7969687068957837836296) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 5436088337) (lf 954846692946640920) (lf 8191291225207982391364) (lf 5436088337)) (node (lf 96768634470540) (lf 8855256896282189807644) (lf 96768634470540) (lf 96768634470540)) (node (lf 62128917192781) (lf 8634103149472806371386) (lf 62128917192781) (lf 62128917192781)) (node (lf 110621361578709332299202606) (lf 7453232280287582666764) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 84023517546408279781031942) (lf 94566456066059) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228309031) (lf 1053942375476805672) (lf 4228309031) (lf 4228309031)) (node (lf 135804653068487) (lf 8855473106447699329120) (lf 135804653068487) (lf 135804653068487)) (node (lf 17249018103) (lf 5903651740395191353366) (lf 17249018103) (lf 17249018103))) (node (node (lf 88521223397517) (lf 1026937269984591883) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819284142) (lf 8412670155297269645356) (lf 12819284142) (lf 12819284142)) (node (lf 1826911) (lf 1103492969312894996) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 7010528444612839030810) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 7674737332057157451802) (lf 1335429)) (node (lf 6375596055) (lf 1026943869403299936) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 8633895980591412068404) (lf 15235375299) (lf 15235375299)) (node (lf 53332287299617) (lf 1103503965234642976) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 81000834017453136196747268) (lf 3539307) (lf 8781505956480817807402) (lf 81000834017453136196747268)) (node (lf 819750800901554310) (lf 8855256894083166552088) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15772262603) (lf 8412670160794827784246) (lf 15772262603) (lf 15772262603)) (node (lf 1892581) (lf 5534689831825006821388) (lf 1892581) (lf 1892581))) (node (node (lf 12013707411) (lf 1053928083772227612) (lf 8781650096957661364312) (lf 12013707411)) (node (lf 16040452267) (lf 8855446047466539712540) (lf 16040452267) (lf 16040452267)) (node (lf 8855446076609906966672) (lf 9150621000632472748108) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 141303419363537) (lf 7453367388276404027404) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 2214797333) (lf 98965107228724) (lf 2214797333) (lf 2214797333)) (node (lf 3691421721) (lf 1008923970718318632) (lf 3691421721) (lf 3691421721)) (node (lf 66526963769369) (lf 1117021358905032810) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227907) (lf 8781415873493153955862) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 7305703374689027883040) (lf 4630585349)) (node (lf 88521156264080) (lf 1117018061242564708) (lf 88521156264080) (lf 88521156264080)) (node (lf 14295801989) (lf 7896161325630509187124) (lf 14295801989) (lf 14295801989)) (node (lf 9445746397715736690848) (lf 1103500667370799146) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 385041) (lf 3449251) (lf 8191237171017337569328) (lf 385041)) (node (lf 90067113590792198824411146) (lf 8412724187497681911832) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990906280989769924) (lf 8855464076158700388406) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 131407411962059) (lf 6124994649384040972300) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 83418980840614172431630340) (lf 116557292929064) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1080961229026328720) (lf 819749693805658152) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1531272257522515988) (lf 8634103163766457532500) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023635) (lf 6493929535256949604372) (lf 2023635) (lf 2023635))) (node (node (lf 119307280490633) (lf 1116992772206690358) (lf 119307280490633) (lf 119307280490633)) (node (lf 1531963) (lf 125352782102568) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 1103503963624030216) (lf 16711950553) (lf 16711950553)) (node (lf 3326221) (lf 7453367393773962166294) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3244363) (lf 7969885240535582031904) (lf 1105927)) (node (lf 12013854883) (lf 131949851967499) (lf 12013854883) (lf 12013854883)) (node (lf 14430101703) (lf 8634085131775761973300) (lf 14430101703) (lf 14430101703)) (node (lf 1876069) (lf 5460866824533992112136) (lf 1876069) (lf 1876069))) (node (node (lf 1695879) (lf 123154362793995) (lf 7969903271426765963326) (lf 1695879)) (node (lf 1417261) (lf 85770363011100) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 9150539925943575281722) (lf 14027448523) (lf 14027448523)) (node (lf 827469) (lf 8191048000041778364428) (lf 827469) (lf 827469))) (node (node (lf 117110136283269) (lf 136348770959400) (lf 117110136283269) (lf 117110136283269)) (node (lf 6863008549520194945170) (lf 1035926877187244072) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038939215151174) (lf 9150611998930776129622) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800663) (lf 7969786154746709934100) (lf 8523800663) (lf 8523800663))) (node (node (lf 837755303000948874) (lf 1008918473160097803) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1564735) (lf 7527091331768779194412) (lf 1564735) (lf 1564735)) (node (lf 120960373571738) (lf 1103503963892465676) (lf 120960373571738) (lf 120960373571738)) (node (lf 3326231) (lf 6493974574551758274586) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10268844169) (lf 3424599) (lf 8781442903887011250214) (lf 10268844169)) (node (lf 125906229436549) (lf 1053925882802274328) (lf 125906229436549) (lf 125906229436549)) (node (lf 1777861) (lf 1080962875072053300) (lf 1777861) (lf 1777861)) (node (lf 16577847527) (lf 7969732104954111623176) (lf 16577847527) (lf 16577847527))) (node (node (lf 11879456909) (lf 1080947480969019403) (lf 7674755370644922777670) (lf 11879456909)) (node (lf 3288719403) (lf 8412553052910864777244) (lf 3288719403) (lf 3288719403)) (node (lf 12396716473473078771728) (lf 8855473085556978401338) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507192090799) (lf 7305676342096147333132) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782145171) (lf 918833285130780679) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307581975) (lf 1008908577555300392) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 1053965466563592288) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105589) (lf 8191048005539336503318) (lf 2105589) (lf 2105589))) (node (node (lf 88521223348365) (lf 1080980467862077524) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228259873) (lf 8412679162496524402732) (lf 4228259873) (lf 4228259873)) (node (lf 69825498701855) (lf 1103512760522489876) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260709) (lf 8191120065332397817882) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 548869) (lf 3260711) (lf 8191147086930162090010) (lf 548869)) (node (lf 990879889489084556) (lf 1008923973335646294) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5033730115) (lf 8855464070661142249516) (lf 5033730115) (lf 5033730115)) (node (lf 105785658228184424395685918) (lf 1103500666028621846) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 352267) (lf 3318163) (lf 8191246172719034187814) (lf 352267)) (node (lf 1026919682631049348) (lf 8264916047727113371672) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1777801) (lf 8412553067204515938358) (lf 1777801) (lf 1777801)) (node (lf 15503777959) (lf 7969786148149640167432) (lf 15503777959) (lf 15503777959))) (node (node (lf 11879587985) (lf 810733703893778460) (lf 8781587036667273412678) (lf 11879587985)) (node (lf 4228243499) (lf 9150503880653881835548) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353743) (lf 1116994970625966138) (lf 132506252353743) (lf 132506252353743)) (node (lf 8855513644349823500462) (lf 7453277316283856453644) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1253401) (lf 1008905279020367883) (lf 1253401) (lf 1253401)) (node (lf 135802505322663) (lf 1026932871938015272) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 9150639028225121796196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826438225983) (lf 7305631311597431685142) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1204363) (lf 3178809) (lf 7969930273233320935450) (lf 1204363)) (node (lf 2214830105) (lf 1080987063388209163) (lf 2214830105) (lf 2214830105)) (node (lf 11953940565910645915652) (lf 8264979113515059462196) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 123710025212113) (lf 1103489671851704356) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 112711552868493) (lf 3342703) (lf 8781541985277836836906) (lf 112711552868493)) (node (lf 26940786663461) (lf 8265060162915189489688) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 8412679167994082541622) (lf 1679437) (lf 1679437)) (node (lf 1974501) (lf 6272559594774731063308) (lf 1974501) (lf 1974501))) (node (node (lf 12013756563) (lf 1116978477548142603) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 8855464061865049227292) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 1117004866230616140) (lf 14295916739) (lf 14295916739)) (node (lf 16174948529) (lf 7674755338759085572108) (lf 16174948529) (lf 16174948529))) (node (node (lf 48930482233353) (lf 954863185621057590) (lf 48930482233353) (lf 48930482233353)) (node (lf 3691323417) (lf 117656200593448) (lf 3691323417) (lf 3691323417)) (node (lf 15101272279) (lf 1103466580228128776) (lf 15101272279) (lf 15101272279)) (node (lf 3449251) (lf 7674638250666331865110) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 7453340377673756033056) (lf 4630814725)) (node (lf 1335331) (lf 1117019159478976523) (lf 1335331) (lf 1335331)) (node (lf 8412670172895966150788) (lf 8855392017465150701620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181492323) (lf 1103496271069052996) (lf 7181492323) (lf 7181492323))) (node (node (lf 385055) (lf 3359103) (lf 8781541988576371720240) (lf 385055)) (node (lf 129204361732267) (lf 9150611964845915668504) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695823) (lf 1035927978309894198) (lf 1695823) (lf 1695823)) (node (lf 130857656139946) (lf 7305586270103599759372) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 117108525670547) (lf 125351036780555) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187619) (lf 1026915279751708712) (lf 3557187619) (lf 3557187619)) (node (lf 9003002018649834406036) (lf 8855491114249139077204) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1108019663920054450) (lf 8781325800401094754324) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 972861642219094152) (lf 918836583665713163) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1414164371814563866) (lf 1080992560946429992) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14967087307) (lf 1103469879031496716) (lf 14967087307) (lf 14967087307)) (node (lf 3293455) (lf 7969885235038023893014) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122439) (lf 3244369) (lf 8191291205416773091360) (lf 1122439)) (node (lf 1351717) (lf 8633778871607937433624) (lf 1351717) (lf 1351717)) (node (lf 14564253893) (lf 8634103146174271488052) (lf 14564253893) (lf 14564253893)) (node (lf 125909316706469) (lf 5903624711100845686792) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 2214731789) (lf 83571943735320) (lf 8191327250706466537534) (lf 2214731789)) (node (lf 11068262641749675245580) (lf 8633886960198017777692) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972619) (lf 963872583295090746) (lf 14966972619) (lf 14966972619)) (node (lf 69826572574827) (lf 7453205258689818394636) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1237015) (lf 918828887084204043) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 837769590141796392) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653084887) (lf 1053959969005453398) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130775) (lf 7674755343157132083220) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143888187405) (lf 1117004867103031372) (lf 18143888187405) (lf 18143888187405)) (node (lf 8523341855) (lf 819749698637578284) (lf 8523341855) (lf 8523341855)) (node (lf 1810589) (lf 1103472078591655956) (lf 1810589) (lf 1810589)) (node (lf 3293467) (lf 8191075029336124031002) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 286739) (lf 3195179) (lf 7969849208440028119066) (lf 286739)) (node (lf 2214846487) (lf 1053959969609433174) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 9150638997438796218412) (lf 13624713411) (lf 13624713411)) (node (lf 123710025162959) (lf 1103496268250480666) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1400971) (lf 3440993) (lf 8781650069469870669862) (lf 1400971)) (node (lf 88859811084653856798556166) (lf 8412526029114077249560) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 9150422830154240180278) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805726941383) (lf 7969849198544423469064) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1204243) (lf 954848891969896476) (lf 7969930299621600002122) (lf 1204243)) (node (lf 7449600047) (lf 8265105201110486532124) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353741) (lf 8855401037858544992332) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 8781442889593360089100) (lf 1974385) (lf 1974385))) (node (node (lf 48929945346069) (lf 1035926879402246196) (lf 48929945346069) (lf 48929945346069)) (node (lf 1107989974220161190) (lf 963886874261880872) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 48934106603545) (lf 1117018060370149476) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249018097) (lf 8781370837496880168982) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1597587) (lf 3440955) (lf 8781623041275036631066) (lf 1597587)) (node (lf 6509830169) (lf 123153758814219) (lf 6509830169) (lf 6509830169)) (node (lf 15369543875) (lf 8265060178308352278580) (lf 15369543875) (lf 15369543875)) (node (lf 141302345490641) (lf 1103500666968145956) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 112711552966797) (lf 3473779) (lf 7305766433879904206896) (lf 112711552966797)) (node (lf 26940786663433) (lf 8265096191712208519192) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 8412724203990356328502) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 7305577262904345001996) (lf 1925227) (lf 1925227))) (node (node (lf 29139004497941) (lf 98959536488459) (lf 29139004497941) (lf 29139004497941)) (node (lf 7583703057) (lf 8855491083462813499420) (lf 7583703057) (lf 7583703057)) (node (lf 14430134419) (lf 9150548947436481200212) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 7969930265536739541004) (lf 679987) (lf 679987))) (node (node (lf 84122774184073) (lf 1008906378532012043) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557105689) (lf 1080987063388209192) (lf 3557105689) (lf 3557105689)) (node (lf 14564384921) (lf 1103475376321282056) (lf 14564384921) (lf 14564384921)) (node (lf 3227913) (lf 7231979443291280621590) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 8781505950983259668512) (lf 10000375941)) (node (lf 6644080675) (lf 1117021359509012586) (lf 6644080675) (lf 6644080675)) (node (lf 12027736546106338197510) (lf 8412679166894570913844) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789603) (lf 1103496271471706186) (lf 15369789603) (lf 15369789603))) (node (node (lf 1187979) (lf 3506559) (lf 8191327243009885143088) (lf 1187979)) (node (lf 129204361715875) (lf 810733698323644444) (lf 129204361715875) (lf 129204361715875)) (node (lf 7449747535) (lf 9150666024534118629430) (lf 7449747535) (lf 7449747535)) (node (lf 925803) (lf 5903651734897633214476) (lf 925803) (lf 925803))) (node (node (lf 117108525703317) (lf 126453166161960) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148170915) (lf 94566456066088) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 1080980467258097748) (lf 1761367) (lf 1761367)) (node (lf 2007221) (lf 7231844334202947633172) (lf 2007221) (lf 2007221))) (node (node (lf 85231410240267290920763402) (lf 1053944574500093963) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911211163) (lf 131949851967528) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967005387) (lf 1103478675124649996) (lf 14967005387) (lf 14967005387)) (node (lf 3227925) (lf 7969930271034297679894) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122313) (lf 3375445) (lf 8781650066171335786528) (lf 1122313)) (node (lf 88255274378863047984037892) (lf 819738698689347608) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1712327) (lf 8634112153373526245428) (lf 1712327) (lf 1712327)) (node (lf 61029808365607) (lf 7010438362724686807048) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 3288473609) (lf 819738704125280280) (lf 8781541999571487998020) (lf 3288473609)) (node (lf 97318390243469) (lf 8264961085922410414108) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 8855446063959214129210) (lf 16040845519) (lf 16040845519)) (node (lf 69826438324303) (lf 7969732107153134878732) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 84023517438318590189256710) (lf 1053936880133685292) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134152566636692) (lf 1008906378532012072) (lf 134152566636692) (lf 134152566636692)) (node (lf 122609976631495) (lf 8634103170363527299168) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577650871) (lf 8191327227616722354196) (lf 16577650871) (lf 16577650871))) (node (node (lf 1279038238836817932) (lf 1008922873824018516) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015844192430) (lf 8855355984270085161004) (lf 105015844192430) (lf 105015844192430)) (node (lf 14832804045) (lf 1103486372243030036) (lf 14832804045) (lf 14832804045)) (node (lf 3440925) (lf 7674593216869081333786) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3326251) (lf 7674728324857902694426) (lf 1106053)) (node (lf 4228112411) (lf 1117010364392734806) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 8264961099116549947444) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018385) (lf 1103489671583268896) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 81000833945388945089052676) (lf 3391845) (lf 7674701312056231444522) (lf 81000833945388945089052676)) (node (lf 100617059360931) (lf 6863008534118911098904) (lf 100617059360931) (lf 100617059360931)) (node (lf 129206509478091) (lf 9150503894947532996662) (lf 129206509478091) (lf 129206509478091)) (node (lf 9076870067985174806694) (lf 8191291192222633558024) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5570224147) (lf 1008892087498440732) (lf 8191327260602071187536) (lf 5570224147)) (node (lf 16040468655) (lf 8412724189696705167388) (lf 16040468655) (lf 16040468655)) (node (lf 15101206673) (lf 8634103159368411021388) (lf 15101206673) (lf 15101206673)) (node (lf 17248952559) (lf 7969849200743446724620) (lf 17248952559) (lf 17248952559))) (node (node (lf 1677910025) (lf 1080962874132037643) (lf 1677910025) (lf 1677910025)) (node (lf 9076653868811560468630) (lf 1080980466318344232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 1117019159881777254) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162371) (lf 8781397859094644441110) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3277119) (lf 8191102054232423186464) (lf 872488965)) (node (lf 123705863938201) (lf 1080989263955099748) (lf 123705863938201) (lf 123705863938201)) (node (lf 15369609413) (lf 8855355988668131672116) (lf 15369609413) (lf 15369609413)) (node (lf 9445746397716005191888) (lf 1103500667102363686) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 7527046286980775231620) (lf 3375481) (lf 8191210149419573297200) (lf 7527046286980775231620)) (node (lf 2751766537) (lf 8265105198911463276568) (lf 2751766537) (lf 2751766537)) (node (lf 114912724082885) (lf 1008906380545622070) (lf 114912724082885) (lf 114912724082885)) (node (lf 61030076604459) (lf 8191020978444014092300) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 46732801122309) (lf 100064886702120) (lf 46732801122309) (lf 46732801122309)) (node (lf 97318457409680) (lf 1080949680932519964) (lf 97318457409680) (lf 97318457409680)) (node (lf 46734814781461) (lf 8855446078252865290324) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007251) (lf 8781623033578455236620) (lf 2007251) (lf 2007251))) (node (node (lf 119307280507017) (lf 1080963975187660854) (lf 119307280507017) (lf 119307280507017)) (node (lf 991257) (lf 1053967664244621352) (lf 991257) (lf 991257)) (node (lf 16711885013) (lf 1103492968507588616) (lf 16711885013) (lf 16711885013)) (node (lf 3178765) (lf 8191210135125922136086) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 8191237162221244547104) (lf 13221666949)) (node (lf 12013838499) (lf 128652189614186) (lf 12013838499) (lf 12013838499)) (node (lf 13893165251) (lf 9150548929844295155764) (lf 13893165251) (lf 13893165251)) (node (lf 15772442819) (lf 1103512764549021776) (lf 15772442819) (lf 15772442819))) (node (node (lf 1433739) (lf 98965106622475) (lf 7674737351848366751806) (lf 1433739)) (node (lf 8633913991695816810634) (lf 1008892084880736284) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6375989319) (lf 8412670162993851039802) (lf 6375989319) (lf 6375989319)) (node (lf 925797) (lf 7305604284502109274124) (lf 925797) (lf 925797))) (node (node (lf 99516339626117) (lf 136347495235591) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388627) (lf 963869282075574312) (lf 12282388627) (lf 12282388627)) (node (lf 52232641470535) (lf 1008923972731666518) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147479) (lf 8781370836397368541204) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361555) (lf 102263642112058) (lf 10537361555) (lf 10537361555)) (node (lf 104466155389082) (lf 8633886968994110799916) (lf 104466155389082) (lf 104466155389082)) (node (lf 122060556353738) (lf 1103492968776024076) (lf 122060556353738) (lf 122060556353738)) (node (lf 3227927) (lf 8781623039076013375510) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9740061028098481635332) (lf 3539285) (lf 7010555472807673069606) (lf 9740061028098481635332)) (node (lf 99517413499013) (lf 1008889885857480728) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630345) (lf 9150639001836842729524) (lf 1630345) (lf 1630345)) (node (lf 16040911075) (lf 7010483398720960593928) (lf 16040911075) (lf 16040911075))) (node (node (lf 5436219409) (lf 963853892201398296) (lf 8781587035567761784900) (lf 5436219409)) (node (lf 95119165653132) (lf 9150404801462079504412) (lf 95119165653132) (lf 95119165653132)) (node (lf 62127843418129) (lf 8855464078357723643962) (lf 62127843418129) (lf 62127843418129)) (node (lf 110621361574202983892762670) (lf 8191102043237306908684) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 100615582834835) (lf 819754097288069172) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228309015) (lf 1080963973643681832) (lf 4228309015) (lf 4228309015)) (node (lf 122609976533143) (lf 1035951068054077536) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303956299993) (lf 6493947550754970746902) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 121506840682651) (lf 1053958870097805396) (lf 121506840682651) (lf 121506840682651)) (node (lf 105015844192430) (lf 8855392013067104190508) (lf 105015844192430) (lf 105015844192430)) (node (lf 53332690001999) (lf 1103496267847827476) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244321) (lf 7305676349792728727578) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 7969885237237047148570) (lf 1597573)) (node (lf 6375858207) (lf 1026943867054456843) (lf 6375858207) (lf 6375858207)) (node (lf 8338874188302428700867) (lf 8855256909476329340980) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457315920) (lf 1103473179177041956) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 95117487743109) (lf 3244399) (lf 7305793452179133595690) (lf 95117487743109)) (node (lf 1035923583015338118) (lf 9150404799263056248856) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198019) (lf 8634031089679745056822) (lf 13893198019) (lf 13893198019)) (node (lf 16712081639) (lf 5682263784414951669772) (lf 16712081639) (lf 16712081639))) (node (node (lf 14161191059) (lf 1053928081825431563) (lf 14161191059) (lf 14161191059)) (node (lf 12819226791) (lf 9150593952646429409308) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 8855491109851092566092) (lf 1728595) (lf 1728595)) (node (lf 141303419363505) (lf 7453376395475658784780) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1677893641) (lf 98964502642699) (lf 1677893641) (lf 1677893641)) (node (lf 8120623157) (lf 1026938369496236072) (lf 8120623157) (lf 8120623157)) (node (lf 12691792317210438565912) (lf 1117024657439916144) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3252619) (lf 7010555464011580047382) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 7674638256163890004000) (lf 1409392645)) (node (lf 1008894837687255184) (lf 125352782102539) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 15369543813) (lf 8265096207105371308084) (lf 15369543813) (lf 15369543813)) (node (lf 9445746396616225063072) (lf 1103500667773452336) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 647185) (lf 3506553) (lf 8781532981377116962864) (lf 647185)) (node (lf 90068884478223274941366282) (lf 8634085116382599184408) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 936861435992506508) (lf 9150611981338590085174) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407411962027) (lf 6272568601973985820684) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 86321931657363) (lf 117656804573224) (lf 86321931657363) (lf 86321931657363)) (node (lf 131953275027600) (lf 918828887084204072) (lf 131953275027600) (lf 131953275027600)) (node (lf 1531270608053633044) (lf 8855464092651374805076) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023603) (lf 7010438369321756573716) (lf 2023603) (lf 2023603))) (node (node (lf 119307817394313) (lf 1116992772475125814) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638576115755) (lf 1053968763756265512) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272217) (lf 1103512759717183496) (lf 15101272217) (lf 15101272217)) (node (lf 3162383) (lf 7674728322658879438870) (lf 3162383) (lf 3162383)))) (node (node (node (lf 73735) (lf 3260747) (lf 8781541979780278698016) (lf 73735)) (node (lf 15235080355) (lf 136348502573176) (lf 15235080355) (lf 15235080355)) (node (lf 15503843527) (lf 8855446060660679245876) (lf 15503843527) (lf 15503843527)) (node (lf 6778806341) (lf 6272523563778688778248) (lf 6778806341) (lf 6778806341))) (node (node (lf 1695919) (lf 125353386082315) (lf 8781560010671462629438) (lf 1695919)) (node (lf 26941055131685) (lf 9150359765465805717532) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 954865384040333370) (lf 14027448519) (lf 14027448519)) (node (lf 827437) (lf 8781343810401557757964) (lf 827437) (lf 827437))) (node (node (lf 6641530511650192507012) (lf 9060728872) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 1053941275965161512) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 8855473100950141190230) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800631) (lf 7969849205141493235732) (lf 8523800631) (lf 8523800631))) (node (node (lf 1286173) (lf 1026932871938015243) (lf 1286173) (lf 1286173)) (node (lf 4228341815) (lf 8412535047308448284716) (lf 4228341815) (lf 4228341815)) (node (lf 122059885199514) (lf 1103512759985618956) (lf 122059885199514) (lf 122059885199514)) (node (lf 3162395) (lf 7010483408616565243930) (lf 3162395) (lf 3162395)))) (node (node (node (lf 684626317392527492) (lf 3490135) (lf 7231979452087373643814) (lf 684626317392527492)) (node (lf 810742502000967812) (lf 1080947480969150488) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14564237449) (lf 1116991672091082804) (lf 14564237449) (lf 14564237449)) (node (lf 16040911047) (lf 7010510420318724866056) (lf 16040911047) (lf 16040911047))) (node (node (lf 14026940557) (lf 1116976279532273688) (lf 8191264204709729747014) (lf 14026940557)) (node (lf 3288719399) (lf 8633913981795782049820) (lf 3288719399) (lf 3288719399)) (node (lf 14027448525) (lf 1035930177333149754) (lf 14027448525) (lf 14027448525)) (node (lf 131407411994831) (lf 7453250294686092181516) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 819738705199775878) (lf 918833289090400308) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015642841255) (lf 1026922976333217832) (lf 105015642841255) (lf 105015642841255)) (node (lf 8191327264458147414166) (lf 9150666047623862812768) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105565) (lf 8781343815899115896854) (lf 2105565) (lf 2105565))) (node (node (lf 121506840682645) (lf 1080980466318344203) (lf 121506840682645) (lf 121506840682645)) (node (lf 401441) (lf 9150548925446248644652) (lf 401441) (lf 401441)) (node (lf 69825364418639) (lf 1103469879702585366) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309861) (lf 8781415875692177211418) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p35444 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49ba93fc11b006549f60188446a4f7094c141527988c2160a93bc10324eb0c4c19f480f901e0b0289bc08f226d49ce9298244a3af13ac34b47c580c6475a066c7c5019949c608584df01c149be085926d89c203823dbc7b701312bb61f18aeca4d7145431f407f835e01fa934c31724251f4645187d0a4cf1c5427d5265909a1eaa931c409246d47568ea80cca34f0c148d352618216496a92fc84f10b7230c42d525d820e496e047831101c1496608380e0a3af0dd414a47bf80be03343df88c10f5601d4002922e90a30cd407046098f0e18223e1c0cd23ae05ba039c0cd0f7e1f0c46088b50f5621440398007089944fe89f84fca4af2f045e386eb179d4956035831301c1494e30a84fca4a30df4404524f86fa47da926c50d01c1492e06a833ea4930dc41fb5247806e02628f3c4c900be479a922c05f089d490e06687bf1182218c27d52418d421c328d7d1af019948fe2368580a47b017c00380728f931f24066523b80be06440b752398d420cfa91bc6b7092518d630d8634a46b1ebc433479f80be1e7a919c7bf019901e602f8078a46303343df88c10f5601d2917d1a9051d48b60cb880891572314455873096cf0f845b3522b8e4e0cfa914c05f055600ec0385227a34a01e2912c19101da0abc17f8808a447017c039522180be00f403951df8c3613f28ddc70f067d202602f91df110e2024146800f000a46ea8efc05f0f661f6c8ef51d5a3aa0a4a41bc8a3106d487e393833aa43b0b7419b521b862a0fda90cd1d90fc520564438814a42f01a42b48180909322d4424521584aa0bd242bc83910ad484e38d833e8f6f1edc06647c18f82033231ac0cd09fa18d43df52118f9a04e2907c0fd066d483602f80e5012a01cc905c7af0f750af61e082bca33b01ac8ce5209810e0af2903c8cb105b2314416520581fa0bbc19b51f3811603f417791f2a407480c09781331615480e559813514cd4806189829ca33b0c4c8ce48bb917a22ea3e3c7c7019947fe43f8893119d21c64628870a2f70d141e2482ba2f620aa8fec3ad1a05468e3ae85f90f1946261a483e90789232607d91a2918f232446391888f9b1f3446187aca3f704040d9807ea387138c07047a581f21e92407c0cd2386203a406c8c1101947e612886730529201645a88048f5f22d43d751f780c203348eb8174a3eb232441547b991861ee240ec81d066147ce02880b0a3d3230c40751d5a3aa20128e8c06323d1200610681e3019a025c3dbc7bf11821eda3d2c08b009202c23d1c857019a1e943e44799900220243cc87a30f5621548e851f18f8603323cfc0cd0f7e1f0c3cc879f0f5621448e8d1d100e947be066844f0f8647b645a8850a3d720244438854a3d3094414751e78812113a8f2c4090ab611528f1c197239d478608a91d28faf018407782b9032e03343df87c30f321e7c3d587d723bf01c4001816ca3bb02448edc4dd01c1474e8e980cca3b322d43eb51d78fae475645a87c2a3a71f148a8816c90431e8c41051d1800e113a8d1c08b03fa468a3e9c8c10fa5473e03891a5819a46943d547e591461f928e6c31b07e546de8db8800a39708540b651c9918220028e3c06700fd1f8646187e0909b230442651c5819a1f848e1c8c30f81470618a83f2a35f46bc3e351bf863e0fca8dec11902fd1f663ec88a3100d46ee0b6807123731f4c8dbc8c10f5546d646187cc850f023c14351b3849646c61b1804304d946be14691ad8f4620228d5c31f072546a640480cd0f461f1a143c31b05ad0a06140801d050d469e128828c903b033440e91a591821efa8d1c04f0161468606983f6a33f01ac18f919d84a60a728cdc06b063e094c14f519981a60fca8cbc7530f1644a68948772a32b1b3c608519386460fca8c8c74d086a17bc2a2518f84ba097c3a34229845218828c6c17b0725462e05284c4a3131d4c3c64823918a208a8c3c14d230b1d3c8c24879911e1e9e3d391868f5321e43d488b70ee5461e45d8772a30b0d2c1b55183838e11dc2c1518187522f528bfd14b006545f68b883f4a2f71ea441d51798c42148444788730a7945de0288282a2eb1d7c3c65173829a45ba8b8c0df0c2545be3a4834d06d545b63a685230b4a17c40a78546a2d71d341a6815506d51dee3a4877a915b22b439851698fde21ce45e8872a2cf041c19b5165919221e2412c8bd1049458e016802f0cb5458618d82d2a2bf179424e84bca2bb095c12a83d8a2b70f541ec808f04aa0c6c16a51598aee15bc095515780ce040c03f515581aa08fa8a9c85322a3228c3ec46838cf21a0c3a3514f869a0da28a6c0d901ba00ca8a5c25704b21d1a8a4c4ef01c13d8e2f584c09e8b3dbc7a285551ec5451e0178411082605941b38746910723044415145823205828a1c5eb098945060688242a27f213431ac8c110c518ce0a082710065161618b870a8aff161439e857e8c5f18d431987828c4f18bc3138782a27b09f413a8032a2771cdc89cc5f30f0544de18e82d6a26b096c1694897918a225a899c737226317ac3c1512f81561dfc2888239098a015c105512d8d26448a895c11f02520812281c5030a2e0382894c8b71aa723244634d2d9a5a34dc2c68d529a5b16442cb8d2c8a53149c2948032a24f09e45b0512586920f7c1e1512384b60c641525121874a0ed45b7859116d9447e1d283b516ed) (ReplayFast.packedGroup 6 0x4da64398540a4d71e4c93553678ea61e9a9b2c5230a8d25361da894ca6c716cc2a253618ede05ec1c8535f84f2453a9aec2cd07b14d6e43a88bf0ee54d663c98782a6af192c362535587c20f1a9a9c5e5093a175a9a8c5e726994d3e3b7817b0b5e16029a6c1d90bb14d2e3a9877294871b5c521534982b2152a9a3c64f0c9a00ca9a2c5910ee54d0e2cb853d0a7604b4210820b098a08842798624a68314942eb48518666214299fc7330f054cf68fa83c6a67708e40705339829e151a99bc13503dd4cd621d8544a66720cc3f99322a6630f24997d1f50fd54cb616686c6a6571d2c3c15329859a0f4a993c34507914c9612a82d4a64702140419321845a07b298fc31b079e0fda98ec06310aa47b48d691f100160a3a98dc08909aa216244cc08b01f603823d0c5e50bb919d633a88990f41404602980b287d70f041f54f7d9efa085498d4f7d9efa3de410e90109efb086c10b821f1ef94c6e10c82171f6d4c663dc884ea4cb113c9328074a62f042493648bd80c2156c45e915302e94c563a7874b05094c4e32886c4813303a4257804101314c4607484af00821eda987c03d089e4c369329222a0a33b9c25990509e5b3cb43398f1ea6170124059530982424a42983c6110a56175a982c12103b94c0e1bb816c8c7b16fc31cc63d0efe18e2980c127069a077297fc21b06fa05b297ec669088e11f42f18546a5f714ac2f0860b0bad4be60bf81850ad2072a97bc11b03e6077297ac0eb008212cc04c529383ba04a42eb51af810a018c1858217235d43fe32c92928d1f1a3c26684d721f91a3e88884cb21fd1a26344868f0e8d4bce32d874688331d3c3c144178832105c3a352f190ae1132407c087060e0f0440752ef8bd612f2976d1b7051d4bae15891a6a5d3058c2f88206a453092491491b705194b9e1a58368a5cb044c95e522b821648aa971c4eb08c94b861588078a5bf1ed443684fca5bb1c7c3c152db86ea469a96cc06901c14b5e01b9222a5ab185412152d38782085c0e752d187e60fd41a983d8a59f0dac14247298e521e0a966c31524dd4b2e38587092593194436552c78b46148c8c852c58c3a13e2961c40508994b0637d80e0a57f04640c252bd80860d8c09c52bb8026113a95cc4ef25450e061c483810e8d45261919148a56f192c36547cf812a04e43e787baa56b138430952b386f2472a958c34507854abe30e8232802b454400a52ad8e461e0a954c8590f921eac42b92a8a557452c14152a980ea001c22652a78e921e0a952c55b02e91cc641a8730a5470c8c38552a1881a119294fc54f0cda119294ed1ad0f6601e294dc405089d4a6608c817ea52f2014433528386f2469c3ec91caa4e31f4c8e55263877a0fba923c19f00e148de07d92368823104c2088746a48b01c48dc91caa4770c8c1fa52378c5e090a919c1010372012c8e3522f851a46b43d98074a44b061c03c439583021dbc1c7438d871a1cfc1ca51eba3d6113a906c7af00e91ede04187b6a3f3018c91751d580c64752400c0e71001451e02b91468f3301943cc463382a218ca15ec0870579479607884f8a3bf13348ef48c5811248da461c08924c5182626d8608918301948fc48bd89a6479245ac083241922ce08382429163083c94148ad80da49c2454c20f2475229e1079224914b132c92248a38106491a03ac05f00e901c602f807080ef017c03b41cf810a073a146c063051902660418098813b020c04e42bf810e0afa0e8c08503a1074e04281d288a30194228444f80ca113a04ac0830129123e044848e889b0194226445580ca1152229c06508a50a460318290852b018c14a428f80c60a3a149c063052505d6030817482df01840b7417180c205c20b9c06102e505b6030816c891b022424644918112124204bc083012d026e041809a8583021c16044938112124a03fc06900fd224e45e88ac90fb22f443e47ed918a1fb23cec8b50f391f3e45a87ce90b32304919479791821e5a421c8c110b121064218840906b210c41a47f590861fd2448c893112121fe449887e90eb224c43a47f391261fca44dc8a9113522664548898907320e4453488990722222436c83910d9221e44388a48fff221c3ff488591462212440c8a3110120a645188288ff3228c3fc479b91861e6a423c8c3108d1fee46187fa8e6322cc39848af91621cc23d0c8af0e6100563d080148f3b1e7400a479b8f3600523cbc7970029469e03191a6a397045403091caa52b03e402491c6a40301ac90051fb80ce47ea8b0c08f22c102de04580b6816b022c05a436d8e9e0db2896c06b22590a76035829c894b024425242a580d60a92150c06b05410a7e035829e854701ac15142db811e0b6a169c08f05a50b5604782d485af023c16b5135811e44d216cc08f05b1151e3a6854682ff01a40bf418380d2060a0c2c069030902ce04580b28163022c058418180d20602335c74b0cd515363a6854c8a931d342a445458e9a15122a5c74d0a950dae3a7836a86df1d3c1b743698e9e0da20eec08d03b9453e3a7914ea24701ac89151bd80d206b48de52938cae00ca948c069036605fa947c62d048111960368464a45b0abc916528d8c264a2e29585dca45b03bc9165289842a4a1e1bc880890c320e44305157809a455a03fc04b00fd4a1628584bc8fbf23043ef5283822206240b65281811a)) (q (ReplayFast.packedGroup 6 0x36c068806b00ce51647448e8305723a4a744c0db01a2019c15882ad1d121aac19f4e938d560cfc83d4e85880a4c3a739c32d136d2836036806900ce3a6473985551d25282e1f1908291f323e406d806d00d601a403394590afe282c74c8e731d063a4c1bc855528ae26a2505c06911f201b4a2c857f01ba036c068806b141a1dec3c786a30d520cfc3858a0b211e3a144a582b1057241ea742c06d00d6516c8438e8512be1ba44a9545b80d601a4339908b0aaa3e52847c06d00d2447488685551fb1282e50986d71415283647c94590eca01a4036857f01ba036c03586ab128a1c2c158908b210e3e548478555141a28643748a12928b1aac35489530dae2512a2cc0dd00da01a430987671e7714ac2c14e6d833639b2733cf3b1cce06740c98e649ccf01a479d80671cda06347334f3b834a067c0cb8f3a9d2f0a543ec817491f323e406e85ad0c2601a403384831fa2065c74b48f98b86516447788f9120216241f19175119e224430f545981b601ac0349457871a1da4a2ac39306a60fca9c3c84111a123961748336875f243c47243a784f24e1c1b4439b875e0e9c473839b11d90e9e1ce83a712590ebe4778933075e25daa29c06b00d20d2c1c95451a8a20ecc1d5892ca8a323b41d488e69d170ac47454e8580da019c15682b11d09222e8b2888aa89f04cc9d3544da62a0bdaa25c7b110a648f42265287832e4a1a3ccc799051d51261249447861a0a3aa22c4f9241b483443354438ca21b32a20c68727cd50fe06a80d30e1950f60838243047a18b40e3543ba31e0a72a1cc215022a05d2a1bc0fb03ea02c2a1ac52d286710743a3543181a2033c2078057006550be0d68180a85b0c1414a542b824a15cc0c254298bca12549834ab187660eac5b1498189d21af420e84a482630a641c7412f826204bc5328133161104be0978135156104c65478ae502623102472c8e511ea04d4476490f9302241c099890e930304c40978980a84f01ac14f802901c150963aa8772a8471dbc3a354218b6e4642a0fc49d0985507632582c70d8d506e3b7857ca8331dfc24b84c0a82f02bc17a5415885e10fc019541383e245a429f52c98122023c9645411806e1edaa07c08b011e09e417b52eda5da01d27cbcfb906ea3e5a494c99b026a24a2a06c091011a179c2ed4ec5a81a3b2c2548ec4a81b12b42578fbea8173edc1bc9082a81316b49c254078b7a1dea2d4c5a92709005600a88b093cf17ac4f352fb8a1218fa457c8af10ea14ea974c5f30981411e2dc854694c31b8c3c54a2b8ed649e24f3c0910116143c2604973812202342f1897292f3022c0138019011a4ba410149738a4a177249bc03700e112ae4b9893712f2009c0bf818501ae0fbc2559406934719dc3a344ab934624a40678091011a14ac97d87a114c2177c1218a2b13ce233c2fa822d1122188c255904694c30244046852b0bbe29842fa9174a80f009c0bf8185137e268e2d893850efe50024b9c9731345293644d8830938b16c49c2497387be0f844e2496f92e6293436d896e92e71b3c36a8972926f0e941da8936a80b3d7c0f28f16a42303949088070a807403c82581e31e2d5006048808d25154ff601b92232416228a4bcc08b011a4ff44bc877f040e46f4104497992f21d3c9ffc5e70f0525e61d283ad12f14ff6013817f27fa0614045808d27fe46f4104877f270a26fc1d0895ca7ff009c0bf93fd030a022c0468203040e05343bf9385137e0e644cd53fd811602340d881b50405275644988cc9347009c0bf81850122036404689a313aa1d9c2d8877b0efe1e449fdd28d0bb5268e1d289a2a7f30c6412d829ea7ef46e40b653f586264f9a9f9c05301694fc60bd85230a8a11a42c153ef8efa4fb613082630e8d4fae3a3826307b14fa604382fd0f8d4f9e129829ea4bf1344204845524be124a9f2c62d0c254f8e26a84090ce611529f0c67308a54f7e25285e5148d4f7604484d310b14f6e185821f23e143e6155824904d9415e0a8836ea0ab415430b861d20ad415687c861b20a94f661e781dca7af1d6c3c553d586220ba412a82d2a7a700bc9dc852902c14f4608093cf809a471a463c8c7116d4f3622c8032a78f01a49e3534d8a564d329e5d3bd01c202341ec53c9895a12a4756530da61a11320ccceb503323a729e3c06d0afd4f1608480fb1d65205e41c8816a78701540b153c18d260a929dfc6b7091d02569058094a77b023c18d80e0827714e409d92228f9b044408a8e9e82771f3409d47c380c21f0a9ddc05900654ee632993b78eda1d1a9dac0d501a61c229d9c0a705e94ec617e824b05be0afa9d7c12103090d061e7916086730d040698338a75b0d4c1e953ab8be602bc10553a986ee3e4a9d3c5210b1614f29cec52127394e962fc93a3a3464e86310939f9122233a9cec58b234614f443988cca7370f8c8ba5399829a0daa9cbc73f06d5291e29585d89487046c0ee4a318fda22324a6d3971462253452386ab14854e5e4a686a9148d4e562929190a7270c6c1fa53918a4a15129c7c74927154e3607f851ca7171e3c3c1538981fe02d29c3c7430cd54e163b3877aa707178c2928546a70317e48d183fb0c414dfe21a854aa6fb07649bdc34d07b14de6292854aa6ef0d341b553758bca02bc9b9c1d904114dc63b78586a6df0d2c9b0536d8ede0e429b5c43b0a99) (q (ReplayFast.packedGroup 6 0x1a9c3ca8779038a292409a81330d9e29a2524cf531ed2186c7b74a3394662906354879494671a9483d4a138cd6098c04881db131f0594019824300d2019c0e09450924324845208a5b142604d437585f91ee51d6632482630e761d0c3a585d5039a0aec04887590066076ca47831d0486046c7b5898f0d9e1a9c3ca8c7118fa1de4375906d045a2ba24c7cae729ee4cbc9904759920e2644a35898f1306162c99087ef1176509436789990f1e26521e4c2eb05da024c0e682bb0eb228cc016802103b6048408d82db277a0c7418c82431ed6292457f86cf0da22c9c57e872b068a1e3c1e48b2b16524d9c4174aff964a2bfc36b8345165e0f24395882f0f1e22ec599934b1661292609a93370fde1fac412887323ea14f42a0872f06ca0f24330838d0732321a519c165149228cca7d81dca9ff2c9436b8b2ea9f702441628a3701c128ce048878f146607727a7c3ad16513d2609a8345266207ba519c2c501c2090c7a486d114653d261d68a3a946728cc48e8135045a3d243308f4e94931e0c82a8a4903b941ee1d68d03166241ec66554f9875a53a66cc86d71b0d292692087350e661d2404882c501c201ac03686970d5928de52486cf0da228da524ca330dae2922920c31d0e114156395831d24811d6617581cd057653ec016802103b6048408d8127277a0b6c18e831929da1d64a734f6b8b123dac30b861d20aa14e47aa4f6b9ed643d430c90528eb31e3c12194e929ea53e43a987590ea20e5c61154fd80c603dc10f837d099a474aa7dc09129ca00cc16180e0a9f353d43b988b9105a53dc3688c2926aa31b2a7bcc2b26aa31e2a7acc6b0da231daa74c58929d253cc0e18477298553ce2cb858b18ad53c64cc94ef874a25daa76c72b29cd53ae9a583a51845396670d861b1cb12d7e1da8b5e9ed714e47b586191ea153a62cb85991529539ea738c670d9e31a2a73c6d70da231d2a72c9890da22642a22c0f128894bf602c92fc901f085c407528985624a22a71c0f1293d1e8e26b87a2a89703c4a25528785624a1a9a7c52b269d4f6e03193daa7e316949f848bd843a22f21f5c30707d548b617f922ca9c3041c122479b80c61e6aa6fc21903a52ac61db8ab0a83f1794a0f50f9807643e29f0c4d927c1537618a9258a43f042c90f530384364c0a15ec3070579477e07a91de918b135446248c389a2230a304c21f0c11230618488c0916b00dc45a53638bd24d8aa6ac5e729a953262f194c8a9370164a4d448d89921232847c5f3211d4f0619093c0a69b179c9a648b180c222c2451c0e51145536e1a683d2a90319eca4045a98f2216a289ac31922695366207854aa2ab06d48aa54d78ce61e62a6ac1d90bb5534e0ec94d18bb21d141ec54cf810a021c99354cd89de0c7407054cb89ea187aa64c1d92929531e2d18544a98b1a8c4a654c38b5e15faa60c313054552fe016801b050901ce0398001001a4c32841c25305410a468418290a96303bc3cc5247880a00f4158837929621eac42691c9089e032c14951b786f2065c15881110072491c0b680c701760a4c8db8070a48f00e415887db22a246b43d88293017a491aa5ec58329771d141c954b9869a0f52a5bc40508a152d60c192bf039552ce274831d0d821c1a3ccd0830f3152c60cb8076a95f0924154828ca85b0944a1654ad845a3d32a55c05502c9345ea5594ad0db21b5c68b54ada956361436e8d1ea9571b3c36986d11a315016a02900ea95317a42a34e658ec21d5c3ae8d968347068c73254a78216041c31c54a582060cfaa51c3d905d2456aa50c1352739025601b8094a93f187427e549d84920c2c146530b81f24c2aa4dc2e9293319a4a4bc2550505525629285d8a927195401951298ea644a43c4448d880e12a4246549186160dd48ea409581ca0254038548fa7da1d1c36182daa91b06940768070a917195c24d86c4a913041c11e8245067e521e2f69358a90b0244034838b0706463c3a3841d00651c1612982a48e071c0c06f8704a9070b3417954818e761cd43a0918f24330c4c14f4f43a432074a735c053016134e673581971e85163e2c785930b2a34e23d1c08500ca154410c87a32585281e50389ef0b2227aa503c5970b1a281aa23c673288d51fe2f9820aa8fb21c44468624a8f7083c07987c2a7d3482440a93e8a8f30dc498f54778b6a08f2a3ac21d0ab605baa39c5e509814c56036801700464c54714547185da02c23cdc08704a21e6a9e3d3c7142d51be010801702ca16d40af546d86fa229aa35c06d00d21d0439d8586a8d309448fc51d1860a4742914c2ab24514fc63b793f0a8cf004422a546590a647b48a891f1001205baa31c7410e76160aa30c74f2271200618180851001517e42d8802a8bb00dc8e7545b801a1152a2cc7d302d9515e3a98788a61f1274362508f815e1312843c0d1030e09144a24e8386c6198a47cc8f9210e423c74192658b860e84473508f91f23a242e19450a10f23e40688021002e061c1228945210e3a242db8162a10f0e8c1d98932a107004c0029264a0f70f7c11681351e993a660968e9384420702741c5c311dd399e2538446928b01a40338e6691f3516447c493b8a4214ea47cc8f900d6019c74c908b0562251247cc8f909e601b403480671d062504a2c857f127e162c49e84890d5610d44a984f512753a263b494529d07) (ReplayFast.packedGroup 6 0x34ce22284c499df0b240ed85e5092a1264048898f15fe00cc67689ef079233b62898335098a2c7602c82f883170eb46bd412f813a088c2f2818b265604ba0f5c2bb248233b4677932710661fcc3678b1d1a6e360409a83e103d60ffc7ad4cef8d9e33ba676cd35163635f46768d79026a0f847ad87131ec1316e21b866a90ef1bac34c8c5a825f024424a8b2114d21794097850b10ed33d63688c17875a35ca097c12f161521de4f783c99ade1b5c6bc412f898a2ccc57d8c4316424c1425382dd04861e0c60b91c70792480c368812e879337046f48063079102761118877013928ce3678c4690ef28cc43b850b148128ce1cd8091092a2c845348a3310ed33ae36883ad1a8133561d68d4894672ccc57d850b14662c84a738cd51642242c09a86d1048649041168f571eaa3d343c38ce98d9e363266ad4ff026a53fc1218cd5045a3d3436b8cd799ea0f846c44cd59b3634041f094ac993f01a4033908718e307044764c4b8592076c57f8033021609ec17c439b879e21dc24a80910a1a2bfc00b8afb00d601a4033838d0736090c0e0499593221b3c4ca4c158d9e362a592c5890b2e162c9e348778bca13145928877086e3052612c6e5223130566258a3295730ea45c94877964a1794262843710ed2a66392866905f121de5998afb16424c142ea81cd048631c461288770f2a1ddc3b38769038a2ae49018a4907320eac2c58a9890ef10843c78c9f0da2305460b88771562299264fc421182a305c43b8ab114cd2ae6368812f149216642c58ab898e3539c625cb330e4a0be412a8284984b2ccc9f782db06220a1417c4c17838a11fc0e04c158b12165c2cc81c5158e1b445644b258bca131424c81db05922c942f284c5086e0b240ed85e5098a10840e68499012210e457d803301a2090ca728919026a21dc1168f550c2e3d4248cc9190da22472592c091086e10e401989f393ee1b444f94b1380d2019c0e183af149121de09a8876813b062c5908b33013a2c4c2f2850b265628ca589c18b16422ccc04e8afb092a2c842ea85e50a16090c99f8b12946308b43128a3103d52c4e953932b260a30940488b2114d2539c60a84831626305c5924c4384b60c6416d4c25a47e161a589cb13182f04d41168f52964b242c36b8b24982b165c2c58d5d0da23592599c01b03b92c8606982db005a077204ec2230bca131421b809c963330543678d49073e327a589cb3716022c4c1f085f921cd2bee08d816495df0e9460e4aad983e0e9463d409d892a088c2f284c503161264253809c949b164455649ed8382171243bc54110ee1fd448bc22d03d502760488783122e027451989ed20a9027604e89ed862227b204eca69260a0b7417c905504aa490416d80db05f60c640198a43021e293409b8133026a2bbc45a809d0f76476457d8b1904862ca258cc46708fe36d46de94751b492bee71a8e4125fe3812577cdd11bb237746e78dc329fa372a526cdfb1bee37bc6e08dfd1bda378426680eb043e1c540309242922f02444f68311122d27b616d802301c1245e82a924129d9062e11185e5092a126404882dd03b60f441e782c90f06062c57f8033122b1434487c4390989242e36786d1164d12de6ec8ddd0c36371a0c5c74b0e661d24253801700d201ac0b28397031612dca72891700da01ac033805d0e92243c48a8135124a0e7c48549159bf637bc6f88de91be6368c10f80410616135c07287b6921f01ac0348dd11b82370c6e5813506fa242a0c5c06d00d601a4033805d0e92129c145818b0792243c48a8135122f28041cf89a6922b01ac0348067116a242c6d88dad06fa36921e4cdfb1bee37bc6f48da3099a03ac10f830b2821062e6e88da11b8237546ec8ddd1b86372c10f818b01e2135c088855b06161f0a145c74b29c9088e2ea81cd0bca125424c82bb0122122c16e809305da0bac25d84b9015a029c53483c9184a1df448b8aff260a287433586410e861cec324948f05f60c7418c8397149a2ccc48a8c1713da33546998d3b1936090c37583e90d9e413c8729085217243ac11180f5099a0a2c40e491595f624545908b1915de1bac1f486cf21ca42147dc90b921d61334145821d01ee207260bd3370fe21fac44d91f50d764c9c67586eb19e52cce5998d34949b309c62e8c5b18c6305c3759189145b293435d4a1d9616312c5998c43266e1fac36891f5264e33a24f7c6cf0da235c248bca21130a245c4f793370fde1b3c36888bb144a28743c7866b145a28a4a358a072695309604887830e96263c57f8b0b184a312e69886d11a6930960e6874b05762ccc612813518871b4458b4c2594d2290c1218de51bde0ff46f64b3396363d246764b0b98b21b4462e4aff858a03824c7ca1d0da228821e4c09114d20bb404985d5039a0aec1e4898f260a2bfc3a5866b0e861cec324948f06320e5c5998b0b0d4e1b3c1cc8ca0982b32841cf8d4c966730946228c43189630543ad86eb165f0fa48c48b09a40e1e2a57fc1cd057627f458586d116122bfc66b4a3394b628ca594ce590c2e187470e4b0b99b22c2c57fc34526624c82534c31b27b200840704a5b8d9e1b4469f4a339a8e284e36b8d3c93fb31043688c44931f02440ed82c9131d1d6636789fc87930bb404985d507921d2c33587830e861cec3ac8a13260a523c18d831914860e5c1218f6b1466)))) (q (q (ReplayFast.packedGroup 6 0x9eca7349198046036c16d4831815e179424a849901220b140ec82c926ea4d3410385d9023e50bc39e874507aa283c4184915a9e20eb4485c399137920c601994dd0d77015417c4397892a12640488831072e02bc2f28209040e176408f913b0f261aec676814b04891aee35d88249063024424c8495072e02bc0eb86bb05b6209418882f900b2142c84746bb8046095442882f8872f02bc2f282c503b20b249ba934d040e176408f942f0e7a1d144f983d5141e4ef204ec5e5057602742ec8a470e6e1d0429986b1072e0f2435d8831093202444858a5a906333646a38d4b07c24ac441a88d105161b5c6a1869d1a791aee5198c448793126404883c90d761d643c78ceb088a246441246bb8bca0aec66c8d4b1a560f84958883511a2468c9ac8d348793024448589fc872f027435885e50bb214cc3a087370a3e291c24c809107920e5c418890b1229191e32386eb0d7524761f08ce2922b1e0c4fb86d10f22247448a86cf07c233da48ac6d119d120c62f2849901221cc4222882504aa19ac25d8a990f051cc63ac87930f1e1b4460b878f1062293c15d8915026a1a843984915875a4e741f08cf890630eb46ae473196562bf41f08730872f1264048883109321d643c98915088a0e5c48cc2550cd612ec54c49158da231b45858c2915ca313c43bc5f90b160f8411693a28e632bf459183452562191c3b087309063242ca7343c9813a1ac42f285d90a661d0452384990576024443b853f03160f243c8883104aa316ca7c43c98bca027452385d90a3e1d0429986b110ee14fc15d818b0932024448582bb079121d643a88bf2695242e222890b1049062e3c9878f144224548fe83e1256220d446891a3031514fe39b8758879314fc48c83c929fe04d49ce8a369233335c48c83e10dae3402449d47d274d209616d80db006514fe6708d6707c235645888ce1026a0d141e1882f104a21cc1b286610a7d21de29987410a3e12646158ae718a631e43ae887718ba44cc3c98791112631dca7382550b1a19ac210935b0a7521de629858b18f2314c2fc83e1045a4e8443b490b84aa316a3acc5e50f051ac62f285d90a661d143a0873d0e6e291c16483d50f061ac43ac87930f2212640488831121600cc22289f7875a24863688c14906320c4019844529f124561d68d648eb30b241628495145a49045168499012224544908a5b088a1d6401949219a8e27dc01984451425245651683dd0bca125424c8091122a24742228165006601ac03686970d9e2484512491d8da227bc48e8b2d026a1b3c5934b2da73a33a248ec6d10d9e356a48ac3dd123a00cc05689152795294e02c84c4945b125404884990bca27cc96c8a0f279528861d68d9c941f01ac4cac39307e924765108a5313ee2474a508a0e8d6317942ec82c90a661d043588499112702444ca8033088a539a43bcc792346314a389c1650066019c4a28c708d6317942ec87370f060b2416285330f26024424c85e513e612541cb801701c11116222827b0cd50e5e04881650066450464f409d892a02440e6809d025e1df43c98791248207ac9828b21166629a457d88770e261b3c0e6849524824c14590809114d22ccc57d87130baa126451683970d620eb46a646b185760eb43a88d05166a0d1499383e1026a20bc7b086b10dd6224c6c983990a421db43b58caa945b0eb46cf4713988631bc5168cd5075a2cc4681813507c23d843898c271eb528b61d68d9890ef0aeca7388770d9e318a111c3b5224d07ae11182c903b6125409787930f22179424c8091145a07aa580c3ad1b15293e1d68d8e945b20c4485c6cf075a2962418c3ad149d19061d68a5e844704bc3c982c903b6179424a8499012226540f5caff00661444053890e825f07ac0978b3315f617949828c43092a088c0488b2114d249044858782872f310c5999305039a0aec048848b27da0b6c06d8033024e1d1c1cb86410d9e33bc3248831160204d466d8a2d1a892c065808b2d145b4c9c3758a2c90633234993883111361aec3758399198532366468cfd07c61bac7b04cef8d9e1b441cc8cbc98df0e641c68ccc92171ce439983970e9631bc368890b19d233bc09a8a5a98df1d2ca7f8a3718de33bc09a8a1299df37ec6f787871bf931be6808cc91a8e0fa409a8dee946f362448cc6d71b3504be2f28495093202443c18919146e0b240ed85e5025d24662f287830592076c0f584950932024428786370c7624644f9c0d1014e33b401949198e960f3c0488aff047a0174033806900d601b4a3789f3030e246409a8dfb1bde37846f48df31b4637dc10f830b09ae156c0788072946f1d2c51b41eb8bca12540f582232656539a631cc7b163b0ed45b04877985631e4a7b8c7507c220d4468828b0d3a31ba145c6e927ad088e590850f03ba00b401082db24b60c7439541eb8bca125424c809103b60b243c1828b025f2bfc0198511014e18ec2628107163902760e684950122088c04e812f18964c145908b33188629a457d887703d60eb41cc838d196907ae3c781eb184f0c4419f487799de317443b86cf18bd21de62e8c2705761e3c6318c6107c21d4c1e3883511a221dc3c54cef961633bc36889ef0f1e305a677cd6f0dae35e43c7818a9897125424c809119de312c51089851a6e1b3c5124d378f1e0eb45144c4b8592076c2f28c4b0066) (ReplayFast.packedGroup 6 0x1374274872a8e271a6461946b38a66076c2ec458789ba129204ec6ab013914462fc9178813b144404e85870da20eb4358c6dd1a41161e288809d19fa0eb43698d1a8a7f0d4c9dc4511813a062c25bcc670dba30d21e4c41509ca12920c5c6d30da230c204ec5e5013a534c0c5439b87522ec21cbcb630742308212bc3a915b5062e353818a83d721440f5827305e5062e04e85e5271e125404883970316095c6758cd484af024404e84950bca53441cb85d5271e095c00b806900da036c8a08afb096e12ec25c898f1ed60f241e983f526e20e6a25bc01700460a1417b439b964a0e6a1e4c5e529a2005c57d806d00d217549c787390e7e161c1cd84b90e520bd21cdd14100d2019c4f68b1284af024404e84950bca53441cb818b03b64e3c24c8851025e07ac17982f501a6095ca5584b904860f4c1918a2519ea2d6409a8b230d6608b47a543978a1e1e4c3c187390e660f4c1cb806900d6036c4ca439790a204bc191872a8317179404e94d1092a02440c583970da231021cbc091013a12542f294d1031627bc2f2809d29a2076c24c8091072e008c00b806922821c4a1cbc09d0122126424a85e5271e53440ed839707a6062c0e68851025e0bcc17a80d307da52ac04984bb0972090c7b5839b26421b44572439b8fde22eca7594f4872f0d641a994f103d7214401980ad05e9062e2f2938f18ba31e463b8c4515ce1d4c2cb85e5271e31dc4c881cd10a20bd404993210f4e1fba097c8512766038204ec12f015e17cc04e80850122126424a8397106227cc3bb8a0f03ae1442097c12f0bca02740f5818b07920e6c3a593588793062c1e4839b87361ac429f84b68d631b3c491453f810a020c99b87eb0d9e47d4a6789d087930aec35283c90a7e27c44e489112666533a29fc53f075a249a29fc08501064cdc3f591f5299e0eb44e943c9810a267c4bd83c907c24cf43f543c992124c8c4c3418b810a020c4c9891f13f2273c99b932f299d04be04e818b079217943c9812f226617620c5c09d03160f260f786d10d9e28e20f7ca4b0dae28d20c5c09d03d6179424a81ef0bb2291c28f87370e8214cc1e4818b0e62234a0c5c09d0576264c0c5853e83df0aec0428083143a02445908b3315f6090c53486b111a607bc36889f483df1b4448d8a3f03de2732469c6d113151ac652a8993123e27e44e781ef845a04d41f08f4c83d707bc0f586b0896f1b3c4ff439b8d9e265a0f7c2c9013a021404180910932179435881db096e1d2c3c1839b05da12ec056866b006651ac46b88dd11b2234c46d813503de45a49d344b78d620f3c2f28495013a020c04884b709720e6c3c18dd111be2bfc084810b1b8e0ff46e7439b87361ac225bc6b103b6179424a84990592027404888df00662bfc0568ced098a016417c8107096e1e0c1cdc39b189512de0418749096e288c67a94e691bf237c36888e0957b08b41138abc9a6b08b48354d2b8906423a682c7790f05340e048803302be5362533c22d14cd21e643c86209a0302442a28547081e49fa67ec3ad1b0d33e62f78443269120962f78cf88a1b14942f785d919fa125424c80911a02075c48c85ef086a423c2a5850d02b2038416188249a0317bc29285d919fa2ccc67cccf902364dfa67ec4950932149404881d903b61aec00b8cf98bde10d48c8854b0b72057a35dc1db059214942f78aff0066029c22184c50a96042c35d4cf787522f32677c02f003e058a674c3b516a9338e1d48bd099c3007c1424cdb87522ef266cc437211d335e3ba8746993f1d243c8878298c7318c3104c8d8a5a00ca638c17b298531be310853d18c7088409693aa98571d7c1f1878a985308d40b14c178be622e445f887111224d0a60ac52f00651ede1f287b68e5f1cbc29e4aef86a62bba5afc4e90e112d663688f4e966b1d6c374878896631d9c2d6857c965b042c19f4b2b87520e645bb4b2787520e645bd4b239eae3dcc30d8f6c96331b9c3758d7496230ea45dd4b0b80660d6c580c52f0e8d2bf608c839294b72d641da8c60949f14bc0be9370946f142c2624a3381ee490a512c3a9075a2f22509c3b516b518ee3c9863a93df1b4462c409d8122126424a85e5013a02bc1cb8831141e07340eb89f30eee144648c80af01221444509809104aa28cc412805500b24eac847862f0da21b3c3a48b008a23246462180af057602444f7874b0f061e4451982f90622496c99d83f30a22529c89793ab098a16240b1812d084206c41c691fd264e289458c4a3384aa09ec412477793e6024424c84950bca02bc4188a0f03ae0e5c3bb82f904aa209413d89ef0da21b3c516c3a9177127be4f786d714430ea45db49ef87522f1a3bbc9f30122126424a85e5015e20c450785d503ae24641cb877724b6041c08593ab098a04b45108421039a0aec3ca87830e9628cc52d89ef124228b49934a338da21b3c67b4a2d8b2e28969b4882e944310dca7c49f38122126424a85e5015e20c44f98a0e94270be4188925b05b64cec288801d275618f40b14a0f8412081c2ec8533141e0be412a80551049283e48c925c93e70e5c41885e5092a12640eb89f293fb2d7c63b47778e921e0c48c831124b60b6c0838103003a4fbc9d581630eee1da43b389f7a96a07224f9c0af13e627dc17c49f3812227ca4fbc919015e496c08584c5086e539a4f9c255104a)) (q (ReplayFast.packedGroup 6 0x16f497d4a1d8f2217043bd49f38ed223863c894068e5f17b464f47138dbe2f6a1cfc7131a0627cc4708d87143a2c9438989f311c231141cf8cbb06a6312c397439f8e26340c4f988e11b0e312c1cf4c459a960d4c47089f30e26340c6c38c451439352e47089f30e2632ec6818d871a3a1d14622839f873e319a4c5c25522ed23864c589f30e26352c6ac898b13e61c4c36a83b715120eb48c388e09ab31c4c4f9898b188a35626a5c353069a35624c5c9f31a061c4c4c549f393e60eb46a54aef829e411a4f9c6d113e60d346818aef18ed36063b587470ca7194ca494d7d886a4a12412c825006535de0ec83d49adf10c42a54b13a3fe157a4f9cd6f188a1b444f9472f96260764295934d0bce0f5422085dd0c220fb400e80230062129439793ca9adf0eb46b74d758b464d926b8c3a516d535be3898d031a96355a6b3c76f2319356e29693b89ab30e941d68c189aaf302436a8d869a97340c607c6df0da2303a6a1c2fd27d134fe07b87150606207255bc59b0b1a2ada69ec75f0ec6355a69dc3a9175130d606688850c052c4e0168b1296332c6461a8d809a6f4e843c6450d8a1a1b3c36a86d1180d34ce9c384009a47053c2dd85469a430eac1cc83a914dd347e9f584409a3b179c0ec935117af2f5c2ee4d038e261aac681850d0d9e1b546034d038d561c4c368850c988b076462248d9886a2362680c15b041533f627f924c99eb105c2324ced81aa184a625c1d9189533ae296913c99ab0ed45b4489587462dba445c10904891ede44586208e271a9c3db88950e261dc43ca4c798a5a116420f4c5d869a4e62389c6a90d4e1c4a559c3b31565314e296874698970d34622d15b229d2cd62fc8b3498770f649c983d4986b1b946bb4c33886e12f2617c4e70949302e34e8c0a941f095450746498e9619249db4c29886619aa60ec3a5076a2d42606c5f3015634ca602c35907a52fb61d48a8097af139c3094bd580ce01a40e44b5995f60f4a599c06900ce071a592c34d02b60daa3dbc6a70f6d2c8e1ea83d7011e2bea590c08d011e0f5a4bcc0cf048a25e2589c1d508812c4658890e30c3a4132588c6190c2e4122583c61b21912bfe82590e10c36439a57dc35906b600ca573c08d01160822572c245040d2b8e102820901f6091254cc3ad15230e641d48b78941f0c4416a4987881e12924bec523298d1ede3db86d30daa1b3c5f7491f80c24782389c7130daa465246fc77920d923662f8814f0b72153244ac74b227114462c58510845317e411447b78f6e1b6436d8bec8f6f347c3708c0c8e27366436d8c0e8a1b143436d86d7180914366c286df181912de02780b0825f02743a685e326b202743a685e32716143409788d918ee317425b812f013a532457385e30a4a17640e6874d0f0631e446f87b70fea2254389822d074a18841db8c1d0bf2261a46cc12f0a1a1a9c46c412f8d5604ba48bc525284124261f191a2904b1db432a87468d77013c07e80b08b6b0ed45ab444187b20f5418d82d483d7037c1fa418b8e860f4a097c09d0a4a178c2ec81cd0d66532409785b503d6062c220891f0d761d343c1869909161edc3f887eb1136354c3698d271a3a1bac3238c2b27ae0aec5078c968d771b4c68a44418da624220f5c5b5025e027429285e30bb21acc0488499092a11044cc81eb0daa2f6a220c09d0a4a178c2ec8495093216d409786b3012211040f5863b87522562220d4c908821b5456f44418bc61104292854b0c7604b42a285890bb2073435994c90d76245c11687f5112a189431086d509e61314027815f0b4a2ffc2fc8c128d771b5460041eb8d7607aa286c50d013916d604e85b50a1b14942f194c90a1a176231dc50f0c7623248a145b58b6a0274a6486d3075a2b8a2dac3ad013a14942f194c90d6617640c5812f039a16d23dbd321122e024c0968a990a9516d636986d5185e30ec2da87138b124cd22dac97d0b6a4d2c3a9822d117222dc45f87ed1aa62244990891728ae1e2c312803f0f6d16d63758712825f1b4409785b513151ede26685fd01d61eda2dac3ad025e2382286c435104a142c2a5804f0989062e0c584a50062009400f8d030b6a34020c5c79301aa137431d94770c6d04be09794f50da22c42097c18b013a14341d6812e91a70d4c1f683d2825f125404888d306a60f4c1f694e5025d29a62f1852500b201542a54a5b8e920d4c3b48746944b0d4c1ed4a218be6462a4feca2513f928761d68c66941f0f749d649f9876a2d924fac76f286927ce36f8bd693e31b74691497b8bd625ea4f7c5f90f1127b63b4838e93a70eb457b409d8d4e02724e4c353132b1db41c9498f8a56506a4c5c6d518111cbe05282071852082204ec09d1316263c51086df07522d221b2c72f06c9264e3b7817b0b012646262809303e1263e04e898b0da21b541d48b46931723845eb86df18cd261e629934f152125ee2878636924f1dac230857c91c31b4447040b780a202da48fc6d3160d246e2f394d29223106ca1949098daa2fc2470c6d517a9237e5eb86e11869237602880b291b7137431b48d9875a23620c5c18b075a235a1cdca5b075a0e6a420c7f5108208b41ec83d3039a0f74990840101260c9c17a48d98d62361a46bc6d30da2346a469c3a50da2306204ec6a7013920c61d48b8c8fdf0ed45a947a78f261dde2f087828e63) (q (ReplayFast.packedGroup 6 0x533ca7688f911c625043a8805d14be0054a638a010a42157443d887f10fa21c4467888f12761e343c486210c3e12c41f283e70e22133c1189242802b533ca7694f7266e03742a7861311f22504068806b002a045c2dc88ff048a08bc81b4117a9ee53b447c94cf01ba153c3098015022e01ac0348a5f133225040338a011ede04dc1ee838c826f4e9474c939c822f297c06d806b137a0fd45054015a9ee53b447c94cf14be26644a094c71402242c29088e30ea201741b8876d148a112c33986710f12311446588cf10e222ac44893a7022e0d1c31081370029531ea6794ed29ee4cdc2dc94cf29da23e44cc83ab11fd4cde06e854f0c2623e452f89410e7a0344036806b00d25324884908b1faa2804a6388cf11225044492933911fe091499b54f7a99e53b447c94f0a9db533c4a094ed29e21da43b3948f29eb0e644c154f19332285ca77c76f121553b6a6789410a9e524c4a085f90ed226741cc89c0a99f0eb4a76894129de1dbca678982a9db01ac03483ad074a25dc1c6899d07ba231aa75c3e31351539626c824928694ce62f8933895df17c45774117822e044429e54d98b724e0aa69c0f10c4953463399128a99f17e44ce54c98a4201b4035806900ce422c7ea9109298e232c4678871112214ec30f842109e612227b7c941292603743098a1728ea2804010801711fe058c2e281331edd531e3a8878d0f120df433989bd0eda2912a56c9010bf223daa53c06d00d601a47dc8f910ce63ec2a49ca5f0bf2285aa47c9a90bf227027cac37706ea3e52a3ec165038d261603580690e861cec1c94941930a2502a3bc87112753a263b6945294530b34a6d49ada65a0b340c54985876a0ea41d08a29130a3a244d654758a9e281c500858b14511c7e38f82f8a8df1a4c85b546ba30a0a12a25c4cb28950fae10b83eaa45b0de4916468f8bea1a3a72cc0af1cb116f62f585bc9b0f179c6c34d238be2348a6bec5ef1af937b62f38deca723178c9c8542f823250baa32c76914394f4e01893d2a3a701848e9545780c25192a28c539084d50d633991eb288d4c360c8944b22a222a40088003261950ce026917ea73f187c9cf878ca84b0d441b554238212470aa10c31724b150461168620918f231c9a54ae5811a022c57254078116024426153ef811a02442ee53eb82fa0e4a9f4d0eb22ed4f5e0bb8392a78f1cf439f812a81f303e405a4915a25e24527adcf5b216a0ffc82553a18bce4e829dcc76f0b054ede3a1873b07214ece3f087aca75b0fcc1c753a38d221d1a54bc3e1152d4e8698380e0a70f034c122537f8a0250629b8c03303aa2c8a7aac52d083d05e60bc812a9ccb0d4c6b34c538ede314a6b0ce651ac12a5654a83ad1ea920c64188c38a6d3094c6b3536786964ee29adc34306d54d6637e93430e554cbe37c86c696031dac5805071811a023c1ec4ae5819e2b92777c091265d0b960ea814504110b8e17290931e160b8c83942e59dde0b7c1728f009ddf3bbc1709070a69f43ac9a4528ba5164ad42ed4ded83ae37b29a6c31105ad4d262959422a66b037c99a534386220c5c363533d86220b4a99bc22f20d52c1e5839040a66b035419b533384aa0b6269ccd39033e06347385331824205fa997c40f00651a3e269868ea64f1adc15f52ff8e8a0daa942c1810725088e325822299d71d2c942874b22ee33aa639cbc3075231ca97dc17b1ace4db4968c31f053d1c36191870ca563341c1ef8cd2a513461c1a58394a50b0d2ca11527f893212f292ec3b5076e2a0a926c19725110e561ca838ca47f0ed41d28b7aa40f179c29981d7240e30bc2ee52078bce2d942ec84a503ae4532901c76d21d61d1a8ffccf10bf233928fec40d227547865bd83df17092d9e1f18b66a32b315c8c5c3a9174933a61d68ce8a31342d483a82df213145e6875838ea2ef1dbc5805169875a2cea8adc145006544ee1a78351006543ae1aa90eaa25f01ac06d8e04a24f14ac5b2422384461b1a875c3570065438e0fc928ca16f0c8414f507b83ea07e40e545b5875a16d21e3c3e10f1a481c1e34ce3940a162c50c49f993f20eb46715055815e4ba2823c17b07193dce0a6836e96130f8458483c699070f841f18c829ed7165c6404f5b87f20fec8204f5787c20f0a551c3df15452fb65f683f907fe41325f6d0b707f6410a039c06500e52a5654a8ab117d93d5655883b514d92a7e54f83a107462a0254fca9f07662de27a9c3b7074a0ed45374f4f97320ea46244c8f87c60f846474b519a422d441d18a6c9e97047408f8746964b1d4c5924f4981aa091263fc23501c127e64fc8c7e9cb317cc2614b658bce175a593cb2716c9373e2f3938e8447088c179871b1b9d088e34e864b0d9613a411186a70e15088e37e8317282e1aa411183ad075233dc36c8b8c844709e411186d916a60ed461c422384f2088c63d4e3584a2203a70ec3e10515381603483f3071937ce05182069bdb14cc2ec4d618eaa35826e7c2f705e6028c18b833e872f30741cb4da18c960b3436381d907ae0c8c9684a918742307a1cbca91072d30761d68c1c804b005c012806700da111c2444d9ba6a2535429884a49b1b05fc2c14d89a46612226c3c1d90bb936160f98c3a952b2ac454a4d5981a60fd26a5c31507e9340e2df926a9897242c4cc4c458eba2c4c3c44b258eba1d7c65545bd8f22) (ReplayFast.packedGroup 6 0x541ea808589025a541c0e554f3a9e63132a83d5010b1204b43a4874f038a541ca84817b072d54263a4874d0e9e2e3c69783b11879541e29c84852a1216243c0877d0c7e1d243a79506aa13120470b55078902391ca82c61d0735540e30e8e2c9a631d2c3a6874f1a622e441358c3eaa031d243a78a94a9ff1b5c63d54fd8b122ca470c86190c3a3952a7dc4bb088d53e608382f898d71d243a78c6aa9ef1ccc39c873713d6264c8c6860f063e4f2c1f94c6b98ae1d243a68d2f026a2c52501c17f005a0a92494c12d0f021d243a6874f15ce24a450149eb8e661cdc034806d0b05260e1d48c6a92271d343a789eb122604d44c154f58ca21b1aa78c2cd05a20a0aa76c69729da0dfc3a354ef863e467c8a783eea9db0c7ca1d54eb9e9600caa6bc2c907b153461a78368a7d34fa4019542189de5082a67c49d29a9532610a820d04323e325fbcb41065a2fdaa63c52329631dbc0bd858296271d74589878ca95b14843ae91a30bf2162c58940f9809203e2a54c4ef26414cbe328932ea92b1c6ca5954938236047c2ec548f8be2152aa3ac6f926255156047831d2845513e1858292a7671364a6b538d863a0b6a9b4c2bb039a0f041eb8cdca6cf17bc2a6491d923a35aa99ccead1d4a3abc26c8249080a50d2933c03b24cd4cde01d9222a6430c8c38452eb832606940d48e70859f1c0416786c6a55f4fb416952a5879e4a4a948c681053d49b61088f78a4cf0ad4038524b8812134422752418b6652a2918c3490789476e04380851da546de26784d91e413af61ba8ebca21315548744b1181ea4aba57fcb1115fd422e948801b23f5421e12d8319053941ae447804d01a6471a81bc12103013dbe02581629e8b04041224f3589ca10542324e99a63a113c702c00d002647e269ac31724961612671d48127ea19aa625c6db0daa1bc2611c4db099e187a5f9c4db0ded2f5624e87a091b7183446d85d6964f05ec0e44a8782aa0dba542c4c909f5286689d803302820daa506c5210b1a21d429e4a0b86964da497d4a0782aa16e42a4415b82b64612502c7410bb2177420e8c2e93ab27543c649a7934e2a1c2cb8a8493af2fe460085991519269e2ce859b17e526763a7936692ef17bc26247318e621bec36249458946175a492c34926420f7c3f591f50789245602c8eee920f12e49c6490185fe52c247ccb2707520e8461148f7811a04248ed48f584021e0a477c0f724cd23b602f923091c709fc9bb9160911f094c14e41e18072044c0f080ed03a24ecc911487f86f24baa43dc4d7258521ce265882f8aaa4b0a3c4c10500ce49b2388c08f06320382338c4d108121132320c2d705a6098c362413b807204ea258c21d25490f963609240875f192c363439d8bc6525211fc0d100d2019c2dc81c9038e053c12141ff81de01d20e1c7b12445017602e801500d601a41d681c3074a0e4c4bb41c381b601ac1d2897706a6381209bc6512659017602e8137142e070c01080170b6e170c0b141c3826e285c02e90870b8623da09bc941026e26644ce85f911f104de09b839d075e04dc02e801503fe0374309894111f2523c4a088f90bf2061c0688945047e179c0e1882f10e6513c2db8a04875f04dc0c3805d1282008400b8163075e16dca4943af826e005447c81ff933207fc1ce89bc83ff036c035806928aa0e320e1c06b00d20e341c983dd0e8a0d4c2ec89d7039a45ea09bc137002a070c0358069189624541a983928387170c02e4137875e250202ec0dd0c262504034806700ba071c09b81c303fe0ebe47f94ad11f107fe2c98d38838701a403381c7210e23da09bc06900ce071c09b88f70b3a34e209bc06900ce071c036806b0b2234e448094ad141a44248458fd51e8a53448db411790a645440b7405d838601744ce811711f2190208bc941022e03440348067026d070e02e8a19133a04b406e8613002a2504035806900ce008400b8ce3140a05940b193a710e222340e4822103e607fc31085d907321d141c9948e80bb037430989410042005c02e816502c6070c2fc8a0d11f251d40348fd500d6422c0c3806703920ac41bc81f303fa40b479a80e5006e49120e1c021002e01740b1816501ba184c00a89830bce01ac0348067039207cc2ec874507260e644d44137829e0f9202ec94101ba184c29285e30bb2070c47c8137141a01744cc8591075e241c8a08d34875f01a47ea933903e612c4476405d941a23e429285e30bb201a41d683af124a017499c81f31faa23fc258c19120d50ebe0108017075d0f9612181c8826f23e409b8a168387250401080170bf2260c0e183af83be057c0348067228207220e1c5250bf2244c99c8117875652b200ac9410e7a005408b88f90ece070c1d78d23295a164c1d58982875f045c3b388f912821da4a47801519c617e4a7a41c3822e036c3b483f50ece23e400a89410c321624034806722820f940e19383295a338c1d7859329d63d321f2d141002a162403480670042005c0e4815e826f0eb44c14117826e45044a08015022e16742cb85890042005c5ea815f270623d209bc015022e1cf409b8347928216742c88589140e4ce447b41379282005408b859d0b2e1dbc1d289a722da23ba08bc999128200542c4806900ce045c8a094ef142e164c0e488fe822f005439e94f100bb16244a094750b264ce447f4015a9ee))))) (q (q (q (ReplayFast.packedGroup 6 0x8c19a870f0966389c2348e2909964b5427e4163962237c40b182ef05d61c3c70f80af0e3611a47108e269c3f2c440368df102c60bbc175802306661c3c70f80ad00a6389c71084ed1131388671087350d8e38cc1e484cf1c56101c7164e1f962201b46f884f300461e0419a8333016611a425e84e511312c4638d8b109c17013c0b24b119be20bbc71484cb02c60bac7108023066a0ccc3878e331c462c4471586b70812382c2538e2509f5382e93e901108fa1a840fa81fd1c5e0a7c7058de70342387c01c811324461e6c3d64b1180a61d2c3a68b109c470bbc1758e211c661cd43638df11c52132c27981630116008c3a483330e1e389c2028e2d1c56388c0358e1f0ce654dc7424e239c46139c92c4e2d89522a1435b8e2590ca216c2474e239c661d3c7188e231c4a53741f9812f09e1388e3a4874f0f0e27e26f8c2ef0fbf0c9c711416385de0c9c0788e2280470ccc01180ed01ca384c9028dc68047058c393874b0e9a0ccc16e80231c5a391c90282e900b254fc6ec944d1cce4ff2011c16318c21d343a782dd0fbe53ec0118e171ba654fc45a81df03ce52ac6f852e195624ff2011c74b0e9e0164142825300461d34174944d088e129c63082dd2a7e4b84a5593fd1b8200e491187b510da551a970c74b0e9a513422384a705ba077c45a8dcb2a8e219c3d792e0aa930dc446055478e1e13ec2639544a9f71d343a78e131c4e37240d288b503be079c6f394e380ae05923efc1630e961d341778e2700a61f7c588c40f29f51f7e0b182ef1c4e014c70981a518c21e043a6874f0e6e1c3c71587df244600e46f3816503f217723efc4c90f6a21b4a71847d1c5d058e393833305ba1c3c01e95472a920bbc71681a524461ebc3da886702c62a14715416385de06947168c610e1e21b48ef81631c61078638d86c682c7174c705820d0e9a1d3c91181e10f561ec46f387df0ff2013c0b2816303be2c440e88e2f022a06c4700554985ba0ccc3939547007a31843c0874d0e9e1c3caa48dd91b9254fc91187b510da477c6ee8a851bae174c6e28207041a0784a558dc0950b12a4542554b8e6a377c36384cf185e13ec2548dd6aa93318416e803d2a9238b497a87bb0f5e06949115549807a1d343a7953f244622d43d681df03ce1ee4a5592f51bed551e01e87490e9e384c70c92051b8e4bd43dd87af1562488a93ec74b0e9a007493e55458e961d3c19a885124b6543e045952705ed48d68a887b100ed34c607884fd246a488a630c74f005a1d2419995010d420a7caa2953884d71d243a6874f04d631842c585911891318613587490e9e3184698426b8e961d24a878d310b1a35cc1358bb0aa1f1d2c3a4874d0b161644a8755398e661ce43a4874f2a7153f659494fd07352ca63a4874f1ca62ca41cd554582ee0e5aaa1c391072d31862c68c60aa834fe49fa82f6a89b00c400f944caa7f1d24a9b553d86e20e5aa9dc1b72a730e4c1cb55378e9e2ac2a05c7c328ae00442264f959f2a502aa98d5332a6154d61f083e3190954ce117822715ad54c653b822d14c554be9fd80e099cf049c0ee4ca5994a0f7c66f4cad99ce0f7c656552d8bda08dc681552b829a2b9a498c3ad126114f6290858d0a7954a64a8918d1291549e00c8029050954963b88a94aa4706041c853fb81b2024404693faaa431dfc572551f8116023c17b551d860e474aa21c091011e510aa8dc6d70d9e28f48c68a50a597022c04782f4a0e34b2c364499b81ae41c24aec99b12b9546630995178bc217724cdc3a913355456048808f0d9541c683883f2aa1b078c1195509a3da113a9bdc08f011a4dea48cc2f705f2246492d5507805e14c40ee87a0a9ef0c540704b5996460b245ac4b238066076c59154f3892a18342eb520b859a0d6c0ed83d8a31b023c04892b6a3070b34a418e3f85ee03f40594c6ba29e4ddc02a94f096af4fe4a4086c692531644a83413396ae0eb45ab83632a020d1c3a483a9026631ac71741339c7e04cc5ab83a90e6204b43c08135230624a410551838e922b6a494c74b0e9e24a271fcb570752540409983470e9238fc635c5af17492d5ea8081330e921d3c5ab8c6b18ad38fe71f83ff1c3531ae09687490e9e31aa5abc1332a020ed409687490e9e2d5c635c39702f616bc0e249eb85d61e92494c2ef0501228e90588a2826704cca80812d13d654040968235047616bca7947318e921d343a78f4e8267460c494918d0e961cd43be87490e9a1d3c6978c571aba31ac50b813315761b446b294f726b21cc463f54f78e92460c3a58d5d0dae35a28c1c3ad2a0204b43a4874f076a0e5c5ab817b0b5e1ccc39b918296a7108c5a9518d8e924634a7b918b875a462aa7bc7490e9e16d462b518d820e04b43a4874f152a27ae2d789938e661d243a78a950e720e5c8c6806b26c253dc4c94347825a1624a8095072a1a0d1c4f58993932653ce3a4874f072e090c0bd8101038d264e3c087330e721d243a7873715ce08d41cb817b26c246344c98583063e13ac07049ebaa1a1d24489c74f2a1253cc1cd859723150d1ea8685890e921cdc4f58913068e285aa79c7490e9a1d3ca798c3caa2711742c15511822205c2711ce2d0e4e388aa86d5072a0208ec2c487390e921d3ca86839729ee4d82a87cd4104d62e62a86d5072a0208dc3a785b518d5542e3a4874f072d) (ReplayFast.packedGroup 6 0x540a3d4c77d04421e0431f87490e9e53f2398c6a12a8112d61109501096a07221a3c4ed068d1c863a5874f04a60a121a3d46f0d2600c42324225844208940118dad068e38dc39987390e921d3c19a8397072601fc1278de904df09bc1cd43478e661ce43a4874f2a762a52112c22100461e043998739066a54e403483472a02542caa284b5071e340c26380d900c61d243a7870f073614146dc80f50c3636f4273914908fa36dc6df8db3011212a41868225248512d603480232a8a08843a4874f1b76093c28295051b710d1ea9c806904421d243a7833500fe093412783471bf20e6c30e95450a0a37da1a3c2212a720934127806902ce1ccc39c87490e9e0e5c1cd838f2a8a0f741a3850502650d1e3a4874d0e9e12d41a38ce88a0f1ea42af44b58e921d3c3988347a95a27e2137c7490e9a1d3c1a3892904cf162c7a7424f80d21e043be863f0a0e5512126c7490e9e06dc54a41e7841e15540b9413d8996527a04ec0872a39008ea80874f0e9a318404e813d03c60bac04580230e920cd419982dd030e0e5c15b824d036a4b640bd81e703be07d411b81631c7a37e4708824b23624b943e887fc83cf131c15b803b0f021df412186150a0e18dc275824f2022129c03b94450f5a1fec0f3424f80de1222126c74f0e920e5c3a681e3011601bc3c087330e721cdc1c99255049a50f412185d7094253cc24f8b10849b1d3c3a4839706e20adc0c3803b03ea1a8414f8077048e1eac3d687d30ff646c46f091cb1bc5078e0fe8e0a827b04f43c08d032a0104f604e82eb004600ec0378c610e921d343a7833505ba1c3c54a82b70736061c0f18e0b049e07040349545098e141403b87ad0f6a46d43fd886d03ce03c427d84a7202208b46f2813d1c2d078e3a78749072e0dc454a818700460adc04e82eb007601bc16e81df015e078c12681c103f2099c125826f1c1237fc91a91ca84df0adc01d8749291a1eb43fd826f04da0eb4135c6dd1719099e7068e031c2a03b4922424d830e0adc01d81b100ee1eac3d691c9236a1fec1268deb2362003c95e424d86e20adc12591a7236237a46f2838507f637ba0f3ce3b236637da0f1c74f0e922a540118397013a0bac0378739066641ec0e483d902f6058c70d83fb07e6390a0b1c74904d6244a04ec0230076099c3c0877d0e921d3c19a82f7013a13cc078953f24461eac3e981632a02078c15b824d1bb6093c0f38dc70c7e54120f3d501046e079a127c7490e9e2b3c1d68ada83cf1d3c3a4839706e25404279826b026637040d682431b8607cc0f3424d81e200ec91187b510da1eb48da874f0b5e16fc02e824d1b8e06ec0da8dc11b86044495e424d81e21c3c8ef83fb1bba37449de84c709ce11f427d8dd70952374a0f3d1cb1b89078e0ef81632a0202740788023007654fc91187b510da1eb43fd91b509e601bc63087810e661ce43a4874d0e9e0b743878397056e078c2108a85098a375c09e8dc102ca0074350954125f63cd41c981b1091104f63a5874f23620d8c0078b5b16a604f20f1c1df0e921d343a78dd329c637048d883630266003c127824d027a2d8c29087570b1a22ba0b1c09d01e254fc16e84b527f902763a4874f15621d243a78a950046099c17b8c610e9a1d3c19a82dd013a058c3908165003e015c6e480e527fa22d496b87ab03ce4f643938e1903c6383a0f3c4a701ca020c02f87810e9a1d3c39b87271c82386470f821103c62c4470786c10ba6395c72a830f09b621620b1c1bb035a079c0b1872183be22d46e441638e9a1d3c0b2801700ae058a0f3c7330e721d243a7954282c71e043be93bd0486141c6ec863701ca4ff42738e1e813b008c13382f700be318419a82dd013a37dc6e0872101ca22d496b8dfd03be1eac0b18df11bc9058e0ef808303c6378c9ec8def04220c3c42c931b09b637d42e98dfa813b008c13382f7066a0b740b1809c83c315541a341638e9e0d8c15b8505125a496a04ec7490e9a1d3c6ec88b503be079c70c824306c604cc15b8b6316aa16fc2c68e528047027407881630fbe0ba4a26874b0e9e549c01183330e1e0784a8081871b9a372c6e992210f6a21b427d84c709964c5492c4dcb82c61f7c174944d013a0784a808dcd030e03c43a5874f0e1e016414282531b961c6c6ef84cf08d213ec6ea88670ce647b43d7923d114937363a5874d094e3734710c059088d3736253818701e2017c3878dd3095248846eb87ab0f6a21b438d884d1b9a021c39a86c71bbe552c1e484cf061237746ea84fd10b210142fd844c83c3027427981630fbe0ba4a26874f18c21e0439a874d0e6e0b7471084c51c4612b42598e452a02061c45a81df03c22c42711c0f10e921d3c9704e2181e21d2c3a4874d0e9e016422384a725c102760b187df05d251343a5874d05ba54fc04e8059088e129c2858dd901ca4ff270fce47095e393a04ec1631b9254fc16e80e527fa058c04e8dc98e4e376204ec4a702c61f7c174944d004631843a4874f066a0b746e4809d1c3e12bc7238e390e42392c55886b7061200dc91187ab101a210c15f80131189387e7279501030e22d40ef8df18a2a090a04ec7810e9a1d3c39b8c2f0b0e2c4404e85d903be4bdc45a819f1bed3726174873503c12c46617809d03ba17623efc7df02c6372401b80e52a02061c91187b510da0b7445a81df27fa)) (q (ReplayFast.packedGroup 6 0x135c40e8eb6916b0fe4755457f854e3a9424384811d6a3ab417f819b055a0de42428eb310e6214c42a9151235a05c4007828c854f0c9c0b18eb90202019c22483210d024fe414f82a327ce121c753801d00520d5475182f11d6a471c8fd82df1d3a0acc2aa8b430afe45249b0416396aa1b8c5fd8e9d116a3aa4153818718063a9418184d90202120475692c3109e214c8f691e922a2219c0b1837106ee421c7558ea7063e467c14e8ea3048e1e2616f92632411058e033817102e61f3410d821d011a3aac75b831f0f12038475984e702c623ba601c30309b22b3c33983790526201c405915110ae519c0b848b596aa13642408ead2586214c42a91ed22a246b443388b5030e300c752830d0ce60de414a800f02e1300e2408ead18060dc41bb94c11d561a8ca77839698070404a1c81731d3e02ec10e808d24aa3adc27384e124ee3ac4759870f150922d6240810122ae471c751801d116a0c4c91c829e916b112475282a926710a9e08091c7020212047568b5509b2019c00f804d1d460a9c75284871d6a12149618eb3109e47b438a80f723d2219c27d84fd094e06f430b8eb709ce30bc38886af27623a9a153c2a7116a19cc42a91ad28912fee44f8eb9020206cc24084491b822fec754915723f63a8c00c8c0301be5222601c06724aa496c752933911b63a9a5fdceb909b22d5408081b309023ab4202844d23da219c38a80f724e52d562a78bfb16aa3a725fdc55516512d5608081b30302006c8e34b538aa22ca62438eb48de703c403a447f89b222948f3845308fe3ac42fd86f31d6d205e18482bf102e1bc2235c409080e3abc2358eac9623021ca344acf855e3974558c81f113f1214759481f855a1c5407b830d0ce61364558881f113e312c1984ab18ce613648f68805089e004ca234aa381ee0c3415793b2903b13442658eb11d6602443c4444185fe018c8fc87c7103a091c128888705ba3a9c378834122c21abc1e584409543000400592ec952f48b474e49d780f239724d3c1852856048c34448399d3a066492846f38ba63a7c10b82151d563a7418f838507e911fe2048eb1080a3ab4003800d08060c0c38a80f7099601943e487c7248621b441c8815094e1b4c37886f30cda19cc752847f1d6e173c97e8ea32762268e9fc8ea688ff03dc38a84fd0606185c3c38eb51d5611fc18f8e5d27ce23b415a8ea293270ff4755492987fe3a82489c86301ea455c0db8eb5027a1c3ca5248db89023ab423b84851d5e46dc339840523d60e8446048b58ce6101426c84548ffb133c07882b90e2a4b7c03c467d8cfa268a3efc0a304151f461b4918500aa05823e5ccff07be331a3d4ccc107be33ea3cbc3e307c2321a2b5c3e307c232222b0c56b0ac21d1a2b7c56f0aea463a3c0caa3096914167c486171f1912d654b8aa088bb117473d81971f1511760d58e6c86c7323c958426f991e0f84a9a83e31ed5093e6098c030b2e2fea126c9a713ad08ce2bd8746844b43ac9b641e38ede16020f0c5f3097906f60b18f67095e3aca0b1c4b309523ac209cc30111d904ce078920d1509010e0c881728047008c0de950b06e21ccc39c804302660e4c6d680692a8a131c282871b1b7e0c3409c84eb09ce36d46db86730812113c42a91ad295e50b46d582e91b5d04e66dc8dbb0f021df43a4874f0c6e36f430b839a8267010c1128023037a36a4630833506661a846dd95010f021df43a6874f0e6e55049fa808b03c636ac0e3899302c6236c96c4043837a008ca808187044a36a4a8587330e720ccc0dd81b51b460e4c03595450a0a04cc2398db5008636ac35093f48087368c1b180431b4a0444030855b1b7a50f427381df1b6e1a8409c808908120a7c3e582470f2d06f63a4874f072e06f411287490e9e2a5424381e10366093c6f2826f1c35078624384770e9e1d2454a81bd0e661ce439b81c50726160c3d481e100ce55141b881bd066a141424086a12a8208cc12641e19c5e380471481e11bcd08ce3a78749152a08dc0b18df90466381a126c7810efa4c2c121897b09ce12f2119c11106c6010c3a78749152a061c0ef81f5046e04e40b187cb24e238420dec067044a31843c087330e721d243a6874f0e6e3dbc0dc81af037a340c70d839707261ea470981630b061174aa242258e921d3ca9e8221049a1f44a8081c100461f44a808187049a36943938db92a1612d4112806b18c21ccc39c833506660e443ef86872a820a7c1198031098e16bc23247df8e661ce412680230fa2542ca808391030e36943938db9044a01ac63083351b6a132c1198731044908ce10780f50e9a1d3c04582eb1c1607e46d781df1b4e021c08a91cb23a6476418487f71b7e08cc8a4861b1b791f4624384b48f530134390424d896a0894011824d2a160e141fd8db0896b5404393877d04421e0431f84b5044a01ac3d487d12a160e143ef47d18e921d3c03d8721072e05ec3e847df8efa08843c0863f096a1c3c7218e531652084407a9545098e13ac27784e71c9a120472d8e5100ca392418780890952490a3d4c221096a0894630874d0e9e0cd419981c500960594390951f0e620bac0578221038a012c390877d0f0218fc39a87330e6e1c3c350829f006249f438d86c708ee160c3d48c2f24aa131c3e88e531c9a38f47248e5b1ca203d42028e2c8fa31d243a7839b02c6) (q (ReplayFast.packedGroup 6 0x1e43d587d3256538a69108e229c2303c407a8e109c4f11dc72e4e2388d23ab270fc2b10f31386e174921e9c334fb416d4e1785b638561de81d29c2703cc0778e119d42058c72e4e0f81de499a706c687053d382e0cb8e5c9c13064c7504e078fba215c2294e03832a2ca2700d15302e5181e2a8887b0c0e37fe44288529bfb065c74e4dfb8ab6114a6fbcdf71d4137e6174833a9bef0ff47544df585320c7c1fa4df189da11926f7c3091d720bf475486811b8d37ae43687dc9bd3058c6f3cea108f30e1423c4de5a7ea378e15b8ea29bc3041c96c4ddf9d6210242494b55870a22d2023c047080a03d4265806510ce21b48f688732586113c74e854f0cda4fe4753808704960c243ce87c9021e37540c2457f82c624a219bc4811d5a10141b8831f103a040c0b18ea11b56064c10780670dda3ac4227885322a205cc2ad9277066e3adc2738850854f102422741b386ee3a720b1c10108ee3abc0b18eb9036649a475441b38366132c44f41b389023ab41538ea5190e2d54961857f10aa3a748d6908b03660dc49e894af1d4511b62368eb29bbb15540cd81729bb70ff47504dd98782074a007c21b00c20df46eb91f123ee201400782949baf00240058e9694671c545194dd5841e08446e9ce9d1ba30e147554dcb84960c14155828e934f040c72e803b02163acc0718dc10196132426584cd099e3ac47578eb71d7215dc79a89a70d260dc415b922f1d49371e0818e5d020e3a840858eb301c6034c6e38ea51b96372414f4dcb81c6040c72e81071d42371c75280d31ba23abc6e5829e9ba3041c75081031cba0644107808700be042c75980e301aa4c342ad93370a9e3adc3d587b50f5e21644368da706123aac75c92b90e1e373692986129b97038c0818e5d020e3a840188191041e017c06a84650a9e4cdc3d587af0fa6369c0b98eab06e235626e4cdc10992132c2668eb11d5e3adc2b78f349b8f083c18292869b8b061c0c8817f1d391e2617e87889807153c2ad8c028273087410c82131d3a3a7c7509309027239726e1c31f1b8200b40938dc30e8e45dc3b582a49b8700b418f868b053d36fe2438e5c9b7b21343e98dbb06e20e1474e819702e536ee89691231d5e36e633684529b6f15dc75b4635899a18d26dac6c12a3136ce9438ea49b631abc16d4dab81223ac42428eb31b5311dc3768eae961f19b438d870a8b3f019c08180e088f30fec755440b9d6e102c2a88eb5036a3a8410991c90c520dc40c3805f01c60fec75583851d4a0ac403c87b510da11e442c800b051911e607180d501a23694759861b23be1b6427c440b9d6e05ec314884d08163a8403781cb110611342028ead0b3e11e4759459f8426186c301440b830e08849e28235047606d475a86170aa22c3ca2592c3089a220420594130b3d369e043830723e118a6034818706e2131c2388e5d0c5236ac6d48eaf09a213646d38eb11d723a94048832101c136a60bd8da91b5f11bc759462988e2397405f80cb02f6061c1b886291d66132c26484cf1d5e3ac475c84671e6a3ab4336869324423a943d582b123920a4a314c4c702f611b475784d70c523ada6d6c46f1d5d369617f83051d5249847534da389c618a6314861288e306cc6d18eb31b4a3aac2388eaf09b220741918eb89b4705ec03484cb0992133c7578eb11d72024420a8f351b461db4349807b22f136ae0bd8dab00fa072a6d5d3c51b53132c26484cf1d5e3ac475c867f1e69369e05f80cb098e134426c8eb11d720244070831d062e3a9c7548251055e4a741464da587f63a826d1c091099a133c75b8eb900fa452267fc1b5242d33ee20893ba96a701ac6e0926700e23a8c01a8253007a00cc2088eac9407061c0d592171d691bb607a840900ca132404480670dda3aa46438a0310ba219c8f882110426083c1068eab1d6e3a7474f812116a604f4644ceb5036e485a5a9c08d09921c3c38a8eb922924ed4542c6af09251bb607a84090992019c081848127922d4c75b8c890dda0844107820d1d563a7474f81b7011a3ad48a492c51d72219c8f68671089e153c33993af070a3a92376c4811d5a040c07a840900ca132404486ed089e47b443391f1150a0bec8dd46ed89024f240818b2901ea102403284c901124b14432886310b6216424782fb0dda484c75c4c8989024f24756810301ea132424391c71d6a006c962886723da19c4439854f1897060474e4b5389024f2407a84c90c3613e443391ed16a619c2501c4c901ea01940448c871406312c75b4a03899210248f6844f0ce2153c402806714060844107820d1d563a7474f808d275e0dc41c28ea50ce60ab48d38eb91d4e45241e791989407321c0328089099203d442c8863090e03d42648eb514064b12643c2fb05fa0bfc1818ea71d4a3ae412d92909897084c30d885910c6132c27c8a0389024f2209cc0651d5203dc15a803b00ea1eac42691c902723a9417f824915460a3475c837109de13a475b8eb127ba19c410e82190a9e3a749d78e9e82733aa407b82b5007601d43da886d0f6620843d5884d098e312c3368c611d7213bc2748eb71d620224338854f0ab6154474e8eb5036a280c81b83851d3e3aac10b813898c33aa415a80f706061c549fc833105be3a9a625c4c701ee479c75884e91d721c5423fc47f09f9300e0c28e9c97f73a841ff8ea8903b) (ReplayFast.packedGroup 6 0x30c0628681054903160958eb9018637041ab83370a66031219bc0c305f600b414f412b81860bec016829d06123a9c1818ea9061e3aac0958eaf0186032c06380bd05f6043c0168371070a3a7414f866d0922397424283371d6512460cb8e8502da3ab48a8949b0f624cdc751412b8922030c6e0812b1d62369475c830f1a623aaa6d2c02f005a4f0434986bd06ae3692698c2fb018600b43f4812b1d6212441848ea70d86030c6e08357070e14cc3a3412b8922030c2458d3106ae36d4755838502563ae41818ea929021b12095c02f0d2637c42978dc3025536d61ab8491018600bc6e0830f060e3ae475386930d7e36968bb8df09a63030c17d802d0fd31a1c152449181860bec016829d0186124475c83091d4e310c1878eab079e00bc013802100362bec1c2879d8a6604aa345c17522a619c2248c0c305f600b494840c58d164e8a061c2fb0042009c0168ea5061a0bfc1828eb91d523a9c06180c505aa214438440c59d4a0c14753830b1d5603141e7802f004e008400d8afb01860c3475c802d1b821afc2488eb70f3a14bc585857902551e762998db489233a941828ea7061a3ae43608eb10d5e0c2c75580c5079e3a7c1de82ff1d52009c17d80c30b3e397401094dd1d4234c475980cb021e537c3f187e90f5e21842498491000e10249e48eaf08ce03b475a40c59d4a0c2c7558305239a3a9a061cea506163aac17d83f3061a3ae42748eb109da3abc20484ef1d6e00846988eb3060a3a9c17f8ea906163aac06580c50186043c017801b004e0ef457d83cf1d3e537c3f187e910c2124c24686af1d5a528c75182490f3a00ec2408e5c9a630c3475c84e31b49222627486bd27bd180e30b84cd111211a47568c350c05220e72e8617099a38442348ead244230d43d588830c0530d603686171c22087410c8213043e3a7474f8ea11d56023409081ab24421ed44368e3b082a1394a6e8ea9186a1184272803d0c2e1334698870f0e2a4a8c75c4c3588ca060433f81870ffa3ae22b0c05f00da185c2c484cd1c2237048f888590f5e218c9108e3b030e0664048841509ca30d42a784650ac2060c33c801b0a66480a432cead0b1238442798eaf091201942a8816325863a848f6821323e1158602f86171c2247c461a87af0aa6488474e81870301097e4328dc10ade3adc12e825f0ac23ae412d8ea70612021c2678e1108d211dc7568e5d00be14ac8c7857b1d3a066410e91a52441389626784f31d6206f471d86b7080e3892432c03108ca3cd46f884c709d63ac475c8eb710ca3a9412d8ea70d6e11cc23b84691d6a397475693c90c2e101c71291e490cb13ac75b84c708e611dc2348eb51cba3ab49e48617080e00f48f2944510ca0aac42d8ea3091e0954720c6b71d4d38f626784d909aa3acc7578eb1012222b21a3c21b0f5e01847088da71d4e1eac004885906160d1c75249a387f6041c75043478d024fe2021c21b00c238440c88de51c361eac3d7884d0fa6010c0b6854f001200445018eb9068e3abc26588a51b4e19b44d14e1b9c22488a6f2c21b00c238440008007000600ec0b68ea30fba47649fa88570cda229475786931d72280e267830f23e11e6e0318251010e38441588375235e469c74f880527b6369c75b821b1d3a048450180788cef3a9c75587ab23920ac496d42bf8622386a0ffc2af03fd011e30d82131d5e132c15f866d0ce63a9424393f51d6a3a8c30380470dd2477a15fc61b04263abc20284cb089e214c44284871d6a1544301405b9d5a3abc20284cb00ca024470884e7057e3ae433b8ea100b6019c081859f24aa496c18a8ea51d4e3aac33982112a12369a02dc09109ce0afc75c86771d423abc7568dc11cba1e6c33686731d4a4fd418992551d46016c9fc94c1053e3a9c0168dc70b9e521474e479b899638440d28e848cef3abc2658e1102c6041c72e92551d4a19cc1868e1e857f139c7578ead09e60c5c2cf8e5d09121c6c33b8ea1020e378492a82bf1d3a491c75246778e36139c18b859f1cba132c7088dc10f3619b4742818703223a740348569242e060c00d802f024a19dc901479b807a101426580651c2252cc95c8ea71d56021c108830711da47c43e087af2442061c0c88e9d1bca485c752810f0f3538ee70884f31d6206f426484f890230c5c8e140ed81da069c911464989b2192410f821d04263aac74e8ea1062a20443368e3a90230c5426c88111c77041c7088dc129120cfc0da870f1d6a154430b913f08a520463398ea5070a5302324ce1109b20194184808710b21eac32488110ce63a949fa8ea30076379403a4811810e0c2426c864900ca38443e391ad0f92215c42c87ab0f3e22946fd8453000e3a742a792231bca061c7529549030519260328e110f92215c42c87ab0cda1e7c4528dfb08a6001c74e854f2446061c0c0818306ae049415b86491d464614a5f433b86124c9a15fce110cda38ec72e8e3d1d4a0c4c9fa93f9284e0a7c19d8ea31d4e13bc273824705ba00ec75c8eb106121adc15f88110f5e0adc03a4e3d9c76397433684cb1c2201943398eb909de0c5c38392b90d5e3aac71e925b01c23a9c0468251101e3a7a71ec30b00d23a7410d92869c77058c7508dab0dda3ac427392550b3e3a9418b86731d7138e6a2b844c9c6f1554a054e3382ce0712718d2211d5938be0ca8eb49c57)))) (q (q (ReplayFast.packedGroup 6 0x8ce1158eb909aa009c01080c501c2038c0e88eab02563a9403181211d3e021409180c3021e08cc757838902fa45641fb8eb7077a08648e294de871308cc757822b1d72135424582d5004e008406280e101c60744755812b1d4a048474f81250186043c01784650cda11aca8c8eb6846708ac75c812b1d4a19cc28d422b85aa009c01080c501c20744755812b1d4a04840928123005e370430286091d6219f411582330e8e1afc1fa8ea706e205f48d3880310b60e22115c1d104563aaa33ecdc1024604940e88eab0c0a1824758866d0d12146c75746098d7a08ac3a3460585aa009c01080c501c2038c0e88eab02563a940928123018600bc6e0870d0e1219b4344870f1d5e146c75884a5094e144c91d8eb306e2132c27d92970525146e16a80270042031407080e302563a940908e9f0186134474c820d1d42058c3cc8e5c88d7018c042821923aa03341b887e507ee0ef4a6f43898d5e19442498df108123aba16ac12b1d4a0b54757847709210b5601380c502563a9416a8eb9159e3aa42cf849085ab048c09280c51b8204ac752867d0e161c6c1568ea884570e241fa40c582563a9403181211d3e021406184c705aa0314753822b08d63abc28d8ea711b61242235c22b02563a9416a80c51d4e131c03181211d3e021406184eb09ca13b475b8eb11d7208643e48861118a11ac248c2b11cb908ae0958ea505aa031475384c700c6048474f80850186124475784eb09ca13b475b8eb11d72086435b87c910c208aa248c12b1d4a0b540628ea7098e018c0908e9f010a030c248851b9d7213bc2748eb71d62086420487c910c21ad4249449184a2131c0908e9f0186511c339880b1622215c10c851b1d6e10241f5c4e71d610b5609081251c221242062c4c702563a940908e9f0186031410c820d1d6e3a8427784eb02c63ae47578e5d0ce6387a062c4c701aa04ac752806302423a7c0428123018603343e391f10f921f948d6888723da21840628eb907d613942738eaf0ce6146c0099447159e3aa416a86af23761bc216ac02d05b60b54174836d025e0cfa28dc4c7089d0fae0908e9f010a030c263812b1d4a018c06687e50f9221840628eb923e247b4087802d1d62146c16d83bd29be0faa28dceb1098e021406180630f922184357822a87d73adc2758eaf0ce60a9a115c4c7092610242038e231d5d0316263810f005a13b427784e91d5e3adc75894df081203120e8c12b1d4a018c0908e9f010a048c061810f005a0f7410b81d1058218143f283eb098e13b427784e90f923abc75b8eb110c2537c20483c10456124a1f5c1d1024a048c6e0867d004e008407086050fca074416081211d3e085c1ee812b1d4a0494091810f005e00b411986091d62146c1f58dd91d4d182601781d10f8a182475782c102423a7c04280c3042e04ac752806302460494013802101c208cc3e488610f8e20541ee802d08122a141f58ea704a20af436a880e8f8b074416081211d3e0214061821702563a94031802f02460494013802101c208cc3e488610c0a1f941ee810f005a370475b87c51d62537c1e08ea707d61afc357874709261024757857b1be11f1674f851b0d2b12942f285d88a37018c35786c11c6a3a9a119cdc10a363adc26b84d31d5e3ac46f888890465146e6e086091d5e132c759851b09a23ac228dc70b0a26146c4c087470af2184a304c5771be118160e882c102423a7c10b812b1d4a018c04281250246030c6e080cd091a3adc30284cb09923abc75885770d123cd2302c1d102423a7c10b8085018604ac7528063058203340138021098e03842468eb71d664f149378df6891b133426b83db9b5e3aba160c021004e038c70880e109c63aca0e8c1211d3e085c1ee812b1d4a048c061810f0042009c0168eb90582038c70880e11d66137c27084dd1d5e3adc75886730f0e0f6c2a88eb503a2228442f8bf3118608ae35783eb1d4d07467088eb309c23adc05f87e5110a074430281df0c2a08ac8aa8ea087b74f8c6ff860885833ae40908e9f042e04ac7528063010a030c160868d0f8e03348f891ad110a47b41ed854f091a3abc339845500261f12246c54f0aee182475b43db82423a7c04280c3042e04ac75280630d1a1f2443087c7110e46b434a8eb707b619cc7578f3508de3ac42348eb3091a3ab21edc78707ba04ac75281230242030c0168bf30d5e0fac753942d06e20f6a34ac12b1d4a018c0908e9f010a030c10b868d23e247b43e391ad005e4b8c757867306ea0a5695d82948d1b048c09084db09b2135475b8eaf1d62456479a42c19d7204ac752806302420084013866d05821dac3b683db0d1a131c26d84cf1d6e3acc28186128d1b1abc3368eb91d3e085c04280c30f8e033444387e50dee085c08783e103a50f6e0908e9f07ba04ac7528123018600b41f58ea706ea0f6a160ceb902423a7c10b83dd02563a940318085024a048c061810f005a37043a3865107d63a9c12883c10d2a0b0435b8eb1100e1a340664807805e008401384c7099e129467e8eb28d2b043c409868d8fca074a1f5c3d505b50f6e10b83dd00c6021415d83c1285a0f6c6458807100a20dc8f886ef07d504ae6e0812b02ee0e1475583f907f63aa4a448ea089233acc26e84e10bbd0cde34686950e8d04ae016829c818b124c1de8db081870bec0958eb9005a) (ReplayFast.packedGroup 6 0x3a7410a81711d5e030c33984d90d6a03347548e1315621a3472e837d0c123aaa066c6b502e23abc3418ea500c63a7410a810f06220c547538eab07820df406688c08d6b05c475786831d4a19cc0318e9d0d6a0de434446b580c63a743418ea506f21a360b88eaf09b2018c74e82150186021403087c910ae1f1c8d686831d4a19cc14a468982e23abc0318e9d021e008401380e31c22038475984e109ba3adc45e8eb08d0700b434186891c26486475446898d1a018c74e868906320c7c1898ea71d563aa41bb81c28d13018c0e68683005a1a24152468d82e23abc010802709b2135c2658eb91d6e3acc190942324de2fea341c1cd00c600b4341831f053a1a261ab879c8c5b18b4122468380c607349e3802d0d06384c344468380c607349e3802d0d061a26754920106ae0e42341c0631d3a19b475586811d7206cc03081711d5e136410a80c3010a1f1c44381c31d4e073c1de8c430d5e0f8437b41cf82e23abc0318e9d010a085408780c323ee155475a855b1d6e474c0c380610f821f841fe81cf1d42077c94741c382e23abc0318e9d010a085408780c323ee155475a855b1d6e474c0c380610f821f8496981df07fa4a3c7504171838605c43438ea48cfb018c1bc8e9c8c130c5418d8ea91d4e384c1578b1082e3018c74e837902e111d61588ea487b7018c74e8021004e0f6a0e1c1c31b5d0f6e966810b1d5649541be8ea4838700bc1ed846500c63a74010802709e638440e18eb70aca11dc72e819908ea0324107821b042a3a847558e9f29ba3aa42348ead24421ed4436860509f6174c0de46058e1e1c5495c8eb88a3700f409984df8ba63ac223ac02f07b611940e18eb70aca018c23b8e5d033238442a78e9d021e05bc8a887b11c51070e70880631d3a08742668e27005e0f6c232854f00c63a74061810f08ea05bc0e187c288eb018c6fe446b879e3a9a1edc17106e2018c74e802d01be0a941bc8ea482e3018c74e80c3021e05c426384eb09ca137c75b8eb11d6608740448e1123ee154c115c4731d6905c6031817122a21ec423b8e5d08d63a941158ea907b608ce7098e28845700b411583131c7a08ca235c4771cba05c48a887b10fb646b406182d508d63aa405f822a88d7018c2398469033238c215ec2bd00e90b5615781ff057b0014146417180c63a742358eab05aa02ec064821d041e08541158eb71d423a7c7548163024e04a472e82bd1d4a0abc0b884751b5d05c60318e9d021e153c2b2819902e111d61158ea9018600bc6e084650cda1a241498eb910161c544368dcc857b0c7c15e42d580c63a74087816d05aa382a235c0631d3a043c10d816d05aa39741edc47303310b560b184751c5e3a82115c0631d3a0184061810f005e0f6c189831506223a947558ea70436021c11582d523e111063ec942c87b7018c74e80c3021e008401380e10b3e038c0838e5d1d420644107816d23a6070e8a8800103850af60318e9d005a370410e82151d6e3a7c2e88127066e0a7a119ceb90d260a7a0d9c063036508ae8ec880502ea4a7ca16412b8cfe3ae2062c7e7102a1f8c402825106fa0af4194828c80c703140318eb9062e3aa41908ea5055a0c8c755831d1d4e4b6c06280631d72048474f83231d560c7475383c10256043c066c22b1005018e06280cd1d520c5418883131d563a9c75282331006018c33683752859018e1198803018a033475483131d4a0c5475583111d4e018c75783751181018e06280cd1d520c4c75280630256048474f8085018608cc34687c105ab38446d7423382423a7c06280cd1d520c5475583111d4e0f04095810f04571f840e940cd818a03347528125863e22d2066c0cd055e2b3c0e88e5c819b384c0668eb709b6049472e8ab103a311dc75741258256018c0908e9f010a030c8f891ed0f8e46b40928eaf0ce6511c8ea8013000a0dc422a91cf0a9e061c0c141258256048474f8085018623b401e8e22819b033426784d907b503360318e13025603140908e9f010a049409180c3005e1f1c8d680cd1d56074472e81631bb5074609581211d3e021406180c501be00bc0e88eaf0ce652420e8c57708ca19b43df40cd81be0c6c7538251288e0334757412b818a037c06981211d3e049409180c3005e008401380bb0432083410b8eb71d423aac8a4816329ba0c7c75c8e5d1d523a9415780cd27663aba066cdc1025503160908e9f024a048c0178dc1018a11ac75780cd04323adc095c5770d061192066c0270042031407080cd1d424f141158eb91bc23aa438a84cf05aa038c0e88eab02563a940908e9f010a08cc22040cd88d63abc1158eb9019a133c6d740cd82423a7c106823304563ae416a80270042031407080e302563a9403180850186043c01680cd0f8e1f94443851b16221bdc75386af1c2d08ce2358eaf04663ac40908e9f010a048c061866d1e6a15b48ac846908de11dc75a8eb71d5a3acc2b08e5c8a37048474f820d010a030c0138021018a0384071812b1d4a018c3e4886d08d63abc1198eb104563ae4091851b0cda1ba479a915908de3adc8ef8eb28a3704ac752806302423a7c04280c3004e008406280e101c603343f282d503a23aac08791d506e238541fb446b84563ae416a80270042031407080e302563a940908e9f018619cc26c846b1d42083474c446b81c60e260b193b31cb9)) (q (ReplayFast.packedGroup 6 0xa7c014825f115a3aca094c4d502524fe20b4c2f9068104a6426866d0d0e0a9c75740c39086230a05fc10b1021018e72e80bf0192032c06180c500c60c5c93740c581223ac42688dac818701ac6d940639d423aa44c98ea11cba031475284c700c6038428180c30ba63ac42688eaf0d26146495140c3898e184c2a78063032202fc00787cd1d3e030c1de88a907ee45441bf83870f620ae45a940c5817e032406592868187032426386130a9e3d0c454406386420c8c752946d1d55003e0b88eaf018a3a7c00784d709a2137c75b400f818a3a7c0318e9d0186043c010802703663adc14a800f02ea3ae40e784ef01c204a475993c5250204147508ea91cba0644a3d4129801e06cc75b81751d72073c0e1829500c63a74061810f02523a84107868282530b6c00781751d72073c0d98eb703860a540948ea502e23abc0318e9d00c2030c010802702c6508472e8ea925520e2442a8857235a1ed416a816900f10e260b88eaf03663adc14a80c51d3e19c426f42db82ea3ae40948ea503663adc010802705b63a840b194211cba0abc75442db801e05d475c81cf03663adc0e1829502e23abc0318e9d0186043c107930d0f86380c72e417583663adc00781c3052a031474f81711d5e018c74e80c3021e006c010802702ea3aa49408eb305b63a84107930d1cba167c08184e7238e3ac40c380890f850b6e16d800f03663adc01081751d520a540948ea5018605c47578673004e058c92c81071cba139c99a833f27c20aac758870f10aa3a8c44382e91c821bc216dc00f03663adc0b88eaf02523a9433981c3052a018c74e80c3019a083c1c48ea082eb05c475781291d4a19cc0d98eb7001e070c14a80631d3a030c0108027159e03341078ea102c64c5c72e8aa31d65003e14a81291d4a06cc75b80c51d3e018c74e80c3021e174c758808902ea003c75c83231d56086c927400f82ea031474f81b31d6e174c758829502523a940b88eaf00c63a740618673001e497c75586b706363a9a0bac0df052a06cc75b80631d3a043c05d8e111c263acc75483db062e0c440ba8eb91d4e1f5442d867c852b04a475281b31d6e05c475782951c22384c0e18eb31d52037c1ed831706223ae47538673285a517c33e429582e23abc0318e9d0aaa3ad42a781291d4a06cc75b80c3052a083c750816308aa397475c82b127650a560318e9d02523a941bc81711d5e018c74e85551d6a153c0d98eb70186043c16d82951d72073c22a8e0923a50c6615e8dbe852b04a475281711d5e018c74e8061018619cc22091f123da201414a42db83663adc0628e9f05b60c6475480d302523a940318e9d00c2030c087801b23e2474c40281870d123ae418e8ea7234e0abc8e38e5c8d1305c475780c30ce62b3c149431982523a940b88eaf00c63a7403080c3062e0c4475c8ea70ce6021c8d4942c825304a418c8ea7010e030c1898ea91c26018c74e8061063e3aac10d87c910c20c8475c81b31d6e19f60628e9f02e23abc2e988c31d6118b60c3862d033118260cb80788253031474f8129005e006c0108027005a370414e829f0cf6480a22ac4ef27c911060d98eb7018a3a7c16dc08909bd070e010802701c6384407084e11d6506ce01681c31d4a06cc18f82db06e20a7216dc1c31d4a06cc18f80631d3a08740b88eaf0ab6031474f8129024e030c087802d1b8212c43ee885705b647dc0438089001a3a9c7588455079e19b462182a50d860e1c3a342db805a11020d9c1c31d4a00b475581b305b6384c754831308831a241f7c66d053d0b6e75581711d5e043c0318e9d036612c43ee885723b2070c752821d0ab6031474f812700c2030c01691f71b4e00347538455063219b40e782a51d724db43c38a1a858319b4a2d41c38cfa070c75481711d5e0b0475c867305b6018c74e821d0ab6030c08786891bae47da16dc1711d5e018c74e810f06220c547538eab06fa110425842c183863aa40318e9d043a05c4757855b018a3a7c061810f062e0b040e787c323ee0b6c0c3837106fa3a84755810707de075411e41cf818a3a7c016808701123a9c0e78eb085b7070c75483170582018c74e821d02e23abc2ad80c3021e1a0a0e1c0631d3a08740b88eaf0ab6030c0878e13038639740b18ea10c123ae416d868383261f0a16dc02d010e02247538eb105b61b049c646099c26018c74e821d02e23abc2ad80c30ce62b3c06642db818a3a7c1e789928387384c0e141cf8d82076c16d41c380c63a74061821d250d033698e8e0508a9031606280cd1d721a0c75280631d3a08540618027062e0b040e1859f250e39720e1c0cd1d72018c74e8215010a05c475780610186131c27484ef0f923ac475b88570812156c22640c580c63a743418ea506f23aa406286831d4a05c475780631d3a008401381c3098e132c40e80e1278a39744538ea083873aa40e18eab1c26033475c80631d3a085404281711d5e030c0878021004e47dc2a7855b0aaa3adc75a84ef2292368c9f284870219070e0628e13019a3ae43418ea500c63a7410a808502e23abc03080c3005a18243e081c3039e216c75383bd05b61abc3608dde8c1305c475780631d3a008401384c7099603847598105278a3974a368ea0818b033475c86831d4a018c74e82150186043c191831d1d563a9c1e080c503a503363418ea500c6) (q (ReplayFast.packedGroup 6 0xa7c09c9426836f0bf40db422b8266384c0238e5d0d0e51041198ea31d6e00ec15a84cd04be3ae438a85570455097e34384ed284d04ce0238e5d1d520aac15f8eb302663a94189868704bd04ce0238e5d05620afc7598ea9055601b418c80471cba0fac75181331d4e474440191c923d21eac19d848b1d6202440708317062a3ae475584cf0f35122e1f58ea302663a9c754831923a2200c8f491c90f560cec15f8eb3055601b40238e5d091613243cd8eab062a03844a786790cfe1b3475c86b712a10cee1288ea90556037c27284ed1d623ae490e833a82670afc7598ea9055601b40238e5d24b615bca4d84e50e1e3ab4758803d02650fae15f8eb31d520aac0368319008e39741f587ab2392372ca248ea71d7213b492d43eb808e397401d86f2857f3aa423782ab85561c9c15f92751d490afe75782ab08f63ab420280771d7211c426c943529ca094475182bf1d4d0aae1f58eaf0632011c72e8eb31c22132c2488eb123ce47b4433857f1d4e023c92a8ea5184e1c3c38d84fb1d724f24186848f29360aac751457f89223ac47578eb307d615fc75283132472509a2bfc319008e39748f38855235a0ac48e844919d5e3acc26580471cba38441f58319012249547528491184e3a9c1828e1e8adf0c446fc449187d6024492a8ea51d663abc0238e5d0e36124475c4561862223921f5ceaf0632037c99a926924560cfc75c8eb30e1e0fac3988ea487d70b7426380471cba0c3424782ab1d460ba4753864904a20faa248c30d0562123e0238e5d1c224eca238c04709210fae40b8eb70d6e0faa0dec4f3037a04cc20386f30dca1eac421848e86330c6475292691d7219cc2388eae8ab3371475045578c2e4b7c379447186323a949348eb9061a01b4237847308d23acc756855724b615647538eb7010e11c22acc06d24b63a9c0238e5d007a3acc7088eb506323a94336855901223cd40708577062a066433b92228ab33acc2678e11008e397475881bd1c4a101c35b86150c3a123c750885d048a1ebc0c392208aaf13ac2728eb71d620224238c4691d5a11cc75a80471cba30d42b043bf8ffe1eca18cc66d0626509caa0933485bf463c14f41d19b6e3a720dbc2df0661058e18191f0808f07440238ea9190e06dc74e84851d66058c7508e111652016e265820f032a155402d800d2815016e0ca8318808f058c7508dab00b6011c75c405b890a3acc0b18ea108ee0efc75786ed1d61011e2408ead090a3acc0b18ea108ee3abc02386ed1d6e016c75841b7913e06dc2bf8ea90902155c2388eb70aee016a2abc1631d4236a475844718afe3aa40b18ea11b560efc75c84770afe3aa42408ead02c6011c75043bf89d20c5c2cf41b782c63a840078185030211c40db8eb508ee12147578eb3077e15fc75484811bd23ab475284050aae3adc31c855114122e7422682a9109a219475182fb1225155e2428eb302c611dc7578ea10dda3ac42bf8ea90902016a1dfc1631d42003c30d861d19123ada18cc20f060f155471c42bd89964a6a0baceaf1d4a0bfc0328e11098e003c40f8eb909d213bc7588eb7011210240ba87c710b247c48d687ab23da1134601855106e20c6475a4175801e084c10e8ea11d3a058c0ba8e5d0ce2215442b91ad0f6a01e415e8187060d04e61938eb909d23ac42778eb70812022412380651c22131c007828904a6096c7518ea705fa0b7c09c87c723e2350c40a91ed2762113422786b9180615642ab855b0cea3a741df8dd08273037c09c8465843a087c6e9425f88ca13b412f8e0c846713ac119831308cb1104a13423388e613ac6e08ea90c0611942a785770ade3a740cc82330f561f4c150829f06e20c7c0b9821b1d55180e70880310806103420a8ead1d6213249fc90b71d4e3ae438a8e2c8a330adc751868127e911060838ea1034a1104a6044dfa5f23ada220d3f51d4600ec0838ea102163acc02f80e301a6375415b80710f5e0a7c9fc8dc91d4e369c6e38dd287b7091c3c48ea681db00ec07180ed00ea3a8415a81071d510ef6007854f0aaa3a741c2818487130abc17f8e13001e1ebc402807905aa061c0cc830786e205fa16dc2af05fe384c02f866d15422164267812a854f3ab401e82af0c0a04cc75882958f6a162415782ff1c263cd4234854f1d5a180c75b85771d3a073c7558605245a085428d8e9e839f3a7410d88388367192c33540c580760c0c70993b300ea3a943d5806b101a0c0c9d893b31d4e1c44752407780ee3aa4709871909c61214237848308f639747578eb51d5a0ae40d58079080a073c3d5880d109a472414a8109054e3a940628ea7011e515496c81b31d3a032441740c58212138c00791a710fe0dc474e818525b2153c062844c854f01ac340871127ce1c1c7538ea30d5e4ec214ac07717f5073e7098323063a0c847558ea71d4a0dd415691a723921eac2428e5d038706ac03c41b380ce01a454b8e5c80ef06cc33f8eaf0d023a942428e5d0cda120c23d8eb51d5a00f420281ab0562491c03b8e9d0f5601a442680bf018a113a0d9c4e30e3216120bac00f0a9e15440c081b51d6905c602f91230e0a3a9c7518087060e00ec8e7412986260a741c28e9d032e04a4757829f0cda1a0475c8e3d1d0a38449158eb282530c4c70640c3901a1b8c18f81291d4e1adc0618eaf0d0e510475193b11d52) (ReplayFast.packedGroup 6 0x3ac475c81cf0cfe0a52009cea9000a042449440079d5200f475282ff008e3974157800b0a9e001c3d5884d2392030c092828f00261142061c00b0a9e001c3d5884d1d5200f475282ff008e397400280e3055e4ecc75c91c91d66132c2268013051a0dc41ba923b1d55001e0238e5d1d5200f475282af000a038c0078007244a05fa003c0471cba3aa401e8ea5055e002c2a7800501c60dc40038eb70ad2070a003c2ff008e3974157800509ae030c1098ea1278a1bcc16a800725e2202a061c00501c6011c72e805f019a049475992a900021bca01ecea9001e00f45aa817e807b002c00280d31b8205ec01e8eaf0ae615ec8c787e8807b002c0bd81871d52001407180d3008e397401e87ab24ce223c751403d909a002c0bd81871d52153c01e8eb709ae030c18182fd1d7236ec75340c3808e397475482b9101a001406980c31d56031433693e722460a941ed8ea2818b135c42684528187135c426800501c6034c0238e5d00be087c42c82c102e100f6005854f000a034c023800f1b8215c42bc92f9231e4f1415284cb1b71002e0078185007a3aa40058b551d49002e01e8ea900163abc00781850302061c00280e301aa011c72e82af01860494086823b00f21eac309840a818700f475482ff008e3974157800b1d5e003c0c281810c5200140718798807b002c757800f030a0604314818706e2001407180471cba00f475583851d4a0ac403c87ab23920a4400280d501a619cc5878eb8807b268c002400b88e6003c0c08005008e002c9e281ca8017003c0c08005008e002c0618ea8801700f475c80471cba3ad4279800f0302061c00280e301aa0c9c086823b057201e43da886d001611a4756867f1e6a38ea01eceb5018a00f475440c5808e003c0c080050187041c0e5403d808e3974279800f0302061c00280d5064e043411d87fd0017185c3098eb6800b011c72e800f0266031475781751d66002c00284eb09da3adc75c8213043a3a8474e80c3007a04e475a86170ff9030e00580c51d5e00142758eb7043a3a740238e5d001e061c0d581810ada3ad2002c00b008e39740028e9d043a083c75b8ea10c5a031475780471cba030c752800b000a3a7410d8eab00da4ef475381d10f56472443f4005807a05d4759816b018a3abc036813301863a9417f80471cba0abc007818503020dc40c381d10f5647248d3828d05263a9c002866d011e3cd495080e11d623ab418e81bd1d7107460238e5d0266030c75282af1c2601e20e1c1c31d6900f60628eaf08c200f4755800b02ea3acc0628eaf008e397409980c31d4a0abc70981d11d3a087475b85651d6a066403c8469054d07462a781751d66031475780471cba15b42bb8eb51d6e06ac441403d80160314757821b043e0742005c1751d6605ac0628eaf00da04cc0618ea505fe011c72e82af1c2607fc75382191d5a00f40e788ed0f56022400591c91d620a3427293bd06ea3aaa10cc0c508d23aba0ffc16b0266030c75282ff008e3974709805f010e47c40238e5d0266030c75282af02ea3acc3d781cf1d5a031475784670711073e01e86f2836b083c7504175818a36b20b5c0c51d5e36bc0da8eb70266030c75282ff1c26011c72e82af02d605d40e78eab018a3abc03684cf09923ae47588091229106d609980c31d4a0bfc70980471cba0abc0b58175039e3aac0628eaf00da133426d84d31d663ae4758832323b905d60628eaf02ea3adc266846c82eb031475784670aca3ab423680471cba00f406480c51d5e04cc0618ea5055e13243798eb10f560b6c79a416b818a3abc007817502d606020bac0c51d5e003c314818502d715dc2468eb6827306d40c041258ce601da062c0c51d6604cc0618ea505fe011c72e82af1c264ecc03bc0771d710316224813301863a9417f80471cba0abc7098aa302ea132c75c87990cda0314753808f063a03840348e9d024a235402f885923e223b495487ab100a001403c816b0519049610d81391d5503160618ea5008e397409982af05fe132c70987990cda2a8c75c844902ea003c0628eab0646049409c8e9d25b202340488e9f1d62086410684091d6e3a8467f870d07121abc42e84928273370410a821d1d3e3adc95c87170b921e0a092c0c31d4a094404384cb008e397409982ff055e384c02f800f10b247c495487ab100a153c03c828d030e05ac62540c581863a9412880870996011c72e813305fe0abc709805f001e031442c91f125521eac402854f00f20a340c3837d1895031626580471cba04cc0618ea505fe0abc709800f04363a74062828d101647243d581ff00f2001c0c381810a9e4bc2062c0c306ea3a92061c0c3024a04ca061c06b0266011c72e81391d66477475880c51d5e0ae406140c5827236ba061c1391d6601ac09980471cba030c75b84e10e22038475380771d721adc0628ea327ce510c4a840c389a2022409c8eb30266384c0238e5d00ee3ae418180c30f3e23b4336803b27ce3a8a061c0471cba003c232821f043a3aac74e80c302fe1eac91241398266011c72e822b1d5e04e433686811d720c0c38a825f0572384c0238e5d0de600d4003803d007622947568ea310aa19a4129882105060b74198425f8e2a132c0238e5d1c261eac3da884d10da11fa09cc22b1d5e04cc19380471cba4f9c751803b056a1bcc3d9882118c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a740238e5d00263abc03187ab1b7a153c1de855b1d6a115475b4063800a011c72e80071d3a038c304401380020c0475582fd1d4e0c0c75c82ff1d4a032c06380071d3a001407180d5019e011c72e800f1b821a4c896837f070e33d40cb854f16a636f43d54001800e3a7400280e3008e397400080c90026018c9e240138002011c0398005021a004c6d64073800203240038e9d000a038c0238e5d02163acc031cdb300263abc0238e5d099a133c75b8eb90d2608ca009c0071d3a001402384cb09b2135c75993c51d72018c75b400b800a034c129829f0eda034406780471cba003c6e0837f19f60ae475681291d51000600280d1019e011c72e800f1b82002c0098ea5000200f41bf838705720adc7548ea304a6010e02181291d5900f600280d3053a37d41514001800e3a740238e5d032e0002001c34d06d900060038e9d000606d400180cd0f6620843d5884d101a001c74e82151d3e002c0098ea5000200f47548005278a01cc1bf838700f23abc0608ea301863a9c12d81688187001407193b1036e1abc3878715276a3ae2060c005278a034c06880cf001e370412980431d5a0fbc15e4079800a4f140038e9d043a3adc10a8e9f008e39746e082330ba20cda039c005000603343d5880d000e3a7410a8e9f0016004c7528001007a3aa4069931f1d4e01cc8cf8ea280e7092c3c440038016004c7528001000e3a7400280e3008e397402f91cf000600ec8e98ea306e2030a000c0071d3a001407180d3008e39740438085018200040048ea71d3e01c41e787ab0fa649240b64013800e3a7423880131d46092403987ab23920de4146407380263a8c0238e5d007611c40624013808e39740038e9d032e01cc75484710016001c74e800501a6011c72e8079002608541078e9f1d424f1406687ab239203b47578aa31d7248ec1b883f3234e11aa076c005000e3a741078ea1278a087475b82151d3e11c400580d501a2033c0238e5d001e37042e880ed1d5a146c38a812b0c0903b602c840d0066091c8a5828f0aea19b495040cd800a038c02389d6802711c4009800480f3001c74e800501c6011c72e8087010a03047538e9f28f22022039c0071d3a001407180471cba041c750820f250d00f60038e9d000a041c750820f0027038c0238e5d00be489a005c0071d3a001407180471cba017c755821b007a3aa40838ea10322002c752837d2452004c751400b807a3aa40058eab008e39748ce8ea3007600140038e9d020e3a840c8810b1d66086c071805f210e3a9c6d387af1c3500f600580471cba00f415a82af00f23a8c1298ea4807b001407180471cba017c0038e9d1d56086c01e91f1100a21643d580731d4a0df416a40738016011c72e807300763a8c061c253000a034c14e4073800e3a74755821b008e397402f800501c6478c01ec00b1d56001c74e800501a2011c72e800f010e022400080091d4e3ac401e8ea304aa2454756807900e61eac3e98197260501e600280d3008e3974157829d1d4901ce00280e3008e397400781cf00e24f142ac403d9d56011c72e80071d3a065c0238e5d0012001c74e821b000a038c1bb80c280173aac0058ea5007a01cc756800f010e3a9c12d80891d62001406889151d46021474f800900020dc40038e9d0436038c0238e5d00f23aa40618199019a1eac3e984671d5e12c42e98eb6819b011c72e82b5018b00140718074818705b48dc926680f3001c74e8005008e39740838ea10322070415b88e880e700f4004800106e2001c74e821b000a038c0238e5d00e63aa40838ea103224fdc9114073807a00240038e9d0436001403993c51bb501ce1b880071d3a011c72e80730fa6065c0b64073808e39743d582b9039d00f601e80051d664f140858df6807b001c74e821b008e39741b8803d0fae3aa2021c25319f500f600280471cba001c74e8371020e010c7504013802621648e987ab0006488a009c005000e3a7407180471cba021c0048ea702da526c8a88ead0f624882005c00705120e32003c005008e397400381071d42069403c8ea5008e397415880791d4a002c039817b06e200f48e48005000e041c750810b1d66038c0238e5d00be004c47491a70f5e3a9c06180c51d560844a27830b140619b442c8eb9287e13243608eb0818b002c0bd8005000e041c75083cf26ee080c54a85a92a61030e03c8ea5007a47240398371234e3a9c002800727aa3a8ca4e91991d5501e60398005000e041c6f34073800e002c00280471cba01cc75284410ed6030a039c00f02fe001400381070016011c03c803d109a001400381071d42042c759800b0a9e038c0238e5d001e132c9f0867108a63ae4758866d292a3a9c18280730426137a061c03d109a0014003800b0a9e034c0238e5d1b8211048ce866d1d4650ec9008573048e3abc4d3845280f3072c2b68eae807b0014003800b008e39746e0803d1d4a11043b580791d6a158c8c79201000a001c0838ea1007a11e47524079801600140238e5d000e00f475284410ed61eac0838ea101c60344067800f1b82069c07692211d463ab48ce8253070633ea01ec7ab008e39741588013800a001c0838ea101c6011c72e81a500f1001e00580071d5e15dc75b856d1d6a011c72e8ea9007a3a94157800501c60e2443380131d66133430b84f909fa11a49e487151d5a) (ReplayFast.packedGroup 6 0x44e2678a3281d30fc457d8c3a807f00fc07482e1022607943e746af885611b219dc08705fa47c219bc33b066d1a4e04380831df91a462608e6b09791a363468d1b0dc23022346c6df0dba2fc2344cc0f1aad03062dc80c08cef16e49ca452f8b5e05ec0e28677005a14bc08e81d125f509b63fd826c8d0f351c3698d0a8d0710dc0d9467f88c212c233ec6cf0da630da33cc2c70d9119c6017801f02c900863b78670802f005c010806728f919de0bd81c5164e012c0b246758e024c4a338c5830c93033418f84548c0b035c87586048c5b401438a902e8c53274c57046098b3e2bb2302c76f23560892301c0e5126d17261ef92308b3f0f841ef8af88b371b5c61b458f9a121b3c6854587970e1b5c5c5457f875a284a2bdccf718f515e64c18bba8aef15dc36b856c8aef15dc53f83ab16c115de1d483b3152515d61d687ee8ae732f43688cc88ae34044178444188822c6c1138abe8adb15b45ad83ab14f115b61d983a9151d15a63cb87a88acb1cfc39c87451c3115660ee85dc8aaf0fa48d1451b87d245d226bcb250ec6334a0a9c14302a600ca231c20d08c507463b581d083cf135c6fd405b81ea016a0cac19503cd04f607a813c8a331d744f744ed8932541a26fc4cf11dd11c60168470877b16e41de410180ce040226ec4cb2585134e176898a897317bc6b742cf8caa0b3a25ac1af253112c62d294c68927137448343e589d20f92248c55110f5123e035871088d71dc4235448d8bc64d02059c1fd0165122e04191da88ff00ac9e9447980ce50ca23ac4cf1a7d11c600d920688db179493f446b8ea63582233cf53153d119602a917e88c7039ca86445d85420a7c1b882fb23a5115639e94ba88a317ac2848c32889b1e4c4bd4449890a120484742a3863e0a8a220c22f14cd102e0aa80c4881317c40a785b926d50fbe12a938c87d7149457743bd82a610f42a44389845e16643104265853209921bec37d18ea0ef463b86d707110f6e0c0946503090ef63b889fc87131aa4633438590ea24ea1bec6ab13f90d1e5d683b51af50d065568399075a333a19dc33b1b261bac6cc433b8dce1ba46c843379b2e367c3728d9c8633179424c843309850c3e041805f01ca5172180ca1902a2461216fd3a10942038216dc7490ece14ac3a342d58d961b1418e870a857f160c08c8d8c854f0e441c9831f05bd093e1a58cea849b0934127858b0b321b5c15f82a70d522a2215fc6a917f90a9e15f86d7054e1aa48c042a7854e4b9c152869b14150a9e35483a117bd093e12686a9049d09361268597076a2d02127c6d717e909361608bdb0c2a2fe42c58bff049a0a9c12782d517ca4dbc8c383dd15be08b4200883b1aa61b5c1458c0b18110b561d08b4c85830ea45a642a7854e0b042cb832d16990b0619682bf8d520ad636b8b46855714ac9a942a78e1e2fda152c163052b4614973815124f508c6290858b0eba17e48d194ad05224e749cf88cd116208c443e87dd0aba21b426584fa8523162c9d2428f80ee1d045ea428d87c2468a144c281242a0a1212fd0ff0d95078e0f1941b02fa4f32128c06d23f9002e26a800a84933b147de4247803a00b40b0410182024ef2119c05500a20822115c05f055e0bfc8e7421f8cba1ab210cc11f1919084e1a5899d104908469a382790cd5080e83084af1dd102ce07d804f016507fe3a7913b0e8d07462d79278839f323c66941c387be44944158400837b00c416982d9063a522a0dbc65900ed06d6016801b0505069e16682f683471e4c898413982ae04e20ccc6f9026d064637e92c082eb44ec1b6417186960da49b6827702fa00ca0b4c17b0b56058c14c92e702d214b4231858282d305a40b5c055009a071a0b4c033028251aa0b1c34b1acd04e613b80028253163c094859b0b3a34a2099c09109ce0382094c58f02523552095c509228504a62c785991a5d04960928ac1156a162c55d4125824a2adc55741258b2e2932076caa5154e165c55540cd8e7a1d141c840c9a5d61172062c5a526c9030e2f28418818310d49b34079859a1b2a03bc49d0d9501ce13b815d06d901c601985290862523a031c77f097a130c07f80b0808f1d0c39d838e808734e40cd81ab034500f60798162806b12d41f1878080271dfc105400f89724e2400f85868017101c9df40078e061c2c27486ca800b12ec9f9400180160dc401e8ea5000e3a740008005001e46747518def210e3a9a007c0470026000400780048017011c0098001000a002c007cea9021a0c0c03b400b807a3a9400080071d3a001406880cf008e39740078dc1088201c4755800b1d4e37bc1848ea31d724674129869106fe010a005c0711d5600f4752800b000e3a740238e5d00263a840c8800501c6003c12d80631d3e491401a803b1d460ba44714071800a042c759803d1d4a002c0038e9d008e39740098ea10322000406580c701c60c3c6f28eb900e21eac1a3945880c74f641a085e70fbd00f6000800501a60c2c1828eab1d4e00f474f83cf07e500f60038e9d000a002c0238e5d00263a840c880e31c55002e0238e5d08ea00040238e5d00163aac180830f1d52146475c400b808e397401e800b1bc5004e0008005008e39740838ea905fe0c047528eab002600f415a800b1d45004e0008005020e3aa41808eab05fa3a9c1818eb905fe3a9406580c7000e)) (q (ReplayFast.packedGroup 6 0x18540d7809b0e7e1dbc309838b0d4e1f0c0208f8d1fa218747ea438b84a600fc14f80df02461854841809b0ede184c3b481af216e4b4490c8487090a12049c884ab07160fe42e3438b9f4e185c7d4409b835e048c129803f053e420c24384770136185406f80210c25026e129804d013600fc84192d1035e0e0c14286a704fe0c04091861527f2486403e8487090a1c843ca838b048623d417a438b80821bd457f83fd1f190e0e1a5839086031aa41c8834b050906be129803f053e035c841809b009a1c8403381af07160e0c0bb946b268e1f5a091c253007e0a7c06b9083009a1c84033812328d61994180838b07061f5a180c09b007e420c0268253024651ac35390b727f20ebc32e92d1053e48642438477090a061c24086490a921ed41808fa31f523cf47d08fad008a101429c8427108a212c4268881057a16841da8b970dca2e52180c0f70602212443387a907f23ee2180c3f9060113e629c8045084d0c0679f8fb11f6a3ebc022840528a1048e129803f25a2486404d9233035e048c0ffc3fb07fe3e7a091cf8307f23e12020c5f500821864282404183fe3f3a01fc03f0246094c026869d050a026c342946b02aa48cc14d927b0d0219ec35186a1090e11dc24284810e42019c02084f901160bbc17683010f9e53d412486068deb3e9c7c1861d1f51181e30386f51f4e3e0c7d4861d068d1bd61ff8f891f161ebc7c746078c0e1bd43d183ff1f1d1e8e35b8fcd0f5e3f2a37ac3ff1f01181e7cc8fad0d6e3e922cfc09104920c0227cc0ed007d0cc662182f481db094c026869d050a1a141a5829b24f619ec350872100ce529417a808f0fad01061a5807d0c7a1d1c2e894a505ba4b2c020409981160bd2020c615230e19b40c38067060203842018249098e4bbc98580ed01323e247e98fa71f8a3efc7bd8ecb00ca01044004099813203ac07a8eba81331eec27c886710d247b43fc844f08c63eec76380991f8500fe026869d04a60a1433d86850e42019c14e80d7007e08161b387d683ff186c7c5403f80ce0134129848101361a74142829d01ae07fc09187cf05f649ec3409087233e467435186a10cda11dc01f87bf29b60b7403e8487090a0134033913b0806071410282370b8e0cc42cf83f91f51167e30b826f194a32b42c68d8286630fe47d342058486339c30a82050b3e3eca102c5f51efa13341028fa31f3e3ea47d083311f59167e7e98fcf1ef63efc7cd8f410f0e14e41e08cde86631e1c303420581ee0cc47e48fd71efe1e8c7e0403f80ce0134129848101361a74142829d01ae00fc0ffc529140d00fe3ec861504a60a7417d80d7233e013434e8285210e536c8ce812306be49ec16e86810cf61a8c342866d08ee121404d81870e42019c10281050e8e07fc673840309da4c2c01f8ec11f3e3ddc2cf8f3c807f1bd41988ecb1ef63e6c01f8f408deb3d1c7668f7f007e3e72198c0f7099e1c543d4886710d647b44108887089e0cc437a8fb1076a323a3ecc09b024601f42438205048607123ebc747020b14cc08247cf83a214b460a44ab9faa3f447d587af1fb10816129829d01ae467c026869d050a421c8ce81230d0219ec351809b0d42121c23b84850902019c0e287c3046e28643a2841f03a208142e984ab0b8f3ecc7cf8fb50f5e3ee2255c3f91f523ddc79e8f991f42448429c9368840b3edc1fc8faa8247094c026869d050a49ec33d809b0d0a121c23b84850902019c8fd81af28d64ddc3df9087233a12ac3a28123227606147aa857d05ea1f3c2e385d304091f3e236930a8f7b1ef465f83b516e11ef61d283a1177511fe23f83a1076a2bda23fcad1074a2b6a04dc04d0e42094c83591c7019e034c9f3876d01360e0c34e867b0f7e1e6c6ad86ec813701348e380d327ce1a8c04d424988362672076cec5049203b4764409ba0d601348e380d327ce1db4067872104a6019c04d84770d3a19ec340828506961f3c1c8811b29da04162988032813701348e380d327ce1a0423b906b009a471c06993e70cda0414071929522ae4f44240872104a6019c34e927b050a0b741a591850fae100c6ad899d08fe149c20d81df211e081c24385ed0f7a026c762824901db12cc7e5409b813603b47e784c90f7503b609480ec8f7b3aec1ff8ec08f771eec3de91ed10da113c27c8fc70c3a3e1a3ebd06b009a471c06993e70eda033c39082530cf61bb23e7c69d0f7d1f360b3820f299208747f347c787fe417a3cec79d02d9118e861903d20023c1430e84628f8b16342cb8b9c8f87013491987be8993132c26784c922011f0602d90c68f7f094c96747b59f4e0fe47d947b3876a298a3d7c7150c551ea6267871509f91e7e26c8e06813b086c04e479d8aaa381a3cdc1af0f3304640c04797856e52323c4c78f270919d6325867505a91e0693585151b111d8e3c7872a8e6308ec086462b9a5a35fc6b4858b1a99159e31580d50ace184a388c65905961b1a383c05b200908361068215041e086c7ef420d8e0e083410b8f848e0f49b47ba47058e0a3e3c1068f7e8e0b08541078fe88b3f07942cf46f9832e0634734419f9e7e067c73746f7859a0bd219dc215067647b496144dd89ba1bce98c92f48c13023ca6643cd879a339a2cfc6090b3e2c12378c6570cb2054a376c067009653aa2c0c52b0b011ae69bb918507e11ad660486d71821) (q (ReplayFast.packedGroup 6 0x134390825301da1a1434e867b0d020a140a683672616016c88d90f71e661d1c25785cf2225016e0ca820500b643ec2598f36840b43bc2598f24832b41642598eec81db11dc242809d065e121c919803f02ce120402682532432420c9fc829f25a242dc06b80df0c9200840ca833a807b11dc242809d065e121c919803f0902094c0268067007a03b41028301053a4b4485b833ba1ca0fec834429d830e094c34e8681050a44648839069219a43dc2cf8555041e03cc202911309a238e2102c09d009a1c841298067053a420c06b868504090c0601e80ed08ee02741978487246600fc0b38481009a094c033833127f20a7c96890b701ae037c3248021032b0cec0ca90e907fa41b20cac0f706e2061c08781950ba641bc02d910c832b03dc0b3820d0602065426587c6832b01848e991f1022a476481181951fd10c0604380851ffd043e0b393b706e2061c033841f099200cc087811b041a545c8e9861306010cc61b8818702ce1c84129866d0d0a1a7433d8681050a0d9c2cf816d09921c1419d80f706624454880805b20c50cee2d090d08663022403087c923a6215c08a924b2045045e362833081db4fd418986a1294900f623b809d065e121c919803f090201341298067007a1a1434e86a10cf60a1408b80ed24ee0d9c39082530226085614e80d70fad044e267866d030e0dc42cf816d0676044c229924b057a155487841138226406c80a8407099e1c1c7fb901b202a1c5407b8e2c8227133c0308085042a045408991d3068f03d481e40ed8d3a421c26980ec8677214c8f6915110ce472c26f8706822f0274129804d007a1a741428367065e05340a0927b05ba19ec35086850cda11dc242807d030e121c919803f02ce12043908067022e023c2b7908709a61bb41b880410b3e100c9ec848f098e0334227885322a2472c81381951fc5033606690ec866f405c8018edb2622409208bc66d04a6045c0b6c08d0fad045e08b8337042a05b219bd0271ff2407480b855509b21d1c22985cf109e0cdc812416d80c2021408a833b214643b482d87470b9e43f426a800b10ba21848ec87c902da03cc1b8919d21810cee26c816f0aaa43cc8548747080a173c227910f109e0cde42d800a82df381c0b74117a20a445c87a90290f9a1554a5b8115022d00f63718477090a02741978487246600fc0b380610902094c026921921064fe414f92d101be008401e86a7050a05040a694db0e5607743c9820d0c260c0419b91052196445c83390f5215640a426c855501e60cea19bc0610226160a180c087010a3ff201ec04d04a600fc0b3908325a200f40e9c769060100f6243809d065e420c01f816708ee094c14f80210c92037c06b837125a24fe490c86e3090a061c9198481009a1ab41d78337068e1a2c31c85d3041a117437a803d204e407480b8fe30aaa136420280f31c7100f60308085022a472c3ea87dd23b21f8442b81d3078213643d4803d20c90f0685183c121ad1ea603084d90aaa4b0c01e90528deb40fc1fd90b288bb4b440b3820d00c2133c37a8707010a04548e5845d0fba03d442b9041207a21cc81d4707a0021c1c7ee46f582261c541da89548d17184c5f64583a18a433c02d9042868f059c9db923306e21b8c0c38067083e054c019810f02362894106951702da184c1a387dd09ba2bfc42b891d0b06441434591108b071c5437a90ce868f2c641a3449190ae12422a4d37b07e513e61d28b3c8717447c5e6432fa0d601348e380d327ce1db4067809d0e42094c03382058d3a19ec1028284819b01848608f2121fa416c18184d5041e4c4204ec487013a160c197838b21060134129946b007e059c24086a90d4e461412990b727f2420ca3583af25a203342a48429866e27f44fc8ce90dd61b9c2c68d5e813b0cbc129838b216e4fe4841804d053e034c8e3946b075e19740c382fb01be0dc49689219007e120424284770f52441c8638f6521b6429c87780f7022214e4022821b013a05b426487d5108e13e42148403094e12923d4c5550f5e1ea486a90bf214243dc10d80f7010e132ca0547afaa2205cc10d8f608f5310143ea87dd108e215c27c88731ed9160e129838b2106013414f80d7007e059c390806708ee04a63b7858328c61d14094432f84a60e2c85b93f92106013414f80d3238e51ac1d7865d030e0dc490c803f0902121423b86a90d4e1ebc19b832f0f511ebe85b92d127f2446486890e91ee242b488584cb01ee086c088808708b90cbe96893f90f5e1ed426c821b0f763da486490a90222021c197845c8f7713649fc871521263d7485d808702220114202845d02da13dc212c7d5108e10923dad0e10e2a42d23d7d1030e2a430a3d4c3b524ad1e8e8a98ddc8deb42f443990c48ccb021c04180891dfd187607580f51dd5152e294854a8c0f42d42aa90ae8b8f1014032412998a64fa2092c129024916863e090448717013434e82530d021a8ca35908729ea0e2a26ec4dd0aaa18ac2a990c5220a1c5488644dd80c216842ad9117205a447426e90ce8b43440c80f910b21861376042811287170e2c3de44ab835e0e941d08ba487170e2c1d283a10da22f221c5c38b084f1b44665438b876a1b445ba41af96da0ed465541238aaa137204dc6e51795019603284d923dd01063b68382807f094c2428487007e420c14f80df0246) (ReplayFast.packedGroup 6 0x184399876d225e01948c38155229e450403680670c5e1224334802503461ab2032c0c700d201ac22a809d002a0eb400bc05d002e46449b1897f08761b744c44015818e01840358069002a29640328999073226f422a809d00ba16fc00b91910db2279204ec06d00d216bc9dc406580c2005452c80dd01b60344035806900ce256419f83a1065a26f41c68e8914be2914951809c802b018400a80cb142d0056063806100da01ac03485af00ca03344cc801707320054a5e89bc819b031c030806b02c60332065c061018e032c3a7870f00d601a43538a3b12b21b741d089e5137a068c1c68941047e297c50083dd046103364de83a112b1032e31d8998818f018406383b707662562063c06111fe0ed447340658b722ccc030815513320194485401780d2019c00b81c8817b0d346bb40998f26106200bc237002d0186035806900c2026205dc37920ed027637480bc8133027435186ab01b602ec06e870b01a20cfc0358067013226d449986e91ce602f6745907c81331a8c35580bb00d2019c1d183990742499449688e7038e072404c814d0b52450205dc9b70742254a04cc099013b27041d0895e8133036c06e870b07ea034419f806d00d202644da89a912661ba47398fad218e1554868409980da0f8c1d0894b127e1ba4a53910921b501960358e65225d018622a898514b644ba02dd30f0e824d4a020c2cd26ba0f5c3a1835324764cb201fc74707a24aba01ec31b0ac900462f8854c801b0234070400b809a1c841298067090200fc04e8487065e061c03e848508ee002c17d80c701964f9c447866d0d0a1a74350867b0d020dc493d8285029a0d9c008816d001a022c17782ed261618cc2538403049200f402085551c02113a020c041218e0c24848404185fa0c0c853403d819602f401e804121860bf4852403d90a647b48a88867239618b427d400d80ce01341298721013a0cbc23b800b05f64f9c44786850cf61a0434e828506ce00fc0b68487030e01f424286a1002249ec16e83710cda032c06392330902003401e805b221643ec79b86f30081016e02d811523961e743ea90ef1e4a1ee497a405ba04640640918ede807b032c06383090606016c03080650aaa00f2032d0010ade3fda030c11523961e743ea91d90f721fdc231856f1dfa4bd484f405b80b6472c3ee91d910ae1fdc02084630ade429202dd0050ade3fea020c2bd249643c201ec79f02e500461b8866d0196031c390825302da01041848303007a15bc86090c90022400a020d02b22320044883403da1523fe48518011822a1e72006c32f00160bec9f3888f04a6013434e828500ce167a005c253001a4b443509277007a0cbc04e8253009a0034968869d050a05340aa927b0d0219ec35086a30cda467c1b8837f070e121491980110bea18f423b803f02ce530c10e8187090e12043908067040605b404c86330806010498584a709ba05cc3ea87dd10b6215c0f3805b21fa0a74876800b21450106129869d050a0554340867b0d421a8c33683710bea18f40b394c3043a061c390866500820cc402d811300ca13dc315861c80831a3c34e927b05ba19b410e818700c20a7419b80cd022a156c0b7403d813a094c026800d25a21a7493d86810cf61a848cf837f070e0c7c00885f508ee1214197807d0e42019c269856f0406045c27893ca801b00fc0b38253009a00349fc90870d3a0104142400d813a00fc0b3804d0e42094c033800d0d0a1a7433d828506ce010410a400d865e11dc01f8011043a121404e8187090e48cc2408253009a019c90c9083053e42dc1b880d701da00f4266805b0ab600340b980f701ea1f7482084912075016e02d80f7068d016e266821d00c20c0481187071fc23fdc38a80870c6900f60c3833b0dea00f41ff905a807b136c10e855b001a05cc05c80f30fba476483288570f51004623b8485013a0cbc0c38487246600fc0b38481009a094c01e84a700b6004490c908327f20a7c96881d30176043c37a80f307f24122076c0ed03f2053417a827e821f043c09e8205032a0ffc864420587f6435a0cac4d90aaa0036a05800d1c7104f6832905320b613642028306821f083c10d90488177059c010864901be035c3719233009a04f405d820f0436083408785d3209904f61b89233027a03dc07a9041207a40ec3d18872827b133c91981670042037c06b83710dc6061c0268301027a05340a7827f050a507435382f503f21c1c21483ff1fc904f60c384cf06e20c04030804d00ce4c2c076848b0e0e216438a886309fa18543098fe7205a04f481040ed8236290c019939129b619c2008c09d009a1c8412980670d0a1a7433d828506ce05b401e84a700b61b8c0268721090200fc04e9233090e0cbc0c3848508ee19b4342867b04a61a74142814d06ce4c2c07684cf032a083c10280f524f600441b89087233a0f6408b401180c20c041e087c923a6215c008844f203612b476b43c18106022476c4301810a247a102c09d04a6013434e828506ce19ec3428721040506560ca9051040702443a3841b0dd9065625684a91dc903b6076905320ce1d1c2e7820281db083c0768f21236e3cc4797855502de1d1c08a85d11db503b6107808301ce03b487990ed09b238da076c083095e171c88290fd0b9e1d1a02dc03d094e11dc242832f090e0274919803f0902)))) (q (q (ReplayFast.packedGroup 6 0x301c3708d18900b1b7436f8bee90071b6c36f8d8a90031b6c36f8ac48e0b252436889508deb1bd413882770de5136696484d884a31c1412844d98ca22c0426c80328fff1b443678bb88e030a7438047fda92e1fea1dfc3bf21f1001e00386c68ff71b1c3648091013919c602b86708ff30bb41ec47f78fee0ab41588e868fef3a0415c90788fdf1fbc1bc83751f691fbe9d490808b8f19cc2e347e9860a0c34185909c8fcf2b0c36e8aa88fcb00bc00f81608fc70ba450747e191920b8a3eec039006e0002382c05700b20dba31cd4a90e0a18e23edc0df07ed1f661b4836b00aa4512108c3a504220ed45ba47d78dce1bac66147d58a123362108cf530faa30743eb8211074a0ed436a8b3c8faf1dc436887bc8fab0e941da86d316d11f4636e8b688f9f055406047cd811e022c06780d70f970cfc17a448582aa1212108d40f04f21f2c0a88141042210cc3e047cb84f20db43e5874318511f2e13c940f06da05d43a18444846b08d43ef47bb811e543a392cd590e4a1812180c3010f7600ca3e4c5bf0d3a10dc228850902563cd43d284888e131c2461e8591187d0e9e13c940f074e0da4217843f05391f1e13881748133178404c47c5976e1b5c5e347c38a1633623e0c29d06d11efe5139323124501860128061021d1eee0ea80e88f6b423c17790548f5f1d3ca434069a81a01a2035d40d00d5135e3ab84d689ef25cc27b47978bce4dca238c03b0f2d0f2e0178470878302141e0403d879600f20b4c76b02d11ea602f91ce845703bc11542138e9e084a3d1c34b0fa10cd60458334865f2c84197479f86964bea09dc1a102750846a07821086632c8419845738ae61b5c3678cba8ab311043688abd14ca08bc58b44e7885604aa252c559094a290c273479d8822015c223443d887a4d8a2a4c0d70a911e2ea00852b068d10f621e842d09fa05b492047338dce1462390c6d114711c262cb858d18991c1e0e5811903911c1627187088e0313f41b546ff84ee027c17c400384ee054400144db869a136c9bb456b8ad61f2a1e6c3cd14860daa37ac36906de055c14e46f3853a01941b546f187ea0d348a7932507a51bb60aa94d88d1f16e49c846058c0a0bca345c5592705121e3a6848681ff03fc46e40c582a60312343c7530f1519f62f084188ca70eb4329462da7f218b2338cf4b02c1199605384c08ca719f41be458f8b1e1b64343463d80a20154105463b85fa082a31ac743054d15160b685448c671b1c1f680068c5b0a7c18982f28a3b034c06f851c8a531f14294462ba7f242dc363461d82fa0a9a305c5af2a25182614f90b72839181646e82f48ba317e4a0845a58a26140407045a181aa090a27bc5b9270613dc9c8459f8a4217e4589939d1a6e04b40b38e928b070eb4628456f83623d6a2b2c031003e0a0a273c39d09ce156629285e30ab2046c2ee45558e9a14943a3454d845a2b522a5d477119514a65c785911721149e1f680e089fb057427e44438bde149c0b6815308861532248c2f309220bd2038c14f00e1140e305898e89fb052401944f7885a054a278c35727ad137e1f085f91a6d13761a5918509b7062c1b444d98a5a0d1a26ac11b02c113462518078899b07641a68c3a89931e4c28785eb0c7d131e25186c4897302bc2f9820689671e54a3044ad8bd61062254c6ff0e020382248c0510509123e9f682d8890f148c1a34485950e0dac13b82710e8a12e4181446581a6090a231c33f05e101c667c807088bb06140e3445385e60bdc07e833e889f40dc5714429a6622b8a00ac0150a95106e00a8608825300540944407802a1f5a082c0150209101600a87ce8807005437843d1802a11920a9c01502a50e1e00a860481d3005407442df802a0b7a12fc01504bd05a600a816882eb00540ba4211802a0842099c015026505c600a81708433005410c437f802a194a1a3c0151b01078e00a81e2842700541094191802a064219dc01519f50cde00a8914817f005405f4071802a01c2112c01504490cd600a94f6866300545ac432f802a2c8a18fc0152a5d0c2600a8b0a860f005447b4303802a2862180c01526e10bf600a8c7e85f700549d042ef802a3bba15ec015269d093e00a824e853b005489d423f802a43aa11ec01519f908c600a8afa84370054a0a4215802a4ef2106c01529b9082600a8850840b005444c4203802a4cea0f3c015262d074e00a9148832b0054940418b802a18ca0b9c0152279038600a80e082df00542814033802a00ca0b6c0150a5104f63a781a28247027499641178c8622ba089d2930bb5043e05782f681ef192c3a5930f0e2e1d62050c01517aa076c9a9849d079e097c36491490a260284a3940f3859a062c03c40eda686037607e833c81a303441e78bd481b713bc94640d1893a01dc3648651257103369a994cf0e82179424e8077254a176a065c015020a251401940c78e8e027600a90fe80db16949c1406b827201a600a891b26a20b24082406783e608f2032c01502ae456a006c015015e009419983350be608240068501092a4152030c107184d01762f19378804b02bc17c401787c60a4200ac015076a0e944998015076a031c0358069071a11541ee809d002e16e42df894100ba44bc9bb812d127e24f49ce895e802f031c034806b08aa027400a83ad004a514c00b4025818e2ccc03380690392) (ReplayFast.packedGroup 6 0xdfc20345378eda0e3c8c9869689e31b7419a44c3a08e359c1ee823f007a210c8cb42358be2053c11a4431a91600ca1c3c12309e24cb21b2c5ef0b3e10c424d82ed098500861c3845900410d864388823112e198c1b283610a6e22aa312c5290da21b5c1d68c5518be2ba41be8c47127608b4210862509e6457a47bd0550936024405780250dea23ce473828891df126c21581e091db027438448e78be602ac52948e58be602ac48748e38596043a46dc2c7282d02967b186c50d96029420d4847908e1b12456c49b0065018605785f300c2043c01293ab040e0b1c1658b2d02360cfc97494310989036e345874101b5219e2f38ded0195138e24d842b0cae31e224bc49709c6078222bc45b08ad117e356845f091102fe05f8b5f20a911f623e8d2a8e13522c36382d1006514a629483b10e111a2e24e8d8681b717cc24e930f299e076406d45c980623382242c485247d136e24e868a890b1f4432e8485042230747a9937b229e4ddc6358151014206dc141448590ce1f4427685e50ee208442e488ad10c230747a980c3090a19e442f84ab141a04b426d836f04ee0c0a456c3a50dbe22b245ec22d196103f60f580fc8cf312742f293fb285222f426080a7063e064433c48bd8e3a19e42d248af859a203a430c9e70f2620c2287c7930a1d213605682f8909717949fd80a09063179424e87590e6a4c3c37e81910b4a199231fc6d70dbe2f622d9c4350b65028624e807901e61d04050450f8a1e17ac24e947322be1a4407d863e84bf0d349bb8c6b00aa097c2e683d8901b0e9466a45b38b664e423e3ca0d17251ece3e387b3070a15fa3ffc3b70ffd1f1e3d983850ee24b9c3de47b38aea4b9c3e84755876e0ed453845758dba15d233fc67f054d1ac61db87b286831b5c1a046758e82176232ac31b109518ee2588c690db230c22a7c65d0d61136e00e87c689974dec26d42af855e132a132c65504c9135e2a784d68b3f195c40640d18eba167a066cae70c75032e2c180ca8143028406880cc8997132c480459b81be19d219ac575106103f607e833489631b742cd405d918a213402e4175805e05140ba42a78e9a148c3b7817b09620ef4153851788b208fa03ec51700fa1cc2329c8bd115d160e04680910bb50a5e14b862c870b214c353865310c20e12229c3b512610e1642983850d4e194a21fc7570eaa160a217c3b50a510e168c681b3087e114c217823f0c96214c3a59349070a1636674858d0b690e160d9842110a61dc467485b5070a27e231ac7410c691296335862d008d103e34593832722103c252426586aa099246bd305054d23560bd81c48c7f11f431f48c9890211f40e5870729c5044e24e930f0bca01e416a84ef0225228e4518602918b460c02981a6918708ec0c8445390a6307214bd3f9052e114a460c4a9098d218e2f2949290a70e9c973877110a61a0c108485390a6218a45ec6dd0dbe2cfa431c3b510c5214e1da86a710a508a62c98228916b0e8466948af968e1b845c348ad876a2cf229eca730a7a29d2124c14506961d3c13880650676092472c48a991e61b7447d47ff876a29e2283c7570a0d1f163ff87c4914f1a7493d4213820a084a452c23d09891f2e3cc83908cb7022c06787ca88c7023c04580cf01ae118a015c0290056196a450c51d1659227e2ca8a81174a164c5d848998282054401948899e6a37c43644887876a214a442d14b25e521966788cdd0b1633923e8c3b50fa1161e43285871771220e285872a91030e84662487f8dae2dc22c3c6d90b0d13f64b9939109fa4e0a15ac6db056921ee5db88738dba2e22436c2a121065342435c6dd192d21a611e84be90cf1b5c88f485d90ba29d2039c07306d209c438048658dba161a431c7bd0fa30e943e8485390a62d2c3708b8a90c310ec0d9485f876a35c22cecb8d0dc22d322cac5950b3a164453a4595973a165453b485d8b1a29ca42dc6df17c9215642a8bcc90b314a45d88ba50b162e6242bc3a11995215636d8b4c8ffb06d43fe484f909e2fc436c8c1090a71b6c36c8b3e90a32484a74481d903a00ca427c6e10db63492426d183009e069a1e6c3cd0bbd212e0c886c6903b041440e44f18e7613c22e4c5c92a29131e3fd808f013a131c019484982aa4612423c4ef05a9211609691848b931d049f7428f8b920a3c89248438dc6522a415d53510550a3e15d81cd051d1ac646b86b09077142c21a897690734cc461d4837815e139a19ec10b0679203e1fa83d289fb10b427e426d84da1eb231fc47b0c7d06360c6819d03263cfa0c6cf4d031a3e122a2c659101d0cf69a1833c82bb05742a2480f813a203c04787fa817707fc1ff80ba8df33e141bc9032833f1be40cf482faa562b92415ccf307be32da412c0d301aa1c2a407c703013a1afc06b880e9043320c656481f8476072240ec4a3083d205e82783ff2171115e20a845705a9200e36b86dd1a49200671f82f28b7732941f083e31901151e2dd85470efe1dea35ac80115161b5c544443d90061ad20b6c16d08791ade86e90990d6e43a20d5c1ab1f6a065c74741ab833606ac7374815902a06940c98e6e902b3e140cb8e7690271d0c406829c902313b42f293fb00651b3628e848889cb1394366480f8cae1fec8a6870a901b126c365480b97ae1762403c4a1260d201640286db0db21b5c5f54805900a)) (q (ReplayFast.packedGroup 6 0x4a148cd952289cf0d2c973918502ae051493d9284848f091c272c7cb25a22bf494244d98dae1b7c5a544c38ca212a407084e50d2d0e062b18380889f1e6422744a797aa4c14673839086af0d5c9f5447b89363962230c54b0a31117e36e8c38888319e4418443f911a232c9c0443180f610be32e843c880b178c202441fa7da2002203d353261e01dc676841a880b1494405429982f60744202829908a909963688a7c80f7099403d83b7076a1b7c53543cd876e0ed429e426584ca01ec32e82a507990e5644b88710a7615043968e8284cb0f348c3839500f6101c13286d10dae1b7c1da8b4b0a1e2d22132c265230e01ec2178773117e224436f83b5169e2d0c5a285d11599101e1e687cf07290f3603d83ad0dbe0ed459d43b1893a457c27f82d50e824ad49a9439580f619741da865286cb167c17684e686ab1ca426042c384e20d9438042498856167c24d82ed058e21a2112d2c92a2a4fd402342058596219a0b3d527044904c61d683b516b90186030810f02620a5c01e8d66827f04fc0664131a6c2411c1aa862c81eb16bc297822508ca1684459820505f101ee12481310cba1dc407a807b02ce169c230850282cf1dbc973827104ee0d2c3a786ad0f2614540b38393071e05f42a4816d290e1e8a124c13100f609243b682c306270d2c01385492a450b0e124813125ce09c413b918500f603d40b686dd0eaa047c41b86f2849304c403d877101ea19743568793095a0b0a0b3d0b727ea1caa098d52500f703d432e813100f64b9c505936f0a9205a203dc13101ea197422981670b5605ec0e884610e6e11543248c710532183c09480e100f6207a0b3c7710cfe16ac0bd876f0d5a08943c9952d0f6614bc12f91330476008430580e0826303d409880990f9a04c41a5865d0ee21ab43b6874f25ce09c48c281510282101a098c5b5049216340b386a10b6a09242c6816719d214843ab845301ea1dc432e87730dba22e419a89f904be0c4c1d8876d072a04c412f876d072a0e441c781770d0210c21cac3dd232e1b8ca7a8137058e0fca189c74506861d0c11f88ab08b610ac322841f093627f212fc0ad087204aa0b3cce90a4203d43b8865d0d5a1e4c28a85bf13f21b7419a844d0bea231c894850707ba1b8c0b3872b071a2d5c12d424981ea1dc42d984f081eb0924350824901ea0d2c1b4827104be0c4c22183cd004e0e521e6c34b06d209c48c2805502e20514161850b0f6905c63b7834b06d209c48c287e50fb205c41dcd19b07250e5606b854927ce0e52189c2490d4203d41a5836904be09241e683b904e2461402a82c30a160c4c20cc1450f690c4e3b8812524ba17141a587a30fb2090420c88c707ba0e3414f83131eb510662fa8862879b0d2c1b48271230a035c9bd879907e60e341c88685053d0ee607a825f24ba0ee49a588b90fda0d2c1b486d102b61ac48c2805504e21c040968249058620ec1b28093088207c21dcc3b50b29097e07a834b06d2092412f86a11415097e07a9185028205541a5836900aa04b4124825f011e4b2c38d86d10ff6295c4fd8a0d1421097e12486a104bd09963a98757076a2e9a12fc0f509ba092412f850b0d5d097e07a918502aa05041a5836904e2015432e842f0da2097c1dc8123013a1fec17483cd0c5609921e6c65d0da20ee48e687fa87730ed443d425f81ea11ac8c28155085e1dcc45b8d5306960da436884dd0282461c138805504921c5c38d90b704be09961c681ad0add097e37182710cba0f74343841913e21bec12f84a3020a184c1e640f58ee22a54124865d01ea15d435084530cfe16bc28582250ee20e6c67489f90b2e1d4c13280af004a043c4729541098509962d7817b0ede14bc11088790bea1602112c17b0b9205ac112823f2336359a07ac2490d421dc41328575094e14a4124870f06e216d41cd8ce9087e14843b988b9116e22fc438916511224e9c4fc85f92252188430f855f184622c407a8deb09f5099612486a10ee216e41248575018210d48c8850b1afa20ec39e87451e6a029c244807f072216d41cd843f07ba16443b988b71aa6468c4fc425b8da227f2124c7710cba1ab412d824904ca1d3c1a592e704ee09c426c844308be009c04887a30772396423d9054877322a41dc870488bf19743b886ad04b60924132918525ce09dc138844306961d3c22f84fd0be605143c544fda5ce09c413b918504320d2c3a784d908c21db43d187e50fb2293c0b88995295219eca76445fa5ce09c413b834b0e9e136432e86d10fce0ee443944438b4613f2124c24925ce0992124c25b0cba1dc4356876d04ca0d2c13b8271230a110c08f8145250a0a6c706800b08be17cc3da824908f6501a22fc7710b8a05141a5874f0eda19743ce8489256a5034109411f86961d3c3b687d90f46265408f867b0e8d110e132918506961dc412d865d0d5a1db40a492850cf61552161c6dd0ea90996a92825b8cba1dc4356825b08c216bc29594b084b717c4973865d0ee217c433186250d5a16e406085ef086a4644a0387450886099412d82c3132a22943cd823d014e117c07046638be21eca1d8c7c50762539a2f8c65d0ee21ab42f886630c4a1e540614625885e1dc42da839b19d21d5c2908773117222fc43888910c4a02bc60b46638cba1dc435686770be315d43e69185028209c413b8212880f) (q (ReplayFast.packedGroup 6 0xc4c09285c525ce09c41a584e50e7a09dc26a87e505864d741ec94a327f21fdc8e380d519da1a542ef42c380f600ac189865d0da21b741c982c30ab22acc6b28d9d0a2235ea161c00d0e9e0e0208fc00d043e4b9c1a5802b00f6056c08f82c317622f4456d8ba50da20d145e4411f823e0b0e13b86d10dba0e4c161838687270ecc55541b5836a2d3210fc00d0cba087c152802b001a087c8c3807b10920e4c9bb812d0dbe0e421c9c6df15be30046098bff17f221dc5f443919802304c5ff838317f1097e368825e870f0ecc564431397622f445cc83831749087e015807b043e1b7c0da421f8dbe2d320dac3b31519047ea988bb117a214bc44f8ba509be2e0a038c00d005601ec32e8071036a047c217834b0e9e1bd46ad821e83a32f341d98aca836b05ec15284dd25ce14b40e88a0a823f01c400681b5230a4b9c13883130886047a189d2e704e2110c0b841b580e200341a5802b0cba096c10f823b036a015424387a280e30034015865d00e24b9c8c2814500aa0c4c13882130d590c4e8c384e70eda1ab2038c02b001a01ec8c2812d00e2055436b836080e308d40068313005601ec9738277230a01c408f43619b3e35fc6a683831ad1097e56483b31791096e8c2800c84774b9c00642358056087a039c4a3108e219a038c65d10060b0c428400d805601ec4ae802b00f601c4006823500e61b7c5ed84f10a2a1e4c2df84c904761b441be81910e56008c0d14235805601ec03894fe829f1b3c4fe407180e600342df839100f600ac36e83350bd6142412f86d719ee1e4c68186a1089a08ec36889fd11861cac5ab8333070e04cc1f980470d89003601583b9046a00340a7825a801b00ac12d802b00f601c400683b906c2110422f400d80f600ac03889f9185a0f8411a83b907360d84039865d0dba30e40578393001a096a1c9cc5718920e0c148812d044251fa11ac02b13f201ec0388361077201cc575823506a60e4c12d835326c239940cc841c87270e6c62b825b068b0b34994884107ba095e46891a2846b00ac12d807b00560e6c03889f9046a0ee41ed8360846b30b41f08aeb045a315c3ae85f9052234dc62486d10dba16241be84db187101c6038802b04b501c612b83b900e2053e1a981d926b901c601583b906c20f6c01589f907360d8403d918b0eba0ea45c18393068a0f84465882d22f63d5c0e682bb265e2f0c32188ab0a4210145cc400d829e08d400694bf0a4a0644388807084af00ac1b083b90736101c12d835300f600ac12b89f900e6066499484131cca107697d919b003a02848c14413a6520f74166918b2346210446844078056096c03d802b04ae27e41dc839b06c2101c36e8335082611048c5441387522e0c5cc83e12941101e0158361077227e41cd86dd066a110403d802b04ae462c1d485f90eba2e0c11683e11a6e162426d43db888213c21dcc02b00f60e443894393851a2e0a1c8c02b00f61b7c1604381893a101c5ea94750e861cec46b436180f600aca7f802b00f61b5c67b4313805610c2039ca95005719743b480730052006406b802b06260d2c1b0878f0d3e1dec14f8393036251ac1b64361862600ac039865d0696035c04787691336196c14a838e86271aac039865d2a4e118c26c402b80e6035c01387690cba14f41a5937b005616a41ed83f3072100ae4b98027003200a49738283230a05841a580910116023c3b487492a421f3417a877b0d3e0c4c38d93f50d924a241c9802b07010c4e3b4831280e71da4470807282bb0d2c27e918509ca09c497340738a0601cc0ae918525ce0ee41b092e709ba1b5c36e86d11a2609246bc43b98ed21e3c34f877b03620a9a1b0c07302ba140c1b083b90d461b5c6ca43b98a0601cc0ae84dd109246141b08031025a1a8c3cf83b907061b5c6af43b98dae35121b0d2e709ba00c48c2812d1092461c1a587690e9219b43cf82a703621e6c8a38417091213cc1b086d7166e35ac6a7822d0b16224a1cac58b17350d8636b836107061b743688d0f0492358a1c1d39d07f614421b0c6d10dba351c1248d0a854f0d2c1dc838282bb1aac0ae82a70dae317a153c3a90a0d057628180730b861aac351815d072a0a9c1b083950a6a197436b841301ea059c03086dd186d104e32e84130b1610fc43894e7096224ec21083b0872b0ea41b0c41d0a820e5429a865d0dba1b5c5c58361174603d40b3806086c31d6c321858b06c210fa153c6d718f9057615386ab0a961b5c0ae454b854e0ea4355891709610a9e35582a7072b1b5c5b042a780e61a8c3558395054e152a1cac6a30d560e5420ec6d717810e5603986ab083a140c1ca854b8dae2e5a1cac6ab072a150636b8bce872b1d8432185c30d5619742fc86d70a822e041ca87c48a830d141f089d50a3e46442c3441d8dae2e8a1cac7690d461aac16688d30a4a001c201854686c30d84330839488270ea462a415d8752311a039c7690d5614f4281918525ce09c413b834b00e61d2432e86a309ca08640b887470dea104c20e86571cb2345a039c5030ed214f41a5918500e600c42db842d0ef61dfc0ae453d8cba1aac2bb452f8eb61d745d045038a061aac32e84d925ce46142b281511132143ea4b81b78a1a06dc40244d989b20ea431f45038d56140c1d984d88a0f1b5c5d745038cba1ad227ec34b09ce091c1b681b509f7) (ReplayFast.packedGroup 6 0x94c93d936d01be0bd410c81e302e205f4a4290e280f71dbc3a785232296110a030c07b0d42018203dc0610d3a02dc01580ff028201840a8837f02aa04b43b6834b00fa137403d811f024a26541c781b1285e116c29b8697068a0fb431c4125805602dc07f8155025a01ec08f814100c201f426e803125ce1db41a5874f0536002c092845b02de0cec244412582aa04b42df811e80fb00ac05b80ff02aa04b4006807b00fa0ed421e40f5801a1a8c03840b7801a01c403dc6a300c30184015807b230e056c05b83b5076e217205bd2e7230e0d2c8c2814509f61d44096815b02b90186015807b230e0184353802b00f6461c973834b230a051427d876900c203d40a4407b80f61a9c015807b01ea0494443807b0d4e00ac03d80f5016e0494427412b88ae2072092c0ff005604a403d8275016e03d421b8131029e04943e4816911310496235843704fa04b407a834b048e1f9426a873d024a17ac228812b0a124cfc79a9295096e122406a856726a61a52092c12502bb1dcc45c88710799053e098807b01fe00ac09680b701ea053c3e486a707221b6c1b0414f81ea1a9c0a4c1b50db60742098c07b01fe00ac094827d04ea02dc1a5815502da17bc27286a70f2a4cfa07ac27925cd02de354807b805601ec05b80f5230a04b404c811e82534b9c015411f801a047c1da8d8f1aba35041c18d72823f2e7c5d48bbd07062e4a07fd185005503d6015884900c103461168d32816f01ec356407d973e2ef43e38bba80f71aac015806128ca1da41a5874f00f6461426e92e700620a9c0d8879b082e1044244807d1142147407f829f05ea058c6358d1680fb00ac030876900f6519426e874f06961044488838680f701848c292e702a2143c1414061801a0184038c7ff17760ecc563406186961da40ae9185029213ec973402b801a00ac030807128ca01ec03e87d52a5a092203ec07100c20034a32807b0d3a0184038946500fa0cd41b2806100e2519400686a700f501f6030807128ca003403d802b0d4e0c4a03dc57f0af101c6109806180f601c40bd876f005601843a5869d0b5e18d403e825b0cd64bec13d812880fb16bc353869d02f619a423494b1052e115203dc07b0d3a018203dc0610d5201ec03e83350d521a9c1b2407d87ba0184354807101ea10241c0826707260e6c015844901a227e203dc02b00c201f412d86a900e21a9c11d829504f601ec671811e80f70184015807d01ea0a5413d825b00f61aa403884090d4e08ec13380b7023f0e340bb8033029e0b0a05bd3f9282e04c203ec0610d521a9c167823a80f7018435480f50d4e08ec015847d058501c654a86a900c303d4015800d00e215fc2b685790b621aac351816700c2097a038c00d00e215fc351857880e303d4015800d0afe02dc2b6807106ae15e408f807b166a17e446588cf10e2224436c83ad11b201f42c58c63274d0eb65c383a918610d5e5da83a918c903d607a86a706ad0e4e2da919486af03d434e8356870333a47a74131873608ec19a84f50262182414f90b713fa14746124267873614a4133919484930b0c11d414f8492053a1abc0f50d520d941ab833486cb1b6411d435781ea00ac35483138626192c0894313829e08ea167c6a9086e0b0e36c8334826304c4639423b847615ea094c517025108fe3a587410c9a08fa14ac25b094908fe3b7823f0c3a00ca12dc64f04e619aa07ac00d01ea15fc355857881eb00ac006825b0afe15b42bc89c50efe4fc435180f484b700342bf825b001a15e212dc02b001a1d243b4856d0d4609ac12d825f10960ec408988c90e8211941f984a684d719dc27b8525003a452c20f425f8b0e0ea431d425b8f8a0ea4a7342358ede0d5a109c9f3152900ae006802b0afe1a9c01582350db608ea015c02b001a15e4353802b04261b6c2bd423b875a2c7211ac3b522d108963e988b0843f1d6c69b421385822f6a0b4c499070d00ae006802b0d52047e355811e80571aa4006802a823f28b463440b79a76316203ecab9188101ee66d8c6c80e3313c1d48b9e80570ad436d918080331694262400d80e200a4015807b001a197400c92e705064b2c2a482250da22942038c00d0cba01c408f807d25ce05a4505407d801a047c10f807d230a05040a884dd0062084a03ec21f023e01c4006802b00f608ec60786a10cba15943b68651230e0ce48c2815111320a54a4b8077016e01f416784c2843f003408f8071005601ec11d821f04b608d409e854e84b713741b280991005087e11d800d023e01c4015874f0cba159412d815102aa197435681a30cba111c2f085150b7e1e4c10f92e30c6d087e2df878082c70d2c9d6411f80e20034015874f00f6047c0d1838104d5047e015807b0dae0742038c00d0e9e087c8c292e704ee09c408f821900e213749b78163141614fc8df407180e21a84006821f25ce09c413b9185023e08643b7834b00561d3c03d82c302e20514063825e8587003410f92e704e2110c08fc11f0d4201c208fc00d043e4614096802b00f6047c8c384dd02aa0c4c1a286d105850e1e298846d0bca4ad42eb43458cae1342189c6dd09da349c6888d0d07063452161cd9d1a9235941c18d7a823f003410f92e704e209dc8c2812d00e200ac03d811f06260b0c1a283818dba0e4a1a2c74f0be64ab420c42c380f600ac0069185025a))))) (q (q (q (ReplayFast.packedGroup 6 0x1fec074839f20f60bd212dc02d003a27dc9c2878f0ff62d841be82598dce094e868824b87fe41b201dc24b00761a8c151403b8496096412e908704a6096c1af94db00fa41d48c482f3167a0e8c7ad8a6b00763dcc7478acd0f4a48cc1b693012809096e129824b04b20974843825b23120bcc12f425b84ba01f4136825a85230b8c12f426da10e301212fcb3b07322cf212dc24b0d460a82129c25b04970974843839702ba53bca6d818700fa0a4444782532106467400580d7064219b485a8e8f21d203bc125827729ea0c0c1088bc9005e2f4435b86ef066e10548698e8521b1092e12e9087072e53bca6d807d0522467485a90832132097c1708f1700a2229a01dc03b2132092c85a918904da383a148c39704ba421ca7794db00fa0a448c482f304bf13e45a6425d84ba0e5c12f919d05235344900425fa10e09741cb94ef29b6097c8418295056e0acc148425fa10e09741cb94ef29b6097c14882b3052e0a560ae839720ea0a541b188530f790a5e843825d072e53bca6d888f00160c84747836329ea084214acf7320ea12141b14291a10e0e5ca7794db02ba3a1c85a800b06c63dcc4298267890a1ef212fd08704ba0e5ca7794db057242d41da836284bb096412f82670d46002c15082a304ba1aac35483a107523d6c919836d183e1b5c60c42679d0e0acc12d8e7c84bf0ae415b825920e6096e351908284b31a8ca60424f801a326c1d08b90849300341d08bd2848f1ba43738bbe847f1b0489b423980360d6c9ae80b0846b01548a7422982e60592111c367295508162d29472832b02bca0f8205093a4c3c38886c90e821d0c39a873b058e2f540ca833b05f101060ec8040840b075c2998bd483ab036c1cf410f85f20bcc0548204817f043c18b80be821f00941f79416811b147c2ee406980d2043c13c81d480d301a49d584b9023602340578229004a0c4403484b92756046c11a87c304461d2c0ec8e190baa2cb482a42358e7608d462d41958be641540ca85d6846b01a49d584b9023602340578229863205ba111c2230c9611148c6816f11c600ca111c43308f501a62f980690f861d2c520878280d301a48c685f30e961e0c057862f04465064163820283ab1aa40b44069815e0c640ea874b0c5e02bc97481d5181a17cc045849504721d2c9ff86311bda01a40b7891883ab1f0c3a586a90f2a44e20bac139069a075417287f902e908663bf80a329f21f7a0e8c1d11785084e16282f483ff20942c2860483c708f447287b483a3003444041cf801a1ef2060cbb917522e7c06087330a322cd45db86e3176a04dc5bf8557001a2dc2060c8cf1122233445d8bb9173e1d745d480c115b2073c9a28bba8183233c44888cb0fda17e41149411045a29e42c58623172613cc27a8b87018210d42f7812d1321073e5dc8ba9173e17e40e78b872996164c2c58a7907d62e4a0e7cba9173e245c5c981d1039e373c5dc41d1977a07444378d530a32468c14686e307ba26b45bf41d1815e162c49d8421283d073e5de85f9176e245c3998b931196233c290858b10e2224463741b5a59212a20d9c34d101d01c61a680708363211c2eb41a9825a0884719418382aa4bfc2a341818b6223520bbc64b1b420b340d98077118905c600683f082df09ec139803282db003460e4169801a0e5a0b3c3771d79058e0c082bd02fd058607d88dc82b7056c0c3815d801a119a0adc221030e00340d4819d02ba471c025818d02b63d7a0aec193001a061c081815d02b607fa0aec187001a064c0d4819d1f6a4a647af415b8b5a060a0a7c39f05ad0526006835c8117022c04884c08263003424241298252142c47386a7292d04a612a86a7292e015402886ab050204a42f387970c7a0b4c0698245230e1ef43e8868c82531a9c3d78280824b41fc1588e8c823f0e7c99940f7824a333c07b8cbf10b60494667811f19a62bdc0988cb5093a51d466289bf014211040e78cab045a17e410f82910b12136c651411f83be049466786a70252047a098c125199e218408fc11f17c90496098849d0249051636b8cce82631b5c65f412995ee02bc2f98129004612741aa41298a1623da08fc6df023d029624e868b299e1cdc3a086270149049621b81b30c961a9c34e82d5256e4d5c06a84ff092e12fc0289470808b14843ad85f90b1614642308c4511962334467887110fa22449d3855d0c420114458844b0849047e3538cbe81ff1d2c89840f58d720fc48ae828480cf019c61d40cf8c0e3e7a05bc2c705ed01f65b391e080e3203c18a94da80c3538410540478f2212b2009cf45002500ae27791d6801b00ac006804700c21a7403840618d46011e01580d900c215241a580d7019e0034a13838f008e1da4a8a80710d4e01c4a07896e80e325241da8a3c80c300ac00680610d52114c4ae4061931a0ea44a4402b80e21a74030802b06961d3c0388d5b00fa03d4038c02b00e20184094918500aa09d411f824e80e3018401580b700e101ee8e691c105e901c603d800d0d5601c203dc061005601ec05bc79f006201f626e82a480f70034015807100c21dbca04918525ce01543bf85a906961d3c3bc807b00fa08d41c78161016e1bd429684590822244472c8d8723320fcc8e386cc816f525c1418259016e18cc1cf40b7a3261b1c286407da5ce01ec02a834b0e9e4fe48cd93e727ea) (ReplayFast.packedGroup 6 0x74026405f829a057439794e0806b007401d807f0086007401d8035246612d4081804b238e053402f908120963ed4154820f20ea4f548f98477090249a484c8f1721b2434c87487e9010e039c2e3405f82060ed401d836307f61a8c81a856b08ee49a482e867320d900d61d98043003a00eca85809d07f600d40a080b5237a05341fd80b503ba017c915862f08c9017e1fd80b5020e017c15482b11cfa39d48f9926901c6398a02fc3fb016a041c1d083b321123a047f88f9301e2017c0428217239647649348a032119038e10b808507420ecc18582b11d3639c474a84cf022a03ac8e940b5a06a0ac473d409da1020ac47474099803a11fc1b1940280870074a6d914f26ee015402187e305d253c4353833880874ddc00e834d0076542c02190b520f20dd4185809916f63d6c1f39233237a36147438fa9032e202407880e5219248dc7854099803a00ec9bb807f8fee01369198f5a8087007401d804301c64ddc1fc8f5b07fe420491991bd021203ec15682ff1d1e1fbc7da81ab1e2e4a1c5bd8a6f0c06087439887ab16de472410f8292808700749bb834d2a16010c1fc8f5b246646f46c282431d1e3ed4916821d21ce18c43bb4043803a00ec1fc9080803b00ec6ac83f1003a453c9bb834d005202d49cc807f0fee06e425a809d00861a8434e87bd090a013415683ff2069013683c8fa906f20512021c09d013235641f8801d229e00ec014807f0fee4ddc05a8141069a4e6402a854903d6013435387bd090a074408080430e1a0c8ca7881b282031b8c375885702461ff2026c1eb254601341d083b5198a1ba4667409d81320fc400e9377007635648a7802900fe1fdc05a81b90a9207ac35186ab25460134351937702820d349cc914f00aa0e843eb8101013a16f40b288ed1991059619686e9117a410204ec3a1229e02742658279068a345a080caf50dd22bca04ec09d192a1b845f1409d8dd22f843708c92813302d41f8801d26ee00ec6ac914f005201fc0a080550a9248fc45a86a30d561fdc1f881eb01324a8c04e81230e120e845f386e1193102660f59321009a0e846688cc70dca333203fc01d07e24ddc05a8141229e01542a4807f247e2f4404c8bcf020206cc36780ff1795040618d832302021b3c5e54099a47e1aac5e8407f803a0fc49bb80b502820d346ac914f005201542a4950b013201fc1fa81ad296a0c8c295834702ca1e240bf821117922f0c375825282ff027432a416587e200741a6854926ee02d40a08d59013201fc0d694b5229e0154a85852b068e0fd4191831b005205fc0b290d082ff02641fa8323016a0fc400e9377035a092c1f8801d069a15249bb80b50282356404c807f035a52d48a780552a1614ac1a383f506460c6c0b2c0f5020302743634099803a0fc405a80990202059426583450f890596080809907e200749c99377229e01540db828282030fc400e834d2726203c19180b527324ddc0a0916b1ab2453c02a8549075e09e41148211096e0c64354859c81330fc400e834d2726203c05a93990202072404c8464820300741f880b526ee453c353834d27260f640e6880f06464e646ac8029025a0f740dc86ab04a611fc3de848516f2256c4ab875f02022ec41168d370bfa28c482086df08e904062f0926a81ff1aa463540f5848e495a05acd5907e200748a7802926ee01541a681eb0076471c0ae8067253203243fb8a6f01ea03fc3518a7f15064a8c53d86e9016903fe3528a7929e2099207ac01d07e2453c9bb80551ab2471c94c834d00ce032401d80290fee29bc541815d0a92203c19180b501ea29fc3c7869f0ef629ec39d86eb0caa29f207ac6e90d4629ea05ad08d06f23f5a014c56100e100760b486ab005223e40b480f5003a02cc1fa83150d46094c3748b5d07322dca00ec169003a03d401d80b5009903d60f586a3254502d61d488f9016a1ba40b483a10d46306a05acb2b152102ce5958b60809b010c18a94a4805305a4a8583f5005211943c887768087423415690d0805305a435481eb003a040401483f5062a010c179923301ea07d417a4029803a35640f5810107ea0c5402191c70646035c0b483f100521aa414082e30f4a02d4a1b8237016603a2021c049009a0bc4171802984be0ea4124401d82d20fc401d83f506360c8c18a87f7003a2d44021802901fe006c22e85a908ca059412f839f075e1b1c140874305c641ec1ec416581520bd207fc3f5062a03fc18d801d02d20bcc354828481ff0fc41fa831b062a00ec3fb801d00862d4406b83231ab209fc12f82e3016202d411b83010167522c1cf402982d200a4059827f0fc2097a059c0b3050a0bca059c2f503fa02cc232879101fd010e1fa8315003a0c6c0b480430d521242021c16907ea00ec18a87f716a227dc18d83230e0e072c01487fb0b5200741f88d5904fe0e7c12f84b705c500a602a804f05e20a4200ec01d005a05940c3817f00860324014815e82cb00b400e803b07ea0c543fb8323063623e40b481f3073234840b289f7270a1e3c3fd8b2b04b22dd20b2c02d003a0fd40b4950b02c907ce016801d00760fd418a87f706460c6c47c81692a1629b412d816584ba1174136802908ca05942f48782805300c4014801d03e603a2136c031005200743c880e903e6119212ec031005a00a400e831506460c6c1f885a908ca)) (q (ReplayFast.packedGroup 6 0x3424293990e860d0c7b98211105a1b741e183c502020aec0e6951528c204bc40940b38ee2036407780e30dae02ca071c77102ba003424293990e860844a8a87d10a16138c472829c81b3035c07880eb0a4202ac43a853a81571dc40ae800d090a4e641a783510422108421181010156142c25940d7801a12143b883eb02b902ae2f981e1098a02ac0a2408f811e024406b80d920e100ee0ac8147007604dc062d21505f100f6062803d02b90316062803d0b460034291876728121dfc6ba8469057d031601e897d0efe50240ae403d8d1e178c01e842d08761d343c1840b01c61eec06287170e21038e6ba803d085a25cc20180c5007a45b4963874d05961c4436584a104d61dac0ff403d807a10b429183bd066245b42d180e280db00cc11894d6807b45b4963800d00da00f43ed815e807b10b4036803d22da4b1c0068153011e050a0a9c42d22da4b1c00681530592050e6ac8d4b0ae100f629183bd22da4b1c006951f10024c7c01e831b07ee0b240bc803280db148c3a6806d0ed6452c27b406d80da050c2a1842d087645b4963800d0a461d344b984f707a209543b386ad0e4a1e0a0b2cd590c09057e8d0921b202208541784145812222b209bc03312f2057a097c77f0465048e59284d71ad9047684394c105e5006e016801b22c60c22060c0c1177904561d983a1153904362f58c9e81c714948c8840e809f043453c80e30d56013c540410d8d520572071c6d700b502d6277861280b7005c05a8b60802f00345bb810d001a2ddc0598bcd01c62ebc2e18bcf00b62e8c00b86ed172d005e1f18017273a06a4a56410d874629fa084c00d0c51040e006912080874634021402587520092013c02702e90406006880c81e3003442f40ef801a12aa06dc11d0445029605280da81d7003491f40e9801a2a6205dc3fb0175039e328854481c700341c580c38bc2327a05ac00d165502ce006911e80b71aa43558bb900b61b745c5405b8d561a8c5e080b3119630ac9cd86e3013617d402d40b386e21aac05983a314fe1aa45dc882d0dbe2d2c3e284e309960a3c5c040b193aa232c32f9476814f16dc9c84043808605da04ec23b06be00945e6409ba4ae03d404d4099801a32141d08b7c812b08dc0ae40638b6e16e40ae40538c9a19aa012c3a100fd006600c878f02d2000e012800300321e4c0ea85e5001a014c031849d146e02c406986f080a708d49bb4025800600643c981d50f1e1794391802528e61a4402980d3001a05a40d99499229d009600c8793000607543c7877d093a10e404a812f229e19a401240958bca4fec24a86130a56127424c85d30462347c3b78c3a804b003405a8688804707040ae40198eb2002e3a7874902d1000e2f2800300324cac06187830f76008c00582f905e6029c162841b0b4a1caa005c00b0bca00643c1932b01861eec0018025058a0bb4102402580461ce43dd82f507a6029c0e98882803317949c78793004a1df400593fb0132029c04e831f11a60e5c3c9877d001617949fd8099013a02b400c820903b6025495686ae813b002c2f2850101be1e4c9fd877d013202b400683f50d5e0cc2012c00b0bca1e4c9fd877d013202b400c81db05920b1401985a50d5d00663d0874529ae0412005c4950122082400584990006174c04885e5271e00648ae803304ee05a200cc2f905e602b416480328017009424e80030b9e126424a85d301221794016801b06b60cbc1ec821504120b14053851305f20064071877d0f2603a404e8613057a1dbc0be810d0cce221400589c8813b1e4c04e40e38bca4cac06194be813b0d6c00d802d065e1df407482410c260af43b7866705322212012c003093212542e980910bca01a40579375041200948ae823300ca0a22001c5e50b06028404e812f00d6000a04ec5e50b0653542ed85d70e6e1d142988099015a0cc4952809d06660034407409d8bca176c2eb85310b061cdc04c80ad0d664e3c04a816881331794a39835504261692001c5e50d66028409784950932000c104809504ee213204ac33100660f3c13882f280071794050812f069a1d3c24c86b307b217641ce82c90e7a1d04019800304ee02b41b782f90ce21ca4262407f801a308403f8cbf001a0e9c5f286db0d4e333a03fc00d00fe03dc213407f801a21aa037c00d07662daa02fc4a9026d013e3b8815c809b1a0c1c240438c9601e4139827b2416128c019403b809e046c0fc815e806b0f745148568803b010c00e803b006a01f4840806f1d1e02548de807f035642d402f804c812b010c01a807d003a01bc747803b20960694026814d14de4a643f7406f808600d403e801d007648cc25a904b0fde056c537814d009b007401d8043006a01f4840806f1d1e48cc25a804d0fde3ed45688a6f028207748079403250627ac84c406f803a00ec021803500fa420403790b500fe3d6a037c043006a01f4096801d00760c9c0378221237a4bdc3f78fb5201e2b448e5840122a220f43d887ed0c0607c2037c06f003a00ec021803500fa42041af904b013a025404c87711ea611fc0e493052805025678b833914860b74a018094816b1dc41334099806a010c03e801d06be00ec840904b013a3c5c30187b1105202643f783ba81334c1404c8789257d02768f986bb20ea0b741df847080ff03bc17f91bd25ee3ed4926900e809b) (q (ReplayFast.packedGroup 6 0x1d24042808711ea3f6c02b861b1ff21c642494057810a021c517809912d62c243ad894d0d3e012e36d8a26808325ac36a8a2280771e1c010c9d900370f7c009c00d138500060108081010a020c04385e7000207643cb80410782081c76982c9058a004c1e5803b1e92261c053808103b20f04042808701063b4c16482c50026366c2f382070f2e006c309403b85fa052c24f914c8037179c0ec8a050e921d9c523852b0e8e30bc308834d05fa33ba009c5e703b2081c3cb874900d2125424c82fd00ca004c01d85cf0c26079c18f8767144250c400d81190b5a28aa01dc5e703b2081c3cb8ded0bb24f0c3a282f9041a0f52009c03d080900062f3938f000201a4010801303ae012c01d8008809702040448083010e12740ca8eff063a0b2c0f1403b8bce4e3c000806903de008404085e7271e02fc034807b010600ec78d86e70e4100ee2f3938f0d9e001a009c0850106021c1e08ed3093a0f948e68edf1daa00243c3878500261b9c0034013810a021c1e389ce801328fc3688a548003179c9c78021010a020c04380011da6473476a80070db2057a000c5e7271e051c01080890106021c0048eff239a3c4c000810f0db2001e52e83e113a1000604485e7271e051c00480210106021c77f91cd1e260fec77392f7000e000400940098bce4e3c2e98013026d00062e980810106022404380211dfe0b1c17d82cb0bce201c3a4878303ae4e3c0ef87df0002086406694e111163d147838f271cc2002478e805901ce00cc2638847081a19b478f82af0d023bd2004c0b900120224041813b0b5a3ca2009c0070a561d9c0eb803b0bce4e3c010874903be020404191270946004c16f8073016e0b1ca0e847907a2388405480010b6203ba009c007224e128c2f388070a5600840eb803b0102034c06280a905961b0c01982db0026018437f81488027449c16d84a30102075c01981570291001e0038ced01aa034c3a485e70f06075c01d80210102032c5b284a3018a02a4165803300264bdc02580570166042c07040138946020401085e70e921e0c3ef82190026222c0b78e2101c31a8c79a8779091102a617b82f501520182062cb650946179c9c78749019a052c43380c505961c442c280e105ed032e010807b0bce02040448083010e175477f8f131e560b2c082801f0196113c0a580cc819702240418ec90ab6154c78f84731e51007e50d83e11395001e010807b0e92179c3c1803b000e1d043a285d50d8a06d40418089010e3bfc9fc808301123c4c4f68779105616ec410858b1e51001e04080210bce4e3c003801f0196052c03981010d8e1b1416384a10199040604180870ca2253408082f705ea22243498f0327ea19cc77841018ca225342f3808901060b1c36180cd0bae13ac79693f91de901ce0448083010e06d40398eff0d7e06c2039c4a107ca161417a400783ae039c0398033018a0b2c3889343036a001a039c1d701ce00c446080728197075c01d85e7271e0084122820b02024f0c31e8271019602d4263410185f202dc19f40a98dea4f0a01dc5e7271e0084040803d0a4a348c20281d7015204045b284a3094204941228d0100750496292803d1a4604045b287490bce1e0c20281d701a60494a4780610432031419b41258a4a2d9425185e7271e1d240ac80cb01ce0b2c17b800701c31d941e8403b848a038410581590076039c9a14101880a075c2f38ced0c2613bc12287110416056426340a98a4a1d240448083010e050c77f848d188633b420d861309d63bd479680df129a1d9470c40218d560082051c69b1299008608081250bce04bc0938a5d014602a40408085010e05144e89355106620d444888d1051a285401e8a470c2216b44ff85f501c20e2428d88fd137205ec01041458202049405785e7025e049c4f180410289049e0578085010e049c0a981751ff247348064175810a021c27a89e9138e4d5441a88d1051653120a9c0af02a613d40afc9e907c2271a0a9c085010e3fe417583f9200504be249928a824f0104081c6d9020504960578146820304043c7812703ae054c09281d702a60764057810f0db204bc4e84153814602a407386c50d960b2c20d8866825f02bc09781f503f202140439355106620d444888d1051a054c36c8a15007a449c4ff85f507124e6c47e81811371054e0eb80a3015202bc040810f13b6039c17d82c70d95051e4ee86d9144d05163698a4a824f04043c780af024e050e0928137821e0f242e98085010e07642ea86d914ba2744598935507c2285441a8256824f049c08085d301521d242ea88670eea452a097ca5d0db227a2093c081020204bc2e9878f0152128c09382f310ce028c38884a1036a1612093c1f503f602a43a482cb0d8600cc895812719ad04be080878f015e043c36c8a4b0da21aa451c412594461b3c513410f93c6040e36789e0820307ec95340f19dee3ce43398f2281df02e40048083010e397c780813b1df503ae4a680850106021c76983c1226a52cc7688edf0ce611bc76b40e392da1b6c51c40d992c61d7c1e340d793420e8449c40b38bce043c31e8866815705b406b800d01d61d4c3b88211090a057436f874f18ba3dcc9cc80f107e21d1439f874306a202cc2c481030b2e09bc04c80ab01b2232c3c685f5124e15f4436951508b2094437a8479024a2d1206cc77102ba) (ReplayFast.packedGroup 6 0x60008005804a256a000c72f000a00041cf80a51b9e001c4b386d912e1001e6e786db0dc2278a002c00d000a000404280890106021c1f8800712ca27644d083e32016425478981fb271e274419590b106220372003c001000a0fc43a480850112020c003897513860f7c8058f1303f61b6c9c58a5c800f000400283f1010a0224041808726aa0f8441a900b212a3c4c46881fb000e146c3c680090eb61b6c4a6869f1371001e042808726aa20d446885f5000e26bc14691271355001e2fa8085010e4d5441a88d118561b8c003896b1212449c4b440078db61b5436f938f0c82292c2cd8a38800b003400380050bea000404280870012035c1e3875f0db6373c4dc4009810a021c06c8964800f000400380050ba628bc00689d912ea1d24042808307e2270c1ef8ed50db629743c7812911ea3f7c117890307323dcc4cf4007800a174c0428087000e276400683f113860f7c7fa4007800a174c0428087000e00341f889a107c63fd2003c085010e0f840b88ff4800b021c0028007001e0084004400f810e0014003800f001a0fc44d083e32135003e0038087000a0f84004c1712135001e003894d000a0004004804b265e288c3688699143d00260028007129a003c0048083010e003434f83f11df207d424990390c36425a007c005001200440074007800a002400780110012006c00381f9000a07d40008087001a0fc481c8f5907e2021c0ce801f0b6242643c486190095007e47883a1009d006e0048005001e020c043801102e23be2008c3e3001a0f844d0400f8106021c008800f02e200ec77c401180020042007c9d90106021c781919300363be2003c66d000a00240008083010e3cd40038057001e286c00886930aa2156c7808ebf0b8640da008c97503f61b6c9c78a5c801f021404385f90eb62c244e540078cda3cd40028009000e07d40b8803b010e40e403490970c360192003c083010e1a4c3398ef1007646fc77c4005801200043a48083226a08fc8e6800703ae175424787670ed21d940c28f35129a0014078800f00223bcc3398f1080231e1c4ec83df1385003e78d8f251d9a156c41040058002053c16c82630bce034c08f8005271e19ac07186d103dd001e0048001001e001c36186ab01da07d48e68bec800f000411f800f00221aac8e680831e323ce479880070e2a0ce47864011801e000411f8069000244d404186a308de03c44a6400f8d8600040048011003e00c4355833d0d461b0c11f930f129a175402586c3239a44d43a480830a3a0b4c01f802d0ece1da400781851e6a1ba44ba8a1b1386120c1958167019d00c6355801f00221b0c00080090e92012c018933d04c217543a387670eca003c4a686e900f500c6000804b239a1d2404180410092186c2ea80590e2a00c4770405980961d24041800f000e1d9c2d88ee3270e4aba024c0830082185c7858f170e2a001a020c0831e123c543c38007065625d200fc0110d86000411f80090e9207ec0fc81f500d201cc3c1804b01da010400f877920f64c3c07c401f83ea07e43a4801f0ef2016200fc0810c2e3d4481f801f0342063c73c8505009203e409081bd02c501668328b070e2a001c8e6904a80831b0c11f807301da186c30c804100b240dc3bc8b0714923f3c0c4801e80b3170c0e2800d275d010630c861b008216c40c08b0707e20ff487040418c3216b4583822f003f23ac19588fc8023000411f80090e92015c00f804103f607d403487830022186c30c85ad22310106004801f0ece000402b86c3047e1d2404180411e66185c30d8f371dda16c49c385d5007d0106004801f0106000402b86c3047e010402c8eec808308fc04186190b5a3cda00fc0830002015c11f801f0082018477680a7001e1c9c1ff8f0e814f01ec2fc86db12d101ee36d897480c3000402b801f00821b0c11f805983ee0c1c9c7930f0a39010611f874901063ccc30b861b1e6e3bb4018c1f71a09007e0008057047e1d240fd81f500d21e0c008861b0c321de488c4011a0d2185c46f400f94ba17e450a40098002016411f800100b244d404280830022053c08f82d901a6037c01893df0d46253479a8061001201ec0538673001e3b42004c2d904c60a1c04280831dbe404c0208005003e19ac2fc8008814f0a1c9a69135010a01ec3398fef1fd63fb438a87870ec6297203dc2d904c60a1c04280831dae402400287870cd60022030d0311fe619cc810401180b200040428083010e1b0c0088edd206201a4814807301da401c38a8a5d13a2179c52383c70eba2852008c061002101a6355849280c3000435584930d4603aa008c0590d8600043a480850106018476d806500e601a4076900307fe3f8c07d81fd11ea00143bc8011204e0cac12640738f1e1cac9ac920e80cb0004032406180b21b0c000807300c2019602586a500c9018604280830c360184034872b26b2483c8b38ece80d329742fc85e700d101ce3bf878f0096018452e85f900d3291c50a406189ea1b6c987896680b302140438ffd00b201a4030404b809625aa034c6c70bce19d2032c96b0dbe287a030c087010a3ffc0308a2f14461b9c3758a270d3e2532030c085010e122c000800f1ff21d2430d86171fb63fec3bc88f480b302140438ffd0916000402c878f09263fe43718085010e015c30b87791ff50166371848b0002)))) (q (q (ReplayFast.packedGroup 6 0x1044024095801e020c00786dd0db2073c0b486a7002d01f635381cf0dbe01f2044c00d011101f600c806b801e01f200cc1d90032025400c85ed040e006407b80d9069a01aa06cc0f700320f64176836900d701ac03d406d9bda1764298806c8033006407b81cf01b2179c0ec82cd00920f5c00387948033012c00c879481f3184418f40f7a6be05a2038c2c511a601c41798279001e1f12075cec303ca3de202fd2c900bd032e00780ca813719b404d40ad826a1442048c399021101fe11680be805f00bc03f407b801e01ea02ec8dd00b9005601d8091015a12ec0198015023608e2003c00700321a9c27881ce800f4dec00380eb00320034078c07102c903be007808281d70b3403c86a701d503b6368807881d71b440e74079801e01e2017c02f0581009e017802681cf00bc8ff40e3805e048a04ec02f0139038601781d081bf00bc42a40dd805e219206cc02f0a9d035e017884e81ab00bc34640d1805e0d8a067c02f2a3503360178850819700bc1dd40c7805e3392062c02f1aa9030e0178b1e817f00bc56f40bd805e2ec205cc02f17f102de0178c00816700bc60940b1805e341a055c02f1ad902a60178d82814f00bc66940a5805e3542051c02f17d102860178cdc811300bc5f24087805e2c0a042c02f1671020e0178b8c810300bc5ff407f805e2f6a03ec02f169901ee0178b6280f300bc5e44077805e2c52039c02f15ed01660178b0c80a710cc029404d815e012c2f9871f0e3a0164479402f8ee205a4006877102ba01cc0e78211231a013413e827500ee00bc181407784ea09f4325918d0d4e086c0958172802b17bca03801480e704c405587710dae003c0ae952d00b501ae0e7835f02ba08dc2f686d71a0608ea003c5e703b24df405e84cd00d60b14003860d040637cc293400b8016031a034c00b1221019600592aa80c7002c1e840618016068a02cc00b25b9015e005833a8097002c89c404980161e0a023c00b229501160078895009d010e36b8b5a8083018c9ca403f801e01f201dc65905a201da01ac00f00b500c6163934305e900b619988da804f03dc6654025801e2e82000c0010455008600087a8803f0904064401ba1060472009c0130f8209c4181401384ee415a008c3e906921d7c29085f92346162c058400f87420ea400783b500fd003e006801100260034355801100361aa465e86a31986003c66880210dbe2f8c321875b003e32a44dd802515ea1b4437a84e31991009600686ab0022006c3548cbd0d46330c0078cd100421b7c5f186430eb6007c65489bb004a009c1b4818b09c615ca013c00f004a05040a881df0042006c1a7834d102100960ef800d0d56004400d86a9197a003c01086df17c645bc1b5836f06a20d3c13b88108043003c023801a803f00340048ca10a42334465983830b1604b421f935b1155006e3548011001a1aac65e86dd1929004e35581148023003c00686d900221b5c64886db074e2f72008c6a90026003400786d90e1e004400486a30dae26cc65c8c9d065a1ba400d8a1d195e1b6c022857317be329c27180350dea0a2c0688af080371ba40048c9d0ece329c0228047195d004e00686a90dae3302008c00d0dae0ecc54d400f875200340b68c210d56307c36b86a9183100260c18155272d00163af8b2e800300340028001076a24d2002c3a5000300040028009001a258a004c00500020e844954005802200040028009001e08841168227128623a42e086db00b61a9c2648652801f0014004800f0656016c36f86a5128d003e0068009126a004400280850106021c1cc892f12c20f8c0e18401127220f48b787ed025a07a2004c00d000a002413486db074226c435289b880130ca40088083010e0b9c00782270011003e008881b0fe6021404181ec8013003400483a113721a9c36f89b0801300441948083010e0b9c40d87f3264620646a9800d000a0e841fd89c3135e23c41458a1d0eca2532000c001002600041d089608003003c0048005010a021c00893230fd6354c8fa93550002006c00f86dd004a009c01089cc804f003c0048005010a021c00893230fd647d49aa80010036354c00f86dd0d4a00964e88043147100863a4878f0f0606644a6875b00421d0c1a9932d0dc630ac36e89b080430b34010401f8e92271c4f182cd0f1e1e0c0cc894d0eb6007c3a18021a6ba4ca42e683dd14c21b2200fd32d00f21b8c2e58c2b14b6269200dc001010a021c007801126461fac8fa93550c2a002400285e510964e3c4e84001810a021c007801126461fac8fa93550c2a0024000870f0db21b5c00d884b139a192c34e81128037271c02189de80230004482800d07422432007c009000a020400780a10086030c4ee86dd143d003e002800f01321aac4e8810d0db2271a007c00f010a021c9aa883511a238744a686a30009003e00280110036003c4cb867d144d006e002800f144e0eac47e9465073226e2007c6ab000900260048103001200140078a4b13c21b743528a34801f00143a4800f0da627743d389e280231e3c3c88a26801f00140448087001e191ca62400f80021854002889d0fea1aac3df40098bca00149c78c9f001200140008089010e292c3df87f10da2226c51c86470145002600286cf0dae1aa451a40078bce0d2c3a781d926fa04e401382c9020a01b46c389f51a39) (ReplayFast.packedGroup 6 0x35640078015000a013c00d93cf01910016001800f00021aac02d802707e24ddc00e80090dae1aa45cf8b930b162ea2000c001030a4afca12400180060004351886c8003000c0078031009e00bc01b8021000600041108037001e00c40278009005e009c2c48041038a04b40a686ab0d46005c0248bab17661ba405d8d351f7100060018027001e00c40278009005e0014000804100650006001802f0062003c0278009006e00940008b8f002600862e18fb4802700bc79f85890a72071c2408fae8003000c0178031001e013c0048027006e3e44002802526ee3cfc000836b0e863e149d285f9295a16247ca803f038e1aac3518ced0c26004c27085e70902211c25e858e80033e14007804f16f62e145d38b9b06f6162c2908fb5037e39bc01c80010f6e157a000c5fb0bee000420081c3107e0c1444894d3004100960018005006e00bc7c2800f0062013c0048027029a06ec2d08465003a184c0208fb7004a0e545d34025800617e435586a3002e1c2c0158024800b000c01b802f1f0a3e440078031009e009c5b78bb306e600140a685a108ca1aac35180170e162eac015c6e91f2d00160018027173a013c004824f0a422ecc69e802f1f224ddc1b58f3f06de1d1439f8743069e0d4400285f5016a184c4ea8f97005619bc5d54005800602640278009049e2ecc5ce8fb70c0217fc00285e70bca2b5c0ee816101d500162ec85d7039a07740fa8337000a3b0c7d7830d061e14e473781bf1f6900de01b8003001e00c40278009005e009c1af822100760de40238589038a04b40a686ab0d46005c0248bab17661ba405d8d352109011e023800280930124025939d0a99012e1168ad2809308b456e403b801e2db45b78b7b01962dac4138225273900de013800f005e00dc01d8003006e011e0078031009e170c3f74037800600dc0078031009e0024017802700821be40018027001e00c4027800900820de401785a108ca184c7ca8553174e1aac35180170e160094374908480832db45b7858b16d500fe00180270b42184c9bb836b25fe1cfc1a8877b03ba1dfc2ec40378006003c018804f004e3dcc9cc87450e7e00dc2c4877b02d61aa43c7801700ca1b5c0604037804e003c0178037007700cc5b74037804e00bc0078031009e053401b811127321d140ef835f0fde0de437c81bf1cfe00ec0fa8201101500ee3ee92111de500de00185c31ebd00c6007802f004e061c02280310326066c01ac3a300672db49d28b7a8063061c017803102b63e1491993d106dd00c6001802f004e061c007819f102a39bc12081df03fa3b0c01b80e500ea1eb46e787b9002e1b6404b401181fe000a005c00307e24ddc0a8917303b60d348a786ab0ece14ac354804700c601940058069002203c2017c00d007e000c35483dd29b631ac017800f07c62ef43688bca805f0f74a6d8c6b001e2dd43688b70805b000c9bb914f29b609549bd94b902360154019834d0eea01a2013c0030f2219f2011c0f501362f1200dc34d00cd00660cf93d1031900569bb84b5253246f44fb400380060252009d1710265000e0208002802317949bd81db006610ac25e80710479001e271801280070054001800f013a1a9c0e786dd0105000e0118061000e00640e786df0006028c05980b90036020405b80110111000e00c81cf0dbe001c05c801b010202cc0118027016e073c36f807d017e01fc056800300f5009e00c81cf0dbe001c011813d005d001e011801b0032073c3688079000e009c016808700c2001c06380b10eba028404c80dd01ce08b469b80ad0a220344422807a805b142c24e9054804f008c00d8019039e1b4403c800d0062009c016803500e6030c04280770022016201ac50b0be620bc47786f4805b00c401380230032073c368807900f60244016815c8063018401140278046001c00680d10036038c2858019039e00c4013824f014a17e41168d37001e2162013c0e30a42009c05480a70b160d243688079093a457ca3a8421022e0382013c6d1004e004400780bc8063001c06880e30032073c3688079015603140d783490bca1274a399475012603844928643039a02342ed85f513a900b62f9804b015e00b49bf813f0061006e00a80350032073c368807900760184006800707e21a84285801b0bca0aac04580490c22082437e82c70649012624e82ab0cca03e201dc019039e1b7c03540318a16013482a88e5211e1c441774023802a027200cc0150d4e027200ac0150e1e035200ac6d7039e1b3c03c80cf0db203a403d80ef04f2192c22280530f81001e07b81cf01da005400389ad0df62c840c88209013e1bda00ac00d004600546ac801901ee0334166808f039e00c4a41860500a200ec2cf823100664d7408d9377068100c601180fd0029008e00a80cd1a961bda00ac01901ee033400a82cd01e626b41e983d70d7a017c0d386f70062036ca52805d020e17340118049275e4cc43ca85ab0395017e047809f059a26b407984e900be161424e8604813f0b341e9809f01e50056166808f01ae1d0c36580d9002a027e04f84a3046103661ac834d034e29a4142405d8e8600c419f86f6802b005402e40d7859a22bc99480d31a960c8c30286f70d92005624d8014819b03dc06640d5801e037a01ec0d70d4e0364020803d01a9035e01e804101ae036601e86a90d56)) (q (ReplayFast.packedGroup 3 0x3c01393770b5a00740029173009e01142cc8009874601ba002c003000216b41a69377001e009c0028009009e20e400f4009800600049bb80050d461aac3549409229e01549bd834d0ece003c0178187028200240698d59104a06cc01682550022134ca4b805700460b7486a8e911e36437c25788a28013000c35186ab229e009c007802f00520024a6d824300221c0c0118816801300049bd834d03d6085400583d8800b000c2d68767096a11dc79d4001800a000c00083f1004e45f42a4800f005e16242e1804f008a0024a9880348013453c9bb8055069a009c2f381d900da0f64008839e800b00041f89377229e) (q (ReplayFast.packedGroup 2 0x3c355805a8003003400180010d52003c002804f0b621e2402d86cf0dae0ad43e285872a52001a002c003000a0fc4000803d001e00bc0138187001201142cc800b2a6609042d6904a8017000c00085ad0006009c0c38045000200f40048599000a0fc4017801d270a0dbc3bf8429003100160018001007a) (ReplayFast.packedGroup 1 0x3000a0e6400780010d56016c3548042800b000c007800d000a1aa443f40058006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35444 : (runProg 6 (evenMask 217) (s35444,get4 s35444 0) p35444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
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
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h79 h84 h94 h96 h100 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s35444 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,Z7346,(R u1 Z4 1)⟩,⟨Z693,Z4582,Z693,Z693⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5296,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2420,Z6178,Z2420,Z2420⟩⟩,⟨⟨Z194,Z3729,Z7601,Z194⟩,⟨(R Z912 u84 84),(R Z4766 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5421,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 Z2646 116),Z6814,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4046 u127 127),Z7822,(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),Z4976,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2059,Z5581,Z2059,Z2059⟩,⟨Z2864,Z6978,Z2864,Z2864⟩⟩,⟨⟨(R Z541 u79 79),Z4274,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1379,(R Z5112 u84 84),Z1379,Z1379⟩,⟨Z2238,(R Z5851 u127 127),Z2238,Z2238⟩,⟨(R u126 Z3205 126),Z7190,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3550,Z7380,(R u65 Z25 65)⟩,⟨Z758,Z4658,Z758,Z758⟩,⟨Z1712,Z5325,Z1712,Z1712⟩,⟨(R (R Z2477 u46 46) u64 64),Z6354,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z286,Z3822,Z7666,Z286⟩,⟨(R Z967 u84 84),(R Z4812 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u109 Z1911 109),Z5470,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6886,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4110,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),(R Z5041 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),Z5748,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2914,Z7017,Z2914,Z2914⟩⟩,⟨⟨Z561,Z4315,Z561,Z561⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5160 u84 84),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R Z2268 u36 36),Z5954,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3323,Z7240,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,Z7440,(R u1 Z42 1)⟩,⟨(R (R Z807 u79 79) u96 96),Z4698,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1755,Z5376,Z1755,Z1755⟩,⟨Z2507,Z6582,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z308 7),Z3866,Z7713,(R u7 Z308 7)⟩,⟨Z1049,Z4887,Z1049,Z1049⟩,⟨(R Z1974 u118 118),(R Z5498 u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2761,Z6906,Z2761,Z2761⟩⟩,⟨⟨Z469,(R Z4162 u84 84),Z469,Z469⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5063 u84 84),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5777,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),Z7048,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z593 u92 92),(R Z4366 u127 127),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1461,(R Z5184 u84 84),Z1461,Z1461⟩,⟨Z2287,Z6030,Z2287,Z2287⟩,⟨Z3384,Z7271,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3670,Z7474,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z854 65),(R Z4732 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1799 100),Z5401,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u54 Z2579 54),Z6725,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3959,Z7787,(R (R u71 Z333 71) u79 79)⟩,⟨Z1079,Z4937,Z1079,Z1079⟩,⟨(R u71 Z2012 71),Z5555,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6935,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z488,(R (R Z4187 u84 84) u127 127),Z488,Z488⟩,⟨(R u28 Z1291 28),(R Z5085 u84 84),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2217,(R Z5810 u127 127),Z2217,Z2217⟩,⟨(R u57 Z3032 57),Z7144,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z653,Z4539,Z653,Z653⟩,⟨(R u32 Z1557 32),Z5217,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6102,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3443,Z7300,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,Z7363,(R u1 Z12 1)⟩,⟨(R Z703 u94 94),Z4595,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1672 1),Z5301,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2427 u45 45),Z6234,(R Z2427 u45 45),(R Z2427 u45 45)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3757,Z7623,(R u7 (R u1 Z207 1) 7)⟩,⟨Z917,Z4778,Z917,Z917⟩,⟨(R u100 Z1866 100),Z5426,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2651,Z6836,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z369 71),Z4059,Z7827,(R u71 Z369 71)⟩,⟨(R u7 Z1145 7),Z5015,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2067 100),Z5713,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z2875 u127 127),Z6987,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z547,Z4290,Z547,Z547⟩,⟨Z1386,(R Z5144 u84 84),Z1386,Z1386⟩,⟨Z2242,(R Z5859 u127 127),Z2242,Z2242⟩,⟨(R (R Z3232 u61 61) u64 64),Z7197,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3585,Z7389,(R u65 Z29 65)⟩,⟨Z771,Z4666,Z771,Z771⟩,⟨(R Z1738 u36 36),Z5334,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2485,Z6374,Z2485,Z2485⟩⟩,⟨⟨Z290,Z3830,Z7678,Z290⟩,⟨(R u28 Z972 28),Z4855,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1925,Z5478,Z1925,Z1925⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6890,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R u65 Z431 65),Z4116,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1193 32),Z5045,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 Z2119 121),Z5754,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2924,Z7023,Z2924,Z2924⟩⟩,⟨⟨(R u28 Z565 28),Z4334,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5172 u84 84),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2274,Z5970,Z2274,Z2274⟩,⟨Z3341,Z7244,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,Z7456,(R u65 Z62 65)⟩,⟨(R u1 Z814 1),Z4710,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z5380,Z1765,Z1765⟩,⟨(R u121 Z2535 121),Z6614,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3881,Z7723,(R u7 Z315 7)⟩,⟨Z1054,Z4899,Z1054,Z1054⟩,⟨(R u7 Z1981 7),Z5503,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6911,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z476,(R Z4168 u84 84),Z476,Z476⟩,⟨(R u57 Z1248 57),(R Z5069 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2186,Z5784,Z2186,Z2186⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7068,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z597 u92 92),Z4383,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5188 u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u109 Z2325 109),Z6046,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3390,Z7277,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3692,Z7482,(R u71 (R u65 Z125 65) 71)⟩,⟨Z877,Z4748,Z877,Z877⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5405,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 Z2602 116),Z6739,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z3979 u84 84),Z7793,(R u7 Z337 7)⟩,⟨Z1103,Z4949,Z1103,Z1103⟩,⟨(R u71 Z2019 71),Z5566,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2830,Z6941,Z2830,Z2830⟩⟩,⟨⟨Z499,Z4219,Z499,Z499⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5091 u84 84),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2222,Z5814,Z2222,Z2222⟩,⟨(R u121 Z3048 121),Z7163,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4551 u127 127),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1566,Z5233,Z1566,Z1566⟩,⟨(R u126 Z2386 126),Z6118,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3449,Z7306,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3521,Z7367,(R u1 Z16 1)⟩,⟨(R u7 Z713 7),Z4608,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),Z5310,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u109 Z2438 109),Z6278,(R u109 Z2438 109),(R u109 Z2438 109)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3762,Z7636,(R u71 (R u65 Z233 65) 71)⟩,⟨Z941,Z4795,Z941,Z941⟩,⟨(R Z1895 u45 45),Z5458,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2657,Z6855,Z2657,Z2657⟩⟩,⟨⟨(R u1 Z389 1),Z4083,Z7834,(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),Z5025,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2071,Z5723,Z2071,Z2071⟩,⟨(R u54 Z2881 54),Z7002,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨Z551,Z4298,Z551,Z551⟩,⟨(R Z1390 u92 92),(R Z5150 u84 84),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2248,Z5864,Z2248,Z2248⟩,⟨(R u126 Z3302 126),Z7218,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3594,Z7396,(R u65 Z33 65)⟩,⟨(R u32 Z778 32),Z4675,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1743,Z5367,Z1743,Z1743⟩,⟨Z2490,Z6390,Z2490,Z2490⟩⟩,⟨⟨Z294,Z3840,Z7699,Z294⟩,⟨(R u28 Z978 28),Z4862,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u54 Z1936 54),Z5489,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u54 Z2720 54),Z6895,(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨Z453,(R Z4128 u84 84),Z453,Z453⟩,⟨Z1205,Z5052,Z1205,Z1205⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5768,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7028,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z576,Z4347,Z576,Z576⟩,⟨(R u28 Z1409 28),(R Z5176 u84 84),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2278,Z5994,Z2278,Z2278⟩,⟨Z3355,Z7258,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,Z7462,(R u65 Z67 65)⟩,⟨(R u1 Z823 1),Z4716,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1789 u36 36),Z5385,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2544 121),Z6658,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3886,Z7729,(R u71 Z319 71)⟩,⟨Z1067,(R Z4906 u84 84),Z1067,Z1067⟩,⟨(R u7 Z1990 7),(R Z5507 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6919,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z480,(R Z4176 u84 84),Z480,Z480⟩,⟨(R u121 Z1271 121),(R Z5073 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,(R Z5788 u127 127),Z2194,Z2194⟩,⟨Z3018,Z7077,Z3018,Z3018⟩⟩,⟨⟨(R Z621 u45 45),Z4411,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1490,(R (R Z5192 u84 84) u127 127),Z1490,Z1490⟩,⟨(R u109 Z2334 109),Z6066,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3417,Z7284,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z162,Z3708,Z7508,Z162⟩,⟨Z895,(R Z4757 u84 84),Z895,Z895⟩,⟨(R u100 Z1851 100),Z5409,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2629,Z6760,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z341 7),Z3991,Z7804,(R u7 Z341 7)⟩,⟨(R Z1123 u94 94),Z4960,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2024,Z5570,Z2024,Z2024⟩,⟨Z2848,Z6959,Z2848,Z2848⟩⟩,⟨⟨Z517,Z4243,Z517,Z517⟩,⟨Z1341,(R Z5096 u84 84),Z1341,Z1341⟩,⟨Z2228,Z5840,Z2228,Z2228⟩,⟨Z3071,Z7169,Z3071,Z3071⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4563,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z5266,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R u126 Z2393 126),Z6138,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3455,Z7328,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3527,Z7376,(R u65 Z20 65)⟩,⟨(R u7 Z720 7),(R Z4618 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),Z5321,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2461,Z6330,Z2461,Z2461⟩⟩,⟨⟨Z270,Z3789,Z7656,Z270⟩,⟨Z958,Z4804,Z958,Z958⟩,⟨(R u109 Z1902 109),(R Z5463 u127 127),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u116 Z2693 116),Z6878,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4098,Z7845,(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),Z5037,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2075 100),Z5740,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u116 Z2910 116),Z7006,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z555,Z4306,Z555,Z555⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5155 u84 84),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2255,Z5869,Z2255,Z2255⟩,⟨Z3318,Z7227,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,Z7425,(R u1 Z37 1)⟩,⟨Z799,Z4683,Z799,Z799⟩,⟨(R u100 Z1751 100),Z5371,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2502,Z6462,Z2502,Z2502⟩⟩,⟨⟨(R u7 Z302 7),Z3859,Z7704,(R u7 Z302 7)⟩,⟨(R u28 Z987 28),Z4870,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1954,Z5494,Z1954,Z1954⟩,⟨Z2738,Z6900,Z2738,Z2738⟩⟩,⟨⟨Z461,(R Z4135 u84 84),Z461,Z461⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5056 u127 127),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2151,Z5772,Z2151,Z2151⟩,⟨(R u121 Z2953 121),Z7035,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z583,Z4359,Z583,Z583⟩,⟨(R u28 Z1414 28),(R Z5180 u84 84),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u100 Z2283 100),Z6010,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3373,Z7264,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,Z7467,(R u65 Z71 65)⟩,⟨(R u65 Z847 65),Z4722,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1793 100),Z5397,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u121 Z2551 121),Z6690,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3935,Z7778,(R u71 Z326 71)⟩,⟨Z1074,(R Z4915 u84 84),Z1074,Z1074⟩,⟨(R u7 Z1996 7),Z5547,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6926,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z484,(R Z4182 u84 84),Z484,Z484⟩,⟨(R u121 Z1279 121),(R Z5081 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2206,Z5803,Z2206,Z2206⟩,⟨(R u57 Z3022 57),Z7109,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u109 Z635 109),(R Z4419 u127 127),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5205,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6082,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3427,Z7291,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3716,Z7584,(R Z166 u36 36)⟩,⟨Z908,(R Z4762 u84 84),Z908,Z908⟩,⟨(R u100 Z1855 100),(R Z5414 u127 127),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u116 Z2642 116),Z6788,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4022,Z7812,(R u71 Z361 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z4965 u127 127),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2052 u36 36),Z5575,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2852,Z6973,Z2852,Z2852⟩⟩,⟨⟨Z523,Z4256,Z523,Z523⟩,⟨(R u28 Z1349 28),(R Z5100 u84 84),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2234,Z5847,Z2234,Z2234⟩,⟨(R u116 Z3114 116),Z7179,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z683,Z4575,Z683,Z683⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5275,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2407,Z6154,Z2407,Z2407⟩,⟨Z3472,Z7338,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,Z7348,(R u1 Z5 1)⟩,⟨(R Z699 u94 94),Z4584,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1659,(R Z5297 u127 127),Z1659,Z1659⟩,⟨(R Z2423 u45 45),Z6186,(R Z2423 u45 45),(R Z2423 u45 45)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3750,Z7602,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z913 u84 84),(R (R Z4767 u84 84) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5422,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 Z2647 116),Z6815,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4047 u127 127),Z7823,(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),Z4977,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2061 100),Z5582,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R Z2872 u127 127),Z6981,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z544 u79 79),Z4278,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1381,(R Z5113 u84 84),Z1381,Z1381⟩,⟨Z2239,(R Z5852 u127 127),Z2239,Z2239⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),Z7191,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3564,Z7382,(R u65 Z26 65)⟩,⟨(R u32 Z761 32),Z4659,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1729,(R Z5326 u127 127),Z1729,Z1729⟩,⟨(R (R Z2478 u46 46) u64 64),Z6358,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z287,Z3823,Z7668,Z287⟩,⟨(R Z968 u84 84),(R Z4825 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u109 Z1914 109),Z5471,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6887,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4111,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),Z5042,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2112 121),(R Z5749 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u116 Z2921 116),Z7019,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u28 Z562 28),Z4316,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5162 u84 84),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u100 Z2270 100),Z5958,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3326,Z7241,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,Z7441,(R u1 Z43 1)⟩,⟨(R (R Z808 u79 79) u96 96),Z4699,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1756,Z5377,Z1756,Z1756⟩,⟨(R u57 Z2509 57),Z6586,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z309 7),Z3868,Z7714,(R u7 Z309 7)⟩,⟨Z1050,Z4890,Z1050,Z1050⟩,⟨(R Z1975 u118 118),Z5500,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2764,Z6908,Z2764,Z2764⟩⟩,⟨⟨Z470,(R Z4163 u84 84),Z470,Z470⟩,⟨Z1235,(R Z5064 u84 84),Z1235,Z1235⟩,⟨Z2180,Z5779,Z2180,Z2180⟩,⟨(R u121 Z2962 121),Z7049,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z594,(R Z4367 u127 127),Z594,Z594⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5185 u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u100 Z2288 100),Z6034,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3385,Z7272,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3689,Z7478,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z856 65),(R Z4733 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1805,(R Z5402 u127 127),Z1805,Z1805⟩,⟨(R (R Z2584 u52 52) u58 58),Z6727,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z334,Z3967,Z7788,Z334⟩,⟨Z1082,Z4941,Z1082,Z1082⟩,⟨(R u71 Z2013 71),Z5556,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2825,Z6937,Z2825,Z2825⟩⟩,⟨⟨Z490,Z4195,Z490,Z490⟩,⟨(R u28 Z1302 28),(R Z5086 u84 84),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2219,Z5811,Z2219,Z2219⟩,⟨(R u57 Z3034 57),Z7155,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z654,Z4543,Z654,Z654⟩,⟨(R u32 Z1560 32),Z5219,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6106,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3445,Z7302,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3506,Z7364,(R u1 Z13 1)⟩,⟨(R Z704 u94 94),Z4598,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1674 1),Z5305,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u109 Z2428 109),Z6238,(R u109 Z2428 109),(R u109 Z2428 109)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3758,Z7627,(R u71 (R u65 Z221 65) 71)⟩,⟨Z926,Z4781,Z926,Z926⟩,⟨Z1871,Z5427,Z1871,Z1871⟩,⟨Z2652,Z6838,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z370 71),Z4062,Z7829,(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),Z5017,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2068 100),Z5714,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R Z2876 u127 127),Z6988,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z548,Z4291,Z548,Z548⟩,⟨Z1387,(R Z5145 u84 84),Z1387,Z1387⟩,⟨Z2243,Z5860,Z2243,Z2243⟩,⟨(R (R Z3233 u61 61) u64 64),Z7198,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,Z7391,(R u65 Z30 65)⟩,⟨Z773,Z4668,Z773,Z773⟩,⟨(R u100 Z1739 100),Z5336,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2486,Z6378,Z2486,Z2486⟩⟩,⟨⟨Z291,Z3835,Z7679,Z291⟩,⟨Z973,Z4857,Z973,Z973⟩,⟨(R u54 Z1927 54),Z5479,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6892,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨Z436,(R Z4123 u84 84),Z436,Z436⟩,⟨(R u32 Z1197 32),(R Z5046 u127 127),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5757,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R Z2928 u118 118),Z7024,(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨(R u28 Z566 28),Z4335,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5173 u84 84),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2275,Z5974,Z2275,Z2275⟩,⟨Z3351,Z7245,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3637,Z7457,(R u65 Z63 65)⟩,⟨(R u1 Z817 1),Z4711,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1779,(R Z5381 u127 127),Z1779,Z1779⟩,⟨(R u121 Z2538 121),Z6626,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3882,Z7724,(R u7 Z316 7)⟩,⟨Z1056,Z4901,Z1056,Z1056⟩,⟨(R u7 Z1984 7),Z5504,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6912,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z477,(R Z4170 u84 84),Z477,Z477⟩,⟨(R u121 Z1265 121),(R Z5070 u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2187,(R Z5785 u127 127),Z2187,Z2187⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7070,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z598 u92 92),Z4387,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1484,(R (R Z5189 u84 84) u127 127),Z1484,Z1484⟩,⟨(R u109 Z2326 109),Z6050,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3412,Z7278,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3694,Z7483,(R u71 (R u65 Z126 65) 71)⟩,⟨Z879,(R Z4751 u84 84),Z879,Z879⟩,⟨(R u100 Z1848 100),Z5406,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2611 u118 118),Z6744,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z338 7),Z3983,Z7795,(R u7 Z338 7)⟩,⟨Z1105,Z4950,Z1105,Z1105⟩,⟨(R u71 Z2021 71),Z5567,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2836,Z6942,Z2836,Z2836⟩⟩,⟨⟨Z503,Z4227,Z503,Z503⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5092 u84 84),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2223,(R Z5815 u127 127),Z2223,Z2223⟩,⟨(R u121 Z3058 121),Z7164,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4554,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1579,Z5262,Z1579,Z1579⟩,⟨(R u126 Z2388 126),Z6122,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3451,Z7321,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3522,Z7369,(R u1 Z17 1)⟩,⟨(R u7 Z714 7),Z4610,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R Z5312 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6294,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩⟩,⟨⟨Z247,Z3763,Z7639,Z247⟩,⟨Z942,Z4796,Z942,Z942⟩,⟨(R Z1897 u45 45),Z5459,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2658,Z6866,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z392 1),Z4086,Z7836,(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),Z5026,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2072,Z5735,Z2072,Z2072⟩,⟨(R u54 Z2882 54),Z7003,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R u28 Z552 28),Z4299,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1391 u92 92),(R Z5151 u84 84),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2249,Z5866,Z2249,Z2249⟩,⟨(R u126 Z3304 126),Z7223,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,Z7414,(R u65 Z34 65)⟩,⟨Z780,Z4678,Z780,Z780⟩,⟨Z1744,Z5368,Z1744,Z1744⟩,⟨Z2495,Z6398,Z2495,Z2495⟩⟩,⟨⟨Z295,Z3841,Z7700,Z295⟩,⟨(R u28 Z981 28),Z4864,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1937,Z5491,Z1937,Z1937⟩,⟨(R u54 Z2723 54),Z6896,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z456,(R Z4130 u84 84),Z456,Z456⟩,⟨Z1212,(R Z5053 u127 127),Z1212,Z1212⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5769,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2949 121),Z7030,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z577,Z4348,Z577,Z577⟩,⟨(R u32 (R u28 Z1411 28) 32),(R (R Z5177 u84 84) u127 127),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u100 Z2279 100),Z5998,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3357,Z7260,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,Z7463,(R u65 Z68 65)⟩,⟨(R u65 Z840 65),(R Z4718 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u36 36),Z5386,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2547 121),Z6674,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3899,Z7772,(R u71 Z321 71)⟩,⟨Z1070,(R Z4911 u84 84),Z1070,Z1070⟩,⟨(R u7 Z1992 7),(R Z5508 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6920,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z481,(R Z4178 u84 84),Z481,Z481⟩,⟨(R u121 Z1274 121),(R Z5077 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2196,Z5799,Z2196,Z2196⟩,⟨(R u57 Z3019 57),Z7078,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z625 u45 45),Z4415,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5193,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u109 Z2336 109),Z6070,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3422,Z7286,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3710,Z7518,(R Z163 u36 36)⟩,⟨Z897,(R Z4758 u84 84),Z897,Z897⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5410,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2632,Z6761,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z342 7),Z4008,Z7808,(R u7 Z342 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z4961,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2030,(R Z5571 u127 127),Z2030,Z2030⟩,⟨Z2849,Z6962,Z2849,Z2849⟩⟩,⟨⟨Z518,Z4244,Z518,Z518⟩,⟨(R u28 Z1343 28),(R Z5097 u84 84),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2230,Z5841,Z2230,Z2230⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7171,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z679,Z4566,Z679,Z679⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z5270,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R u126 Z2394 126),Z6142,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3456,Z7329,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3533,Z7377,(R u65 Z21 65)⟩,⟨(R u7 Z722 7),(R Z4619 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),Z5322,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2463,Z6334,Z2463,Z2463⟩⟩,⟨⟨Z271,Z3806,Z7657,Z271⟩,⟨Z961,Z4807,Z961,Z961⟩,⟨Z1903,Z5466,Z1903,Z1903⟩,⟨(R u116 Z2694 116),Z6880,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4099,Z7847,(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),Z5038,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2076,Z5741,Z2076,Z2076⟩,⟨(R u116 Z2911 116),Z7008,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u28 Z556 28),Z4308,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1396 28),(R (R Z5156 u84 84) u127 127),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2258,(R Z5870 u127 127),Z2258,Z2258⟩,⟨Z3319,Z7233,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,Z7436,(R u1 Z38 1)⟩,⟨Z802,Z4686,Z802,Z802⟩,⟨(R u100 Z1752 100),(R Z5372 u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2504,Z6474,Z2504,Z2504⟩⟩,⟨⟨(R u7 Z304 7),Z3860,Z7708,(R u7 Z304 7)⟩,⟨Z1023,Z4874,Z1023,Z1023⟩,⟨Z1957,Z5495,Z1957,Z1957⟩,⟨(R Z2745 u61 61),Z6902,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z462,(R Z4146 u84 84),Z462,Z462⟩,⟨(R Z1231 u84 84),(R Z5057 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5773 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2955 121),Z7038,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z585,Z4360,Z585,Z585⟩,⟨(R u28 Z1418 28),(R Z5181 u84 84),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2284,Z6014,Z2284,Z2284⟩,⟨Z3375,Z7265,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z87,Z3663,Z7469,Z87⟩,⟨(R u65 Z849 65),(R Z4726 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1794 100),Z5398,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2556,Z6698,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z328 71),Z3939,Z7781,(R u71 Z328 71)⟩,⟨Z1075,(R Z4919 u84 84),Z1075,Z1075⟩,⟨(R u7 Z1997 7),Z5548,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6927,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z485,(R Z4183 u84 84),Z485,Z485⟩,⟨(R u121 Z1280 121),(R Z5082 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z5804,Z2207,Z2207⟩,⟨(R u57 Z3029 57),Z7119,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u109 Z644 109),Z4519,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1499 u125 125),Z5206,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6086,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3428,Z7295,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3718,Z7585,(R u100 Z182 100)⟩,⟨Z909,(R Z4763 u84 84),Z909,Z909⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5415,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 Z2643 116),Z6789,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4028,Z7814,(R u71 Z362 71)⟩,⟨Z1129,Z4972,Z1129,Z1129⟩,⟨(R Z2053 u36 36),(R Z5576 u127 127),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2854,Z6974,Z2854,Z2854⟩⟩,⟨⟨Z529,Z4259,Z529,Z529⟩,⟨(R u28 Z1350 28),(R (R Z5101 u84 84) u127 127),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2235,Z5848,Z2235,Z2235⟩,⟨(R Z3120 u92 92),Z7183,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z687,Z4576,Z687,Z687⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5276 u127 127),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2408,Z6158,Z2408,Z2408⟩,⟨Z3489,Z7339,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,Z7349,(R u1 Z6 1)⟩,⟨(R Z701 u94 94),(R Z4586 u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1663 1),Z5299,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2425 u45 45),Z6214,(R Z2425 u45 45),(R Z2425 u45 45)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3754,Z7604,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z914 u84 84),Z4774,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5424,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 Z2648 116),Z6832,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4051 u84 84),Z7824,(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),(R Z4978 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2062 100),Z5584,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z2873 u127 127),Z6985,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R Z545 u79 79),Z4286,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1384,(R (R Z5114 u84 84) u127 127),Z1384,Z1384⟩,⟨Z2240,Z5857,Z2240,Z2240⟩,⟨Z3229,Z7193,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3566,Z7383,(R u65 Z27 65)⟩,⟨(R u32 Z768 32),Z4662,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R Z1735 u36 36),Z5330,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6366,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z288,Z3824,Z7669,Z288⟩,⟨Z969,Z4849,Z969,Z969⟩,⟨Z1920,(R Z5472 u127 127),Z1920,Z1920⟩,⟨(R u116 Z2703 116),Z6888,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4114,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1177,Z5043,Z1177,Z1177⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5750,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u116 Z2922 116),Z7021,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u28 Z563 28),Z4327,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5163 u84 84),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2272,Z5962,Z2272,Z2272⟩,⟨Z3328,Z7242,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,Z7443,(R u1 Z44 1)⟩,⟨(R (R Z809 u79 79) u96 96),Z4702,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1757,Z5378,Z1757,Z1757⟩,⟨(R u57 Z2512 57),Z6606,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z312 7),Z3875,Z7715,(R u7 Z312 7)⟩,⟨Z1051,Z4891,Z1051,Z1051⟩,⟨(R Z1976 u118 118),Z5501,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6909,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z472,(R Z4166 u84 84),Z472,Z472⟩,⟨(R u57 Z1242 57),(R Z5066 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2183,Z5780,Z2183,Z2183⟩,⟨(R u121 Z2963 121),Z7050,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4368 u127 127),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5186 u84 84) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2291,Z6038,Z2291,Z2291⟩,⟨Z3386,Z7273,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3690,Z7479,(R u7 (R u1 Z101 1) 7)⟩,⟨Z859,Z4745,Z859,Z859⟩,⟨Z1817,Z5403,Z1817,Z1817⟩,⟨(R u116 Z2590 116),Z6731,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3974,Z7790,(R u7 Z335 7)⟩,⟨Z1088,Z4946,Z1088,Z1088⟩,⟨(R u71 Z2016 71),Z5557,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2826,Z6938,Z2826,Z2826⟩⟩,⟨⟨Z491,Z4199,Z491,Z491⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5087 u84 84) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2220,Z5812,Z2220,Z2220⟩,⟨(R u121 Z3046 121),Z7157,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z657,Z4546,Z657,Z657⟩,⟨(R u32 Z1562 32),Z5220,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6110,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3446,Z7303,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3517,Z7365,(R u1 Z14 1)⟩,⟨(R u7 Z707 7),Z4602,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),Z5307,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u109 Z2429 109),Z6246,(R u109 Z2429 109),(R u109 Z2429 109)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3759,Z7629,(R u71 (R u65 Z231 65) 71)⟩,⟨Z938,Z4782,Z938,Z938⟩,⟨(R Z1893 u45 45),Z5428,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2655,Z6848,Z2655,Z2655⟩⟩,⟨⟨Z386,Z4063,Z7831,Z386⟩,⟨(R u7 Z1148 7),Z5019,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2069 100),Z5715,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R Z2877 u127 127),Z6989,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u28 Z549 28),Z4292,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1388 u92 92),(R Z5146 u84 84),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2245,(R Z5861 u127 127),Z2245,Z2245⟩,⟨(R (R Z3234 u61 61) u64 64),Z7199,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,Z7392,(R u65 Z31 65)⟩,⟨(R u32 Z774 32),(R Z4670 u127 127),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u100 Z1740 100),Z5338,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2487,Z6382,Z2487,Z2487⟩⟩,⟨⟨Z292,Z3837,Z7684,Z292⟩,⟨(R u28 Z975 28),Z4859,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1928,(R Z5480 u127 127),Z1928,Z1928⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6893,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨Z440,(R Z4126 u84 84),Z440,Z440⟩,⟨(R u32 Z1200 32),Z5048,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2123 121),Z5758,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2945 57),Z7026,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z573,Z4342,Z573,Z573⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5174 u84 84),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u100 Z2276 100),Z5978,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3352,Z7247,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,Z7458,(R u65 Z64 65)⟩,⟨(R u1 Z819 1),Z4712,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1787 u36 36),Z5383,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2541 121),Z6638,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3883,Z7726,(R u7 Z317 7)⟩,⟨Z1058,(R Z4904 u84 84),Z1058,Z1058⟩,⟨(R u7 Z1986 7),(R Z5505 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2771 u125 125),Z6916,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z478,(R Z4171 u84 84),Z478,Z478⟩,⟨(R u121 Z1268 121),(R Z5071 u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2188,Z5786,Z2188,Z2188⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7073,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z599,Z4399,Z599,Z599⟩,⟨Z1485,(R Z5190 u84 84),Z1485,Z1485⟩,⟨(R u109 Z2330 109),Z6054,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3413,Z7279,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3696,Z7485,(R u71 (R u65 Z127 65) 71)⟩,⟨Z885,(R Z4752 u84 84),Z885,Z885⟩,⟨(R u100 Z1849 100),(R Z5407 u127 127),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2613,Z6749,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z339 7),Z3986,Z7798,(R u7 Z339 7)⟩,⟨Z1108,Z4952,Z1108,Z1108⟩,⟨(R u71 Z2022 71),Z5568,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2838,Z6945,Z2838,Z2838⟩⟩,⟨⟨Z514,Z4231,Z514,Z514⟩,⟨(R Z1339 u94 94),(R Z5093 u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2224,(R Z5816 u127 127),Z2224,Z2224⟩,⟨(R u121 Z3059 121),Z7166,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4561,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1590,Z5264,Z1590,Z1590⟩,⟨(R u126 Z2390 126),Z6126,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3452,Z7323,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3524,Z7370,(R u1 Z18 1)⟩,⟨(R u7 Z716 7),Z4611,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z5317,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,Z6302,Z2454,Z2454⟩⟩,⟨⟨Z268,Z3764,Z7654,Z268⟩,⟨Z943,Z4797,Z943,Z943⟩,⟨(R u109 Z1899 109),Z5461,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2659,Z6874,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z398 1),Z4093,Z7839,(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),Z5027,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2073 100),Z5736,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2888,Z7004,Z2888,Z2888⟩⟩,⟨⟨Z553,Z4302,Z553,Z553⟩,⟨(R Z1392 u92 92),(R Z5153 u84 84),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2252,(R Z5867 u127 127),Z2252,Z2252⟩,⟨(R (R Z3315 u96 96) u127 127),Z7224,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3596,Z7419,Z35⟩,⟨Z795,Z4679,Z795,Z795⟩,⟨(R u100 Z1749 100),Z5369,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2500,Z6430,Z2500,Z2500⟩⟩,⟨⟨Z296,Z3854,Z7701,Z296⟩,⟨Z982,Z4866,Z982,Z982⟩,⟨(R u54 Z1940 54),Z5492,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u54 Z2729 54),Z6897,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z459,(R Z4131 u84 84),Z459,Z459⟩,⟨Z1224,Z5054,Z1224,Z1224⟩,⟨Z2136,Z5770,Z2136,Z2136⟩,⟨(R u121 Z2951 121),Z7031,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z579,Z4350,Z579,Z579⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z5178 u84 84),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2281,Z6002,Z2281,Z2281⟩,⟨Z3359,Z7261,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,Z7464,(R u65 Z69 65)⟩,⟨(R u65 Z843 65),(R Z4719 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,Z5387,Z1791,Z1791⟩,⟨(R u121 Z2548 121),Z6678,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z3903 u84 84),Z7775,(R u71 Z322 71)⟩,⟨Z1072,(R Z4912 u84 84),Z1072,Z1072⟩,⟨(R u7 Z1993 7),Z5544,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6923,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z482,(R Z4179 u84 84),Z482,Z482⟩,⟨(R u121 Z1276 121),(R Z5078 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,Z5800,Z2198,Z2198⟩,⟨(R u57 Z3020 57),Z7079,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z631,Z4416,Z631,Z631⟩,⟨(R (R Z1496 u94 94) u125 125),Z5202,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u109 Z2339 109),Z6074,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3424,Z7287,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3713,Z7535,(R Z164 u36 36)⟩,⟨Z899,(R Z4759 u84 84),Z899,Z899⟩,⟨(R u100 Z1853 100),Z5412,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2635 u52 52),Z6775,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z343 7),Z4010,Z7809,(R u7 Z343 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z4963,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2044,Z5573,Z2044,Z2044⟩,⟨Z2850,Z6965,Z2850,Z2850⟩⟩,⟨⟨Z519,(R Z4251 u127 127),Z519,Z519⟩,⟨(R u28 Z1346 28),(R Z5098 u84 84),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2232,Z5844,Z2232,Z2232⟩,⟨(R u116 Z3102 116),Z7173,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z680,Z4567,Z680,Z680⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z5271,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2401,Z6146,Z2401,Z2401⟩,⟨Z3458,Z7334,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,Z7378,(R u65 Z22 65)⟩,⟨(R u7 Z723 7),Z4650,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),Z5323,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2472,Z6338,Z2472,Z2472⟩⟩,⟨⟨Z272,Z3809,Z7659,Z272⟩,⟨(R Z964 u84 84),Z4810,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u109 Z1905 109),Z5467,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6884,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4106,Z7850,(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),Z5039,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2080,Z5745,Z2080,Z2080⟩,⟨Z2912,Z7010,Z2912,Z2912⟩⟩,⟨⟨(R u28 Z558 28),(R Z4310 u127 127),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1397 28),(R Z5158 u84 84),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2261,(R Z5871 u127 127),Z2261,Z2261⟩,⟨Z3321,Z7237,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,Z7437,(R u1 Z39 1)⟩,⟨(R (R Z805 u79 79) u96 96),Z4688,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u100 Z1753 100),Z5373,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2505,Z6478,Z2505,Z2505⟩⟩,⟨⟨(R u7 Z305 7),Z3861,Z7709,(R u7 Z305 7)⟩,⟨Z1044,Z4883,Z1044,Z1044⟩,⟨(R Z1971 u118 118),Z5496,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2757,Z6904,Z2757,Z2757⟩⟩,⟨⟨Z464,(R Z4150 u84 84),Z464,Z464⟩,⟨(R Z1232 u96 96),(R Z5058 u84 84),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5775,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),Z7042,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z587,Z4362,Z587,Z587⟩,⟨Z1447,(R (R Z5182 u84 84) u127 127),Z1447,Z1447⟩,⟨(R u100 Z2285 100),Z6018,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3380,Z7266,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3665,Z7470,Z88⟩,⟨(R u65 Z851 65),(R Z4727 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1796 100),Z5399,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2560,Z6713,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z329 71),Z3947,Z7783,(R u71 Z329 71)⟩,⟨Z1076,(R (R Z4920 u84 84) u127 127),Z1076,Z1076⟩,⟨(R u71 Z2007 71),Z5549,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6929,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z486,(R Z4184 u84 84),Z486,Z486⟩,⟨Z1282,(R Z5083 u84 84),Z1282,Z1282⟩,⟨Z2210,Z5805,Z2210,Z2210⟩,⟨(R u57 Z3030 57),Z7124,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z646 u79 79),Z4527,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1553,Z5211,Z1553,Z1553⟩,⟨(R (R u109 Z2346 109) u125 125),Z6090,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3430,Z7296,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3719,Z7587,(R u100 Z185 100)⟩,⟨Z910,(R Z4764 u84 84),Z910,Z910⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5416 u127 127),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u116 Z2644 116),Z6802,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4039,Z7818,(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),Z4973,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2055 u36 36),Z5578,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2855,Z6975,Z2855,Z2855⟩⟩,⟨⟨Z535,Z4269,Z535,Z535⟩,⟨Z1358,(R Z5108 u84 84),Z1358,Z1358⟩,⟨Z2236,(R Z5849 u127 127),Z2236,Z2236⟩,⟨(R u126 Z3200 126),Z7185,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z689,Z4578,Z689,Z689⟩,⟨(R u32 Z1614 32),Z5279,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2411,Z6166,Z2411,Z2411⟩,⟨Z3493,Z7340,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3503,Z7350,(R u1 Z7 1)⟩,⟨(R Z702 u94 94),Z4594,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1666 1),Z5300,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2426,Z6218,Z2426,Z2426⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3756,Z7615,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z916 u84 84),Z4777,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5425,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 Z2649 116),Z6835,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4058,Z7826,(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),Z5010,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2064,(R Z5586 u127 127),Z2064,Z2064⟩,⟨Z2874,Z6986,Z2874,Z2874⟩⟩,⟨⟨Z546,Z4287,Z546,Z546⟩,⟨Z1385,(R Z5142 u84 84),Z1385,Z1385⟩,⟨Z2241,Z5858,Z2241,Z2241⟩,⟨Z3231,Z7195,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3581,Z7388,(R u65 Z28 65)⟩,⟨(R u32 Z770 32),Z4663,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R Z1736 u36 36),Z5333,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2482,Z6370,Z2482,Z2482⟩⟩,⟨⟨Z289,Z3825,Z7672,Z289⟩,⟨Z971,Z4852,Z971,Z971⟩,⟨Z1924,Z5475,Z1924,Z1924⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6889,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4115,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,Z5044,Z1182,Z1182⟩,⟨(R u121 Z2117 121),(R Z5752 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z2923 116),Z7022,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z564,Z4330,Z564,Z564⟩,⟨(R u28 Z1402 28),(R (R Z5164 u84 84) u127 127),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u100 Z2273 100),Z5966,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3333,Z7243,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,Z7455,(R u1 Z45 1)⟩,⟨Z811,Z4703,Z811,Z811⟩,⟨Z1763,Z5379,Z1763,Z1763⟩,⟨(R u57 Z2518 57),Z6610,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z314 7),Z3880,Z7717,(R u7 Z314 7)⟩,⟨Z1053,Z4892,Z1053,Z1053⟩,⟨Z1977,(R Z5502 u127 127),Z1977,Z1977⟩,⟨(R (R Z2767 u118 118) u125 125),Z6910,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z473,(R Z4167 u84 84),Z473,Z473⟩,⟨(R u57 Z1244 57),(R Z5067 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2185,Z5783,Z2185,Z2185⟩,⟨(R (R u121 Z2964 121) u125 125),Z7052,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z596 u92 92),Z4379,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5187 u84 84),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u109 Z2323 109),Z6042,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3388,Z7274,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3691,Z7480,(R u71 (R u65 Z115 65) 71)⟩,⟨Z864,Z4747,Z864,Z864⟩,⟨(R u100 Z1846 100),Z5404,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2596,Z6733,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z336 7),(R Z3978 u84 84),Z7791,(R u7 Z336 7)⟩,⟨(R Z1097 u30 30),Z4948,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2018 71),(R Z5558 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2827,Z6940,Z2827,Z2827⟩⟩,⟨⟨Z493,Z4211,Z493,Z493⟩,⟨Z1322,(R Z5088 u84 84),Z1322,Z1322⟩,⟨Z2221,(R Z5813 u127 127),Z2221,Z2221⟩,⟨(R u121 Z3047 121),Z7158,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z663,Z4548,Z663,Z663⟩,⟨(R u32 Z1563 32),(R Z5221 u127 127),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6114,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3447,Z7304,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3519,Z7366,(R u1 Z15 1)⟩,⟨(R u7 Z710 7),Z4606,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),Z5308,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2432,Z6274,Z2432,Z2432⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3760,Z7631,(R u71 (R u65 Z232 65) 71)⟩,⟨Z940,Z4793,Z940,Z940⟩,⟨Z1894,Z5429,Z1894,Z1894⟩,⟨Z2656,Z6852,Z2656,Z2656⟩⟩,⟨⟨Z387,Z4082,Z7833,Z387⟩,⟨(R u7 Z1149 7),Z5022,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2070,Z5722,Z2070,Z2070⟩,⟨Z2878,Z6991,Z2878,Z2878⟩⟩,⟨⟨Z550,Z4294,Z550,Z550⟩,⟨(R Z1389 u92 92),(R Z5148 u84 84),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2246,(R Z5862 u127 127),Z2246,Z2246⟩,⟨(R u126 Z3301 126),Z7201,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3593,Z7394,(R u65 Z32 65)⟩,⟨(R u32 Z777 32),(R Z4671 u127 127),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u100 Z1741 100),Z5366,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2488,Z6386,Z2488,Z2488⟩⟩,⟨⟨Z293,Z3839,Z7698,Z293⟩,⟨Z976,Z4861,Z976,Z976⟩,⟨Z1931,Z5488,Z1931,Z1931⟩,⟨Z2719,Z6894,Z2719,Z2719⟩⟩,⟨⟨Z452,(R Z4127 u84 84),Z452,Z452⟩,⟨(R u32 Z1202 32),Z5051,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2125 121),Z5759,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2947 57),Z7027,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z574,Z4343,Z574,Z574⟩,⟨(R u28 Z1408 28),(R Z5175 u84 84),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u100 Z2277 100),Z5982,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3353,Z7257,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,Z7460,(R u65 Z66 65)⟩,⟨(R u1 Z821 1),Z4714,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1788 u36 36),Z5384,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2542 121),Z6654,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3885,Z7727,(R u71 Z318 71)⟩,⟨Z1062,(R Z4905 u84 84),Z1062,Z1062⟩,⟨(R u7 Z1987 7),Z5506,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6917,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨Z479,(R Z4172 u84 84),Z479,Z479⟩,⟨(R u121 Z1270 121),(R (R Z5072 u84 84) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,(R Z5787 u127 127),Z2189,Z2189⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7074,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z620,Z4407,Z620,Z620⟩,⟨Z1487,(R (R Z5191 u84 84) u127 127),Z1487,Z1487⟩,⟨(R u109 Z2332 109),Z6058,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3415,Z7283,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z141,Z3707,Z7487,Z141⟩,⟨Z887,(R Z4753 u84 84),Z887,Z887⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5408,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2626,Z6755,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z340 7),Z3990,Z7802,(R u7 Z340 7)⟩,⟨Z1114,Z4959,Z1114,Z1114⟩,⟨(R u71 Z2023 71),Z5569,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2839,Z6955,Z2839,Z2839⟩⟩,⟨⟨Z515,Z4240,Z515,Z515⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5095 u84 84),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2226,Z5839,Z2226,Z2226⟩,⟨(R u121 Z3060 121),Z7167,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4562,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5265,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u126 Z2391 126),Z6134,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3454,Z7327,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3525,Z7372,(R u65 Z19 65)⟩,⟨(R u7 Z719 7),Z4614,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),Z5320,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2459,Z6318,Z2459,Z2459⟩⟩,⟨⟨Z269,Z3776,Z7655,Z269⟩,⟨Z954,Z4799,Z954,Z954⟩,⟨Z1900,Z5462,Z1900,Z1900⟩,⟨Z2665,Z6875,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z402 1),Z4094,Z7843,(R u1 Z402 1)⟩,⟨(R u71 Z1165 71),Z5036,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2074 100),Z5739,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u116 Z2909 116),Z7005,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u28 Z554 28),Z4303,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1393,(R Z5154 u84 84),Z1393,Z1393⟩,⟨Z2254,(R Z5868 u127 127),Z2254,Z2254⟩,⟨Z3317,Z7226,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3610,Z7420,(R u1 Z36 1)⟩,⟨Z797,Z4682,Z797,Z797⟩,⟨(R u100 Z1750 100),Z5370,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2501,Z6434,Z2501,Z2501⟩⟩,⟨⟨Z298,Z3858,Z7702,Z298⟩,⟨(R u28 Z984 28),Z4869,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1951,(R Z5493 u127 127),Z1951,Z1951⟩,⟨Z2735,Z6898,Z2735,Z2735⟩⟩,⟨⟨Z460,(R Z4132 u84 84),Z460,Z460⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5055 u127 127),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2145,Z5771,Z2145,Z2145⟩,⟨(R u121 Z2952 121),Z7033,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z581,Z4358,Z581,Z581⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z5179 u84 84),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u100 Z2282 100),Z6006,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3372,Z7262,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,Z7465,(R u65 Z70 65)⟩,⟨(R u65 Z845 65),(R Z4720 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1792 100),Z5388,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u121 Z2550 121),Z6686,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3911,Z7777,(R u71 Z325 71)⟩,⟨Z1073,(R Z4914 u84 84),Z1073,Z1073⟩,⟨(R u7 Z1995 7),Z5545,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6925,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z483,(R Z4181 u84 84),Z483,Z483⟩,⟨(R u121 Z1277 121),(R Z5079 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2200,(R Z5801 u127 127),Z2200,Z2200⟩,⟨(R u57 Z3021 57),Z7081,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4418 u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5204,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6078,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3425,Z7289,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3715,Z7579,(R Z165 u36 36)⟩,⟨Z907,(R Z4761 u84 84),Z907,Z907⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5413,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 Z2640 116),Z6784,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4014,Z7811,(R u7 Z344 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z4964,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2046,Z5574,Z2046,Z2046⟩,⟨Z2851,Z6968,Z2851,Z2851⟩⟩,⟨⟨Z522,Z4254,Z522,Z522⟩,⟨(R u28 Z1347 28),(R Z5099 u84 84),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2233,(R Z5846 u127 127),Z2233,Z2233⟩,⟨Z3103,Z7177,Z3103,Z3103⟩⟩,⟨⟨Z682,Z4574,Z682,Z682⟩,⟨(R (R Z1605 u79 79) u127 127),Z5274,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2406,Z6150,Z2406,Z2406⟩,⟨Z3471,Z7336,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,Z7379,(R u65 Z23 65)⟩,⟨(R u7 Z725 7),Z4651,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1706,Z5324,Z1706,Z1706⟩,⟨(R (R Z2475 u46 46) u64 64),Z6350,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z285,Z3821,Z7660,Z285⟩,⟨(R Z966 u84 84),Z4811,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u109 Z1908 109),Z5469,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u116 Z2697 116),Z6885,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4107,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),Z5040,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,Z5747,Z2083,Z2083⟩,⟨Z2913,Z7016,Z2913,Z2913⟩⟩,⟨⟨(R u28 Z560 28),(R Z4311 u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1398 28),(R Z5159 u84 84),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2264 u36 36),(R Z5872 u127 127),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3322,Z7239,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,Z7439,(R u1 Z40 1)⟩,⟨(R Z806 u79 79),(R Z4691 u127 127),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u100 Z1754 100),Z5375,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2506,Z6518,Z2506,Z2506⟩⟩,⟨⟨(R u7 Z306 7),Z3863,Z7711,(R u7 Z306 7)⟩,⟨Z1046,Z4885,Z1046,Z1046⟩,⟨(R Z1973 u118 118),Z5497,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2758,Z6905,Z2758,Z2758⟩⟩,⟨⟨Z467,(R Z4154 u84 84),Z467,Z467⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5062 u84 84),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5776,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2957 121),Z7044,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z590,Z4364,Z590,Z590⟩,⟨Z1458,(R Z5183 u84 84),Z1458,Z1458⟩,⟨(R u100 Z2286 100),Z6026,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3382,Z7267,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3666,Z7473,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z853 65),(R Z4730 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1797 100),Z5400,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u54 Z2566 54),Z6719,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u71 Z332 71),Z3951,Z7786,(R u71 Z332 71)⟩,⟨Z1077,Z4935,Z1077,Z1077⟩,⟨(R u71 Z2010 71),(R Z5550 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6931,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z487,(R (R Z4186 u84 84) u127 127),Z487,Z487⟩,⟨Z1288,(R Z5084 u84 84),Z1288,Z1288⟩,⟨Z2212,Z5808,Z2212,Z2212⟩,⟨(R u57 Z3031 57),Z7141,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z652,Z4531,Z652,Z652⟩,⟨(R u32 Z1554 32),Z5216,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6098,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3441,Z7298,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3722,Z7597,(R Z188 u84 84)⟩,⟨(R Z911 u84 84),(R Z4765 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1859 100),(R Z5417 u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u116 Z2645 116),Z6809,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4042,Z7820,(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),Z4975,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2057 100),(R Z5580 u127 127),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2863,Z6976,Z2863,Z2863⟩⟩,⟨⟨(R Z540 u79 79),Z4270,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1378,(R Z5109 u84 84),Z1378,Z1378⟩,⟨Z2237,Z5850,Z2237,Z2237⟩,⟨(R u126 Z3202 126),Z7187,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z691,Z4579,Z691,Z691⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5283,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2418,Z6174,Z2418,Z2418⟩,⟨Z3495,Z7342,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35444 ok35444)
