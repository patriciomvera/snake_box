import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s13770 : Store4 := (node (node (node (node (node (lf 90117) (lf 15906218155) (lf 1957999) (lf 675614717204676616)) (node (lf 6346382602072256233604) (lf 1414162721943142426) (lf 3457325) (lf 8559955859918876213260)) (node (lf 2214780949) (lf 50033081294923) (lf 3187075) (lf 8560226081394077073430)) (node (lf 2214846493) (lf 52232641372183) (lf 128649974579264) (lf 2214846493))) (node (node (lf 1335431) (lf 12819243183) (lf 811091) (lf 7674593206973476683784)) (node (lf 1695903) (lf 11732417495893935505438) (lf 3195205) (lf 7231799298206673846292)) (node (lf 85232590957989897410068490) (lf 1679437) (lf 9329049664) (lf 8560172043696106668064)) (node (lf 1876141) (lf 1704096) (lf 128650914381888) (lf 1876141))) (node (node (lf 10000375941) (lf 3959857203) (lf 3350935) (lf 828737104535552008)) (node (lf 14026940557) (lf 13624729795) (lf 3473755) (lf 891794096388620308)) (node (lf 18143888187405) (lf 1062963875027697804) (lf 9329115248) (lf 8560226095687728234544)) (node (lf 11879637129) (lf 62129454243941) (lf 125352379465828) (lf 11879637129))) (node (node (lf 9740205138888510980100) (lf 11437260579666835947542) (lf 3326223) (lf 8560226073697495678984)) (node (lf 3557007381) (lf 113263053914246) (lf 3244399) (lf 7010591492808599076886)) (node (lf 2214846487) (lf 13893198023) (lf 1053941276905127988) (lf 936857580453101638)) (node (lf 1400875) (lf 1630361895557480490) (lf 6789068426640514777096) (lf 1400875)))) (node (node (node (lf 286731) (lf 1433647) (lf 13503521126143666798638) (lf 7453178234893030866952)) (node (lf 647215) (lf 104466222637226) (lf 3391797) (lf 8559964867118130970636)) (node (lf 3825475607) (lf 99740291233317385855918090) (lf 9060401163) (lf 828747000140202010)) (node (lf 10805829789) (lf 52232909840411) (lf 112158239719488) (lf 10805829789))) (node (node (lf 1335443) (lf 16040452267) (lf 206716307046456) (lf 7305676339897124077576)) (node (lf 1140957193) (lf 12819325087) (lf 3260743) (lf 6789122476433113088020)) (node (lf 120407060603027) (lf 1495239061920104516) (lf 9329115200) (lf 7305739406784581795878)) (node (lf 1026919682631024772) (lf 1876069) (lf 125351171489864) (lf 1026919682631024772))) (node (node (lf 1613957) (lf 1387139475112869908) (lf 3211529) (lf 7305793433487435923464)) (node (lf 11879587985) (lf 11953940561512599404548) (lf 3342687) (lf 6789095455934860443670)) (node (lf 103914654638235) (lf 5436465227) (lf 85769960947740) (lf 8560172056890246201400)) (node (lf 15637733513) (lf 62129454243913) (lf 5460866824533992112136) (lf 15637733513))) (node (node (lf 352267) (lf 3825655861) (lf 3195163) (lf 5682263784414951669772)) (node (lf 12147990677) (lf 113263053914246) (lf 3457393) (lf 7674674279463350894614)) (node (lf 6375596059) (lf 62127843418185) (lf 8053588022) (lf 1044949469739335760)) (node (lf 129204361715875) (lf 131407411765419) (lf 666607517949919240) (lf 129204361715875)))) (node (node (node (lf 548899) (lf 3154468903) (lf 16040943791) (lf 7231844327605877866504)) (node (lf 1302673) (lf 12685107373) (lf 3408183) (lf 6789122472035066576908)) (node (lf 3825377289) (lf 129206375243971) (lf 98965106786356) (lf 7010591498306157215776)) (node (lf 2886000675) (lf 14698496154) (lf 119854284357696) (lf 2886000675))) (node (node (lf 1409359877) (lf 62125695688749) (lf 1949886) (lf 7305703361494888349704)) (node (lf 2214731785) (lf 35737953509409) (lf 3342667) (lf 8560009907512451268628)) (node (lf 8043492070650799079562) (lf 130306155323595) (lf 9060532310) (lf 8560118003799113007142)) (node (lf 10847144912193109417990) (lf 129757943210180) (lf 7517028424) (lf 10847144912193109417990))) (node (node (lf 319495) (lf 12416622741) (lf 3178765) (lf 7453376393276635529224)) (node (lf 1543675923) (lf 13758931077) (lf 3539301) (lf 7231844335302459260950)) (node (lf 103914654638229) (lf 6375989323) (lf 981879284820557868) (lf 8560226100085774745656)) (node (lf 1515657) (lf 66527500738633) (lf 6789032397843495747592) (lf 1515657))) (node (node (lf 1400971) (lf 4362543157) (lf 3375389) (lf 6493920523659648335884)) (node (lf 3691241495) (lf 57729796874311) (lf 3424627) (lf 8560145016600784257046)) (node (lf 10805829787) (lf 12396716465226540187664) (lf 8053768246) (lf 10805829787)) (node (lf 8633913991695816810634) (lf 130857655943338) (lf 6124994647185017716744) (lf 8633913991695816810634)))) (node (node (node (lf 1204357) (lf 7449468967) (lf 7584211025) (lf 8560009900915381501960)) (node (lf 1302663) (lf 12684992669) (lf 3162431) (lf 7305739392490930634764)) (node (lf 50031738724379) (lf 8043708269824413548682) (lf 9060401216) (lf 8781478929385495396384)) (node (lf 11476983971) (lf 1576312102422429726) (lf 128649974825024) (lf 11476983971))) (node (node (lf 9463472261) (lf 11216124835161333678096) (lf 3187075) (lf 7010591485112017682440)) (node (lf 5436088337) (lf 5570617411) (lf 3342673) (lf 7305739396888977145876)) (node (lf 1286173) (lf 114912724033677) (lf 7517028363) (lf 7231952435987167510576)) (node (lf 1515687) (lf 56631493189671) (lf 112158240014412) (lf 1515687))) (node (node (lf 1368199) (lf 34638441930775) (lf 3211535) (lf 8781541966586139164680)) (node (lf 10403094675) (lf 98530627489893313900199942) (lf 3391851) (lf 6789149499130388987926)) (node (lf 846764701413228684) (lf 7449862223) (lf 1053941275965259828) (lf 891820484667686980)) (node (lf 15637881009) (lf 1925227) (lf 8559919828922833928200) (lf 15637881009))) (node (node (lf 42334217805837) (lf 1531963) (lf 3260711) (lf 7305577262904345001996)) (node (lf 86871553228934) (lf 44535120437257) (lf 3375481) (lf 7674737329858134196246)) (node (lf 12819095707) (lf 6107619411) (lf 102262634971194) (lf 12819095707)) (node (lf 26941055131661) (lf 15906676941) (lf 7231799291609604079624) (lf 26941055131661))))) (node (node (node (node (lf 286725) (lf 12684992653) (lf 62129856929895) (lf 8559964864919107715080)) (node (lf 7526974222789667537028) (lf 105016045559979) (lf 3178801) (lf 8781316788803793485836)) (node (lf 1543675913) (lf 50032947060803) (lf 3219847) (lf 6789149501329412243482)) (node (lf 2214830097) (lf 1540282755446358038) (lf 7516782656) (lf 2214830097))) (node (node (lf 1597575) (lf 16040468655) (lf 811059) (lf 747672311242735624)) (node (lf 1695919) (lf 11732417495893667069982) (lf 3162439) (lf 7305586274501646270484)) (node (lf 87421711769747) (lf 44535388921925) (lf 8053587975) (lf 891800693458386976)) (node (lf 1482885) (lf 6913040483) (lf 8053981248) (lf 1482885))) (node (node (lf 1155205) (lf 3959873587) (lf 3482023) (lf 8560117987306438590472)) (node (lf 10805715081) (lf 111063963566275) (lf 3490139) (lf 8560181044298291658772)) (node (lf 1279039888305635348) (lf 1062962225558880396) (lf 774704905868115996) (lf 8560145035292481929272)) (node (lf 15637815463) (lf 66527500755045) (lf 125352379547748) (lf 15637815463))) (node (node (lf 79174032212100) (lf 11437233557518980268054) (lf 3227927) (lf 1044909887320735752)) (node (lf 10537312403) (lf 113263053914246) (lf 3285391) (lf 7231952421693516349462)) (node (lf 6375612447) (lf 16040714443) (lf 98964100481076) (lf 8560226107782356140102)) (node (lf 58827831877675) (lf 131407546245323) (lf 7231790284410349322248) (lf 58827831877675)))) (node (node (node (lf 548875) (lf 3288719403) (lf 13503521126143398363182) (lf 6125039683181291503624)) (node (lf 81605370723245044590002182) (lf 104466222637210) (lf 3473717) (lf 6125012663782550487052)) (node (lf 3825393673) (lf 99740291233317385788735498) (lf 94567060389932) (lf 6789149504627947126816)) (node (lf 10805813393) (lf 1558295504352788506) (lf 128649974693952) (lf 10805813393))) (node (node (lf 1597587) (lf 12819226791) (lf 1941693) (lf 765686709752250376)) (node (lf 2214731789) (lf 105015844126878) (lf 3293511) (lf 7231844334202947633172)) (node (lf 120409073885339) (lf 1495239061920104460) (lf 9060679752) (lf 7453313359374526644262)) (node (lf 56628540137507) (lf 1603338648727339076) (lf 125351842578504) (lf 56628540137507))) (node (node (lf 1105927) (lf 169328549208084) (lf 3227913) (lf 7674728314962298044424)) (node (lf 14027071633) (lf 13758931139) (lf 3514795) (lf 8559982887014198624278)) (node (lf 103914386186389) (lf 5436465223) (lf 94566053494828) (lf 7674737348549831868472)) (node (lf 1515697) (lf 66527500755017) (lf 5534653800828964536328) (lf 1515697))) (node (node (lf 614411) (lf 4362543159) (lf 3244315) (lf 5903624713299868942348)) (node (lf 12147925125) (lf 44535120453701) (lf 3482023) (lf 828744801116946454)) (node (lf 4228112407) (lf 12396576851988690042896) (lf 7516782646) (lf 8781695128555888640080)) (node (lf 129205167022243) (lf 130857723322570) (lf 8559955857719852957704) (lf 129205167022243)))) (node (node (node (lf 77978150488493595035746308) (lf 4228243499) (lf 131407344681134) (lf 7305631303900850290696)) (node (lf 1433745) (lf 12685107357) (lf 3522871) (lf 8560009903114404757516)) (node (lf 3825475593) (lf 129207314784459) (lf 98965107179572) (lf 7231952427191074488352)) (node (lf 6644097059) (lf 14698496154) (lf 119854821228608) (lf 6644097059))) (node (node (lf 4630585349) (lf 62126769446957) (lf 991345) (lf 7674638242969750470664)) (node (lf 3288473609) (lf 1597507) (lf 3457357) (lf 6789149498030877360148)) (node (lf 8043618172539944263818) (lf 114912724082829) (lf 9060614230) (lf 8781478932684030279718)) (node (lf 88859811120685952352403462) (lf 61029942616135) (lf 8053899336) (lf 88859811120685952352403462))) (node (node (lf 581639) (lf 12685058197) (lf 3260685) (lf 7674737322161552801800)) (node (lf 1812111379) (lf 1026932878448541828) (lf 3408231) (lf 7305631311597431685142)) (node (lf 103914654638221) (lf 7449731147) (lf 94566053969964) (lf 8781695115361749106744)) (node (lf 1908921) (lf 66528037642313) (lf 7305541231908302716936) (lf 1908921))) (node (node (lf 1663115) (lf 8120639541) (lf 3277089) (lf 6789068428839538032652)) (node (lf 5838725143) (lf 44535120453641) (lf 3506547) (lf 7305793441184017317910)) (node (lf 10805829783) (lf 14027448525) (lf 128650377510966) (lf 10805829783)) (node (lf 8633913990596238000266) (lf 15906726117) (lf 6493929528659879837704) (lf 8633913990596238000266)))) (node (node (node (lf 1335429) (lf 7449600047) (lf 62129856716849) (lf 6789149491433807593480)) (node (lf 1433735) (lf 851282596235411612) (lf 3277119) (lf 8560226075896518934540)) (node (lf 50031738740763) (lf 8634004080183119200394) (lf 6845628427) (lf 7305793446681575456800)) (node (lf 1482915) (lf 1576312102153994270) (lf 7517028416) (lf 1482915))) (node (node (lf 10000343173) (lf 11879686289) (lf 3195139) (lf 7231952413996934955016)) (node (lf 5436219409) (lf 6644359235) (lf 3359063) (lf 7674674278363839266836)) (node (lf 18143888236565) (lf 130306155323533) (lf 9060679782) (lf 7305739412282139934768)) (node (lf 1368201) (lf 61029808136231) (lf 8053981270) (lf 1368201))) (node (node (lf 1630343) (lf 31339772698647) (lf 3244303) (lf 909801897828368392)) (node (lf 10403111059) (lf 98531217785703672605851654) (lf 3441003) (lf 8560036930209727168534)) (node (lf 846763051944411276) (lf 14027448523) (lf 98963563216948) (lf 8560181070686570725444)) (node (lf 15637815433) (lf 61030076604459) (lf 5534689829625983565832) (lf 15637815433))) (node (node (lf 81000833945388945089052676) (lf 34638576050203) (lf 3309863) (lf 7453151215494289850380)) (node (lf 86871553228934) (lf 57729259970569) (lf 3408249) (lf 891795195900248086)) (node (lf 12819095703) (lf 1613973) (lf 102262635036730) (lf 12819095703)) (node (lf 164929764409356) (lf 15906676909) (lf 7305586267904576503816) (lf 164929764409356))))) (node (node (node (node (lf 548869) (lf 15906218125) (lf 62129856897071) (lf 6789095448238279049224)) (node (lf 7527046280383705464964) (lf 103916399583387) (lf 3309873) (lf 5682272791614206427148)) (node (lf 3825393685) (lf 58829979623499) (lf 3416479) (lf 7231952423892539605018)) (node (lf 4362346525) (lf 1540278906820018198) (lf 8053653568) (lf 4362346525))) (node (node (lf 1204363) (lf 11745452199) (lf 679987) (lf 8560036922513145774088)) (node (lf 7600842271574581133446) (lf 11732412989545260630046) (lf 3211591) (lf 675621314274443284)) (node (lf 102815008792731) (lf 44535388921869) (lf 9060679744) (lf 8560181050895361425440)) (node (lf 1876149) (lf 7181475939) (lf 7516897352) (lf 1876149))) (node (node (lf 13221601413) (lf 3691405347) (lf 3547567) (lf 8781478916191355863048)) (node (lf 11879456905) (lf 1613893) (lf 3277151) (lf 936830092662407188)) (node (lf 88521223397525) (lf 1062963875027648652) (lf 85769423683612) (lf 7305793459875714990136)) (node (lf 12416508041) (lf 57731273498697) (lf 8053981286) (lf 12416508041))) (node (node (lf 106507) (lf 1515577) (lf 3277079) (lf 8781695088973470040072)) (node (lf 12147925139) (lf 13356253318) (lf 3309935) (lf 7305739397988488773654)) (node (lf 2080595991) (lf 16040714439) (lf 128649974513718) (lf 1044943972181196870)) (node (lf 90068884532267569981440010) (lf 131407546245291) (lf 7305577260705321746440) (lf 90068884532267569981440010)))) (node (node (node (lf 286739) (lf 3288719399) (lf 13503516619794991923246) (lf 6789122469836043321352)) (node (lf 1187979) (lf 103366643761306) (lf 3522869) (lf 7010456379322219577356)) (node (lf 2214764553) (lf 120410416455883) (lf 98965106638900) (lf 7231871362397781671968)) (node (lf 88521290514576) (lf 1794250) (lf 7516897344) (lf 88521290514576))) (node (node (lf 1597603) (lf 16040452263) (lf 1933500) (lf 8560054936911655288840)) (node (lf 3288473613) (lf 35738356228145) (lf 3342663) (lf 7305631310497920057364)) (node (lf 120409073868947) (lf 1495239061920055308) (lf 112159246434380) (lf 7674674288259443916838)) (node (lf 10846928735012479320070) (lf 195720049893474) (lf 125352379449416) (lf 10846928735012479320070))) (node (node (lf 73735) (lf 12685090997) (lf 3293449) (lf 882780300064096264)) (node (lf 14027202705) (lf 15369543875) (lf 3375461) (lf 6789122477532624715798)) (node (lf 103914386186381) (lf 6376005711) (lf 837764096744439852) (lf 8560181064089500958776)) (node (lf 1450121) (lf 66528037642341) (lf 5682227753418909384712) (lf 1450121))) (node (node (lf 1155211) (lf 66524816023607) (lf 3277083) (lf 6124985642184786214924)) (node (lf 810733704834072708) (lf 57729259987013) (lf 3359091) (lf 8560117995003019984918)) (node (lf 6375596055) (lf 101553901283135817486237712) (lf 8053653558) (lf 6375596055)) (node (lf 6862972516324592599178) (lf 130857723322538) (lf 5682272789415183171592) (lf 6862972516324592599178)))) (node (node (node (lf 1106053) (lf 7449468971) (lf 62129856913489) (lf 7674566185375712411656)) (node (lf 1695889) (lf 12685058221) (lf 3359035) (lf 6789149493632830849036)) (node (lf 1261038684136980500) (lf 129206509461699) (lf 9060679734) (lf 7305739403486046912544)) (node (lf 1368227) (lf 52232909938767) (lf 125351842578496) (lf 1368227))) (node (node (lf 1409392645) (lf 62125695672337) (lf 991297) (lf 792708307516522504)) (node (lf 5435957257) (lf 4765294659) (lf 3178833) (lf 7674611227969055965204)) (node (lf 8043618171440365453450) (lf 130305886871749) (lf 9060679766) (lf 8560145025396877279270)) (node (lf 95668720124038) (lf 61029942616103) (lf 8053981256) (lf 95668720124038))) (node (node (lf 1122439) (lf 103366442524820) (lf 3326221) (lf 891787499318853640)) (node (lf 1812127763) (lf 1630279) (lf 3457383) (lf 720658410059857942)) (node (lf 103914386137229) (lf 6375989319) (lf 98960341909556) (lf 8560181067388035842110)) (node (lf 1908873) (lf 13282196226605860044872) (lf 7674476113383164837896) (lf 1908873))) (node (node (lf 1155085) (lf 8120705081) (lf 3162407) (lf 7010429357724455305228)) (node (lf 5838921751) (lf 57729259986953) (lf 3539315) (lf 882787996645490710)) (node (lf 12819112095) (lf 14027432081) (lf 8053981238) (lf 12819112095)) (node (lf 8633913991695749628042) (lf 15906726093) (lf 6789077433839769534472) (lf 8633913991695749628042)))) (node (node (node (lf 1597573) (lf 11879702699) (lf 62129454063665) (lf 7231871349203642138632)) (node (lf 1695879) (lf 1564735) (lf 3350935) (lf 5903633724897170210836)) (node (lf 50031738707987) (lf 8634058123378647646346) (lf 9060614208) (lf 7453367399271520305184)) (node (lf 1876131) (lf 12913148743045081579550) (lf 8053899328) (lf 1876131))) (node (node (lf 1122437) (lf 97318457409680) (lf 3252619) (lf 7305739390291907379208)) (node (lf 9731940489) (lf 13356277955) (lf 3490135) (lf 7305793440084505690132)) (node (lf 18143888236557) (lf 130305886822541) (lf 9060679792) (lf 8560172052492199690288)) (node (lf 1908903) (lf 13208364209916567371846) (lf 119854821408858) (lf 1908903))) (node (node (lf 1122313) (lf 30239992635415) (lf 3260687) (lf 8560199052099731406856)) (node (lf 84672462880915) (lf 98531217821735768226848774) (lf 3457387) (lf 7674611229068567592982)) (node (lf 846764701413179532) (lf 14027448519) (lf 98964100087860) (lf 936856480941473860)) (node (lf 15637880969) (lf 1630363545429098570) (lf 5903624711100845686792) (lf 15637880969))) (node (node (lf 81000834017446539126980612) (lf 1414164371814629418) (lf 3326247) (lf 7674512144379207122956)) (node (lf 10134634630) (lf 57729796874249) (lf 3449251) (lf 8560181045397803286550)) (node (lf 855771900802187414) (lf 1605780) (lf 102262635364410) (lf 855771900802187414)) (node (lf 11879686315) (lf 15906480301) (lf 7453160220494521352200) (lf 11879686315))))) (node (node (node (node (lf 155659) (lf 8707709976289488486540) (lf 110620845065368920025317422) (lf 7305604282303086018568)) (node (lf 7527046286980775231620) (lf 105015911211163) (lf 3375413) (lf 7674521151578461880332)) (node (lf 2214780937) (lf 99739700883462732043010058) (lf 3383707) (lf 7305739400187512029210)) (node (lf 10625612834976808796176) (lf 1794139) (lf 112157702848576) (lf 10625612834976808796176))) (node (node (lf 1335435) (lf 12819226795) (lf 203416228479026) (lf 6789167505832317108232)) (node (lf 1187857) (lf 12819325103) (lf 3227975) (lf 8559964871516177481748)) (node (lf 102814874558611) (lf 44535388872717) (lf 8053587979) (lf 7231952430489609371686)) (node (lf 1876101) (lf 7181492323) (lf 119854284357704) (lf 1876101))) (node (node (lf 1220741) (lf 169328549208114) (lf 3178761) (lf 7305766411889671651336)) (node (lf 14026940553) (lf 55530505183301) (lf 3318163) (lf 8560226080294565445652)) (node (lf 88521223397517) (lf 1695823) (lf 85769960554524) (lf 7674728341350577111096)) (node (lf 15637880999) (lf 66528037642343) (lf 128650914431082) (lf 15637880999))) (node (node (lf 221195) (lf 35737953558581) (lf 3408153) (lf 5534689831825006821388)) (node (lf 10537312389) (lf 13826056326) (lf 3342703) (lf 7453313350578433622038)) (node (lf 4228112411) (lf 1712209) (lf 7516717110) (lf 8781695123058330501190)) (node (lf 129205167038635) (lf 130307900137643) (lf 7674512142180183867400) (lf 129205167038635)))) (node (node (node (lf 548883) (lf 7449485359) (lf 16040943823) (lf 7010483398720960593928)) (node (lf 1187975) (lf 12685107381) (lf 3359031) (lf 8559982881516640485388)) (node (lf 3825475605) (lf 120410282221763) (lf 98965106720820) (lf 7231916398394055458848)) (node (lf 1335331) (lf 1794202) (lf 8053768256) (lf 1335331))) (node (node (lf 7158066364012550996100) (lf 16040583343) (lf 1958079) (lf 6789194527430081380360)) (node (lf 5435957261) (lf 35738356162593) (lf 3260747) (lf 720657310548230164)) (node (lf 6862900449933387776138) (lf 114912724082885) (lf 112159246565452) (lf 828753597209968678)) (node (lf 10847144907794593103878) (lf 15638241477) (lf 128649974825032) (lf 10847144907794593103878))) (node (node (lf 188423) (lf 103916265447573) (lf 3326217) (lf 8560172030501967134728)) (node (lf 1204243) (lf 15369609413) (lf 3391845) (lf 7010483406417541988374)) (node (lf 88521223348365) (lf 5302214727) (lf 94566053576748) (lf 8781541992974418231352)) (node (lf 1908913) (lf 62129454227529) (lf 6272523563778688778248) (lf 1908913))) (node (node (lf 1269899) (lf 8120639543) (lf 3326235) (lf 6272559594774731063308)) (node (lf 3691175955) (lf 40136939708425) (lf 3391859) (lf 8781478923887937257494)) (node (lf 6375858207) (lf 12396716465226540220432) (lf 112158239719478) (lf 6375858207)) (node (lf 8633859947400709554314) (lf 129758144315562) (lf 5903633718300100444168) (lf 8633859947400709554314)))) (node (node (node (lf 1138821) (lf 4228243495) (lf 62129856913457) (lf 720650713478463496)) (node (lf 1433739) (lf 12685058205) (lf 3506491) (lf 7231952416195958210572)) (node (lf 1269787) (lf 129207314768067) (lf 9060286528) (lf 828750298675085344)) (node (lf 1400995) (lf 12913148743045081579550) (lf 125352379449408) (lf 1400995))) (node (node (lf 4630618117) (lf 11216124826914795126800) (lf 925761) (lf 8560081958509419560968)) (node (lf 3288604689) (lf 5033746499) (lf 3244369) (lf 7674638249566820237332)) (node (lf 8043618172539877081226) (lf 130306155323589) (lf 9060614246) (lf 8560226092389193351210)) (node (lf 1450151) (lf 57731273252903) (lf 112158239801420) (lf 1450151))) (node (node (lf 1237127) (lf 34638441930791) (lf 3162383) (lf 8560181037701221892104)) (node (lf 10134659219) (lf 56630687899719) (lf 3228009) (lf 8560009908611962896406)) (node (lf 846764701413228692) (lf 7449731143) (lf 98964100005940) (lf 7674737355146901635140)) (node (lf 12416589961) (lf 1908964) (lf 630578720930889736) (lf 12416589961))) (node (node (lf 42334217674757) (lf 1515700) (lf 3227943) (lf 7231790286609372577804)) (node (lf 84023517546408279781031942) (lf 57729796874309) (lf 3252619) (lf 8560172038198548529174)) (node (lf 10671579287) (lf 114912791199888) (lf 102262098100282) (lf 10671579287)) (node (lf 1417261) (lf 15906726061) (lf 7010438362724686807048) (lf 1417261)))) (node (node (node (lf 1204359) (lf 11879702695) (lf 13577312605488242360368) (lf 7305658325498614562824)) (node (lf 1433759) (lf 35738356244535) (lf 3547567) (lf 6789077440436839301140)) (node (lf 85232590831888008332066826) (lf 8634058124478159274122) (lf 7516717067) (lf 882793494203629600)) (node (lf 1482925) (lf 1712289) (lf 128650377510976) (lf 1482925))) (node (node (lf 13221568645) (lf 3691421747) (lf 3318163) (lf 7674674271766769500168)) (node (lf 10805715085) (lf 13624713411) (lf 3359067) (lf 7674737328758622568468)) (node (lf 15944730714125) (lf 1062963875027697860) (lf 8053981195) (lf 8560181059691454447664)) (node (lf 12416589991) (lf 1908841) (lf 125351842594916) (lf 12416589991))) (node (node (lf 4899020805) (lf 34638307581975) (lf 3293455) (lf 936823495592640520)) (node (lf 1220629) (lf 98531217821735768159698950) (lf 3162479) (lf 7674638250666331865110)) (node (lf 1302559) (lf 16040730831) (lf 98963563282484) (lf 8560226106682844512324)) (node (lf 1044936280432230536) (lf 1630363545429098538) (lf 6124985639985762959368) (lf 1044936280432230536))) (node (node (lf 95118293082253) (lf 1414164371814629402) (lf 3195179) (lf 666609716973174796)) (node (lf 10604437638) (lf 1663051) (lf 3473785) (lf 8560199059796312801302)) (node (lf 1318945) (lf 52232641470535) (lf 5771952192) (lf 1318945)) (node (lf 12684992683) (lf 1067481769849749676) (lf 7674521149379438624776) (lf 12684992683))))))
set_option maxRecDepth 524288 in
private def p13770 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13c0b6845e901308440d944dd8a720e82260c4dd0981201e1d283aa82b310ac0ac8157008202123ebc403074e0f72268c7d709a11e563ca8060900b10042184249847e0384124468d847e0922345c6850d16097c3464803874a0eb2400c07300de0e4a105c0690416117a3ecc7d90532020a3ffc21702de1e9a3fec179050e04ba3fdc17501491fe61b282e68fef08740fe87eb832e07b22d8c1750fd516ae1e883cd0b610f1e1e383cb078616aa3fac325064619da3f9c7f30b4210cc2cf47f3886a10dc2e347f1886e16f23f7c4370ac91fb606580bf0cf91fae11082aa8fd30f6c20447e780e2089c0524449802611223f2c35707660b6a3f1c41b0471036e0bb80db01f51f860bc8287044e0aaa3efc2870f111f761d183ac8fb7036409747d9818202123ebc48d048d1f56167837c8f03079c3c047d386260e323e8c12b071d14e60c581890149146e29c84370a3511c624a84708f9f079c1f647cd84820a023e5c19703dd1f2602884ab0f4a1e443d38009035d1f1e03680bf0149128e16d84a300c112a6027838109c612a407b47c5806602cc17d80608f8703640b88145025d1f061f983ee8f7f028c1bb47bd8f7a022a25ec379097a0e123cac795035d1ef6262839a8f77054c21647a986ca0ba23d0c05702f602923c1c2210479141e1fa83ee802f005c3be4505813e0632281c0190ef914060d7801105b509f6120827c89fb00b416944f7841a0ed420b8783035d13d61c080f683cb13bc0f244f388960182278c43b090d13b61b280a4897b12f427644ef84f20aaa103c3f7040d08160218205067a0212275c03d0ef9126623b878c8547120c24c82a280fb019403e44e780a213ba0d8c051036100ee01d877c89cb08343d4443980a610e20b3c21702cd138e1a887a088a3016c2284061809a01820d6c0510359047e033811e8243019c09042db80a60b6a16cc05305b10b7e02982de85bb014c16e41b380a206ca07bc04f01ed0c1e0358306861301ac184407b80ca01ea0f2c06903c90c2e035830a89bf13f427844d789ee135a265c5010a09127e28084de891b127c24644bd899612f226ec4eb09b9135627584d4896713ac259443b8a0e10ea24ec49d09cd132624e84c88973127425c44c7898e1392262c4e3098911ce27184728027140c00944a18a061282213c4f5084d13b62798426887713b421340138876004a3c6c0510f191e1e03887868f1301c43c441ff80e207fa3b9c05b0ee50c660398318810f01b4043408580da021218dc07306350c76039831c836b01640da41f580e207d20f6c07103d907be03881ee83e301c40f8476f80e21dba0f9c07103e503fe02b80fe810701b4041408180da020207ec05701f903ee02b80fa826301bc098412f80de04ba09ac06f02690b9602d82e485cf016c17342e185820b823bfc03f0efd1ede0a787b681f3015c07c47b987ea10b2240c4eb09011ede05f818c8f6b0fe421640bd807a1dfa031c3fd067d00e601c8055017a018a3d9c3af05a50ba602d82e889631274258445d807e1dda0d7c051035d022e22e808a88a303341ae80a480fb114403e44a580b603ea251c4a3088d11a623484a488f70ef423d84d2836306c4045478d84221e323d7c0cd094f01c410e80a488af013404584570a02111c030800309dd116e045845708b6140427b8447094e1ebc16c431f80e60c7a3d6c059043e02920b3c16700ce1eb23d8c04d0f5f001403047ad81aa097c27447ab8692013415b82f305b51ea60598355076e10f23ccc2110f311186230808a8f1f022c22b8501088e018221ec2f5009a10f2282c457011513be3c781ae88f714142778426836311ec0d8449b89c6126a257c013011612bc21d44ad893a12b2228c4510115116622c808a887f10fc25c445f88be022a3d1c24104911e761208246892702fc249479b86be0292220c0bd08811e66045847b0f1911de27b8476889713dc22544e9809e022c3ce80f6892b141c24a423789d208da3c9c4270f26133223fc50308fd11ee3cd847688eb01443d1445188ae1404228444180da00e4040443f81161104230443988ea11ec21c843f088e12ac3cc47a788b6022a21ec08b08ae116c21c843d088e129c3ccc79900c11e9627b84a68f4706440d747a1856e0e0416f479f80e60d6c052446389ee118a3cec4630f3713dc22d4485887e12123ccc00505b5124e036814f092511b6271846c8f2b1e5423a47978a0211d2234c50308d1128e28084a2895f140c22c447988da138c257413380de04ca07cc0d701f1119623284e308f11e5628084468f27141c2764791887e11ea26cc50509b11e3e23d808b087e117a3c6c191035913a604584830a02115a249c0410101110e22184e8826f01bc09b4445888a124a0a1c119028512262828488891f141c247478b81ea0982278c4f1084d130e31c862704f6181224bc4c30996125a25fc507097d12ee28384ba8f13089c0f64787844a07ba3c2c28b051a01c40cb822703dd07fe0cb81ff03d91dee160877a8f0708dc23a850109051e06148828c8933140424c44a98952138c23242e180b60d84170477f81861df602a80628ef701cc1b083188eeb01cc15f87748ef30d74171c05b057a0b8a3bbc055018e018a3bac32f06b60c623b9c35d05c11dc614c842c8edf06640f644cf8a0a133a3b6c3050715) (ReplayFast.packedGroup 6 0xae2152c36f00b2016c02a861f0136012c010808b0f4e11b424d84770f1a18a40f681ef04f20f9c1f286510cb220341528607050e191a1b7c09b00b60154010806900d618a432883e703dd0cee04d808f00b6015405d82b9847a18c212ec05900b6015430f809b0132023c0258021031a054c14982990ba607b403280af0f3218a20d5c05500b6015c2fd807d073e04e6080861281df0edc10680b70f920b7c0058011102902b602d8055015a192432982f70cad02b62f1864f05d6198203ec43f0bb6097404d809900b6015c02a804b004217a40778139015a192430985fb0bca0e7c28c816d0ca61edc1a682f70ba6195c0328037015e0c9c0ec8631041a0dbc03e841b03ee07e432c862907ca07ba056c055015a18441cf85e3035502b602a80ad073e0bb40e98618815b0bb417583550132015402585df0bce1854330816d07021edc2ea81d90c660e6c032820d015a118209cc0ef087e176c02d80550c7a18ec30682eb073e18fa077c5e9087e176c12e805b00aa058c07785e10c7a18ec1aa82eb0c7e0ae409c86350ba104e622a809d011e0154025801f00ca02ac01b8461042e08441bb86390c4e0c8403d8139027a1ff430242b980aa016c31e80570bea0e041aa839a81df17a421f85db04ba016c02a80ef0bca14bc02d80550c920ae42e980370156058c0bf83a10c3a10b215cc17f05720e8419d842c8c6b0cec21682b98c6a0ae230ec09d0136023c02d8055009600841bb832107fa0fd419881ef0ca218a41a8821100fa07e40e5863081df176c21f825d01de142c1c08535049b0f4c29940ef849a05fc1d080ef06770274047833b06ed03be0e9843f00aa03bc2ec424d84ba176c21f824d0859179e02b80550bf20bac2ff45e385e2192a2efc0550d7a179a077c5db087e015407781ab83a6193a077c0ab00ca09742ed843f0bd2058c285838106aa015402582b5006e072c0e98637041a118407784ad0355142e02b80550bf20bb42ef424d80ae0154285824d0bbf074c301450b80aa0bb429785e2849b0e0404d80550042093430e81d30bd617642ef81cb0c6a0a4c31b81ed0a1607e4316461d80aa080c15c86628bd310fc2ed805b00b2015430f861b0c3a0bb40e986248bbf007c00a80ec8baf041c37245198bae10b221fc5df0a320be421f85db00b620bc1cf88168bbf146417d82f9087e016c02b81d30dfa1d8c1cf87248a33176c21f805b0e8a14643ab82fd03a61d6a28cc05b0bb610fc02b86f3073e041c38d443f8bb6016c02b82ef05e610fc41785df0dc510fe17a82f305de176c32d82ef0bb6015c1cf843f0d42041c355443f873e0bd417785db04ba197c1c081070e4210fc21686350a660764285870f0466146221fc2ef0bb60bd41cf81070e420164386825d070205b41aa85e90e3a01ac15b81d9087e1c3a32fc05703a61bda32dc1d30ebd177e083839f0e25176e12e80570cbe0dec32d85db05e60bd434f86a68bb701541bd805900ae176c2ef85eb07020edc29846a380ae01540b1816d0bdd1a7e363839f020e1ac232dc1d30cb510fe10680b300961e9c02f87a501de06ae16f800d035613a21b7c43f06dd198e0e985ea8cbf196c02d865f06f61afc02d80550bca0bf40e986c28cbf0dec02d8055073e015c2f286a3020e1ab232dc65b06f6197c1cf86a88cbf015c34f8055020e178232dc05b00aa0dec2f086b905e61aea1cdc4c90735193628c84350a6918d600f8015052a0a64076462b8322139a23ac21108e9188e04e808f066e0dda2ebc01f002a093c0a880ec85770a4409742b9811e0054415425d84ba016c02a82b905760e7c32086550c2e175c33182ed0d49175e02a85d703b218d22ebc05700aa18040b080b7013a023c1bb805506f619342eb852f0859175e190805500b2188c106805b0caa026c02580210bd20ff41fa833b0cb607bc2eb834f0c5600dc0fc807c85770ae412e80550576197c17586a586f6193215dc0550572016c32a42b985760ae22f4c09d011e0cc41bb42bb85de0be402d805705760e7c37d81070e450aee02d8760857309741bd805b00ae0ae4179875885731d741cf86f5020e1c7a12ec25d00b61b0212ec25d05e6015c36286a5073e1aba12ec0550bd1003e1dd82190f4e1e9416f800f05760ae4274825d106710a421d84f88c970bb432540ef841a012c22f879101de06b2418c6e3020e1c4a417c74b105b0bbc3a3482b82aa0202369c05b00ae1b4c08186ac8a5f093c13b452d8a5a0b5c2974829904618f2251c0110006128a413c05b00ae015430182f10bf51c960838724904b016c02a861905e2184a411c2f305f21d1235ec05b10460bcc17c86bc9047016c02a85e505d6178a34ec05700aa1a72077c0f101de12ba40fc2f305e2198a3eec3fb0859134626887dc8d3b044434e881f0bc2208608485da903f015c02a810f0d9b04042fa469d80ae044402a85ef0bba041430641118222044c083810d0d3d044608886a902161a72088c10302221b3207bc1b308ca03da374c11102061ba238bc1070e2d1abe08181070d5d207602b80550c02185c08085e890370a3c2164819852e10b240bc05b00ae0154372863d020e1c5240ac20d09cd10e621c81ae902708640d744f386d613cc25b4811857e0c62407c293085920361c48120854b05bc10d82a481ab059406a80f69017)) (q (ReplayFast.packedGroup 6 0xcfa136c36f0a1609b228cc171026d1446088860d0d9a1782287c2cf06891436166837c82af01cc0ab44f182520e3a0abc2bf005d048e091815702e60372266c765103e1da21e7c2f105fa18f21e6c6410e2e1baa1c8c3f708590dfe1fb8770804f159407a858a801f00d41bf80350fa2003c0138433086a16342c8856706f21332013c3a507a20f342d285a70b0613c42b5400f801e0e440138035001e0f3c136842909f6133c40382c506f9009e1498535006a009c1bfc43306fd009e01a802704e606ac29b426d84ea09bc2aa4027801e00d413682770526009c28681450a311436149855f051509b6286851104da143a138c2710b450e6e15e82e486df142c295418b874a0f7201ac293085a0ffc00782770736009c2af8289006a1464149818b06de0f5c11e85568abf0a4c013842d07fe0a9c28c818b047a0f5c010855789d6077a295c55d04d6155a28cc59f05260dbc2af83a08a2f0f142e2400f8a560a4c074825504ca1464013842d07fe16a400784350a2d14ae149842d07fe0a4c074825504ca146401385a9001e14aa2d4c5590a7514de29b84288683100c1a045138b1210dc2dc439b8736144a29ec525086e14f2266c3a5047e13322cfc2930552049414545618fe2164a1b7c2a706de0a221cdc39b0a49157e1ba837301491306260876c8ab30b2c1be453b8336068c017453789f6133c401453587fe10b228cc2930a3113c611f837909e2099a266c43b099a200a299c37909bf08fc26f44678912119a276c05b09d90116296804502b514c610e82888a5f0f2c2cd452d82ae056c05f80848a23003c288402780de009c254450b84e609c42854519824e1e1228ac06f00da056a285c2690ad10f1e1e383428a130b0c01744f3859e0c6e15f831a89c70fe4407431d857e0c72040c041010113461d385c089530a34145822703dd125e024804706f911e61c0867e867308fc278833888ab08fc21d4445847e091a133c23f04ce091a021c043010d10fe1b180a48873100414e843087c304b41c743d385820d8418d43cf879a0f442af43c7863e0d6c1a243c181b203b21cdc52b0a2a099c0074397892e0a0219dc3a706750e462b084350ab10dfe21a859e86df08a4218434185ae0ef219dc4df09b60f8219cc2670d190cd626f84da866705c405242ed8782134215dc0b509e50ae602487b2854b02ec3f1426180a21ffa12ec16d095101d61b38074848b0bd42f141ff82d220320d5c3c30b55066602984e2829b0fcc1f54141844e07fa09dc2250edd04e618d80f3857e0df2068c3bb013502b6095839081570a3c145409d86c608a41f484128137128c21c40998322202203ec3cf07920f4c2e0407585e60932032c28d03fa1e12025c3c1079e0f342d9403f8b5a0f1c2d4403583321e1a011c3f506220faa010c1950369005601f877c80270eec409400f801e0974079807d0026005417a839f00ae04340e986d6802b004c1cf805700aa003c12e80f300fa17bc30086a3004210b400a82a50046172a00ac35500ae01540478015029a1f6409c85f906420ccc2f682b50bfa034c09d8389060e11e408f402380ae0154007801304ba0e7c30086a30bde01f4055814103a6180c02a800f00ae01642f880f3076e0d5412e804b039617cc077820d102a0dfc04581b1048a064c2138473088a061c15782608043188c2854013801e004c02b80550bfe09740e988268027003c02b80f305e60bd415c8700801f01f4081800f00fa097407980550202004c1b3839f0c220bb40e980208027097400781d30159003e12e81d3001e03cc03e80df00b2015400981030042008c30583b70a620e0440e402380b201541cf8621076e14ec1e9853680430154330839f0c31004e080807c801f01f4080800f01e60bc4179825d00aa026400981d30bb20cf40d5401384ba03cc17882f300aa008c00a82d30026074c2ec4013811e005404283fb0355003e079807d01a2097401a800f002614b41b4853305ae14da009c0af00ea0194178834b05e60d9c04d805900aa012c010834107fa0fd40f781d30c4a1974316881f056e0844009816d08b1026617981d31049003e079825d015e0194178834b05e6027402c80550096008c15c88250c4a207c0b683810a6a003c332809906320c6c1c383e9072e18b426282110115026619a80988573074c12e40998132023c0c6881904ed07fe14181fe854b019c03280690136026402a801f00420a942e685cf050a07b414c812e854b019c035808f00aa005409c87d90666182212ec07d01be1a7402a80f300ae09742fa82f3073e1ba212ec07d01e60154081864d070219020a6c623011e005419c87d9085903ce079807d00ae016c0a681030dc9053603e80f3029a0e7c0e9810300b6015c37c82fd0df9093612682f905f61d8a126c75705fa1d6a0d5c099011e1eec0c6414d80fa053406f86d301e5053603e810d01e504e604c808f003e00540a682bb010103ce02d805500fa015c31e85fb01e606ac09c401380d2064400941ab80aa016c1cf86530caa142429a81ab0c62076412686568357015402d80570bf605b41a680590c3e012c10680bb0f7903ce02a805b0356194c03e80570bf60344011801501ea040407986130caa0d3412e842d054a0ff41fd82d307ae02b2152c34d00b2016c02a861f0136023c19d82a5041a) (q (ReplayFast.packedGroup 6 0x19f404480cf071207fc23784b106160c2415b87f5037f0b8c33c41af8cda00341048217030f0aac33a417b8cda086434182110cde083433882090052103c0fe81ee82ef0864341800d06be17fa0b3c3b5043206bc23e849d0815057e0b6867e81ab08641c083bb01a903ce0e18680816f098433f408b84461e6a006c0b7011603cc33e800d0cf2028417c82e30ced022e079867d0bde03cc33e808b017302d405c81be8117022c05bc5c9001a19e40508091030e0ba2045c00d0cf2057c05080b705d20b8415e867b0cee01ac04540b7816e1034336408b806616a2006c0f30cfa003433381730cd602e41a581770cd2019c0af80b70cda01440bd8675042e132c25a867f02ce1724179836b0642022c26280a107320e1c1c4867b0b5220440198676801b11e40064167812213aa006c0f30cfa059c33580b9069602dc336805102be041c2e4800d0cea05e4334806705460abc3d387a505ba0bc40ee42af816e19b4106867102ce19ac150c10705410a8e0b3866b020e172405b866d076e077634081dd02010036079867d02ce19ac1a580b9020e172405b866d042e00341db84e082cf03cc33e834b016e19b405e817102ea1724334867f0cea02d41c08166854307342e44187803a1df2079c09101e613ac2e440f386a20b6c33381730cd602c40bb866900ce19fc05b866d042e03cc340805102be02840898673054619e41aa808b08e6126c26281d90ce20abc0c382a102320e6216dc10705b503ce07980b105b70e7c33540f3843602dc336815f01e619e41db82f505b6103610b83518c3a19d2079c0f30ff21a0a17dc32f06ed086e33f81c986aa072433c420f820e19aa0e4c35103830b8433d40b7816e19ac05e81730b9206ee3168666816f06ec0898606816702dc05981bf8cd602f42e441bb83761722088c20f0c4103ce30a81110d0203cc335817302e205d433386690cfe19d408581c10ce619b40ec862b039103ce30a81110d02044c33980f3038e19b2079c0a10c2a041c33380b102be01340bd8675043605dc33480670116131422f84c70cfe06fc20683d90cfe19a40af80a1071e0e641c4867b01e60c7a151c2e306f906fe1dd81be839302840b38381037f0b9c33c411182be06fc3368219076a044433381070cd605c40ba86690cea019c12f86290361044610c815f02e619ac05881c9022106fe026815f0382186430e86670cea05dc0b986690cd6019c0588113099619cc24181be83930bd417d82fd0cf219dc3bc867c838307040ba81790cd619a433f8067020e188c2e441c182be19d410d8631017a07240e081c50cd61a043388673055e105c05b8259054608e2318c5c90c5b042c303462b816619c2314c0b50c4b0e7c33e462386b207240e081c50d0219c4339820f082e02dc158880b090a08e20dfc1bf0ce20abc310c4170471187e12c86068c3b05d40bd866b020e199a30cc20f0c31102e10c8347081518660db86708367074433940f7839a19c2006c16b009e097c00387a709d211dc00681b2800f001c00480f681ab06cc23280d48c2b0d6433f4613820e135a305c38109ad182608586728c0f06e433940c580aa0314052421380d2084c3d345ff841a084433887af0cdd17be1a6867e89ef0bc4270c1d50d01135e07d8666880f0d5433f43d5816a018205dc0bb083a0dc218dc0690c550a9601e8776846f0a9434080d103aa1722068c0bb04320bcc06841f7865e0c6a0f8c417076a083411b806900ce0024337866909ee06bc143822703ee11f40f8849d07b2101a11bc20d00a2139c22f8237031e064426381f70cde101c0a087df0f120f642544111876a0f54088445782de19fa1eac00100121e521a4c06b0692115a152c5ef054a106c10783b306960f54270840a87ab106c1d982f109ae10d41ea45ef8766083c20d834b0906127c205444d895611343d887e48bbb19a40b4867e8a230a6c216436d9062044c08586d0842b0c8c1b641118432115a087c2150fd100ee063803a820b0444288810f0bba04142f745fd85e60bac327454181d20a5c28a434387f20d0a224c04d08910d0e16783428a43150421a84330a4117ee1fe87708beb1c4408386e088ab0de422a424d877e0bd41264017811a005a2a0c529086e1502234c07100de0a3c1464199833211a40ff44df86f20c1426f84db07b917ce03880730f81108e219855a848f108c12343ab8f260eaa2f8c1970b5917b621b85968bd31cc4376825f0e8513f600d84fc810f0104043434187920d022f3c0d9071d17961db82da81a30d5c068435d86ba0b9a2f1c2c70755109621283848bc31b1c17986c28bbf0244050837686370d6c18d45d5825e006600c85d48bb700ac00c83f507e60b4a13fc24304fd043e087817f0222208428845d9809200bc16681a88bab00ac169410182020424339450381fe03f4048850285b71f2416d800b8016004427345d387e60fb2206c3590819173e18983928b9b035c07e45cb82f603fa2e0c22d00410db61a4836c835301240d445b3862e0e322d6c04902ad16ae1dd83b50e9916a6026878e8b4f01c411280a489eb05b427a459f816601822b9c2ef0ebd15ae08181010c31157e30d83bb0c79112622480608aab0fdc3e742a5841e0a9229bc28f04a90a5614a842c8a571fbc2b9430d861a0e321a1c06d00e60d0a1b7c2e10ee6) (ReplayFast.packedGroup 6 0x115c3d38477011606b2009c025004206f4340801300a217241158675045a1a0c05981b905c219cc33c801f05ea12142264013832a009402885c900420894337822d0d06028c04b8059000e19ec1ed80130f8a19dc024802f057a19e41f882f5076616ba04ec04905a50096012867081370bcc1ea4025804a073c34040658c2619aa012c09d004a148400683b5076e1a0c33c822309d9009601280510b92015c33381cb0c11009603286830a42014400681b70cda026c25380a50cde0094110806908ea19d423b8615016d02760db866c8137086429080510b9200340518347013a026c33c845106c219f433f867b082a0bf41a4816702d205bc0c886690cea19bc14387f681370bd404d409d80a20092032c52100a217240068011044619f405280b9068e0d941b186790cf619fc3d5806b09561e943c881b70cda098423a86750cde103c3fb8141050e019204cc2bd058219dc33d82f70429014602880f68117097c26b4051854602f433580510cda071414181010ccd01460ea8681000e003402886670116129433c408b841a0d2c17883b7017612dc3d284770a01014610680b303aa1a0405e866b02c2014433c834b05e21792028c0bd0cd60584106805103aa1a0420e80b3011617bc22f848504720ac40d9408b80d60702044c679000e003425240558cf219b4106805301720d1c003800d046e1a0c1b1867b0cfe01ac15b817700aa1e9c3d2860b05b10156003800d02da135a027c09d00d619ea014c68103a619cc027868106ce00a43f680c703fa19aa014c67306be19c4059800d073e19fc33581c902c606f4336805100aa00a411782290cea19bc12b8499042500a620980290149015602a80570b92042c333404f8d02076c2e481d90ce60e7c089866a805317cc1eb40258b9202c433580b90c49007e15681108027003402c85a70cde111c24f8521014a1eb411686710d06105c1a9810e80230334045400785ba19e4203867f000e19b4008822b02f50046003866d05ba19e400f8025001a19d40088013014e02e4059867d0ce2022c10f868304ba0ecc07940138cea0b7433c80cf0506199c00884f508c6001c336816d009e00a4109866f044a06d2008c0070cda0a0c30f8666800f0044009867105ba19e4062868307760264141866702da0e0404480cf04ba001c2744011802219ac009867105ba19e4062868307760a0c333808904b619cc09080b101dd04860b6838100150046009867105ba19e40628683077602641418667001a0044090825d04be061a04cc2dd0cf20a0c33380cf043a0884337867504be026427a4011802219a409380130ce20324006818c82430b7433c80c50d060eec141866702da0e04044800a818b004c33882830cce05b416e8679070200443348089019e00341118211018a13a4090825f0cd619d406482ab024e0632062c0110cd200ac014806900d619bc062867a8243004c33882830542199a077c1d70b91004e141866702da0b7433c83810026172405e866b01de077206ac3bb0015004e05982830cce05b416e86790702022400583b700261a02062c36307d207d4096831e80270a0c333810b03a619ca005c7c900160b7a008c01300221a0c1418667003e009400682230422031400886830506199c0b2806705ba19e40278089068e0d8c1af84610cf619fc33e84ad01a9004e00886830506199c0b2806705ba19e402780890ce202cc18d8461095a004c1b1835f0cf619fc33e80d5856e0e040bb82d8802719c405982830cce05940448067009e0c6c23084c908b211fc0e3866d01aa097c33a80130cfe048433781c70cda064416e86790506199c1c08165011200ac006839d070e0e2433d831f07b20792090c2dd0cf20a0c33380110d0619c433f8381016605940448067009e0c6c23084c900560e741c383890cf60fa418f40d585ba19e4203867101660c22009c0b300221a0c0e3866d0506199c0b282dd0cf20224067802b014608bc11486750cde097c13d82af061204841a783870cf6104418f4011838e19b4141866702ca0b7433c808907760d5c00880130ce202cc185825f05d219d2009c01105ba19e40e3866d0506199c10e82210cde19d40c8825f01aa19fa008c2dd0cf2071c33683bb0506199c067801f004a003400880a701720974052867d04be0d6c33a867f0cf613bc0cc401185ba19e41ab81c70cda0eec141866702ca019c027808908be11843c884ad0616004c00880f505bd097616e86790506199c067801f004a003405380b9014a19f41ad867f04ba19ea0e3c029038e02cc338821f0369071e18d82830cce059403382dd0cf202241a8868302f608ac33a830904b219cc0e381c50d0217241d9843c86a300a411681b486370b74203867886170b7433c835706130b7433c82830cce019c0b280cf011211e427442e98442089c338866f01660c6a16ec02b05c906be2cf8003035902662328098818b029406280c9035d0abe235847703220a9612f81ac85470a9433e4283801a03fa108c01f004a003405380b9014a0d7c33e41ff85ca19e20fec1130b91070e33e87ed018e06be33581070b910226044820902f700a40da417785e613dc2e440898cda085c10682110cea19c433781af050e0a0c032867f0cda084433782190d060fa433d83d9042e19d40d782870cd209e40bd801f02ee)))) (q (q (ReplayFast.packedGroup 6 0x9e0ee843503fa159401385990b1609bc21484ff09f2135424784bb0b020b5c0fa8385053a108440283bc83fb10cc0fe8433086a159c0ee842909f212ec24784ff09aa10cc21a80f10b36163416b83a7077a10e40fa420184d20922002c1690009016e21a843300b616520e2c433038906fe05081be83ff10cc0fec26f04ea159a0fac0f5084a1e2a0f9c23d004107c62ca83c30b35008601081de83cf0934122864905ee194a0f2c3cf0c7e0bd43a541dd886a10cc29780f083b710d42bb41c1886607020ecc40f0631075e0ce81a7005d07260cb83a0837f0df42ea838e8157036c05540eb81d606fa0e3c0d90269071621a855a838709d4139855a838310d42a241bf81ca00ba0ddc433086a1652094c12901b906de071837c8367090c0f181b2836b00641be41b3860a0de408c83970715009606e8025005d06c6197824f06f906be04987be835b15ec2c2829f0ad906ae2188175055506660b980fe832f0254050818c832b0e840b0c3310719056e0b0815a832303a429b415d8efe00e40ae40c1832205bc05280c102b90406049837681e704040794059820201620c8c10109b9061e080879e8023040400840078202001a0bdc1010bb1055e080815682ef04043e3416f820214e2052c101014900be080802e82d71364269411d87fa0a5208dc11b023a12ba0b3c1010b6600ba096c3e50861002608082d30b9e04b40044163820214ea0b0c51902b9057e06687ac82870e9c1a0412187ee0fb208fc3f30859040608084350a790456074837c82230db431d410f86da17e4084861082031494219851c817b096412b86da811f02f439a407580ea19842b9876280eb01d4047865681ef0fe416783b081e701bc19940f181e2160c219858481e310d421b85b481df165c21b85c281cf15d42d1829f0af90356050831881a3024404982ab0861033e067863708361982067c415082e18ca062c29103ce081a05fc12d01b902f612d86f081771d4c2d5873081731cdc34d81f90e8102de1bc811900bd02ce1e283a30bc502be14c8547086e1522053c4370af9026e211855c81331ac42b586d680a301441c9408f85e217f2045c30f0719003e1d4800e8083053c020408987e60ec2041c8290e9501ee135829f00f501f61fe880e80f7090c3c540738bea18e2038c7190dde041c322406b81ea098a034c70b0db2041c30d40658232061414f814308e209fa02fc30509820f7202dc4cf0912091c1d6405981ce0dec28440578746109a028c38d0269013e0498504809303640984041817e0104041403f81c209a408a84670d19000e001807d00520f441e585be805301f42e183a900fa145a011c02d03da07cc1148022804b0b441be401f80560074076401380e60164116843e801b1524070856280170f3400586d50216185a005c11302121802004c02f03d60c4c2834007845e1fea002c34d015e0c941c4811f08de11b42588453060e001403d4003807e06ac02585b480030a0c33380510b92083c00980510b9203243388001041a19b414181ba8003086c00080250cd9000614186670026023c02885c9000e041c33587ed0016111c05c867700021e44001806900d619bc2f8867a8007004c1418667014e202c33f400180260a0c33380510b92041c33587ed0016111c05c86770092000c25a80c90ce200240858673014e06b402b80f503a60004340867903e2107404c87a90d05000e02885c9017219dc009808f011a001c0c78003005e026c15e86788017002402885c90506199c00980a7009a1e5c00584cb00ae05940d6878d0cd2063c33787df02820804216400b80d2019c33787e10cd100261418667002601442e4801f0026029c02885c9009a0a0c333867502d600243d384770996111c04a800d0cee0094336825f035e002c02f809b037d0096141866700a218c2004c6750506199c009808f00a21724003806900d60024337867b032e16b433b800d088e1e5c152862d0cd9003600980510b92001c00680b90fda019200fc6710192083a005c2830cce070c00940018026029c02885c9009a002c014867d05e6116c000809a8027004c038804e802702dc33e8089003e19e402d8025002619b410680510b9202cc003800d017619bc05e867700660be405c85a9088e01ac00487970cf606b41b087e7011619d205ec01f0cf20af400f81fe817702dc33e8089003e19e401280130cda083402885c901660134034820b0f4e131c22580b90cee0af417087a90cf61a0c1ed841b081102e601982f907a902de00f835d0cf10226038866700a2172433f834d05b619f2038c089003f001c00684d702be007a02bc007001a03c426b405586b60bea027c15f0ccd007e003800d01f6007a014c3bb076e00a4341401f8cce0094009866d041a02cc00f868307760d5c06a851b01ea06c200fc01f0cfa0094009866d00a2172401483b70a36139433f401f85aa0094009866d041a01442e480b3001a034402a82f306961a0c00f866f00e208a405280570cce057c027804d0f4e16a422d8477000603d40d6401f802619b402885c9004a034434182d500aa007c33a822f016e057c33387a100de177205bc0130cda0644034834b00a217241798025041a02cc0268007001a1e9c22d8477035a03d426b401f802619b40c88069069601442e48025041a02cc0268007001a) (ReplayFast.packedGroup 6 0x10dc2dd40bd85321ed2046c08d0b3900160f080050715023e2f480bd011d02e62bf84370b4902de0a8829a81570f840eb40a785c20d741cd833e80a71a642e882ef0d2d013602680530c79027e1b6810705de1b9204bc1c3012d0276132810e8133007c2ac409784e2158a046c4370b89022e04586c902da1c22045c16502d21baa043c37908f501e627e81a880eb0e1c3bd406580ce046a02cc0e300b1013e20983630719012616380f0808b177c0974035824e0112014c1eb050a037401740258ba605340f680a31021006e208840f0149001617f87c08003001400085fb00360004012809d005200d2000c01b00020a3c05b8004800300a400d828f08d200140cd800101d6022c0244001804a00a400d83d7000603c4147878501b60014216809d0a6e15641be81d103960b9419e81c9013e013c144842f03ea033c21b84190002153a027c7cb009e0262014c0050452006a012c01b051e1ed4002401b813a001401281a50a8203a414b855902c6048c1eb80f100520b9407f80ab0252006a012c005023a0092015c0a70af1006e21b801a804b0694043800503360f5c012808d011600ac075838d061a0df41978079074100960cd8005034a021c04e80f100060f5c00d80e7011a009406f80e504a603ac06a8065021210b401181bf0466025c03a8441039a1cfc39e82eb0171025e19882c2811b023404b84eb03e5039e04884eb022500962ac80ff0266009205bc3fd0859021e00281d3034a027404380b7003603c205bc1bf01e2000c21b80ab8b8a16ec073809f05ae172c3aa409f842a17142dd82d70df9021e3e9838d061a01e40ca83a1036210b203cc04f0155006e2cb85690b3a163c2bc8593074603d416b82430979001600d8297000a07c200dc01b033e069414781a3033611a403c821d0a6901e600d800508d2066c0cf8537051e01240fe821f041d00761f783eb08221faa00dc01b003a08b41c7401b803a006c0d28078803b067c04e801b013e10dc00e401b80360694015401b834a006c0cf809d01be071c04380d507ae000c10d408583b20fba00dc005033e095421581a50035001600280e9033e001404284f1052e10b428a819b034a068c0b383fe810b001414b8515010a068c296812702c606942168115057e0ffc0968287085e0fc2042c005052e06940d1852d036a0212055c413035500160cf8004813f153c2a385690b12163c2bc859303661682004c29f0a99001612881a5000a0ffc216828f001201e609b837c8013069400283ff085a0a3c04e8009003b171c2dc85750b76154c2a485bd036615f2004c1a5000a0ffc216828f013a064421b85470b4216742c4858f0b2615e41d28403016d00160d2800506fa2004015838d092e0c5c0044005834a000c0e98043013a00142dc85a3042a154c2a4818500f21a4c0cc8688800b06940e9804304260074055800503a206fc04c80f1073e07ba00ec01d085900160d281d3042610b40d181d103960074055837d013206fc169839f0bb603c415f84cd025a10bc15480cf0262040c34486cb0dfe1c04069813f000900760dc81d10346066c04e809f06fa176c07e8157026a00741f8409f8fd60df404f804f0bb603ec04c421388560a3c00dc2130035086e21b854f0a8e16242c98579023201e4347401b80360df41f782d3062a2042109c01b06fa006427e81570435064604e85ec826f04dc1c640d58a9215f406a85a280cb153c2a6854b0a8601942a840d58aea01942de401d885e064200dc01b07d60fb406a84308037007400d8411081e07b418c83ee81ab1e2411382ab005a03520c8c1910aa610dc2a741918a26064421b85490b7a0854109857c8323151c2b485790b2601e40c8409d834a02720c8c1190d1502ce108802e813b02740598191013a0a3c059819b004e11a40d1821d0a6e083c075821f885a0f9c1bd81bf05850276059809d052e07c6074825480571f4c015409d83fe02720edc43303b502760138221013902ce0dd822504ca10d421985870b3607c421484fb099e02cc078409d804e087c015c02b071e0274116c7db0f86177c1d0409d813a0df2112c225004e08a614787b8844b009c13282218fa6087e0dd8435043e10cc2bb421f8866159c2c8859b03e216341218379074620ca10ec3e102cd04b6096828883df17842f54049895207bc024420f851a083c02441ef813e07bc107c28902f20a32066c0cd0f0614c411e41c9866e0ffa0b0c1610859026604c820f0bd506fe1ae81c905cd056e06d838e826f0c740df8138810b02140ad40738c1a01cc3894085810a024409b42118046084210dc0b107d508562ba80f50b75044e04f821502170f5c01041098596058a039c2ef0e2901460398051022604242fb40518d9e042c307402b80560c5c0284215813e024411e421380f20464342418b831613441ee42118622141a0fac76703ea199204cc099021a041c35340018422040c00086b703f21ad2108c6870dba07e436f420f8ad6180a106c2e10ff20532103c2070c35082e10583b5076e1d3a105c72907661cca103c72905e61cb2055c5cb015502c611481ec815302a4058869083cf1cec39c82ef0c5d01d60f38074819f033c33241f585e61daa0f2c1e5040d020e04181f5105a18fa103c6430ea20bcc3a641fd81d609520fac82305d618ea082c0fd0209)) (q (ReplayFast.packedGroup 6 0x17600885ba80a700442bc40438022168a01ec0110add00e600885b6806b00442c4402f802216e2014c0110a91009e0088568804b00442a74023802215d200fc0110a8d003e008800f09c603ba004c009068a110404140178b1a10cc2c74007800e002a00ac0f906f90046008803d006a00040178017007213ac00a81a1018e008c01383f3006e001c2168067003e140c1bd8028803f0fcc0124011805e000401a8015034e004200ac01f0a190046036802f004e0fcc01a80010a2200bc03180270be60fcc00a804503fe0044033815b017e075a008c5f307e60df41d7801101fe00a4216401181e202842ef8010802b00d4031806d008601140178001004e07fc07880ed01b20dec02e820d073e00540298073027a0702036c1a1005d018e01a81ff000200bc0138099059e0fe4078808903a60df41b78009010501760178027011207fc078820d03a6020a01ac04500da00bc01385f300c6000402e82cd075e01bc0bd80e3006a01c42e987f70fd604ec049855680e30fcc058800700cd01be0ce802e80bb07740ff800106fa037c02e842880db0dfc0134063805e009c1a180bd00c30fe4216829304220132017c00101e206ec1e88041085200bc27d405b879203c201ac2930a1a0df43ea803503ad0096033802503d21faa02ac36901e1002e005856080a30bcc078404f85de03c2026c2cf036e075a023c781009a031411d806f008d0136036807f0f02011e0928062801710cc005403b8976123c11f845501ea098c1dc8384806f0754044403386f60412017c05b0389008e1fc850e803701e427340158e0e1c141778604800b125425f8119000a1f32005c4350b21002600081a101ee073c0de83f9059e06740238343073e0dd4216804f0036203c071814b005e02cc011800900f20acc020801506e60b9c01d804d059e0e7c1d483210b9a009c045808d006e01540058071015200cc1ac82190592128422c400980820dcc173839f0076104c11785cd004e014400481ad03ce01cc029809f03f2189a00dc3f9059e013c02383430132018407683c701b2035c00d83ed028210c200dc01b085e05f203cc079086a01e4219851e80f3149c21b853e80cf02141f6405d89f6122412581c480ab0274088404f840605540404045800209da015c23f05d900860ed802a802707142b1401185c60792004c54b0012153a003c0070b820082003c013000e0e8400883d70a1a0e341be832f0571004600383a100260044048838d00aa0df2008c00104ee008400383a1008a2004008804f01ca0292027c0210026001c1d08411071a07dc1be4021800e0e840228801086200041c6838f05c205e4020827700ce008402e808d004e0c4c0808431071e1f840338041000209dc1c682e11002001c1d0804502f2008402e808d004e0fb42158121009e0c4c00980c100f20182010c15f045600840c3406787ae013e218838f0fc20e3400383a1008a004c2e980aa808b0d6c1c64013800e0e842f3804f00ce1f4c0098045071d004e0478067071a0f8c40d804f0025023e033804f000e0e8401d843100020e3c3f081790ba60fb409087db08560a9c066809480cf001c1d0838d03ee0004030804f800e0e843e8838d071e0d6c0a58161085a023c033800707420e341ad8101009d023e1d0835b07c6019e0688376800f001c0338145071d019e003800100270dec030400780ce001c0568431071e05c4400801b004e0e3400980db05fe100400080f100060f5c05a8277011d02d6046852b0aea15c40a1816b031502b61c682e10002019c06580c3008209dc034c0f107ae0792003c06700d2001c04980c30002025613b810a800f05d44008095000e08bc1b180ad055502560ba806700d20e3c04a822b031a05240008277016a0f5c0ef40b582ba0df204ac38f100202540524069819201a42d881750fa20632056c0ad031901a6064843104460e341b1806880cf0e340338431071e1f842e98095015713cc1be40958146065c09581aa80cf20041b1806702de104c18b83e3000210b40d0829b07c220040eb406981e60e3a033c1a106c60e3c20881390002200418787b5029202ac14d406380361552012c0b1004901861c7837d092e0f0202ec20b0175008606380208083000413640378abe1912018c3870ee9005600a872d00ba0e7c3854015806201743858095031a005401c80370e52017438581730db21cbc1c08367040e02e2018c01500ba1c2c0a98095085a00c410287268063005402e870b028e1c0c0a786b30082186c397816902061b640b98031006e0d9c10380d300ce1ca415a80b5069601842d482bb0892113c1048323094612e40bb872b06e20d8c2028732808300e400a4037802a00e400a836700ba1c2c30d8069006e1acc170849300c6010201bc61b00ba00dc385406980ba1c2c1bd86b3006f040c0cc86d8802b00dc39380690db2025400a861b02060dec359406980ba06643854037806e0be417b80e70c3500de34a80690c360c9c01b82bb069a1cba02ec05d0c3601a604a84ea80bb01740bf810d0d66173403440d5870e204204ac0f101aa1cb404a80e901d61cc417b80dc81d703a404a80dd01aa1cb417c81d50c3503a606a872d040e1ca417880e783aa1cc2072c0c703bd035606380cb0122035206ec2e30e4d0356385861b00d2043407c86b2819f) (q (ReplayFast.packedGroup 5 0x5c3f981a10022000401784370136001c1d2805f09be009a006c00500321fcc001800d000e00bc18281e3048200cc1bc833b00dd00360008078800b0004136800100fe01bc0068007000609041c8806d000a004402584370746001c01a801706f201241d54005886e005c1bc8005090e03843d1400d800201e40018279001a006c1df801480370fcc0038089003a035401880a3081e06ac1d040158006007c3ce8487092a122c2218437004a019c006802f002a047c1f98007048209e40008055083e08d41188029058a006c01b81f9003a074c1be827d00ea013c071814b016e0a742ef81af01f602343f584c28053121c24a848b09660fcc13c832d065207e403b82ff06020c0c140814d07de01940c780b0801b000c120800c803f000c120827900020a6c08f800d80220bb40374003800e011400f8021001a00a402b8003004600bc3f98305101e00e40198001012e03fc07a86e707a60144372401f8042003401e8437003e00d400b805706f21fcc18280468037120403981e103f50036000807f00d208fc0208201090e00cc24784bb06f21e2c07a806b0876085c0c9803f070600ec0c08183072a006a001c07100421fcc001800100fe0a440178033000e10b41bc830507f600441d2800d086e011e013823f008e01ba006c0230672010a001c001000601f421b800c80fb000403f800301c2007a038c02107ee0a442164051810601ba027c04f00e218ec028874480e3022c042863c80d3008c21b8026809f1d1c31f804f0e95017e3f9840300dd005603784370642100420187f3029a015400b800700ea009c0208083008a03d43a586e50062177c00a405780560fcc4074047874e0cd43eb403d800201fa01cc091031204940ac402b80020044003802b0046004c04b8445047e123402e837900ae01ba015c011008201e421b8027005601ba019c071002d003e00183f5001d006621b8024800717ec000807f011e142c02382a9008a03fc00c801100060f5c3768749009200f407a80388033011402f845d00320e7c019405f87421dfc1cd8068808f01f4218809303c2023c0088047074a000403f840107be136c04a81170102026404e805f086e0de402e409d807a14cc01c4099804e00d426f8016812b0a4c145409385260a22023c0470fe5023e14987dc80770de401d408d809e175c38a408b85d603c2042c2f901e1020e16b80f080170c3c00540818256002a03fc01300f310dc04d407389661f0417f832a80130b3c1fc80f103a60684004837c805f00bc21b80348023004407740718022033a037c011011901b600880ae801b004400640678022148a031c0110a51) (ReplayFast.packedGroup 3 0x560684000802b000a018c00b809b000600d40218011000e003c029824100121fcc037804d0106100c1d380870015002600280630056000c01a8061000f00140018035000e01040044007800a005c00383790086004404d87f300de020c20183a708f608fc01340038642000a005c02b06861f541fc802d0016029c02c4009805603dc1068008800b000c0068437001e001401583f9014e002407b401180b601ba006c03d004210dc002805d0f3a121c247800c801f003c40740058002025a001c00500ba000400980030086008c03d84910912099a006c07b004500160068005086e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13770 : (runProg 6 (evenMask 217) (s13770,get4 s13770 0) p13770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h82 h84 h96 h100 h108 h111 h120 h123 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u127 (R u123 (R u121 Z3045 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3055 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3056 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3057 121) 123) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u106 := (R (R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108) u124 124)
  have u112 := (R (R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108) u124 124)
  have u110 := (R u126 (R u112 (R u106 Z2386 106) 112) 126)
  have u48 := (R u112 Z2454 112)
  have u42 := (R u106 Z2136 106)
  have good : Claims4 f s13770 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R u82 Z1109 82),Z2825,(R Z6761 u111 111)⟩,⟨Z294,(R (R Z1472 u30 30) u61 61),Z3531,Z6899⟩,⟨(R u12 Z547 12),Z1873,Z3866,Z7285⟩,⟨(R u12 Z759 12),Z2207,(R (R Z5594 u96 96) u100 100),(R u12 Z759 12)⟩⟩,⟨⟨(R u65 Z26 65),(R u71 Z1163 71),(R u57 Z2945 57),Z6813⟩,⟨(R u71 Z331 71),(R Z1577 u63 63),Z3633,Z7045⟩,⟨Z625,Z1924,(R (R Z4460 u96 96) u120 120),Z7466⟩,⟨(R u84 (R u82 Z903 82) 84),(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128),(R (R Z5648 u96 96) u124 124),(R u84 (R u82 Z903 82) 84)⟩⟩,⟨⟨(R u65 Z66 65),(R u57 Z1242 57),Z3328,(R Z6845 u111 111)⟩,⟨(R u71 Z364 71),(R u65 Z1698 65),Z3738,(R Z7155 u111 111)⟩,⟨Z663,(R Z1974 u110 110),(R (R Z4724 u120 120) u124 124),Z7725⟩,⟨(R u84 Z1002 84),Z2667,(R (R Z5855 u115 115) u124 124),(R u84 Z1002 84)⟩⟩,⟨⟨(R Z164 u20 20),(R Z1364 u59 59),Z3390,Z6876⟩,⟨(R u12 Z452 12),(R (R Z1813 u100 100) u107 107),Z3821,Z7248⟩,⟨(R u7 Z710 7),(R u71 Z2016 71),(R Z5413 u124 124),(R Z7824 u111 111)⟩,⟨Z1023,(R (R Z2744 u54 54) u61 61),Z6738,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z13 1),Z1129,(R Z2849 u63 63),Z6773⟩,⟨(R u7 Z316 7),(R (R Z1495 u89 89) u125 125),Z3564,Z6915⟩,⟨(R u12 Z552 12),Z1895,(R Z3939 u107 107),(R Z7359 u111 111)⟩,⟨(R u112 Z788 112),Z2310,(R (R Z5606 u96 96) u124 124),(R u112 Z788 112)⟩⟩,⟨⟨(R u65 Z31 65),(R u71 Z1171 71),(R (R (R Z3095 u44 44) u58 58) u59 59),Z6822⟩,⟨(R u7 Z335 7),(R u127 Z1595 127),Z3647,Z7072⟩,⟨Z632,(R (R Z1945 u46 46) u54 54),(R (R Z4464 u96 96) u124 124),Z7590⟩,⟨(R u82 Z915 82),Z2560,(R (R Z5693 u100 100) u115 115),(R u82 Z915 82)⟩⟩,⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z1311 u30 30) u58 58),Z3352,Z6856⟩,⟨(R u71 Z368 71),(R Z1737 u42 42),Z3757,Z7178⟩,⟨Z681,(R u7 Z1981 7),(R (R Z5054 u120 120) u124 124),Z7746⟩,⟨(R u84 Z1006 84),Z2672,Z6713,(R u84 Z1006 84)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u12 Z1397 12),Z3443,Z6885⟩,⟨(R u106 Z485 106),(R (R Z1817 u107 107) u115 115),Z3829,Z7252⟩,⟨(R u7 Z720 7),Z2042,(R (R (R Z5441 u91 91) u96 96) u124 124),(R Z7846 u111 111)⟩,⟨Z1062,Z2761,(R Z6745 u111 111),Z1062⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u7 Z1141 7),(R u127 Z2866 127),Z6785⟩,⟨(R u71 Z320 71),(R u126 Z1535 126),Z3574,Z6936⟩,⟨(R u12 Z560 12),Z1903,(R Z4266 u100 100),Z7444⟩,⟨(R u1 Z823 1),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R Z5629 u96 96) u120 120),(R u1 Z823 1)⟩⟩,⟨⟨(R u1 Z37 1),Z1186,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z6832⟩,⟨(R u7 Z339 7),Z1623,Z3670,Z7080⟩,⟨Z647,Z1953,(R (R Z4602 u107 107) u115 115),Z7595⟩,⟨(R Z942 u20 20),(R (R Z2607 u113 113) u122 122),(R (R (R Z5699 u100 100) u115 115) u120 120),(R Z942 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u82 Z1328 82),Z3372,Z6863⟩,⟨(R u1 Z389 1),(R u106 Z1756 106),Z3783,Z7194⟩,⟨Z690,(R u7 Z1992 7),(R Z5290 u124 124),Z7761⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2680,Z6721,(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u12 Z1406 12),Z3451,Z6890⟩,⟨(R u12 Z499 12),Z1824,Z3837,Z7263⟩,⟨(R u71 Z733 71),(R Z2055 u48 48),(R (R (R Z5479 u91 91) u107 107) u124 124),(R u71 Z733 71)⟩,⟨Z1073,(R (R Z2771 u113 113) u125 125),Z6751,Z1073⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u7 Z1148 7),(R u64 Z2886 64),Z6791⟩,⟨(R u71 Z327 71),(R u126 Z1546 126),Z3606,Z6994⟩,⟨Z609,Z1919,(R (R Z4434 u96 96) u107 107),Z7452⟩,⟨(R u65 Z849 65),(R (R Z2425 u48 48) u63 63),(R (R Z5643 u96 96) u115 115),(R u65 Z849 65)⟩⟩,⟨⟨(R u65 Z62 65),(R Z1207 u20 20),Z3318,Z6839⟩,⟨(R u7 Z343 7),(R u1 Z1674 1),Z3696,Z7130⟩,⟨Z652,Z1963,(R (R Z4699 u115 115) u120 120),Z7689⟩,⟨(R u84 (R u82 Z998 82) 84),Z2629,(R (R Z5750 u120 120) u124 124),(R u84 (R u82 Z998 82) 84)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1347,Z3384,Z6868⟩,⟨(R u65 Z418 65),Z1787,Z3803,Z7217⟩,⟨(R Z702 u110 110),(R u7 Z1997 7),(R Z5348 u96 96),(R Z7800 u111 111)⟩,⟨(R u84 Z1014 84),Z2719,Z6729,(R u84 Z1014 84)⟩⟩,⟨⟨Z267,Z1447,Z3503,Z6894⟩,⟨(R (R Z540 u76 76) u91 91),Z1831,Z3858,Z7273⟩,⟨(R u71 Z745 71),(R u57 Z2095 57),(R (R Z5519 u96 96) u124 124),(R u71 Z745 71)⟩,⟨Z1079,(R u126 Z2815 126),Z6756,Z1079⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u82 Z1119 82),Z2826,Z6762⟩,⟨Z295,Z1475,Z3545,Z6900⟩,⟨(R u12 Z548 12),Z1876,Z3868,Z7322⟩,⟨(R u12 Z769 12),(R (R Z2212 u44 44) u59 59),(R (R (R Z5595 u96 96) u100 100) u120 120),(R u12 Z769 12)⟩⟩,⟨⟨(R u65 Z27 65),(R u71 Z1165 71),(R u57 Z2946 57),(R Z6815 u111 111)⟩,⟨(R u71 Z332 71),(R Z1578 u63 63),Z3642,Z7046⟩,⟨Z626,Z1925,(R (R Z4461 u96 96) u124 124),(R Z7471 u111 111)⟩,⟨(R u84 (R u82 Z904 82) 84),(R u57 Z2509 57),(R (R (R Z5650 u96 96) u120 120) u124 124),(R u84 (R u82 Z904 82) 84)⟩⟩,⟨⟨(R u82 (R u65 Z67 65) 82),(R u57 Z1248 57),Z3335,Z6846⟩,⟨(R u71 Z365 71),(R (R Z1706 u105 105) u113 113),Z3739,Z7156⟩,⟨(R (R Z675 u30 30) u46 46),(R Z1975 u110 110),(R Z4935 u124 124),Z7739⟩,⟨(R u84 Z1003 84),Z2668,(R (R Z5860 u120 120) u124 124),(R u84 Z1003 84)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z1365 u59 59),Z3425,(R Z6881 u111 111)⟩,⟨(R u106 Z473 106),(R (R Z1814 u100 100) u115 115),Z3823,Z7249⟩,⟨(R u7 Z714 7),(R u71 Z2019 71),(R (R Z5415 u120 120) u124 124),Z7825⟩,⟨Z1032,Z2748,Z6740,Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z14 1),(R u7 Z1132 7),(R Z2850 u63 63),Z6780⟩,⟨(R u7 Z317 7),(R (R Z1496 u89 89) u125 125),Z3568,Z6919⟩,⟨(R u12 Z554 12),Z1897,(R Z4218 u107 107),Z7413⟩,⟨(R u112 Z799 112),(R (R Z2320 u46 46) u61 61),(R (R Z5621 u96 96) u107 107),(R u112 Z799 112)⟩⟩,⟨⟨(R u65 Z32 65),(R u71 Z1172 71),(R u126 Z3208 126),(R Z6826 u111 111)⟩,⟨(R u7 Z336 7),(R (R Z1600 u91 91) u96 96),Z3649,Z7074⟩,⟨Z635,(R (R Z1948 u46 46) u54 54),(R (R Z4506 u100 100) u124 124),Z7591⟩,⟨Z932,(R (R Z2581 u54 54) u58 58),(R (R Z5695 u100 100) u120 120),Z932⟩⟩,⟨⟨Z88,(R (R (R Z1314 u18 18) u30 30) u58 58),Z3353,Z6858⟩,⟨(R u71 Z369 71),(R u106 Z1743 106),Z3763,Z7186⟩,⟨Z684,(R u7 Z1984 7),(R (R Z5220 u91 91) u124 124),Z7749⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2674,Z6714,(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u12 Z1400 12),Z3445,Z6886⟩,⟨(R u106 Z486 106),Z1819,Z3830,(R Z7254 u111 111)⟩,⟨(R u7 Z722 7),(R Z2052 u48 48),(R (R (R Z5451 u91 91) u100 100) u120 120),Z7848⟩,⟨Z1067,(R (R Z2766 u113 113) u125 125),Z6746,Z1067⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u7 Z1143 7),(R (R Z2874 u115 115) u120 120),Z6786⟩,⟨(R u71 Z321 71),(R u126 Z1536 126),Z3579,Z6944⟩,⟨(R u12 Z563 12),Z1905,(R Z4306 u124 124),Z7445⟩,⟨(R u1 Z827 1),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R Z5630 u96 96) u124 124),(R u1 Z827 1)⟩⟩,⟨⟨(R u1 Z39 1),Z1197,(R u64 (R u62 Z3275 62) 64),Z6834⟩,⟨(R u7 Z340 7),Z1659,Z3675,Z7097⟩,⟨Z649,Z1954,(R (R Z4610 u107 107) u120 120),Z7596⟩,⟨Z943,Z2619,(R (R (R Z5700 u100 100) u115 115) u124 124),Z943⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u82 Z1331 82),Z3376,Z6864⟩,⟨(R u1 Z392 1),(R Z1761 u100 100),Z3786,Z7195⟩,⟨Z692,(R u7 Z1993 7),(R (R Z5310 u120 120) u124 124),Z7768⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2683,Z6724,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u12 Z1410 12),Z3472,Z6891⟩,⟨(R u12 Z500 12),Z1825,Z3840,Z7265⟩,⟨(R u71 Z736 71),(R u112 Z2058 112),(R (R Z5503 u91 91) u120 120),(R u71 Z736 71)⟩,⟨Z1074,(R u126 Z2803 126),Z6753,Z1074⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u7 Z1149 7),Z2888,Z6808⟩,⟨(R u71 Z328 71),(R Z1547 u96 96),Z3610,Z7029⟩,⟨Z615,Z1920,(R (R Z4451 u96 96) u115 115),Z7461⟩,⟨(R u84 (R u82 Z892 82) 84),(R (R Z2426 u48 48) u63 63),(R (R (R Z5644 u96 96) u115 115) u120 120),(R u84 (R u82 Z892 82) 84)⟩⟩,⟨⟨(R u65 Z63 65),(R u84 Z1220 84),Z3319,Z6840⟩,⟨(R u7 Z344 7),(R u1 Z1675 1),Z3716,Z7132⟩,⟨Z653,Z1966,(R (R Z4702 u115 115) u124 124),Z7690⟩,⟨(R u84 (R u82 Z999 82) 84),Z2632,(R (R (R Z5814 u107 107) u120 120) u124 124),(R u84 (R u82 Z999 82) 84)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1349,Z3385,(R Z6871 u111 111)⟩,⟨(R u65 Z424 65),Z1788,Z3805,Z7225⟩,⟨(R Z703 u110 110),(R u71 Z2007 71),(R (R Z5349 u96 96) u120 120),Z7801⟩,⟨(R u84 Z1015 84),Z2735,Z6731,(R u84 Z1015 84)⟩⟩,⟨⟨Z269,Z1461,Z3505,Z6895⟩,⟨(R (R Z541 u76 76) u107 107),Z1834,Z3859,(R Z7275 u111 111)⟩,⟨(R u71 Z748 71),(R u108 (R u106 Z2177 106) 108),(R (R Z5530 u100 100) u124 124),(R u71 Z748 71)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),(R u126 Z2816 126),Z6757,(R (R (R Z1101 u18 18) u30 30) u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u82 Z1121 82),Z2832,Z6769⟩,⟨Z296,Z1481,Z3550,Z6901⟩,⟨(R u12 Z549 12),Z1879,Z3875,Z7354⟩,⟨(R u12 Z770 12),(R (R Z2213 u44 44) u59 59),(R (R (R Z5596 u96 96) u100 100) u124 124),(R u12 Z770 12)⟩⟩,⟨⟨(R u65 Z28 65),(R u71 Z1167 71),(R u57 Z2947 57),Z6816⟩,⟨(R u71 Z333 71),(R Z1579 u63 63),Z3644,(R Z7050 u111 111)⟩,⟨Z628,Z1928,(R (R Z4462 u96 96) u124 124),Z7472⟩,⟨(R u84 (R u82 Z905 82) 84),(R u57 Z2512 57),(R (R (R Z5677 u100 100) u107 107) u120 120),(R u84 (R u82 Z905 82) 84)⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1250 57),Z3339,Z6847⟩,⟨(R u71 Z366 71),Z1712,Z3754,(R Z7164 u111 111)⟩,⟨Z679,(R Z1976 u110 110),(R (R Z4988 u96 96) u120 120),Z7741⟩,⟨(R u84 Z1004 84),Z2669,(R (R (R Z5866 u115 115) u120 120) u124 124),(R u84 Z1004 84)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1394,Z3427,Z6883⟩,⟨(R u106 Z476 106),(R (R (R Z1815 u100 100) u107 107) u115 115),Z3824,Z7250⟩,⟨(R u7 Z716 7),(R u71 Z2022 71),(R (R Z5439 u91 91) u96 96),(R Z7830 u111 111)⟩,⟨Z1049,Z2749,Z6741,Z1049⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u7 Z1135 7),(R Z2851 u63 63),Z6783⟩,⟨(R u71 Z318 71),(R (R Z1498 u89 89) u125 125),Z3570,Z6923⟩,⟨(R u12 Z557 12),Z1899,(R Z4254 u91 91),Z7415⟩,⟨(R (R Z805 u76 76) u96 96),(R (R (R (R Z2342 u105 105) u110 110) u111 111) u125 125),(R (R (R Z5622 u96 96) u107 107) u120 120),(R (R Z805 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z33 65),(R u71 Z1174 71),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),Z6827⟩,⟨(R u7 Z337 7),Z1611,Z3651,Z7075⟩,⟨Z644,(R (R Z1950 u46 46) u54 54),(R Z4518 u107 107),Z7592⟩,⟨(R Z938 u20 20),(R (R (R Z2582 u18 18) u54 54) u58 58),(R (R Z5696 u100 100) u124 124),(R Z938 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u82 Z1325 82),Z3357,(R Z6860 u111 111)⟩,⟨(R u71 Z370 71),(R u106 Z1746 106),Z3775,Z7192⟩,⟨Z686,(R u7 Z1986 7),(R Z5233 u124 124),Z7752⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2677,Z6715,(R u84 (R u82 Z1008 82) 84)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1401,Z3446,Z6888⟩,⟨(R Z487 u76 76),Z1821,Z3833,Z7255⟩,⟨(R u7 Z723 7),Z2053,(R (R (R Z5452 u91 91) u100 100) u124 124),(R u7 Z723 7)⟩,⟨Z1070,(R (R Z2767 u113 113) u125 125),Z6748,Z1070⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u7 Z1145 7),Z2884,Z6788⟩,⟨(R u71 Z322 71),(R u126 Z1544 126),Z3589,Z6961⟩,⟨(R (R u12 Z569 12) u44 44),Z1909,(R (R Z4362 u91 91) u124 124),Z7446⟩,⟨(R u82 (R u65 Z840 65) 82),Z2412,(R (R Z5640 u96 96) u120 120),(R u82 (R u65 Z840 65) 82)⟩⟩,⟨⟨(R u1 Z40 1),Z1198,(R u64 (R u62 Z3277 62) 64),(R Z6836 u111 111)⟩,⟨(R u7 Z341 7),(R u1 Z1663 1),Z3689,Z7113⟩,⟨Z650,Z1956,(R (R Z4614 u107 107) u124 124),Z7603⟩,⟨(R (R Z969 u91 91) u115 115),Z2620,(R (R (R Z5705 u100 100) u120 120) u124 124),(R (R Z969 u91 91) u115 115)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1337 u89 89) u122 122),Z3380,(R Z6866 u111 111)⟩,⟨(R u1 Z398 1),Z1765,Z3789,(R Z7199 u111 111)⟩,⟨Z695,(R u7 Z1995 7),(R (R Z5314 u91 91) u96 96),Z7780⟩,⟨(R u84 (R u82 Z1012 82) 84),(R Z2691 u20 20),Z6726,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨Z247,(R u12 Z1413 12),Z3498,Z6892⟩,⟨(R u12 Z503 12),Z1828,Z3841,(R Z7269 u111 111)⟩,⟨(R u71 Z739 71),(R u112 Z2071 112),(R (R (R Z5506 u91 91) u120 120) u124 124),(R u71 Z739 71)⟩,⟨Z1075,(R u126 Z2806 126),Z6754,Z1075⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z1158 71),Z2897,Z6810⟩,⟨(R u71 Z329 71),Z1553,Z3613,Z7038⟩,⟨Z618,Z1922,(R (R Z4458 u96 96) u120 120),Z7462⟩,⟨(R u84 (R u82 Z894 82) 84),(R Z2427 u63 63),(R (R (R Z5645 u96 96) u115 115) u124 124),(R u84 (R u82 Z894 82) 84)⟩⟩,⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z1232 u96 96) u120 120),Z3322,Z6841⟩,⟨(R u71 Z361 71),(R u65 Z1689 65),Z3722,Z7145⟩,⟨Z654,Z1969,(R (R Z4722 u120 120) u124 124),Z7710⟩,⟨(R u84 (R u82 Z1000 82) 84),(R Z2634 u59 59),(R (R Z5835 u120 120) u124 124),(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨Z141,Z1355,Z3386,Z6872⟩,⟨(R (R Z436 u89 89) u105 105),Z1790,Z3806,Z7233⟩,⟨(R Z704 u110 110),(R u71 Z2010 71),(R (R Z5350 u96 96) u124 124),(R Z7809 u111 111)⟩,⟨(R u84 Z1016 84),(R (R Z2740 u54 54) u61 61),Z6733,(R u84 Z1016 84)⟩⟩,⟨⟨Z270,(R (R Z1469 u30 30) u61 61),Z3506,Z6896⟩,⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z1837,Z3861,Z7276⟩,⟨(R Z754 u111 111),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R Z5584 u120 120) u124 124),(R Z754 u111 111)⟩,⟨(R u82 Z1103 82),(R u126 Z2818 126),Z6758,(R u82 Z1103 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1126,Z2848,Z6772⟩,⟨Z298,Z1487,Z3563,Z6912⟩,⟨(R u12 Z551 12),Z1893,Z3881,Z7355⟩,⟨(R Z782 u48 48),Z2295,(R (R Z5605 u96 96) u120 120),(R Z782 u48 48)⟩⟩,⟨⟨(R u65 Z29 65),(R u71 Z1169 71),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),Z6819⟩,⟨Z334,(R u127 Z1594 127),Z3645,Z7051⟩,⟨Z631,Z1937,(R (R Z4463 u96 96) u124 124),Z7589⟩,⟨(R u84 (R u82 Z906 82) 84),(R u57 Z2518 57),(R (R Z5684 u100 100) u120 120),(R u84 (R u82 Z906 82) 84)⟩⟩,⟨⟨(R u82 (R u65 Z69 65) 82),(R (R (R Z1310 u18 18) u30 30) u58 58),Z3351,Z6849⟩,⟨(R u71 Z367 71),Z1724,Z3756,Z7165⟩,⟨Z680,Z1977,(R (R Z4989 u96 96) u124 124),Z7743⟩,⟨(R u84 Z1005 84),Z2671,(R (R Z5869 u120 120) u124 124),(R u84 Z1005 84)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1395,Z3433,Z6884⟩,⟨(R u106 Z484 106),(R (R (R Z1816 u100 100) u107 107) u115 115),Z3825,Z7251⟩,⟨(R u7 Z719 7),Z2030,(R (R (R Z5440 u91 91) u96 96) u120 120),Z7832⟩,⟨Z1058,Z2755,Z6743,Z1058⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u7 Z1139 7),(R u127 Z2865 127),Z6784⟩,⟨(R u71 Z319 71),(R u126 Z1533 126),Z3572,Z6930⟩,⟨(R u12 Z558 12),Z1902,(R Z4262 u96 96),Z7436⟩,⟨Z811,(R (R (R (R Z2344 u105 105) u110 110) u111 111) u125 125),(R (R (R Z5623 u96 96) u107 107) u124 124),Z811⟩⟩,⟨⟨(R u65 Z34 65),(R u71 Z1175 71),(R u127 (R u123 Z3255 123) 127),Z6829⟩,⟨(R u7 Z338 7),Z1614,Z3666,(R Z7079 u111 111)⟩,⟨Z646,Z1951,(R Z4534 u115 115),(R Z7594 u111 111)⟩,⟨(R Z940 u20 20),(R u82 Z2602 82),(R (R Z5698 u100 100) u115 115),(R Z940 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1326,Z3359,Z6861⟩,⟨Z387,(R u106 Z1755 106),Z3776,Z7193⟩,⟨Z689,(R u7 Z1990 7),(R (R Z5245 u96 96) u124 124),Z7753⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2678,Z6719,(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u12 Z1404 12),Z3449,Z6889⟩,⟨(R u12 Z496 12),Z1822,Z3835,Z7256⟩,⟨(R u7 Z725 7),(R Z2054 u48 48),(R (R Z5462 u91 91) u124 124),(R u7 Z725 7)⟩,⟨Z1072,(R (R Z2770 u113 113) u125 125),Z6749,Z1072⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u7 Z1146 7),Z2885,(R Z6790 u111 111)⟩,⟨(R u71 Z325 71),(R u126 Z1545 126),Z3595,Z6993⟩,⟨Z599,Z1914,(R (R Z4422 u96 96) u100 100),(R Z7450 u111 111)⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z2423 u48 48),(R (R Z5641 u96 96) u124 124),(R u82 (R u65 Z843 65) 82)⟩⟩,⟨⟨(R u1 Z42 1),(R Z1205 u20 20),(R u64 (R u62 Z3279 62) 64),Z6837⟩,⟨(R u7 Z342 7),(R u1 Z1672 1),Z3691,Z7123⟩,⟨Z651,Z1962,(R (R Z4698 u115 115) u120 120),Z7680⟩,⟨(R u84 (R u82 Z997 82) 84),Z2623,(R (R Z5723 u107 107) u124 124),(R u84 (R u82 Z997 82) 84)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1346,Z3382,Z6867⟩,⟨(R u65 Z415 65),Z1773,Z3795,Z7200⟩,⟨(R Z701 u110 110),(R u7 Z1996 7),(R (R Z5325 u91 91) u124 124),Z7798⟩,⟨(R u84 Z1013 84),(R (R (R (R Z2713 u100 100) u115 115) u120 120) u124 124),(R Z6728 u111 111),(R u84 Z1013 84)⟩⟩,⟨⟨Z266,(R (R (R (R Z1443 u76 76) u91 91) u96 96) u124 124),Z3501,Z6893⟩,⟨Z519,Z1830,Z3854,Z7270⟩,⟨(R u71 Z742 71),(R (R Z2079 u100 100) u120 120),(R (R Z5518 u96 96) u120 120),(R u71 Z742 71)⟩,⟨Z1076,(R u126 Z2807 126),Z6755,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1161 71),(R Z2901 u54 54),Z6811⟩,⟨(R u71 Z330 71),Z1554,Z3620,Z7043⟩,⟨Z621,Z1923,(R (R Z4459 u96 96) u120 120),(R Z7465 u111 111)⟩,⟨(R u84 (R u82 Z901 82) 84),(R u112 (R u108 Z2498 108) 112),(R (R Z5647 u96 96) u120 120),(R u84 (R u82 Z901 82) 84)⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1239 57),Z3326,Z6843⟩,⟨(R u71 Z362 71),(R u65 Z1692 65),Z3733,Z7153⟩,⟨Z657,(R Z1971 u110 110),(R (R Z4723 u120 120) u124 124),Z7716⟩,⟨(R u84 Z1001 84),Z2666,(R (R Z5854 u115 115) u120 120),(R u84 Z1001 84)⟩⟩,⟨⟨(R u12 Z156 12),Z1358,Z3388,(R Z6875 u111 111)⟩,⟨Z440,Z1791,Z3818,Z7243⟩,⟨Z705,(R u71 Z2013 71),(R (R Z5360 u100 100) u120 120),Z7810⟩,⟨(R u84 Z1021 84),(R (R Z2741 u54 54) u61 61),Z6735,(R u84 Z1021 84)⟩⟩,⟨⟨Z287,(R (R Z1470 u30 30) u61 61),Z3519,(R Z6898 u111 111)⟩,⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z1871,Z3862,Z7281⟩,⟨Z758,Z2200,(R (R (R Z5589 u96 96) u100 100) u107 107),Z758⟩,⟨(R u82 Z1107 82),(R Z2821 u120 120),Z6759,(R u82 Z1107 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13770 ok13770)
