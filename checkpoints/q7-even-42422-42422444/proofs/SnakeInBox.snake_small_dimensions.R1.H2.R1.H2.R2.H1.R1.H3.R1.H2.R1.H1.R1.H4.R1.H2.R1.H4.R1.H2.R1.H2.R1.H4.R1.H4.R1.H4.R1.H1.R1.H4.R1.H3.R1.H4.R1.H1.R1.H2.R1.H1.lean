import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s33330 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (node (lf 55528894275619) (lf 100063612108854) (lf 55528894275619) (lf 55528894275619)) (node (lf 98530627489893313900199942) (lf 7674728314962298044424) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1062978719843958954)) (node (node (lf 352267) (lf 128649974579211) (lf 352267) (lf 352267)) (node (lf 8633913991695749628042) (lf 7516897352) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121509793800333) (lf 693635710233821204) (lf 121509793800333) (lf 121509793800333)) (lf 2023655)) (node (node (lf 14027202705) (lf 1035913683047874588) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 1103472077786349576) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154224275530) (lf 747687701855387684) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3440925)) (node (node (lf 120409073868947) (lf 837768494790950964) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107373) (lf 1103509463195516966) (lf 12685107373) (lf 12685107373)) (lf 9003074085041039229092) (lf 3457353))) (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 981886980865081402) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 7453151215494289850380) (lf 57729796874309) (lf 57729796874309)) (lf 13503521126143666995278)) (node (node (lf 95118293082253) (lf 9329115220) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125901) (lf 112157702930508) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989319) (lf 8560181044298291658772) (lf 6375989319) (lf 6375989319)) (lf 2015470)) (node (node (lf 14161240211) (lf 1026906485001322524) (lf 14161240211) (lf 14161240211)) (node (lf 31339638464533) (lf 1103475376589717516) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810637) (lf 1044926379994841126) (lf 1810637) (lf 1810637)) (lf 3211559)) (node (node (lf 103914386186389) (lf 918833288083767348) (lf 103914386186389) (lf 103914386186389)) (node (lf 11732417495893667069982) (lf 134703462531128) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 135805726957799) (lf 3260753))) (node (node (node (lf 1409392645) (lf 1053936880133685292) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 918839882871832640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509478091) (lf 8781343810401557757964) (lf 129206509478091) (lf 129206509478091)) (lf 7584161873)) (node (node (lf 385031) (lf 125352379449355) (lf 385031) (lf 385031)) (node (lf 7449485359) (lf 126451354222676) (lf 7449485359) (lf 7449485359)) (node (lf 62127843418185) (lf 747682203089240090) (lf 62127843418185) (lf 62127843418185)) (lf 3178761)) (node (node (lf 47832446984211) (lf 8633941012189639344172) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638307680295) (lf 1103509461987557396) (lf 34638307680295) (lf 34638307680295)) (node (lf 14899970256) (lf 127550328651832) (lf 14899970256) (lf 14899970256)) (lf 3260721)) (node (node (lf 6375596059) (lf 837769593765707830) (lf 6375596059) (lf 6375596059)) (node (lf 12953551024) (lf 1103509465343000646) (lf 12953551024) (lf 12953551024)) (lf 9076870068535266164902) (lf 3473755))) (node (node (node (lf 319495) (lf 102263910432826) (lf 319495) (lf 319495)) (node (lf 127555161325704) (lf 8486484164185122619456) (lf 127555161325704) (lf 127555161325704)) (node (lf 44535388872717) (lf 7674638245168773726220) (lf 44535388872717) (lf 44535388872717)) (lf 2023651)) (node (node (lf 1187857) (lf 6715425576528734748700) (lf 1187857) (lf 1187857)) (node (lf 62126769446959) (lf 1035947769116541018) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698569875) (lf 8560172040397571784730) (lf 14698569875) (lf 14698569875)) (lf 3326223)) (node (node (lf 50029859676187) (lf 1026915281094344748) (lf 50029859676187) (lf 50029859676187)) (node (lf 1405189058732695606) (lf 1103473179177041956) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 15772442787) (lf 3506491)) (node (node (lf 2885984291) (lf 918834387058524214) (lf 2885984291) (lf 2885984291)) (node (lf 46734412161093) (lf 8781343808202534502408) (lf 46734412161093) (lf 46734412161093)) (lf 15638249700) (lf 3424615)))) (node (node (node (node (lf 548869) (lf 3473779) (lf 548869) (lf 548869)) (node (lf 10773348927598900822020) (lf 981886979388538938) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127007486173379) (lf 8560226073697495678984) (lf 127007486173379) (lf 127007486173379)) (lf 15906726061)) (node (node (lf 1400971) (lf 9329115208) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 1035953265466703944) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 747678904554356756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8121147449)) (node (node (lf 1812111379) (lf 918820093944234012) (lf 1812111379) (lf 1812111379)) (node (lf 12282405043) (lf 134699301666824) (lf 12282405043) (lf 12282405043)) (node (lf 122610245066955) (lf 891802890870915108) (lf 122610245066955) (lf 122610245066955)) (lf 3178785)) (node (node (lf 8043618171440365453450) (lf 864790090273521716) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559197) (lf 1103490771766001706) (lf 12953559197) (lf 12953559197)) (lf 1892455) (lf 3244363))) (node (node (node (lf 1204363) (lf 85771236016156) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 1035930176393625658) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12101532530700077023300) (lf 8781316788803793485836) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 16040943847)) (node (node (lf 112710479093893) (lf 9060614230) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915460010125) (lf 1035940071998275660) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448519) (lf 693636810148102166) (lf 14027448519) (lf 14027448519)) (lf 991297)) (node (node (lf 46732801187861) (lf 85769960947740) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387139475112755220) (lf 1103490769752735756) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 52232909938767) (lf 8560172046994641551398) (lf 52232909938767) (lf 52232909938767)) (lf 3326247)) (node (node (lf 990878240020267148) (lf 98963563397172) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35738356228129) (lf 134705744511032) (lf 35738356228129) (lf 35738356228129)) (lf 128108608413863) (lf 3391829))) (node (node (node (lf 4630814725) (lf 94566053412875) (lf 4630814725) (lf 4630814725)) (node (lf 11879637129) (lf 918839885153534016) (lf 11879637129) (lf 11879637129)) (node (lf 120410416439491) (lf 76969572302860) (lf 120410416439491) (lf 120410416439491)) (lf 13577312605488242360368)) (node (node (lf 1187975) (lf 126451891093515) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 8053981268) (lf 4228243495) (lf 4228243495)) (node (lf 12396716465226540220432) (lf 882790193923620890) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3293449)) (node (node (lf 84023517546408279781031942) (lf 94566053642284) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135801968320663) (lf 1103489670912180246) (lf 135801968320663) (lf 135801968320663)) (node (lf 7181492323) (lf 1044943972181000248) (lf 7181492323) (lf 7181492323)) (lf 3424565)) (node (node (lf 10671579287) (lf 864791189650931766) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 1103509466014089296) (lf 5033746499) (lf 5033746499)) (lf 66527500755045) (lf 3244383))) (node (node (node (lf 1368199) (lf 1026926274868150283) (lf 1368199) (lf 1368199)) (node (lf 58827831861283) (lf 1026926275673751616) (lf 58827831861283) (lf 58827831861283)) (node (lf 1495239061920055308) (lf 891789696731430924) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1859763)) (node (node (lf 5435957261) (lf 819740899725983772) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132681342992) (lf 1035953266674679908) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 186922681647124) (lf 936839987327189024) (lf 186922681647124) (lf 186922681647124)) (lf 3211543)) (node (node (lf 50031738740763) (lf 94566053969964) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814629418) (lf 1103489671851704356) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 55531981545509) (lf 3277119)) (node (node (lf 11208532131) (lf 100063611879478) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311491) (lf 891787497707929608) (lf 125907840311491) (lf 125907840311491)) (lf 1630363545429098538) (lf 3391851)))) (node (node (node (node (lf 548875) (lf 3375481) (lf 548875) (lf 548875)) (node (lf 12148121765) (lf 102262098165818) (lf 12148121765) (lf 12148121765)) (node (lf 126457663250566) (lf 6051198665889813790732) (lf 126457663250566) (lf 126457663250566)) (lf 1067481769849749676)) (node (node (lf 42334217707533) (lf 112159515082828) (lf 42334217707533) (lf 42334217707533)) (node (lf 1351104630041640972) (lf 1053968763756265544) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695823) (lf 891794094777696276) (lf 1695823) (lf 1695823)) (lf 2007261)) (node (node (lf 10134659219) (lf 85769960718364) (lf 10134659219) (lf 10134659219)) (node (lf 12550856883) (lf 1103492968507588616) (lf 12550856883) (lf 12550856883)) (node (lf 999920078253867210) (lf 765703199876530214) (lf 999920078253867210) (lf 999920078253867210)) (lf 3293473)) (node (node (lf 18143888236557) (lf 8633941016587685855284) (lf 18143888236557) (lf 18143888236557)) (node (lf 7084401006900703232156) (lf 1103489672657010736) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 61029808365607) (lf 3391821))) (node (node (node (lf 1597587) (lf 864785690750451719) (lf 1597587) (lf 1597587)) (node (lf 11745419427) (lf 918839882200711232) (lf 11745419427) (lf 11745419427)) (node (lf 50033081294923) (lf 6051225687487578062860) (lf 50033081294923) (lf 50033081294923)) (lf 16040911023)) (node (node (lf 7527046280383705464964) (lf 119856096477274) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 112158240014412) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972619) (lf 738672806421889046) (lf 14966972619) (lf 14966972619)) (lf 3227907)) (node (node (lf 12147925139) (lf 8412535047308448284716) (lf 12147925139) (lf 12147925139)) (node (lf 1098981675319574676) (lf 1103464382010146836) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14967070879) (lf 8560172049193664806954) (lf 14967070879) (lf 14967070879)) (lf 3375405)) (node (node (lf 990895282651824268) (lf 8486529193584326639668) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 35737953509409) (lf 1103490773510832196) (lf 35737953509409) (lf 35737953509409)) (lf 135805726941383) (lf 3539285))) (node (node (node (lf 11074117765) (lf 98964099989515) (lf 11074117765) (lf 11074117765)) (node (lf 15637815461) (lf 1053947873035190336) (lf 15637815461) (lf 15637815461)) (node (lf 8634004080183119200394) (lf 747674507715854348) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 811091)) (node (node (lf 1302667) (lf 128650914381835) (lf 1302667) (lf 1302667)) (node (lf 11879702695) (lf 125352379449430) (lf 11879702695) (lf 11879702695)) (node (lf 114912791199888) (lf 747682204297248794) (lf 114912791199888) (lf 114912791199888)) (lf 3244301)) (node (node (lf 819742003734659206) (lf 94566053740588) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1107986125593821334) (lf 1103489671180615706) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15504023779) (lf 7674737355146901635140) (lf 15504023779) (lf 15504023779)) (lf 3178809)) (node (node (lf 10625612834976808796176) (lf 8486367065097252634678) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235326147) (lf 5460866824533992112136) (lf 15235326147) (lf 15235326147)) (lf 66527500755017) (lf 3375461))) (node (node (node (lf 9740205138888510980100) (lf 105562445316160) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102816082665643) (lf 1053947873438023744) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793849541) (lf 8781541968785162420236) (lf 121509793849541) (lf 121509793849541)) (lf 2007221)) (node (node (lf 3288604689) (lf 819740902141902876) (lf 3288604689) (lf 3288604689)) (node (lf 106114751783085) (lf 1053968764158951526) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641372183) (lf 114354578456608) (lf 52232641372183) (lf 52232641372183)) (lf 3326231)) (node (node (lf 85232590957989897410068490) (lf 819754093999734836) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816351084699) (lf 1103509463061299236) (lf 102816351084699) (lf 102816351084699)) (lf 1603336999258325028) (lf 3162439)) (node (node (lf 11476983971) (lf 981884781841825846) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878448541828) (lf 765686707202113544) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 131407546245291) (lf 3539307)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 102262098264122) (lf 15369412773) (lf 15369412773)) (node (lf 40136939708425) (lf 666609714423037964) (lf 40136939708425) (lf 40136939708425)) (lf 62129856929839)) (node (node (lf 80999653353768227677749252) (lf 128649974677515) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 128650914381896) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 891794094777892884) (lf 7449747535) (lf 7449747535)) (lf 1810621)) (node (node (lf 10403111059) (lf 981870488190664732) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 1103512759717183496) (lf 12550824083) (lf 12550824083)) (node (lf 999919527894007962) (lf 891803990382542886) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227941)) (node (node (lf 1279039888305635340) (lf 98963563282484) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 96111964126363120197550110) (lf 1103509463866605616) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 108203214782563847118798886) (lf 3539277))) (node (node (node (lf 872488965) (lf 94567328825388) (lf 872488965) (lf 872488965)) (node (lf 15503581351) (lf 1035933474257174592) (lf 15503581351) (lf 15503581351)) (node (lf 99740291179273090748661770) (lf 693631312589963276) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129856913457)) (node (node (lf 385041) (lf 1035953267949748324) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 119854821228628) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 1044917583901818902) (lf 16040845519) (lf 16040845519)) (lf 3350935)) (node (node (lf 12147925125) (lf 837764096744439852) (lf 12147925125) (lf 12147925125)) (node (lf 1499191) (lf 134700106973204) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 891809487940730928) (lf 1827037) (lf 1827037)) (lf 3522861)) (node (node (lf 4228128799) (lf 1035926878395613236) (lf 4228128799) (lf 4228128799)) (node (lf 12953551024) (lf 1103509465208782916) (lf 12953551024) (lf 12953551024)) (lf 9076870068535266394310) (lf 3490135))) (node (node (node (lf 13221798021) (lf 100063611633675) (lf 13221798021) (lf 13221798021)) (node (lf 127555161342116) (lf 1035933474257289280) (lf 127555161342116) (lf 127555161342116)) (node (lf 1679437) (lf 7305676342096147333132) (lf 1679437) (lf 1679437)) (lf 2023669)) (node (node (lf 1433759) (lf 9329115248) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 128650914381910) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 8560054946807259938842) (lf 6107619411) (lf 6107619411)) (lf 3211535)) (node (node (lf 1220745) (lf 981879284283686956) (lf 1220745) (lf 1220745)) (node (lf 66524279136309) (lf 134703328296992) (lf 66524279136309) (lf 66524279136309)) (node (lf 15772475619) (lf 8560226106682844512324) (lf 15772475619) (lf 15772475619)) (lf 3359035)) (node (node (lf 1297071879269629968) (lf 100061330079798) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 14161633475) (lf 7305586267904576503816) (lf 14161633475) (lf 14161633475)) (lf 66528037642313) (lf 3506533))) (node (node (node (lf 1122437) (lf 105562445381696) (lf 1122437) (lf 1122437)) (node (lf 6862972516324592599178) (lf 112158239719496) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323589) (lf 8781587004781436207116) (lf 130306155323589) (lf 130306155323589)) (lf 8121147447)) (node (node (lf 11879456909) (lf 864776896133988380) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 1103458883646619656) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104419007622332438) (lf 936856480001851424) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3277083)) (node (node (lf 120407060603027) (lf 819754095744565300) (lf 120407060603027) (lf 120407060603027)) (node (lf 846779546229620890) (lf 1103489671985922086) (lf 846779546229620890) (lf 846779546229620890)) (lf 130307766132901) (lf 3293511)) (node (node (lf 15235113123) (lf 1035927977370370102) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 1044909887320424456) (lf 1630279) (lf 1630279)) (lf 129207851638955) (lf 3285391))))) (node (node (node (node (node (lf 90117) (lf 3359091) (lf 90117) (lf 90117)) (node (lf 29140078338053) (lf 864793388674187322) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217785703672605851654) (lf 8560172030501967134728) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1071985919098699946)) (node (node (lf 614411) (lf 7516782603) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 8053768264) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 7231817312605183361044) (lf 130305886822541) (lf 130305886822541)) (lf 2023607)) (node (node (lf 936845489248239752) (lf 85769423749148) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3959857203) (lf 1103473177297993736) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224275482) (lf 747687702258040868) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3473693)) (node (node (lf 6862900449933387776138) (lf 864790089333997620) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685107357) (lf 1103512761730449446) (lf 12685107357) (lf 12685107357)) (lf 9003056068993060733092) (lf 3490121))) (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 981886981401952314) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 7674512144379207122956) (lf 44535120437257) (lf 44535120437257)) (lf 13503521126143666798638)) (node (node (lf 112710479126669) (lf 125351037157387) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390243469) (lf 112158239801420) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 7674755343157132083220) (lf 7449731143) (lf 7449731143)) (lf 2015454)) (node (node (lf 7748434236364146507923) (lf 1035913683719208988) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387139475112869924) (lf 1103478675124649996) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1810589) (lf 1071947978161717286) (lf 1810589) (lf 1810589)) (lf 3227943)) (node (node (lf 103914386186381) (lf 98963563380788) (lf 103914386186381) (lf 103914386186381)) (node (lf 11732412989545260630046) (lf 134703730999352) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 131407277777095) (lf 3293521))) (node (node (node (lf 2483134469) (lf 94565516541963) (lf 2483134469) (lf 2483134469)) (node (lf 11879637157) (lf 8412634137495366893632) (lf 11879637157) (lf 11879637157)) (node (lf 120410282221763) (lf 738667307118886924) (lf 120410282221763) (lf 120410282221763)) (lf 7584161841)) (node (node (lf 647215) (lf 125353654681700) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 126451891093588) (lf 3154468903) (lf 3154468903)) (node (lf 62127843385361) (lf 765696601867157530) (lf 62127843385361) (lf 62127843385361)) (lf 3211529)) (node (node (lf 10256632915856606773254) (lf 864785693971841068) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307581975) (lf 1103473178237517846) (lf 34638307581975) (lf 34638307581975)) (node (lf 1859683) (lf 1044942872669356088) (lf 1859683) (lf 1859683)) (lf 3309873)) (node (node (lf 4228112407) (lf 837769594302578742) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 1103512763877933126) (lf 1597507) (lf 1597507)) (lf 9076870067985174806694) (lf 3490139))) (node (node (node (lf 581639) (lf 102262634921995) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 8634058116775067467840) (lf 1400875) (lf 1400875)) (node (lf 1495239061920104516) (lf 76969975152652) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2023635)) (node (node (lf 1140957193) (lf 8486313007608072929308) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605713) (lf 1053962167626055770) (lf 35737416605713) (lf 35737416605713)) (node (lf 119860928987282) (lf 8560181047596826542106) (lf 119860928987282) (lf 119860928987282)) (lf 3195157)) (node (node (lf 32437539397651) (lf 1035922479812231212) (lf 32437539397651) (lf 32437539397651)) (node (lf 1531963) (lf 1103478676735262756) (lf 1531963) (lf 1531963)) (lf 8634112179769926238370) (lf 3522875)) (node (node (lf 2886000675) (lf 918834387595395126) (lf 2886000675) (lf 2886000675)) (node (lf 55530505183301) (lf 747672307484590088) (lf 55530505183301) (lf 55530505183301)) (lf 1925227) (lf 3457383)))) (node (node (node (node (lf 548871) (lf 3506547) (lf 548871) (lf 548871)) (node (lf 11611185315) (lf 1026922976333332538) (lf 11611185315) (lf 11611185315)) (node (lf 113263053914246) (lf 5534689831825006821388) (lf 113263053914246) (lf 113263053914246)) (lf 15906676941)) (node (node (lf 1663115) (lf 112155823800331) (lf 1663115) (lf 1663115)) (node (lf 26941055082509) (lf 1053967664244621384) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 765693303332274196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8121032761)) (node (node (lf 1812127763) (lf 85767679016988) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 134699301715976) (lf 12550840499) (lf 12550840499)) (node (lf 122610245066907) (lf 1044925280483213348) (lf 122610245066907) (lf 122610245066907)) (lf 3211553)) (node (node (lf 8043618172539877081226) (lf 8043645206227906461748) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685058221) (lf 1103496269324222506) (lf 12685058221) (lf 12685058221)) (lf 61029942616135) (lf 3260747))) (node (node (node (lf 1335435) (lf 85769960259595) (lf 1335435) (lf 1335435)) (node (lf 10847144912192639614982) (lf 1035930176930496570) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12101532526851584983048) (lf 5682272791614206427148) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 16040943823)) (node (node (lf 112711552966797) (lf 9329049686) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739076749) (lf 1035940072535146572) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966989007) (lf 82467533094934) (lf 14966989007) (lf 14966989007)) (lf 925761)) (node (node (lf 10182836931262867980292) (lf 810742498443296812) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103915996995733) (lf 1103496267310956556) (lf 103915996995733) (lf 103915996995733)) (node (lf 1576312102422429726) (lf 891806189405798442) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3162411)) (node (node (lf 990895282651873428) (lf 98964100268084) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 35738356162593) (lf 134706147213368) (lf 35738356162593) (lf 35738356162593)) (lf 131407143526599) (lf 3424597))) (node (node (node (lf 9463472261) (lf 94567329103916) (lf 9463472261) (lf 9463472261)) (node (lf 15637815463) (lf 105558888316992) (lf 15637815463) (lf 15637815463)) (node (lf 129207314800843) (lf 882782497342226444) (lf 129207314800843) (lf 129207314800843)) (lf 974947)) (node (node (lf 1302673) (lf 126453166309478) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 119854284357718) (lf 7449468967) (lf 7449468967)) (node (lf 12396716465226540187664) (lf 891797393312579610) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3326217)) (node (node (lf 10671546515) (lf 918828889500385324) (lf 10671546515) (lf 10671546515)) (node (lf 100617260679318) (lf 1103496267982045206) (lf 100617260679318) (lf 100617260679318)) (node (lf 6913024067) (lf 1071965570347876408) (lf 6913024067) (lf 6913024067)) (lf 3473717)) (node (node (lf 14966579355) (lf 864791189785149494) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 1103512764549021776) (lf 13356277955) (lf 13356277955)) (lf 57731273498697) (lf 3277151))) (node (node (node (lf 1630343) (lf 105560632983559) (lf 1630343) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 1026926276210622528) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082885) (lf 909804095509348364) (lf 114912724082885) (lf 114912724082885)) (lf 1728691)) (node (node (lf 2214731785) (lf 819740899860201500) (lf 2214731785) (lf 2214731785)) (node (lf 11216124826914795126800) (lf 1053967664647323748) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1531270608053633044) (lf 891806189405683744) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227927)) (node (node (lf 50031738707987) (lf 7084369478396991160372) (lf 50031738707987) (lf 50031738707987)) (node (lf 1414164371814629402) (lf 1103490771363348516) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 57731139018789) (lf 3309887)) (node (node (lf 11476967587) (lf 1035927976699150390) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 936823494652723208) (lf 125907840311429) (lf 125907840311429)) (lf 1630363545428901930) (lf 3441003)))) (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (node (lf 11611185285) (lf 102262635036730) (lf 11611185285) (lf 11611185285)) (node (lf 1035941177349128326) (lf 6124985642184786214924) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1957999)) (node (node (lf 42333143932933) (lf 112158239719435) (lf 42333143932933) (lf 42333143932933)) (node (lf 1351106279510409228) (lf 126451354222664) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436465227) (lf 747678905762365460) (lf 5436465227) (lf 5436465227)) (lf 2007229)) (node (node (lf 10403094675) (lf 981870486714236956) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 1103496267042521096) (lf 12282388643) (lf 12282388643)) (node (lf 999920078253867162) (lf 792724797640802342) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326241)) (node (node (lf 15944730714125) (lf 864790092018352180) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244535) (lf 1103490772168654896) (lf 35738356244535) (lf 35738356244535)) (lf 56631493189671) (lf 3440973))) (node (node (node (lf 1597603) (lf 94562832187403) (lf 1597603) (lf 1597603)) (node (lf 12282290339) (lf 105558754000960) (lf 12282290339) (lf 12282290339)) (node (lf 50032947060803) (lf 6125012663782550487052) (lf 50032947060803) (lf 50032947060803)) (lf 1076488969238724782)) (node (node (lf 7527046286980976582794) (lf 119854821228551) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488486540) (lf 7516897364) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714443) (lf 747680005273993238) (lf 16040714443) (lf 16040714443)) (lf 3252619)) (node (node (lf 99516339626131) (lf 819749697698054188) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098977826827436180) (lf 134700106776596) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827023) (lf 8560181056392919564330) (lf 1827023) (lf 1827023)) (lf 3440941)) (node (node (lf 1302559) (lf 1026919678603984948) (lf 1302559) (lf 1302559)) (node (lf 4362543153) (lf 1103492972534120516) (lf 4362543153) (lf 4362543153)) (lf 135805726941351) (lf 3359063))) (node (node (node (lf 13221601413) (lf 98965375615028) (lf 13221601413) (lf 13221601413)) (node (lf 15637717129) (lf 105560633147456) (lf 15637717129) (lf 15637717129)) (node (lf 8634058124478226456714) (lf 7453232280287582666764) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 811059)) (node (node (lf 1433739) (lf 128652189565034) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 126451354222678) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 7305658335394219212826) (lf 1728595) (lf 1728595)) (lf 3260685)) (node (node (lf 10134659209) (lf 1026915279752052780) (lf 10134659209) (lf 10134659209)) (node (lf 135252212498582) (lf 1103509462390210586) (lf 135252212498582) (lf 135252212498582)) (node (lf 15772459235) (lf 8560181070686570725444) (lf 15772459235) (lf 15772459235)) (lf 3227961)) (node (node (lf 1297054836638056464) (lf 8633941017687197483062) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 13624729795) (lf 630578718380752904) (lf 13624729795) (lf 13624729795)) (lf 66528037642341) (lf 3391845))) (node (node (node (lf 9740205138888510980100) (lf 105561169854471) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204361732267) (lf 1053947873974894656) (lf 129204361732267) (lf 129204361732267)) (node (lf 112713566560397) (lf 7674755338759085572108) (lf 112713566560397) (lf 112713566560397)) (lf 2023543)) (node (node (lf 5436088337) (lf 837755297430192156) (lf 5436088337) (lf 5436088337)) (node (lf 12953460911) (lf 1053968764695822438) (lf 12953460911) (lf 12953460911)) (node (lf 65426780905495) (lf 127550328602656) (lf 65426780905495) (lf 65426780905495)) (lf 3162395)) (node (node (lf 102815008792731) (lf 8043600170231632674868) (lf 102815008792731) (lf 102815008792731)) (node (lf 103366643826858) (lf 1103478676869480486) (lf 103366643826858) (lf 103366643826858)) (lf 1603338648727093284) (lf 3211591)) (node (node (lf 12013854883) (lf 981884782378696758) (lf 12013854883) (lf 12013854883)) (node (lf 125357547602052) (lf 74770951897096) (lf 125357547602052) (lf 125357547602052)) (lf 131407411962059) (lf 3162479)))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (node (lf 15369281669) (lf 102262635135034) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874311) (lf 666609714825691148) (lf 57729796874311) (lf 57729796874311)) (lf 62129856897071)) (node (node (lf 81000833945388945089052676) (lf 7516880907) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460059301) (lf 8053981256) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302214727) (lf 1044916484390191124) (lf 5302214727) (lf 5302214727)) (lf 134156258083004)) (node (node (lf 12013723795) (lf 981870488727535644) (lf 12013723795) (lf 12013723795)) (node (lf 6863008549520194945170) (lf 1103463281961631756) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1810651) (lf 909818389160460326) (lf 1810651) (lf 1810651)) (lf 3260709)) (node (node (lf 1279038238836817932) (lf 98964100153396) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732417495893935570990) (lf 1103512762401538096) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 108203214755541699262988326) (lf 3178833))) (node (node (node (lf 1409359877) (lf 981879282806915083) (lf 1409359877) (lf 1409359877)) (node (lf 15503646887) (lf 105560633049152) (lf 15503646887) (lf 15503646887)) (node (lf 99740291233317385788735498) (lf 7231817308207136849932) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7584211025)) (node (node (lf 647185) (lf 1053967664244621323) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 1035953265466703956) (lf 3288719403) (lf 3288719403)) (node (lf 8781650092566125297862) (lf 1044917583901868054) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3482023)) (node (node (lf 99516339626117) (lf 864785691287486508) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638441930791) (lf 1103489670777962516) (lf 34638441930791) (lf 34638441930791)) (node (lf 14967087313) (lf 7305793455477668479024) (lf 14967087313) (lf 14967087313)) (lf 3178801)) (node (node (lf 6375612447) (lf 1053941276368257076) (lf 6375612447) (lf 6375612447)) (node (lf 1581244) (lf 1103512763743715396) (lf 1581244) (lf 1581244)) (lf 9076870068535266394278) (lf 3359067))) (node (node (node (lf 7231862348606289805445) (lf 100064887242806) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044931881714614408) (lf 105560633163840) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535388921925) (lf 7453250294686092181516) (lf 44535388921925) (lf 44535388921925)) (lf 2007267)) (node (node (lf 1695903) (lf 8486276978811053899804) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 8053981270) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 891797393312776218) (lf 6107586627) (lf 6107586627)) (lf 3244303)) (node (node (lf 10067542152) (lf 981879284820557868) (lf 10067542152) (lf 10067542152)) (node (lf 66524816023607) (lf 134703462531104) (lf 66524816023607) (lf 66524816023607)) (node (lf 15504007363) (lf 8781695121958818873412) (lf 15504007363) (lf 15504007363)) (lf 3391803)) (node (node (lf 1297071879269613584) (lf 1035927976699035702) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 15235375299) (lf 8781325793804024987656) (lf 15235375299) (lf 15235375299)) (lf 13282196222757368004680) (lf 3539301))) (node (node (node (lf 1187977) (lf 112155286896651) (lf 1187977) (lf 1187977)) (node (lf 8633859947400709554314) (lf 126450682986568) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724033677) (lf 6051225691885624573972) (lf 114912724033677) (lf 114912724033677)) (lf 7986798679)) (node (node (lf 14026940557) (lf 8412580074508629049372) (lf 14026940557) (lf 14026940557)) (node (lf 12953460881) (lf 1103463281693196296) (lf 12953460881) (lf 12953460881)) (node (lf 1794139) (lf 1044942872669356064) (lf 1794139) (lf 1794139)) (lf 3293467)) (node (node (lf 120409073885339) (lf 819754096281436212) (lf 120409073885339) (lf 120409073885339)) (node (lf 102816283967642) (lf 1103490771497566246) (lf 102816283967642) (lf 102816283967642)) (lf 128108474179749) (lf 3342663)) (node (node (lf 8338730055520019054755) (lf 1035927977907241014) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630151028807) (lf 1071931485487300616) (lf 56630151028807) (lf 56630151028807)) (lf 1071986469458690250) (lf 3309935))))) (node (node (node (node (node (lf 155653) (lf 3391859) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 864793390553235514) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 7674737322161552801800) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15906726117)) (node (node (lf 1155211) (lf 9329049672) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 119854284357704) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132676) (lf 7305604288900155785236) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577781943)) (node (node (lf 1204243) (lf 85769960620060) (lf 1204243) (lf 1204243)) (node (lf 3557187619) (lf 1103475376321282056) (lf 3557187619) (lf 3557187619)) (node (lf 1558297154224209946) (lf 90164114685988) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3490077)) (node (node (lf 8043492070650799079562) (lf 7527136372163099492404) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559221) (lf 134701583368234) (lf 12953559221) (lf 12953559221)) (lf 9003074083391570215076) (lf 3162443))) (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 1026922977138868282) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259970569) (lf 8191020978444014092300) (lf 57729259970569) (lf 57729259970569)) (lf 13503521126143398363182)) (node (node (lf 112711552868493) (lf 125353654517846) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915728511117) (lf 981896877006602316) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449862223) (lf 693636808134836246) (lf 7449862223) (lf 7449862223)) (lf 1949918)) (node (node (lf 1220629) (lf 1035913684256079900) (lf 1220629) (lf 1220629)) (node (lf 1387139475112869908) (lf 134699570102284) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14832738461) (lf 1044926379994890278) (lf 14832738461) (lf 14832738461)) (lf 3260711)) (node (node (lf 103914386137229) (lf 98964100251700) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 134704133701688) (lf 1581121) (lf 1581121)) (lf 131407277777063) (lf 3342673))) (node (node (node (lf 4630618117) (lf 94567329038380) (lf 4630618117) (lf 4630618117)) (node (lf 11208532105) (lf 8486421113790339317824) (lf 11208532105) (lf 11208532105)) (node (lf 129206375243971) (lf 747674506507845644) (lf 129206375243971) (lf 129206375243971)) (lf 62129454063665)) (node (node (lf 81605370723245044590002182) (lf 126451354222603) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 128650377510996) (lf 4228243499) (lf 4228243499)) (node (lf 12396576851988690042896) (lf 84666153697306) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3227913)) (node (node (lf 10256777031044682629126) (lf 864785694508711980) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 65425170161703) (lf 134700241190934) (lf 65425170161703) (lf 65425170161703)) (node (lf 6913040483) (lf 909835981346619448) (lf 6913040483) (lf 6913040483)) (lf 3375413)) (node (node (lf 6375596055) (lf 864791188845625398) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 1103496271471706186) (lf 4765294659) (lf 4765294659)) (lf 1908841) (lf 3539291))) (node (node (node (lf 1122439) (lf 102263910498362) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 981890279399964736) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495239061920104460) (lf 882782497342423052) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2023603)) (node (node (lf 2214731789) (lf 810733702350274588) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446957) (lf 119854821408858) (lf 62126769446957) (lf 62126769446957)) (node (lf 46734814781461) (lf 8781541976481743814682) (lf 46734814781461) (lf 46734814781461)) (lf 3227925)) (node (node (lf 50029725442067) (lf 1035922480349102124) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576050203) (lf 134701180715044) (lf 34638576050203) (lf 34638576050203)) (lf 1876069) (lf 3162431)) (node (node (lf 3422871587) (lf 1035927976699134006) (lf 3422871587) (lf 3422871587)) (node (lf 55531042054213) (lf 74770549047304) (lf 55531042054213) (lf 55531042054213)) (lf 61030076604459) (lf 3228009)))) (node (node (node (node (lf 155659) (lf 3539315) (lf 155659) (lf 155659)) (node (lf 12148056227) (lf 1035930175722291258) (lf 12148056227) (lf 12148056227)) (node (lf 1035941177349128326) (lf 5682263784414951669772) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 15906676909)) (node (node (lf 1155085) (lf 1026932871938015243) (lf 1155085) (lf 1155085)) (node (lf 1351106279510458404) (lf 125351842578504) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8707854107422429315212) (lf 81367618813972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1693419988264484920)) (node (node (lf 3422740499) (lf 981870486714220572) (lf 3422740499) (lf 3422740499)) (node (lf 12148170915) (lf 1103489669972656136) (lf 12148170915) (lf 12148170915)) (node (lf 122610245001371) (lf 8560172045895129923620) (lf 122610245001371) (lf 122610245001371)) (lf 3244321)) (node (node (lf 1286173) (lf 8412580087702768582708) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 1103509463463952426) (lf 12685058205) (lf 12685058205)) (lf 61029942616103) (lf 3342667))) (node (node (node (lf 1597579) (lf 85771236081692) (lf 1597579) (lf 1597579)) (node (lf 10847144912193109417990) (lf 1053944575440011322) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12101532530700077006856) (lf 675616913677795340) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 16040943791)) (node (node (lf 6346382602072256233604) (lf 1026940568519524363) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6936768500368374268044) (lf 1053954470507790412) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730831) (lf 6125057705276382412822) (lf 16040730831) (lf 16040730831)) (lf 3187075)) (node (node (lf 10182981046450943836164) (lf 810742498980167724) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 99517816152213) (lf 1103503963892465676) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967070927) (lf 1044928579018096682) (lf 14967070927) (lf 14967070927)) (lf 3195179)) (node (node (lf 990895282651873420) (lf 981883682330198068) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592305) (lf 134703328297022) (lf 4362592305) (lf 4362592305)) (lf 131407143526567) (lf 3473749))) (node (node (node (lf 13221568645) (lf 98963563118603) (lf 13221568645) (lf 13221568645)) (node (lf 15637733513) (lf 981890277923520576) (lf 15637733513) (lf 15637733513)) (node (lf 129207314768067) (lf 891789696731185164) (lf 129207314768067) (lf 129207314768067)) (lf 974931)) (node (node (lf 1433745) (lf 128650377510923) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 119854821228630) (lf 7449600047) (lf 7449600047)) (node (lf 14027448525) (lf 738675005042491418) (lf 14027448525) (lf 14027448525)) (lf 3178765)) (node (node (lf 12282159251) (lf 918828890037256236) (lf 12282159251) (lf 12282159251)) (node (lf 135252212596902) (lf 1103509462121775126) (lf 135252212596902) (lf 135252212596902)) (node (lf 6913024035) (lf 1071967769371164728) (lf 6913024035) (lf 6913024035)) (lf 3506485)) (node (node (lf 14966579351) (lf 8043645207327418089526) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 1103509466953613406) (lf 13624713411) (lf 13624713411)) (lf 66528037642343) (lf 3318163))) (node (node (node (lf 1122313) (lf 105562176880704) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 1035933474928508992) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323595) (lf 8560172032700990390284) (lf 130306155323595) (lf 130306155323595)) (lf 1108019663920054450)) (node (node (lf 3288473609) (lf 8486322014807327686684) (lf 3288473609) (lf 3288473609)) (node (lf 11216124835161333678096) (lf 1053967665184194660) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 186922681532436) (lf 891809487940616224) (lf 186922681532436) (lf 186922681532436)) (lf 3277079)) (node (node (lf 85231410240267290920763402) (lf 7527091336166825705524) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414162721943142426) (lf 1103496268921569316) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1603338648727339076) (lf 3350935)) (node (node (lf 12013838499) (lf 100063075024950) (lf 12013838499) (lf 12013838499)) (node (lf 125358017388738) (lf 1071931485487104008) (lf 125358017388738) (lf 125358017388738)) (lf 1630361895557480490) (lf 3457387)))) (node (node (node (node (lf 548883) (lf 3424633) (lf 548883) (lf 548883)) (node (lf 15369347237) (lf 918836586081779770) (lf 15369347237) (lf 15369347237)) (node (lf 44535120453701) (lf 6272559594774731063308) (lf 44535120453701) (lf 44535120453701)) (lf 62129856929895)) (node (node (lf 42334217674757) (lf 112159515148364) (lf 42334217674757) (lf 42334217674757)) (node (lf 97318390292645) (lf 126451891093576) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 7305658332095684329492) (lf 5436465223) (lf 5436465223)) (lf 1941725)) (node (node (lf 12013707411) (lf 85769423863836) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 1103503963624030216) (lf 12282388627) (lf 12282388627)) (node (lf 999920078253801626) (lf 91263626313766) (lf 999920078253801626) (lf 999920078253801626)) (lf 3178789)) (node (node (lf 18143888187405) (lf 864790092555223092) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244511) (lf 1103496269726875696) (lf 35738356244511) (lf 35738356244511)) (lf 61029808136231) (lf 3457357))) (node (node (node (lf 7158066364012550996100) (lf 94563637493771) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503515811) (lf 105558888218688) (lf 15503515811) (lf 15503515811)) (node (lf 58829979623499) (lf 6272586616372495335436) (lf 58829979623499) (lf 58829979623499)) (lf 7584211049)) (node (node (lf 7527046286980775231620) (lf 119854821228555) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709974640019669132) (lf 8053768276) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972615) (lf 8560036930209727168534) (lf 14966972615) (lf 14966972615)) (lf 3260675)) (node (node (lf 10537312389) (lf 819749698234925100) (lf 10537312389) (lf 10537312389)) (node (lf 9002857884217955877012) (lf 1103475377126588436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826975) (lf 8560199070791429079082) (lf 1826975) (lf 1826975)) (lf 3457325)) (node (node (lf 2214846491) (lf 1026919679140855860) (lf 2214846491) (lf 2214846491)) (node (lf 4362543137) (lf 1103496271069052996) (lf 4362543137) (lf 4362543137)) (lf 131407143297191) (lf 3408215))) (node (node (node (lf 11074183301) (lf 100063074762763) (lf 11074183301) (lf 11074183301)) (node (lf 15637815433) (lf 105561170018368) (lf 15637815433) (lf 15637815433)) (node (lf 8634058123378647646346) (lf 765688906225369100) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 679987)) (node (node (lf 1695883) (lf 9060679792) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 126451891093590) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 765696602806763546) (lf 5839167571) (lf 5839167571)) (lf 3326221)) (node (node (lf 1237141) (lf 94565516886060) (lf 1237141) (lf 1237141)) (node (lf 1107986125593821334) (lf 134701180551200) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15369789635) (lf 7674755369545411149892) (lf 15369789635) (lf 15369789635)) (lf 3277113)) (node (node (lf 1297071879269629980) (lf 864791191529979958) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 14161600707) (lf 8781280757807751200776) (lf 14161600707) (lf 14161600707)) (lf 62129454227529) (lf 3424613))) (node (node (node (lf 1188989884648439812) (lf 105562176946240) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 129205167038635) (lf 105561170247744) (lf 129205167038635) (lf 129205167038635)) (node (lf 121509793849485) (lf 8560199054298754662412) (lf 121509793849485) (lf 121509793849485)) (lf 8121147495)) (node (node (lf 5436219409) (lf 837755300114546716) (lf 5436219409) (lf 5436219409)) (node (lf 12953460909) (lf 126451891175526) (lf 12953460909) (lf 12953460909)) (node (lf 12618104422856248672326) (lf 108856349278240) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3195163)) (node (node (lf 120407194837147) (lf 8412535051706494795828) (lf 120407194837147) (lf 120407194837147)) (node (lf 103366643826842) (lf 134701314932774) (lf 103366643826842) (lf 103366643826842)) (lf 128108474425541) (lf 3227975)) (node (node (lf 15235080355) (lf 1026920778115612726) (lf 15235080355) (lf 15235080355)) (node (lf 1026932878448541828) (lf 891787497708126216) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 131407411962027) (lf 3244399)))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 125906229502117) (lf 102262098280506) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453641) (lf 7231790286609372577804) (lf 44535120453641) (lf 44535120453641)) (lf 61030076833871)) (node (node (lf 81000834017446539126980612) (lf 9329049684) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 112157702914124) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 891794094777942036) (lf 6375989323) (lf 6375989323)) (lf 16577847519)) (node (node (lf 14161207443) (lf 8486529180390187106332) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 134699569905676) (lf 1482805) (lf 1482805)) (node (lf 14832853197) (lf 936839987327336486) (lf 14832853197) (lf 14832853197)) (lf 3309861)) (node (node (lf 1279039888305586188) (lf 918833285667848244) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11732417495893935570974) (lf 16442179640) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 108203214782563847118569510) (lf 3211601))) (node (node (node (lf 2483101701) (lf 1026915279751708683) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 105561169920064) (lf 127005875298467) (lf 127005875298467)) (node (lf 113813212455107) (lf 7305604284502109274124) (lf 113813212455107) (lf 113813212455107)) (lf 7584210993)) (node (node (lf 253963) (lf 125351842578443) (lf 253963) (lf 253963)) (node (lf 3288719399) (lf 125351842578516) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 8560181045397803286550) (lf 1712209) (lf 1712209)) (lf 3514795)) (node (node (lf 810733704834072708) (lf 864785692092792876) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 34638441930775) (lf 1103490770289606676) (lf 34638441930775) (lf 34638441930775)) (node (lf 1827025) (lf 7453367408067613327408) (lf 1827025) (lf 1827025)) (lf 3211569)) (node (node (lf 2080595991) (lf 1053941276905127988) (lf 2080595991) (lf 2080595991)) (node (lf 12953551024) (lf 1103496271203270726) (lf 12953551024) (lf 12953551024)) (lf 8781695141208057757862) (lf 3391835))) (node (node (node (lf 73735) (lf 1053944576715079738) (lf 73735) (lf 73735)) (node (lf 127554490237064) (lf 105561170034752) (lf 127554490237064) (lf 127554490237064)) (node (lf 44535388921869) (lf 7674611223571009454092) (lf 44535388921869) (lf 44535388921869)) (lf 2007251)) (node (node (lf 1695919) (lf 774704905331245084) (lf 1695919) (lf 1695919)) (node (lf 35737416622125) (lf 1026940569324912730) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107586579) (lf 936833390257569818) (lf 6107586579) (lf 6107586579)) (lf 3260687)) (node (node (lf 1269787) (lf 8486529189186280128556) (lf 1269787) (lf 1269787)) (node (lf 66524816023605) (lf 134704133701664) (lf 66524816023605) (lf 66524816023605)) (node (lf 15504007331) (lf 8560226107782356140102) (lf 15504007331) (lf 15504007331)) (lf 3440955)) (node (node (lf 1335331) (lf 100063074910262) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 693629111553441800) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 13282196226605860044872) (lf 3359079))) (node (node (node (lf 106507) (lf 125351037042699) (lf 106507) (lf 106507)) (node (lf 8633913991695816810634) (lf 7516880968) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 121510062301325) (lf 6125012668180596998164) (lf 121510062301325) (lf 121510062301325)) (lf 7986798647)) (node (node (lf 11879456905) (lf 864776897878818844) (lf 11879456905) (lf 11879456905)) (node (lf 864788446912544912) (lf 1103464381204840456) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909840411) (lf 936857579513495584) (lf 52232909840411) (lf 52232909840411)) (lf 3326235)) (node (node (lf 102815008776339) (lf 7084387492795500675124) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953559227) (lf 1103496269055787046) (lf 12953559227) (lf 12953559227)) (lf 130307497435301) (lf 3375433)) (node (node (lf 1351717) (lf 1053942375879884854) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 1071931485487349768) (lf 56630687899719) (lf 56630687899719)) (lf 1071986469458690218) (lf 3408241))))) (node (node (node (node (node (lf 286725) (lf 3424627) (lf 286725) (lf 286725)) (node (lf 55528894275589) (lf 864793391090106426) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217821735768159698950) (lf 8560181037701221892104) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15906726093)) (node (node (lf 1269899) (lf 8053653515) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 119854821228616) (lf 26941055131661) (lf 26941055131661)) (node (lf 8117504253868195217548) (lf 738671705165398036) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8121147497)) (node (node (lf 1543675923) (lf 918820093407363100) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 1103478674856214536) (lf 3959873587) (lf 3959873587)) (node (lf 1558295504352788506) (lf 882795691481956388) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3522845)) (node (node (lf 8043618172539944263818) (lf 864790090139303988) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953559213) (lf 1103489672254357546) (lf 12953559213) (lf 12953559213)) (lf 9003074085041038983332) (lf 3195211))) (node (node (node (lf 1597575) (lf 85769423388683) (lf 1597575) (lf 1597575)) (node (lf 10846928735012479320070) (lf 1026922977675739194) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874249) (lf 8559955859918876213260) (lf 57729796874249) (lf 57729796874249)) (lf 13503516619794991923246)) (node (node (lf 95118293049477) (lf 128649974693899) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 1026932873280389196) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448523) (lf 6272586621870053474326) (lf 14027448523) (lf 14027448523)) (lf 991345)) (node (node (lf 29139004465157) (lf 1053928082765594652) (lf 29139004465157) (lf 29139004465157)) (node (lf 1387137825643986964) (lf 1103489670241091596) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1826911) (lf 7305793449980110340134) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 846763051944411276) (lf 1035926877187522612) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35738356228145) (lf 134705073340472) (lf 35738356228145) (lf 35738356228145)) (lf 135805324288199) (lf 3375445))) (node (node (node (lf 4630683653) (lf 94566053412871) (lf 4630683653) (lf 4630683653)) (node (lf 15637733541) (lf 918839884616663104) (lf 15637733541) (lf 15637733541)) (node (lf 129207314784459) (lf 765688905285763084) (lf 129207314784459) (lf 129207314784459)) (lf 7583965233)) (node (node (lf 1187979) (lf 126453166243942) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 128650914381908) (lf 7449468971) (lf 7449468971)) (node (lf 101553901283135817486237712) (lf 84666556350490) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3260681)) (node (node (lf 10256777044239291965446) (lf 94565516771372) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 100617327796375) (lf 134700241240086) (lf 100617327796375) (lf 100617327796375)) (node (lf 7181475939) (lf 936857579513495608) (lf 7181475939) (lf 7181475939)) (lf 3391797)) (node (node (lf 6375858207) (lf 7527136373262611120182) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 1103509465611436106) (lf 5033730115) (lf 5033730115)) (lf 62129454243941) (lf 3162463))) (node (node (node (lf 1237127) (lf 105557948629003) (lf 1237127) (lf 1237127)) (node (lf 58827831894059) (lf 981890279936835648) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495237412451287052) (lf 1044912086343680012) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1859795)) (node (node (lf 3288473613) (lf 810733702887145500) (lf 3288473613) (lf 3288473613)) (node (lf 62125695672337) (lf 1035953266137808996) (lf 62125695672337) (lf 62125695672337)) (node (lf 186922681647172) (lf 91263223513120) (lf 186922681647172) (lf 186922681647172)) (lf 3162391)) (node (node (lf 50031738724379) (lf 1053936878858616876) (lf 50031738724379) (lf 50031738724379)) (node (lf 32439015923739) (lf 134701180764196) (lf 32439015923739) (lf 32439015923739)) (lf 57731139264581) (lf 3244351)) (node (node (lf 6644097059) (lf 100063075008566) (lf 6644097059) (lf 6644097059)) (node (lf 55531042086981) (lf 882780298318970888) (lf 55531042086981) (lf 55531042086981)) (lf 1630363545429098570) (lf 3359083)))) (node (node (node (node (lf 286731) (lf 3252619) (lf 286731) (lf 286731)) (node (lf 15369281699) (lf 1053944574500208698) (lf 15369281699) (lf 15369281699)) (node (lf 126457193447558) (lf 666609712812425228) (lf 126457193447558) (lf 126457193447558)) (lf 15906480301)) (node (node (lf 42333143965709) (lf 112157702848523) (lf 42333143965709) (lf 42333143965709)) (node (lf 1351106279510458380) (lf 125352379449416) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8707854109071898083468) (lf 882786895388737556) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007277)) (node (node (lf 5570224147) (lf 85769423847452) (lf 5570224147) (lf 5570224147)) (node (lf 12148170899) (lf 1103490769484300296) (lf 12148170899) (lf 12148170899)) (node (lf 120410684874907) (lf 8560181053094384680996) (lf 120410684874907) (lf 120410684874907)) (lf 3277089)) (node (node (lf 18143888236565) (lf 8486367063997741006900) (lf 18143888236565) (lf 18143888236565)) (node (lf 12684992669) (lf 134701986021424) (lf 12684992669) (lf 12684992669)) (lf 57731273252903) (lf 3375437))) (node (node (node (lf 1335443) (lf 837764098019508268) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 102262635364410) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 7453160222693544607756) (lf 1663051) (lf 1663051)) (lf 16040911055)) (node (node (lf 7526974222789667537028) (lf 119854284357643) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488486564) (lf 1053954471044661324) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198023) (lf 738672806019235862) (lf 13893198023) (lf 13893198023)) (lf 3195139)) (node (node (lf 10537312403) (lf 7084369473998944649260) (lf 10537312403) (lf 10537312403)) (node (lf 1098981675319574692) (lf 1103509461450686476) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1827035) (lf 1071950177184972842) (lf 1827035) (lf 1827035)) (lf 3309867)) (node (node (lf 8117414155484147122316) (lf 981883682867068980) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592289) (lf 134703462531134) (lf 4362592289) (lf 4362592289)) (lf 127008828350631) (lf 3490133))) (node (node (node (lf 10000375941) (lf 98965375549492) (lf 10000375941) (lf 10000375941)) (node (lf 11879620745) (lf 1026926274868314176) (lf 11879620745) (lf 11879620745)) (node (lf 8043708269824413548682) (lf 738667308863750156) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 974899)) (node (node (lf 1695889) (lf 128652189499498) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 125351842578518) (lf 11879702699) (lf 11879702699)) (node (lf 14027432081) (lf 6272640667264605274138) (lf 14027432081) (lf 14027432081)) (lf 3195149)) (node (node (lf 12282224791) (lf 94565516869676) (lf 12282224791) (lf 12282224791)) (node (lf 135252212596886) (lf 134700509626394) (lf 135252212596886) (lf 135252212596886)) (node (lf 7181459491) (lf 1044949469739221048) (lf 7181459491) (lf 7181459491)) (lf 3522869)) (node (node (lf 122056462254230) (lf 8412580088802280210486) (lf 122056462254230) (lf 122056462254230)) (node (lf 14161584323) (lf 1103512766159634536) (lf 14161584323) (lf 14161584323)) (lf 62129454243913) (lf 3514795))) (node (node (node (lf 1188959098322862084) (lf 105560632983563) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90068884532267569981440010) (lf 1035933475465379904) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082829) (lf 8560181039900245147660) (lf 114912724082829) (lf 114912724082829)) (lf 2007269)) (node (node (lf 5435957257) (lf 819740901605031964) (lf 5435957257) (lf 5435957257)) (node (lf 11879702701) (lf 125352379547748) (lf 11879702701) (lf 11879702701)) (node (lf 47834326425623) (lf 108856349229088) (lf 47834326425623) (lf 47834326425623)) (lf 3293463)) (node (node (lf 85232590831888008332066826) (lf 819754093865517108) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103916399583387) (lf 1103503965503078436) (lf 103916399583387) (lf 103916399583387)) (lf 1603338648727339044) (lf 3547567)) (node (node (lf 15235063971) (lf 100063611895862) (lf 15235063971) (lf 15235063971)) (node (lf 112163408068740) (lf 747672308692598792) (lf 112163408068740) (lf 112163408068740)) (lf 131407546245323) (lf 3506539)))) (node (node (node (node (lf 548899) (lf 3449251) (lf 548899) (lf 548899)) (node (lf 12148056197) (lf 918836586618650682) (lf 12148056197) (lf 12148056197)) (node (lf 57729259987013) (lf 6493920523659648335884) (lf 57729259987013) (lf 57729259987013)) (lf 62129856929871)) (node (node (lf 42334217805837) (lf 125351037141003) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511147) (lf 128650377510984) (lf 103915728511147) (lf 103915728511147)) (node (lf 6376005711) (lf 765693304271880212) (lf 6376005711) (lf 6376005711)) (lf 1941693)) (node (node (lf 14161191059) (lf 85769960734748) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 1103509461182251016) (lf 12550824099) (lf 12550824099)) (node (lf 990912328639266970) (lf 882796790993584166) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195173)) (node (node (lf 1279039888305635348) (lf 1035926877187407924) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 34638576148527) (lf 1103503966308384816) (lf 34638576148527) (lf 34638576148527)) (lf 108203214782563847118798918) (lf 3490125))) (node (node (node (lf 1089541) (lf 94567328809004) (lf 1089541) (lf 1089541)) (node (lf 12282355879) (lf 1026926274868215872) (lf 12282355879) (lf 12282355879)) (node (lf 99739700883462732043010058) (lf 693631312187310092) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129856913489)) (node (node (lf 253969) (lf 119856096542810) (lf 253969) (lf 253969)) (node (lf 8707709976289488437388) (lf 119854284357716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714439) (lf 891795194289520662) (lf 16040714439) (lf 16040714439)) (lf 3318163)) (node (node (lf 12147990677) (lf 837764096207568940) (lf 12147990677) (lf 12147990677)) (node (lf 1098981675319459988) (lf 1103478675661520916) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14967070879) (lf 891809487940681776) (lf 14967070879) (lf 14967070879)) (lf 3506477)) (node (node (lf 2214846487) (lf 1035926877858742324) (lf 2214846487) (lf 2214846487)) (node (lf 4362477601) (lf 1103503967650562116) (lf 4362477601) (lf 4362477601)) (lf 135805189808295) (lf 3424599))) (node (node (node (lf 13221666949) (lf 100064887177270) (lf 13221666949) (lf 13221666949)) (node (lf 96768164659336) (lf 981890277923536960) (lf 96768164659336) (lf 96768164659336)) (node (lf 8634058124478159274122) (lf 7231889365801174908940) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1666396739890462770)) (node (node (lf 1695879) (lf 8053981195) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 128650377510998) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 765696603209416730) (lf 6107603027) (lf 6107603027)) (lf 3162383)) (node (node (lf 1237129) (lf 94566053756972) (lf 1237129) (lf 1237129)) (node (lf 35737953558581) (lf 16442130464) (lf 35737953558581) (lf 35737953558581)) (node (lf 15369789603) (lf 8781560013969997512772) (lf 15369789603) (lf 15369789603)) (lf 3309881)) (node (node (lf 10625612834976808796176) (lf 864791192066850870) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235342531) (lf 675614713043927048) (lf 15235342531) (lf 15235342531)) (lf 66527500738633) (lf 3457381))) (node (node (node (lf 1188989885118226438) (lf 105561169854475) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 129205167022243) (lf 112157702848584) (lf 129205167022243) (lf 129205167022243)) (node (lf 130305886871693) (lf 8781559983183671934988) (lf 130305886871693) (lf 130305886871693)) (lf 8121147479)) (node (node (lf 9731940489) (lf 837755300651417628) (lf 9731940489) (lf 9731940489)) (node (lf 11879686289) (lf 128650914431082) (lf 11879686289) (lf 11879686289)) (node (lf 12618104422856248672278) (lf 891820483057057824) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3244315)) (node (node (lf 102814874558611) (lf 8486322028001467220020) (lf 102814874558611) (lf 102814874558611)) (node (lf 103366643761306) (lf 134701314981926) (lf 103366643761306) (lf 103366643761306)) (lf 130307766132933) (lf 3260743)) (node (node (lf 12013887651) (lf 1026920778652483638) (lf 12013887651) (lf 12013887651)) (node (lf 125358017388676) (lf 936823494652919816) (lf 125358017388676) (lf 125358017388676)) (lf 131407411765419) (lf 3260783)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 102262635151418) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259986953) (lf 7305577262904345001996) (lf 57729259986953) (lf 57729259986953)) (lf 61030076833839)) (node (node (lf 81000834017453136398098442) (lf 8053751819) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 103915460059277) (lf 112158239785036) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731147) (lf 8560172037099036901396) (lf 7449731147) (lf 7449731147)) (lf 16510730462)) (node (node (lf 12013756563) (lf 1026906484464451612) (lf 12013756563) (lf 12013756563)) (node (lf 29140480991253) (lf 1103473177566429196) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832853149) (lf 999890383050047526) (lf 14832853149) (lf 14832853149)) (lf 3162407)) (node (node (lf 86322065875085) (lf 918833287546896436) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732417495893935505438) (lf 134703328297016) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 128108608643271) (lf 3244369))) (node (node (node (lf 4630585349) (lf 1026915282369413164) (lf 4630585349) (lf 4630585349)) (node (lf 127005875364007) (lf 918839882737614912) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416455883) (lf 7453178237092054122508) (lf 120410416455883) (lf 120410416455883)) (lf 62129856716849)) (node (node (lf 385035) (lf 125353654616164) (lf 385035) (lf 385035)) (node (lf 4228259887) (lf 125352379449428) (lf 4228259887) (lf 4228259887)) (node (lf 62127843434569) (lf 738675003700281370) (lf 62127843434569) (lf 62127843434569)) (lf 3383707)) (node (node (lf 1237015) (lf 8486367059599694495788) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 1103496267847827476) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810641) (lf 108856349278264) (lf 1810641) (lf 1810641)) (lf 3244337)) (node (node (lf 4228112411) (lf 98964100481076) (lf 4228112411) (lf 4228112411)) (node (lf 1581232) (lf 1103503967784779846) (lf 1581232) (lf 1581232)) (lf 9076843046387410583718) (lf 3440987))) (node (node (node (lf 188423) (lf 102262098051083) (lf 188423) (lf 188423)) (node (lf 127555161342088) (lf 8412697187890150195264) (lf 127555161342088) (lf 127555161342088)) (node (lf 42336231399437) (lf 7453277316283856453644) (lf 42336231399437) (lf 42336231399437)) (lf 2007219)) (node (node (lf 7600842271574581133446) (lf 774704905868115996) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62125695688749) (lf 1026940569861783642) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569923) (lf 1044919782925074458) (lf 14698569923) (lf 14698569923)) (lf 3293455)) (node (node (lf 32437673631771) (lf 1026915280557473836) (lf 32437673631771) (lf 32437673631771)) (node (lf 1405158271937331252) (lf 134705744511008) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 15772442819) (lf 3473723)) (node (node (lf 2617548835) (lf 100063611781174) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 693629113164054536) (lf 1613893) (lf 1613893)) (lf 15638257893) (lf 3408231))) (node (node (node (lf 221195) (lf 125353654517832) (lf 221195) (lf 221195)) (node (lf 8633913990596238000266) (lf 8053751880) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306155323533) (lf 6272586620770541846548) (lf 130306155323533) (lf 130306155323533)) (lf 7986667575)) (node (node (lf 14026940553) (lf 864776898415689756) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 134699301470216) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 1044943972181000224) (lf 50033349713947) (lf 50033349713947)) (lf 3375389)) (node (node (lf 120409073901723) (lf 837768494254080052) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107381) (lf 1103503965637296166) (lf 12685107381) (lf 12685107381)) (lf 9003074085041039229124) (lf 3408201)) (node (node (lf 29140078338083) (lf 1053942376416755766) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630687883331) (lf 7305793433487435923464) (lf 56630687883331) (lf 56630687883331)) (lf 1071986469458493610) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p33330 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3954037416d80fe04240c7816c9d4f157c01a4e1581da063c72a8e148ecb207c3b283a09d4b181c34d4ea38e961cd640087349cc703b470a41a98c161a6a0d3c1a90d32069a39ec2bf01e20eac174472d8e7a1cb2728ce5103a1392e3078484828706fc03083430285104e03584128ed71f343b54727859201840df8e4b1cc51bee37d87269c070cfc7014ea187461c8e391880f0ecd1e363b6878c8de7207c3794e9f895a122a74ec6ab03b13a6e25c8e7e9c87390c1374d7b811235ea6f7c9f114ca0d6c57240c5818a18fc6f7422980c208a236ec6dd01893a6608084a901bd3a5e08084ab01bd3a5617980de9c97392c3b34e9380ba386a748c3ab03a13a3e0408e3a9d1b1dc436046b980ba020c35c8e749b5701746d54e8b80ba01ba744c5971d0f20143ef4e858d82397a736c3c91cd9388e71180c49beb0b0c6fa4e8382021b5a740c7730f0f20843c346d781120b3c06f44538116114a039c05d018a1b5c40f86c100e6001c6fb4e25818a38940a244578116115a73fc06905a2037a73ec423098939c602e8e709cf70d0c7014e79807202726d5c2ed1b5637d273ac49300ba0f2473a4e7780ba39d620e84029ce71e6c2634e71801201c2370c6e1018939be02e81449cdb179421d4e6b8d8a1e7a359c05d0d6539a614282e89ccf1b5c0624def9bde0bb26fbcdf70451201641188050cad39960768e029cbb017472e4e6386ca0e6270cc6c50e7d01de70c80769cc303ac72fc05d00ed397601e806e9cb703ac15e8e029c8f01747234e5987560bb2701c05d1c5a1f3439382270026001c7014e2d80ba1b243778e2c9c47388c11647698ff21da2702c0c51c0a0762706c019018a3834357472f8f9a1cba3bdc76d0ef51bee3e686fa9caf378472448e391c6031236cc6d90189383e1b280c51c1e05b26c5c0c50996362c36b4e559c7a0742729c6c50da1050e085814284d70204135475b90461d6a728c6eb0e19393e3d2876d0da938de04280f9054638da35bc6b70f491ffe06287ff00e11af635e87ae8f7b208c3de4815902e205236fc6df01891ea641187a89c9b0c0c1924da986060daa395c72b1b520ba2725c80f0e4637d2724c3030645391e212803f00e5391625680de8eeb03dc3ba4e43818a38343964e41903e1caa71fc80f0e4538f638686c5901e1b1270ac0611c2938ee02f80c51c4a05223acc8250eb138e6396873d05d51b3e41086ce9be337c41754dfd8cae37f43e84e3780a202b2718c8210e59388e71187229c3f0184718491d836a0644062809b11c71b5c40f86cc91b7039c14582ea8eeb021402580ac8e3f236c471820512391ae63bd86b7818a1ae437046ad8e3e1c9c35686b70d821de470f46db8db60312359c0c50dae1b6c35686b30d821dd470fce1f00e538d640787749c671c9c3e687789c63078c1144e2f879213c42034e2d80de00140a14e2b81320ba4714c6cf0e7b208439e4e278116129c06f4e219c420312375c80f0dd538963758e23901e1b6a710c6dd1b46050a3a1c6b70e85387e00484028ea31d44373c81f0dcd387602f803d01d6386e0378e19818a1ffe3ff86c08df31fe437c4dff9bfe1c7a70bc1bd0285385601d806e9c270ec41744e11903e1c7a37ac8210de91dc640f87709c1f1bd4706c8210db1382e38481d29c1301841d8822703a21c7c40f87089c0f07440628e058ffe1c220c3c087030d1bb637687f90e49380e0a1806f1c031b9c6ffc81f0d811b8e38588210dc537f641288029b3b022c6ce4dfb80be050a6fcc6b70e4d1fa641187e89bef1c9c06286b70dbd37d60f182269be70ba46f8c0c51bdf1cec3ffc81f0dad1aee35d87fe9bdb149c2a04deb843236b20c5c0870315376e6ed875883e707cc0fa866c90370e246dd46bd8d7a206a6f4c0a3091d379e051852507be123a6f2c167032d378e1928de190261d1e41187469bbb19c46ee4ddf8cf60ff427a4ddd86120cc26edc8250e89376626b84e8900f201c32b4dd78e021eae40b87aa8f771eec41286fe8d7f1afc3dd85009bab1f0c3e787609ba71e9c6e8c8250f75373e0b3836c9b9b148c0d64dcb8a06195c3df8817100d372627a87a70f6720943d94dc786ea0ddc18b827a9b8b0c946e1c74d0d7a1ebc2744dc18e021d2640b87489b7f13642814563805e00c42b14dbb8a4a36ea6dec1f905ae09ea6ddc0a3035936e61c4869a9b6f0b5413d4db58c0e147422384849b6713542734db1803e00c41f7429b83d60a6c13c4d8787a6361a6d7c08b095e0f4c22b4dad8ce20e141974dab8e3e36a640f873a9b4f207c3b24da5870e1a6a205c06b08151dde3bb8da38ff21bb22cfc59f0b4e19b26d0c37f06160cba06bc0d501ae00d20f7c1ed03de19b26cfc06b095e102a6cec4b108ad366e4b48381145d366608b84e29b2f14842454d95892613223e3c81f0f8d364e290848e9b2325141c08a069b1f13146c6c7711b17207c3cd4d898d0217826c3c08b095e113a29dc53b0d35360e04583cd1b053616254840d80d60f2c2064d8388d6129c2274d818952102a6bfc525071e1a6a6bec5250d3535ee16b827c9af307c413c4d77886a17aa6bac8130fa7208c3e94d738cba35c63078d6f8a421a6a6b6c4350a0d35ae2da8d629ad3045c09081aa9acf04840c24d65860e0e4c1b44d6383e20b541204d6189b214026afc3fd0851) (ReplayFast.packedGroup 6 0x1c8e39183a09f2f0be41c3860f014a0aca396c2bb05d21cb41354f958b0a182c30680b49f270aec0f0828504d93e46251858b08053e3e31f82ec9f1b072408c81509f1712d42084f77895e3dda153c2a701f202c27c4c31106e53e1e29280ab03613e1626885409f0715142b74f8189aa13a23d2c7a50fa13dfe09b83309efb044c0c14f7b87be139a7bcc2d705353dde1e9841287ef15b43ea87ea87db0fb401183f69eeb03ec0584f7380a611cc7b8c3cd07dd3dbe3a783229edb19a42c24f6b8f2a119a7b4c30b06f13d9e3d487d30ada19442734f6584320cca7b1c30906653d866ed8e4c9ebf1eac3ae4f5d8aa617ea7adc51d088e14427acc51f1ea93d5e22185109eab05ec2894f538aae00d27a8c7bf1e9f1eac2744f4d8aae155401a4f4b8cc614427a4c083010217aa7a3c3810d353d1607d85409e8704a40cd48c98e720a42462c8c911893d0626785409e7f0db43ac86fe9e7b09d42fe4f3b84ea0dca79cc7950f813cde181836c9e6b07ac13d4f33810602047974f3185ea0ee2464c6a711913cbe2a385ec9e5b135c2834f2b80c21de471a8df90db63ca600782289e4f020c24f87ce9037149440d838901be02140d64f258d2e1a642424f238a3a145a790c3cb08153a1e74385989e3f014c05743a386ca0e8a78ec45308ae0f346c94c6181de038c0768c6090170f2420f8f108eef017c278880b0eee052278dc2bf07560e6278cc03f01da10940384f178ab217ea78ac52303613c4e01f84191e23100c787ce8d00e13c3602580ae9e170b4c784c4ad0c653c1e307848c9acf142c6b34f05867a37ea04cc0991daa074a767c6051d9d3a9e0c181870242144271cc28503c238e22d8c03d00e115862b08ea68b5716ac2d8866c87af0f5c1ea866c9c1f02041628e0e9e070e341974e4381020b141b28e429e0337fc1144eff9caa0fba77ec4a908253a661538e989df7135c2804ef983be39746ff82269def12dc2094ef586120cba6a6c4b50825351624c84951a9a35142d184129de7125c3e74ef187963602777c039084611840388eed9ca6026a775c2d305f93ba630386009dcf18ac34f4e0b8dce382a772c5530afd3b8e19d8df48e4f0cec3934ee1874a01ba75ec0e31d793b7e16386da9dbb03e415182fc9db70f142004ed980763a2a76bc1d301363b56367870a9da739541f94ed1867e385a767c5530c013b3637286d09d971b1c764c70f03b13b1e71e81d29d8b0f2c761c4b508153b0618183689d7f118404d4ebd80723a2a75dc1451b46006275cc4f102913ade3e78e0a9ce71f3c7394eb58ec6195a759c6c500e13ac625b840c9d5f15ec12f4ead8d6a1d12755c3c508053a6623f80b0856312dc06f42ad85621a5c1564e39857638e41364e7d8f72202273cc0991c5f38bc3684e778d8a397a737c0fb08f602c2736c57b1ccf0f2c1f94e5b8c120aca395c081050a07843954e5985d61aac1744e5587a20f3c336448380a20aac24180b09c670aac72a4e019d16380470b4e2f8d8a3a2a6fbc0e700860a2c6fb4e2b89ae388e1f084e686a738fc6fa434b869619941a94e1d9c66100a704c0f11c111cae15d872a9bef01f47154dab80c237da48ec0611c452096072891c8d73126c35c4823857a36aa356c0630d5920860db8e1c903f03bc73e4817892e132a407c2bf1cb120360418e6c90171274717480780d63a62400c1b71cdd1fee0db8e5a8ff3125473b47f380fa39e203ac05d00e901c602e8070844f0184113409d80fa0272136c08104d905be03f816e82e301fc0b8440380c6100a04cc07d013110e604184388803018c200440780c6101a202c063080908ae030822a845f0184117422d80c208b20a4c05f0291051602f8144828f017c0a34437810610da04dc07d0135027e03e809e84df0204137443b810610ea3f6c817100d1f8640b87e08f6f205c3db47d5902e1f523c8c8230f211ac640786b08fcb203c3f24753901e1d4a38cc80f0e311b9640786e48f9f207c7334785903e1fca3b7c81f0f091d8e3b787628e9f1dbc3a747398ede1ce2383c76f0e0d1f0e3e787c28f731f3c3dc47af8f9e1eba3cbc7cf0f2d1e0e3e787828e0b1f3c38247e790021fb23f1c8010fc51e5640087948f0320043c047d790021f5a35ac8250d691f7641287e68f4b20943ee476d8eda1e923e6c7cd0ff51d5e3e687568e3b1f3438e47cb8ff21f2a3aac7f90ea91c3e3fc870e8d5f2084357471790421c5a32bc80d0cad202640586569007202432b46b59006195a00cc6b500311ac635880188d5f1abc00c406f81d601740374ea986ca06fc16283989beb01846fa4e178216017c70b416d836a05b26dec0891b7936de0448db68537022414d4d8180d63602227c08b089d02d604280b48163021405845818cde1602199c67106650cd633883349ad701a46b544518116114222ac08b08a909060348240850302241404279811209e213dc08904f509f6044827c9af302246bc427f811209fa0a8c06702a102be04280ae815b021405640b3810a02ca2bfc66f0afd161e33785868b0719bc2c145858cde1612198c67106610cde3388336865f19c41974d67810e359a0c2c0870309060e04381828313021c0c4440f80d6103a208c06b082136863388da09b3f0f4c6cf4d6380d2358a72ac2a90d351cae395826c9c2b06d41db8e1480df)) (q (ReplayFast.packedGroup 6 0x42860758e8aa13f14742455099836e03ac84c4ed7832a3b5a357c08103c61aba76bc0e50135332e37286f697d7065476b4be9808203946654be797ce2fac20a8be8a13b01f415e80e70dc1300620d8c008037009400d813ca1370d0c3fd50999d8e3a2a84bc6c11d154256145809ca12716242f046b78d6e1322848c1df044d423e1328d64a11b0e0c0c2508b8f621d3c19450898c961a3235ec6bd09cd421e5de8423176142160f18daa9c3f0b0c70f50838e860ba2840c6290d4141fe33783f299e333c420e8cee99f333dc20e8cf89afb3b1c72e41e78cde182c6be41e583ce079435a507d8d02170a600c417180141ee2a885809cf719c46be482580fe20922e0c2c91cf516f62e086610b793b363078da4999706547664c4da0f6332c0c98c4ca0f706540c78c3ca0f311cc0d350778c1e02ac247507583be4142839c2050ae53b3604d8ecd0259377e2a28ddf0ada1f4c3da4f11802e001c788506187064182838c5810a861ad2837c5450ad941b626a8ddea0d718346d250698c1a1a6a789c3c51e25419e7568322994f329c7c150659c320baa831c22f0dda05227c3c38f1f0d418628f817b0355417e1bf869a9afb0e346be505d86fa0ef282dcff11c9941667f58e4ca0af183410e8f6d065d41562a885be9cfb19ec73e8dde9e3706e478d50538b5a19b2828c2bd1b551ab63568228a09f199c33581faa09b0a0413d831120970e041ba504983be411e1658228a08b1314759ceb30f3d410e06b8412a0831564301503f88e640f61e6844e9c0f06e41d48e06a0771a0c350450b8a16062a81cc3a705d940de05680b1206b0e0c6be503389fa05c2818c1bd02160522817c1c3020e3c12816c3db0cd9361e2868d86a0570b0c1174dbb85a20a640f8827a95af0e3c550c1ad1e2a044c0c54955896617cc1ed8450915705742178514915335dc326c7e70f81192e33a86770cf219cc326864b0d4e1aa44aa87ef0f8627b452d88a911562b4c80d85270a5e14d429986a1159618c431485030a02037c56b815d085e10d45508dbb122a059c50e902986223e5e1be837492ab27b452d88a911562b4c80d852f0a6a14cc3508acb0c2618c431480df15ae179c2f4843504c62a847cb895504ca28741be8f88a04f1d143a786b5103a159c3464dcb860e059c6e541998a061eec0cc4dd7812e375a812c37d0d35408e340869ea0430f9480fc5470ad9193e326864f1b8940762918540a0371a0c351501987c6175c2b650178d2e0ef280ac3e51ecd139632884e50ae13de62a98ecf1ef217ea805c46320131e5c3ec4ffb8b0215fc02c8f7087ef151c1fb85e69fa3151c3e887dd0bcd3dbe30a85490bcd3c061c7860f01560aca6ddc521099e028c6dd86970915375e0ce8dd709d5340e02980b499b32fbc68b84191a31335e6888d1b0bca348a66ac5470ade329e7b787da99170214044860d043a0ad2068c0d1113b3f4443248579e0201c2427c33d1a0503468008857109e0344425882d113a14846538c8b116d329e4259001105a02240438167199e234c1328cd5194e0cf466b4ccf8a42402244ec0d101a6022c04280890056021c44a8097113a0994469900d116e059c61582410ab218a4301489d810a02240438c3502ce403445b485b8792383242bc85b109f213c3538856909f402c800889d1ff6034464590150d4e022404390091162233c0b3826519aa329c1ac868b067e213c66c8ccf070a092c1e050158d4e0354069808b010a00b4044802b010e2244458809702ce30d461582650482233c31485591f5617fa804c08b01123b3c042802d003a181c804489da016400428d8521113a3fec13286a711221a9c04580850112025c62d84351161227680590010a42146c0458085005a007404480870d4e20a4467889d116222447678167012e0fd445f83e71875404e40490118f5e139a807c7af10113236292848a9903323464081911831403628d8c8aa0171a9c422500987e61232803c56f200b1f5c3a5500386020c92800c3891b993ffe1028c309ffb321c0c88c10987310c42198e0c985730ac61983431871330e2a3856e9917022c043852f0a29311e0448cc3188e06440c98c8a988f330c0428089182a063c6234ffb8d4e20a27fcc6a7117d3fde21a85e69feb151c13285e89fe710d42804ff18e9a1ebc7c04fef8a8e09947f6c4350bd93fae3a787b09fd3149c3514fe78a4e140a7edc38b1fb53f961c3808501120bd41594fe384ca0db42f48fe18fce1d7a7efc7d70ad93f76132816719b1330e0428089010e30d4661819518fd202e24d880a9e9f135c7a7875c9fb7084415a4fd98a921fb27ebc6a7109d3f56014801d0ce204f27e9c3890775373604280871b99034601480d102a13f4635388609f9f014c0584fcd83ee07e43364fcb9eea0e3c0574e8189360f242038e8108753f26041849d0f9d3f1e16481c70db53f1609c83369f8703e414c80b09f8312dc2084fbf895213427dec1eb04f13eee2eb85d315253ee62e685d10b922a327dbc5470ae13ed622e845b18393ece3548fb18d562bda7d7c6ab15c93eb63538a649f57180c303844e880b125420e8f0f08093ea62f28e389f4f00e422e809a9f4b13f421b4fa38b6a09027d0c5e50871188e2f286229f3f181c2fe4f9d820e042c6064e2580be38927cdc05900693e662ad86850cd9) (ReplayFast.packedGroup 6 0x40ea860c5510bbe16e285fc34f213b072408c8184a12b204c3a387a9064a1954274508b87be161283bd08b09d1411617a8215056d3d5633e8f549ba7135c7968dd309cd40e607a8e72a0671d243df47bb8f763d0a807c6590d35376e79b8ddb1c913f2e1fe85969f8f0c0c80745ed8fda1fac2f64fbb8cf637f27d1c1291f013e3e1f28db29eff04fc27b4f7986ae400a10fc3eb043e16127aec92902522b227aac7ed0fd53d161f5848e8ec71d8c1b64f3f86b2274a799d08b09d93bbe2ea90209daf07c416a82809d7f1a9435186811e213a66089813c9ccb0c0c79f819a9c87171c6534e1381de411256bc52315ad026607280989c1f07340a84dbd837e383a6bcc1bf1c852fae0728bea9acf0afc81c4c8b81ea3e3a62ec0611f8d1016077840498b303c47094777838a1dda1d1c2c50745310615e8e648d7303bc35c482381da208a61fc67721b130f625e90d2985f18248604c0180864252466c06121391abe03086ae9193107c60048bb8d2e3de2457c1c1206522b62e48fba914f03a475f48a382023efa44dc0e91ddd205e0798816901f03c4407480d8936203244cc4932191225e0e590b0912703e485f488f80823b5a445c52520ed221e1c68f7e9107171c7c1487d85b23e8a41ec0fb1f9520ee07d8e988fe7038c3f948338c0a3d72285c1cb0a15209e1c58c8a8e63072c6b344e58bea36f222ac2d51af10b9622a84e50c0a22f487082e500fa020c04086091086081414887310e6d1e66028822088ab1394870807f010601f4040883b119a21f422a8c5b187e1e646db8c5318d61a8c34188551f1a0d0c617445590fa4384272883b119a0b9422c869500fa020444388430c2220cc381875f1102217c4478827107a222c6d7845308aa316425383cd18ba315c20a8882911f01fc03e819b0252226a41ec07f00fa36dc44780dd096612bc13d827d006607e422a817b0a2630cc6208c3d0cc620f2447c45308a200cc1ec8f5504fd22362ca86ac90fb4384272883b0d2a21f47a288cd0f320b9422c869500fe020c05988430c2220cc3af87c11102217c44688af1e5a226a446c17b0a2921f687084e510762334172845900fe020444780cf08a61144011879910fa223405a488f919a0b9422c807f0102221c05980b10042008c22a845101ba09ec446c88b1086184442f883306061d7c1b6488b8d2e1a540bd85130cd60de2443c8cd0f331e64172488180fe020479b487d819a033c13d803308a120ee27288cd21c2139441d487b89720b5c06f483d8b2a170c462483b85ca149c3cc845900fe020c421861110661f04282852f115d20ce041807d01021cd43ca87e70522119c2f681fd07be150c2a485830bbe23123ccc08300fa183445e8f330fde1cc63cb846707c6220a272d0e10e621394293807f01061e6428287c10f2a20ca3ccc6050c121394870807d010220cc3cc87390a5e222c41a883a90674384172860500fa020c23388330d4e227a398c73105ca20f444c483387ce20ca434c66506e5139627290e0906b081414844e58e620b9441a84e51066181441ec881010601f426083e108ca1e4c3d58db3114d20ce041807d10fa13041f084650f261eac6d988a289cb1cc4172808300fa0f9c23387930faa1eac27684e70ca213942b682050baa174c419860911a120d61728695010601f404088990c12181441a8897040a0a4439b879708ca12f42a0473185ca1cc403f808300fa020441e8f330bd63dbc2f68613118a194481188690c761194297878f115a374428348698c1a43a241ec2e5010601f43f7879708ca130435388868e63020c03e80810e6217ac3f887ef0e721e5c872828e8e6301f404087310c7a0a3a398c08300fa1cdc3cb863b08c90b96172860b111e1a9c44942e590f61a5c03e8081111a183c303883d117a22ec398828f05b60b941dc88688e6301fc04180810e6237443ee85eb1ede17b430988c50ca2408c283888b8a5e22b243dc07d010221ec445888f0c0e23344218f33040a23243f8488b8c1e223a43dc88b21da43ac307887aa1db222c03e8081040a0a4439887dd1e6621ec3038880a1d7222c41950e98d4e2122873c3110699222e44586a71092183c449488b8baa01f4040820505221ccc39887d50fba15cc79983e50d4e222c30388d0a1cb191c23250e38106020431e85eaa1c321343538850a1bf154c30285809f573eac2fe50dd845a37fc7454f1189660b5c2fb86328d5b3c44356502b83c640aa86dc0550279436626a84f8a1af214c461882d112a04a41f38b3aa1ab17542e785d915d1434e20e8d50a1a32b0c1f38aaa9f73171c2ea85d315292a265478fb91511433e6368c031cf300e473c450b8242142a728c10b0322039472850cd83be0b241134f0d81ee3c32865c1cb1ef915762ae8034a1930f1c22d8436a18f168c77b4db783e236da782c2c90676247273cc0e31cf139460db83a91ca23c1282bc38b20ad4316303855f088a17ea861c1e90481430613a82aea17f0a6485ec0530159411e2ca9046a17714940d850b9857a386a85bc4d709cd2fae0208beaa16b1aa40ec50b38e4208a2858c50d030942be29f869aa15b06dc0788e2498a701f40418c528d7b135c35e50ab89c619b2854c6630cd60d52853c1c509e205126a8cd51084610946ae4d519aa2109c6a950a5884a2ec2851c1c30b81))) (q (q (ReplayFast.packedGroup 6 0x1a0c90c521b8d4e009a90bd201065d485635486a71285295e26b84d514ad47f635391e58d52294a85dc3e7242d009e0138fd306220c2c3358f5921763ec28b3c6ab14e542ee90591fd0a8e459c90690bb23c9459e56684d522cd47f655a8951158e27a452a8ab909b247f27acc52f1eb13f2e30a8fcaa423393c264520f92d208144df51eba3d642da8f2ca6714ea479451e4fb19f6229ca46ac8750d5623528ebd1d7052547a626a920e804f0e0c1dd80269e5f14cc80e4027804e1a043418673240e3ebc9068f2f217629cc2a391e8a1770c7435590baa3d325144eb8a7514de0814180916b9bfa220a797d2071f5e4834909868122d61aac7978a72a2d7221c4df50f3870605cc1ba4f2f94ea29bc2e3921522ad009e1c180272422483487991e922d63cbc4b38a73155e27fc1f390ef22593cbe2a38f2f149225345518ead13c547a61c18ab512a22b1c52a85471d5a45ac4f450f3804e48441c18523242643cc33891e8a42f0f9453c50f393423cbc8794fe79ba23f9a013d211241a009c338920b242e1aac90c90baa3fb151c75650bb95ee25a456d91fd1402151c85d4ead8cfe3ab48965217a42248340138671241629545398a5d0a8e486490b89d6a4330e0c8b552178cfe0c04809921587ca28f2905c99523071aac4df4027a40e460c1c1918d06ea009c905521394aa1aac5645211a40e3ebe7d78a66a2cf27cc85d9166a41f0f942e59156a41b135c26c8ab4a41745e4350402782e60e0c33184e3004e39541ec920b22fb45f41b9520b8a46482424380a3203a14cc06f5209899e133406f5207870605ec1ba464d8c9a35b28f7d1ef064548162f3864d0a0915762ad855ca3f319e48fc51a38a4e468a901ca6706ae27ca900c20d042e00d28ffce4f098947f64df912d140147ee3b786cca3f30c041ac86b52026409c40883230ad61a32833c30106b2419a8fbcfeb09d546b68d68744901319fc1808808a3eb0f9c1f28a76a3e713542a39012a3e347b43ec51efa00a3eda8f6c7af216d47ae8708fb69e733ce423146bf8d7e1f428f4c6110d35479e1f28a3aa3cb135c8f2516b862245aa8f2c5d52041460e1c19182a17719fc756c3011d5902a605490baa3c70f9480951e189b2477e180867f0fd947760ae81aa8f071e0c3ec51db8a8e17a28ecc20505223a8c19451d78e721f6a8eac4b3205a115a8e9c64d0bcd0ac603582b0a3a300cc27151cf89d6438480f51cd8b963e0a8e5c43508c5472610291369e5f10d41f390b71ba61eb40ae87e71e5e0de28e3c3d7082547161f390b7238743842b951c187ce455a6e2c30109ae37128dfc4c108c545d60199174a37b0c048ddc67b2373135480951b78f7e46528dac6810d4146ce2588452a36308642c151af894e114a8d6cdd10a0546ae3d590b6a35312c422851a787c236ca8d2c5d114d9468e309869ea34307f42c1519f8aa2160a883c501220e141a8cec5270a01466e409868ca333118c8cbc7950f59465626b8d6ca327008401983eea3230fa42c249c986ba27224f2c6790cea27927a2c5250c1602a47a2518f8a4a182c01180a907d643ea4b7c9a5130e0d6c4b75175805e138c8ba4317862e0dca8c6c08706e9441e0ae9106a317152430a85e8a31317642e789b8932f17644cb518786ea0ddc0448316a20f149c8835185810e02241bb518382ee0dd218bc317063200d20d7c087010a06ba8bfc37706ea0224332917ea20f441c35150fba1f612328c0c2cf04f545fe6e3837722fb0b5c350517b89721a828bcc37309ca19b2371c12d0dc6074a8bbc3cd08a145d633783170aae19b28b9c685047615442ef85baa2e316fc2dd916f896e102a8b6c66f0c1640d28b5c3731b6e439a545d16b0ba61764545516b95d6175c54b4ebf86fa3afc4345169809e02b28b3c95b14ce44b44f951658a922ba28b1c04f01f202b28b0c66906e535d66ba868ca2bf155c1078580a2bb0d5c49a507581e241d22ccc33b0fd61f842cc515b86220dea8abd157203d456626a902187ca40848abd0110fb1455626b915389aa2b326f4c5251bd145461f38dd2a29f090412b514d89ae0f94273514b80b20fca8a4c3e71ecd446e11d911aa28f00bc13d51458cb2196c2dc4f2f84c63cba8a1d0751825450609486551f6d443e88787d882ff05fc89fc513227b198c3514f7986023ab47bc513b860219f435a51398cea25da7a9c5870b020fac7a9513786020c8a89ad005065144ce34283508a1f143c33651318d1615ba897c5d7204144b61808357040a0c8a895c051016944a61808359064540b61ec902ca24f0c94887874ca24b27dc1ab8a6aa247025c23351218e9e0c9a88fc4b301bd44761888374a2371a1487351198cc6144a88bd005064d19563ec87db0e9e1ebc32a83269e7f0d7479f5115894e1502889c215055d195632a84eaa22303ec057510f8f5e13b2886c6130d49442e0fe8322a21313840c08512a20f19947cb5105894e1142881c3e71b6544061888f98a1ff0f4c257845090d321a435147bb8f763cb2874c38721d143f62e985d7133143ee22b84a7091d43e62e985d5153127d61ac89f4a1ef37541b650f58a9217b2879c9bd0d522642878c7e71e5d43be7f584e6a1db0d741ac89cea1d71aa453850e985ea0ada872c3db08ad43863d787d8a1b3193428350d387b60f342bf50c98c26) (ReplayFast.packedGroup 6 0x156431485fc87b30f642848456a1973c8c8658510a637184c3505319809e02d298bc62920754c5610a860d0b014c4e25c84b11e2d4c460e58374a61f1a0431485baa61b10a4985d2af216d3f2e2e78fca97b3017402f806317b14c2602e80ed05761b726fbc3ab057e37da983c6950d2e06b270cce191cb91b8e08381b70dc54c1628d8523030949ce0259272a5ff01447ba46bf89ae151c1f3856d086a1afa6e4cdb309aa372272cc4d91fe53316304827506ee0dcc334811f112e180261bd2ff186e064c66240e78516039c71f873f1cb14c0e3058586a603044c08b8512a5f70cec97d52ff832a30da619c195031e30ca97ec6710cd94bee164822ca5f317dc13d488d8946223297bc0e300e14bd631984b90d45332616b8280992312a42084c8f84760962625c3e30ad930ee61d8193031e312a61dcc3b032a332263ecc7d183d31266248c12991309241df4c83990606446474c7d992206446424c4998fa06446444c379892063c61b52f39186212c10288529dab03940ca888f1daa076a978c70f0e814bbe03183fb0f9d4bb601683f0a5d70e240d652e99f9a09e2973c4b10a1a40f2972c4b120794b8e27d81849c33386417452e1894e1342702c2bf1c0932a60dc8ca8a5bf0f2424d8402a5bb032c06d84d0a2ef129c8bb436b860e0daa96dc1cb0305031616080c48e5b0784142872c8d5f0b0c357472b982e30443958c14a5b300cc018831b1ca94b5e47786a711e14b5604082bb050a37ca969c58903be08a2656ccaf067632b295fcf2b0806005e00880171b5546a61e691a8a563181495850b38aa24afa313c4a50c4d1abe35790b29e630e1c79849858a3614bc289496d930a271c1ae896c930b0d6c1ac8984a5a304a4801494b92962532832c0ed20ca01c24a5c6a712954b3e24984c6a59b016411052cba46600d40988330a59308642a892c7865e1a5c2c052c58cce144c28b83db23514b0e258844ea5830e1477a52bf8bbe160295ec44d0a214aee02c92249bab375428152b989fa334295bc9fb14de0d5c4dc47ff80ba1ffa936c5a9081905be01d8109031e03ac0b7926d00e14ad604482d501bd4ace24d83c9080109f608481b502dd07e613e827903f217ea75cc1c51d714ac62a985fca55f1ea43bf52ad81da01c2955c38306e9387625181df1c394aa62fb8450a54f081444144f589aa13d271ec0eb03a238f40384d5988323562952c4f11a3d4a8e18186b49e770e0479d524d9e7a09d48b04f3d8c123cf2822c3872089322e1608c8a874706fc1d14c41867e3102783c0ab1e0d48be1c6922e843f183c10f4c2f870230ba600c0e7180105e628f8178a1af0dfc9264e218cde435a61cc0831871382602f8e209a8b124c6a24d7d857a3822244c0eb1af9121e2448695090d4a8619d90cc9acf0afc36f87431acd38762ca8e1d208d4a7e0db8144a53b108c01f8070a5371c9436382f99d16001c11442f185f20bc406f52858a364a1294cc55b08154a5e1c58211065d4a5634086310d414a4e78586a4a52304a4726528f87161a6a946c05707dd4a1e94389fea51714d42a04dc19bca370472652898d420b5c8be8377023e0612943c6a713f94a162978540a50712b434f528186fa0eea93fc05300ae069a93ec5fd08aa170a4e6c085011612324b9c973139a262a93dc14d06a149e61228350939b0d644e6497386ba0d6c4b952778cc6199409152758d0a08ec8b8527381ee02c2675c3b519d5492e065924aa4e3161c2c0855507dd27264e4896ea4df19a4330834e8aaf155c107823303f549b637a86c2a4d7069c934cf8d02b5499e0ab834a8b6716cc336526587123c52931c4d709d5498634285bea4bf01ec0814ded897a37b2146c265051949766858c67051234b292dc383243d20763a7881d0d19496625e8d5e80b704d402d524b831606b2912c08b249505e60bc9224a4af0b3c16985fca4ab0b3c13c525384ca0da2928c0590afd229e02288a6a49f07ac13f524d86160cc24e9cacd13a62b62925c3cd006905160838144a49348ec496426d8bca09b270ac3d9089d33c670a8bfe97cb33c45f25153a41a454c55c524782ea144a922c2d10b75490e01d8070a483383c0ad523f86a248f608e866ca477260413289bca4731604334832ea46f04cc01a523583461a6a919c30d061e00d2918c313246139be0298e6ea4630c5401a4c8d81563232917c137066d48b608a81170cd948ae304869a9e0f149478352298a3e14426bcc1e31af1489e06f80a115ad48962708512a4470e3c13a922302f60dda911d16d0aa6182413a85fd0c0212cc22783cd042a1612910c609071e487e291869a9e3b137c228443d9b2e3c7421e8d9c939327241ac896ea43b2b6c90dc6ab14b940662a39018a40f3e340d551ed8b92174c4db50eb8d4e43aa4ddc6a71375409e31f86b69eb3259410289b89c27116c7094f3f8796103a565c9bf0baa266a531c5470bcd29462e58af493a710d455140279fa6009a4a0c4d709aa2b2a013c027240e19ac185831113a61aa45288f591281274e9038311061619ac01389d30d521a9c4ea89931eb2486c26b8a6493a747f401349918a4e40724a0c99114c625044e982051e7e0c0426b867906461d3481391eca437151c8fc5207a40e221c013921b0d52192c4c98a5314ca29c44a1820509ae151c83389d52433)) (q (ReplayFast.packedGroup 6 0xd8c0c153ed81020b1436d53eb8c66091c2f1872aa7d337d460a40c382ae2f4405d80c309220ce49f58c23092a124c24c8c1f184230a47908f77183a16242da929d27d2304a9f5c15717a202ec061849121ba307c25093c2a1bb0ce458d8f211922102c60e85890d0a0f5c01f834721ba304a9f4cdff04594f9e6cf8c209d070af41618c171d0630523fac7f5044d4f961e98d809f3739547cd53e380d22c6c72e8e8b182200dc0f4803f006a395460e53e18db64f560db93d4a7bf094c60851439f1616242d49142a7b7020c20d8c2704aa305c9e68c0f01e6125403193daa79b0af49e653dd857a125403180f5097212cc6128c210106303c9edc1bb0f9e1c249eccc1927af0ec40ec53d582ae302a9e9c03d10154f460a88c0aa79f004c11353cd849a304a9e5c0ef00e14f2607a864509954f1e14282ea9d03162c1e485e5101a3a043c484f11c6a302c7c8841f27550f6625883d8a10b020484253c583764f0e29e8c24a7834ef419d8c1aa77f1f3c6d586c1000e42829dec22d123a38440019096a777177461393b72773094c5e853b781ea0b2c9dac41d111945de2359176a767071c0df8c250a1a30329d8cc0d275f06d46075357984a3a160dd8c0e90af000c007885680e7020c24980728feb384474246259cbe2f422eed357191618fc160858b092a17743fa86248bbb18fc2c5841b0fca1aa42ee53578b160b0431f849526ad39c660b82c10c7e125407a841d275e309c9d887798ef21b247388f90a763162c3e68624a75f0b0407a841d111a304c31f8495048e304401e80710d961db426553ad8762303a9d5c15717a14ea620e93a78a7a308a9d2d047183d3d867b08da8a7470a8c7374c81871e02840d84c37986e32029d0d0c304c14e7e1c08372a73b295447f812913294e6e1c8869aa48f147c923539989b2474a967c5250909328e9678ca308be308a967c46108b63082759c0ef1d664b3a9cbce5d1bfe41229cac04f02794ce6029866f26714e4e02b813ca6730f3499c52cf88b64b3a9c8ce4f098d4e0e09e8afaa2ff014c9945067a6aa106c2138b0e8c470b1c3114015802a10027a8c4d71ea21402700c03d1c01300e20e841518053fde2a48ff6988f059c7f148bf8cf2419a442c885117e311a7edc4d71b87370c19348c78476097a442d38310e24e447ed917f01a24e0c01685c5110a1744463823b0aa21a148b8517f9fb64d84043904586fa45fa7edd38310e218340429044917f4e0c2eb85d9117d311e9c188850ba621fa467c085010e069c41488cf188d2176132885c98b702140448fda90bb022c0428089010e025c62d8c35086a059c42e53918d4e4e0a9c7c60d208921c635486a710e1474e21a91d30a0146361be918ca7074e0c9c6c0d5005a102a6bfc60f1afd4106045808920814e1e33286690b714e0e2e29383270e4e2e3429378a713064c148538791964e0c06a80d311b2171c4619361270b18cc81d5383a6fa21e27fec09708d135461c3837d01a132fe26c913a990f171420f8d5098f73ff463d4c43988632fc0c98c8690b7126c42d41638a4e36fa0afc15f02c63832622c193188931f606980c705f931366268c7ca7030224043915aa6ff06440e9537da6f63cc4068537b8112021c9ba5379847616fc334834ca6ef0224043838106ed4dd61be837690f321e435588d89ed30224043837f1ed1233e42288cf04ca21827a9c60b1ea54b1e3308665258d4dce7bb8efd09154dc6019803106354db6305857ea5b7084491751df89b210d48ef87eb0bcd3c8e01884df1e464b6c288536b871e4d2a9b4c43f0a5a14429b0c08901163b3a617c275070230bc93cc2b501f202ba4e4d36113920d745bb8b678d260eea5aac8ad14d127264e48693077629724e4d36113920c845aa83a916cd394e2998540939327249b586590cbe090c1a649c9a6d64d84190936926da0494348866f0d262ad456889c9150606c41f2805124f2394c20e937107622d647338b5aa6e319bc5c88e67172549e632c865f02ae49e29b7c24502b54db65b183b116a94dae9b0835713dd4d86338936113554da65ae83b117294d863549360a6cf0f9c80f53658cde196c32c85e10496170a9aacb1726aa2f229b1c2990ee94d863498671077626229afc1bb03b1394e57f83b1160d1fce72987f2a6bb1aac4ca5353a6a626929a3c41d08464d1a9adc41d16d54d663538992a6af1cec3c28624a68f4d1c5e05355883a2f028f6c35713bd26c68f689b10b9a26ca5bbc6a714b52d1e2e185e096872d0c5bb833f168d4d4e1f389a0a6a309545804b43867a0cec5a1534f81de03b45ca422b83be08aa804c469201215ca9a6c65306454d2e17883bca6933a3495952e188de03ec9704dfd9bfa15b29a3cbb900b24ca29a2ca5526871a9c5294b9b85960af45cd534183be4cfe15e8228a67b29f43538a7ea67711ec1f6533988e60fd299bc47b1e3d4cd62a2913aa66704a44d0532f81de4a724e4c671265d25be4e4896f13d20d5c52a533182522412997c9ab156a04a448b532d8cde2ed45898bbd2657013473353298cde399a993c66f157e2b242e38ac2a64b1aac5354abb8cde4c942e685d315754c963378abd0b922b0247cc989025223e2062c0f50189436690284351aee194486c5205886a4812991c303264309941b6531f9a4232e41a18d40a63b) (q (ReplayFast.packedGroup 6 0x303c07881b30e4a1c3c9ec41438e822f4460780f103a2304c15e81b318320ec4176873f0dd638fc0ab8c0b067e4f3c6fd400d8e822f4460781d11826095460b82bd01e207446098143184a3a34a0f807f001a30340e48c0b183650741a194208287050c0e68c0a8287072c6068c1b03a2304c1a1814328431bb4a104e8d89423a3460f542198360744609874117a2094c8668c10a83f1d045e8825318220744609806103661b7c6fc81d11826306c60c833b212150760e88c13036637eca09c33f18311d063a08c1aa6bf00fc70d4e8d894a127461493ad18411d063a08c2703a2304c0d982c91d1a302c0e481cd181a3094607807f01d64d7ca09870903b1504e0e88c1300c206cc7e487cf184212942508c29183e4eb61e990c69d1b0744609834305921d046138c0f01d6426c77c8e8ca18709446084e8d9822094460b47418e8231660758c0e8e831d040e88c130366316460f858f083e4afc723c2c9183531666cf8c2118b230943a080db1d1a391c7644e8d8106074460986c518ba306a734cfcd050135ae23584d08e8302ec62c8c2509421d0460f4c5983a2304c0d981cd0b82302a3a0c49d27cd1cee212841f183a307c2da8d8483a306cc0e88c1704922f4460c873b18361b1c3878c0f01d60ea40ec41d183a21cf60788c0e83a330649d681b303a21d0438781d9181d074616d81d10e7a316460f8d6b182209842d48d63182a0aec7344d6b83d2091c43e8c2725aa30a262cc73d17a21cec362805d03a206cc06c8c1b057e0ba462c82472186309c2c49413184a128436d80111d19316614182bf17a20b6ca0e87851b4e07440d980d9182209841cc8285067a305460581f11ac609ec0e685890b4a178c612862718511cf6a0e81d101b209341228c0f184e304496a8c2918b230540f88d6b183e018c60d873d050609ec2fb8c210106126c826541d83661b04384873b17a209246078c19182e0ec407881d898b30aec1428c58a5ab0b0496a473b8e76309c1258247182e3044a0dc0ed1cb91cee39d8c170486304401e9419a142303a39dc0db01da3c6472f8c1d083e3c8460f41d183a2425c0a78c0a873303b41d382bf1c320e6414182852831074611d8245029e30646088c0b0e7630a47e08c1b03a2307aa0ccc1506c61152a0bc247182150560e586a2a8270734a08d09718151d96251849f27ce307a39dc1b318360b3484b824d0492303c6138c1718320eac31c80f1067a0bb43b2873aa81f16d47e0540d9cba3042a05c33d18314d7e1d48c18a5ab18e41765097827e056a764cf2118393a6e6d587cf000e425a732c88501720ae40808e7f100e12b42538c1f185230842c5824917a2090c9e98c1098c3090c6084a37892a00f421393cb0d961db40778641099525ae077935e925f12f4126824b048e16945e88c19182e3184608803d07f6307c20e93cb0d821b1c3648e411b4e1c3c3a1892f0972303c61281bb27ad24be5e88c61182e0b6431985e31f2630546b1833918360e9c15f839b05d20d8c141845487f700f42d284bd096e10341fd8c1d0bc6108c9e586c11c821dbc7c98c151e223084651875789260f1c21c47238c6e18fc61385838496305a1fdc2d9096e18ca1afc249049a305c2ee8c2683eb095461341d183ea308c0318c0f036e125407983fb18260cf41d485830e461bbc375876b0eae1c349f6835f03a224bc03f86dd057e502a497c19b0dfe1d6479b839c8e47303c0db8063028e37ec278800d1f3a309436e808703960afc1668c17185203f474d4583981e03cc0db8ec887f70cf40ef82c9044e1c9471f8da30db600346fd41f5867a303c1d481b703ea304c0ef82c90e46089a0fac0ff067a303c1d481fd027e160c60e8249049a305c1df8a3707f619a40fa926f066624bc4b58285040a30544e782d521be09ea51bc0f1057e0cf41d481fd036e0a0c156873d04c61cfc39d87410dd61d4c6d3870f1c2e0d7c1cc8e6503a10fee0788c27067a0ea40db8063146e0fec4e789c50baa175c40783610eaa1d021fdc0f1067a0ea40db823b07f6305422a83631e361d9c3b487530e820d84407893b8b9a435451c43fb80c60a1496a893b07f624fa51bc1fd21be16046db8479182a134424892d48b070cf460783a9027e5034937824d07be303c1d481fd184e160c20b856b191228daa06c249077e27141268417184d502e1248c16a8131094831c41307963072117c36502e1004e0e1805f0686003c36d8e3b1c7e004c117400f801a003c83154078102078c8285031845e1bb481850398c7e40e2a02c1b91835500e0f082c3045150066ff8070a7ff040461193ff01fa2f44607808110420b1460d53ff892612549fecc211eee307a2e0c5c118354fee27893d09b17125c6c553f98bc60a029fbc06501fa037a71ec33906c6306c1d4839c817f01fc05f8003181a0e6471e836327eb06340c153f381c2397a9f8c06d02b6030c0808c2301c2033c94e8f21183e39d420e8e06a53b040461180e1183a3ed494e84230d964fbe3b684c4a09b06e415f87ce9d53305c036810301c2428472e800718224f14828824718253a3620f84031c0f3a3472f450f9836306416c83470692030c0a6814f00ce0ce458d808b0966037c0708c0f1c0e30540f885f71e22475482685ad0a1d381e1d481b901020b1436e8e070ed206347548399181a) (ReplayFast.packedGroup 6 0x78c1698c170e7a306c06e8119181a047408d8e65163616242d58c1f068a1bec114439f81760e7c60b82cf05a2305460984ff0e42104c2c48e1e882713fc39080bb073e305c1688c13059e30540f193a501760374018841289ff046460680bb073e305c60d82cf182a0d941688c1303c60d0406e8e65020a00c471886f504de05c42f185e5087713ec22b8c20873f10ec60f839f182602ec06e80310472104a21dc39f182610ec5e8805d0232303405d8c1b05aa30541b2873d068201fc73284a30dbe1d0c27f83ab181d13fe39e872d25aa25aa21dc119181a02ec1cf8c1318360b5460a83651836303c1d5873d0e5a091460843a38062102a1cfc7650e7a306c1a08119181a01fc05d80dd0062102c740434182324ec2117cc210b123dda05dc0bb1835070662c8bd08177070460980610232303403f811b1cca041401781bf017616dc31386f9045e124425b84b909661b8460f8c2518421e3427e88af07920d94359843a845f189c37c80bb0b6e046460681c11826047408d802f163608bc2c485ab183e0d141a08c14868b06fc73281050062078c1b290851c3e05c424d872109f6308471884570bc609ba1a0c6290b5d08be31386f9017616dc08c8c0d037e0704609811d02360414018802f0ee635e41a08c211a9a16bc6ce8c1509f608ba1a0c031017635e42db8119181a39940df81c11826018408d811d0ee6189c3b486f9020a00bc58d85f50b5e305434e83651b7a0e8c3368171073e0d141a0854309fe1fb438083af033917d60308b1b0bc61a7433685f5101935e605d85b70232303403f8e65037e070460980610062046c08e87730dc21e3431386f9020a00bc6128d79184213f44578365182a16bc2f1843b07921fda6bccc0d1a9a115c228851d0a25353603085e30bee20366bc8c148ee71dcc61284a10fef3bdc60f477396363bdc60f87f709363082313c0310236047405d8119181a06fc03f8e650382304c03085b70dba12443b98c250e4a00bc58d8627183e126c61087f70b12387c60a85f70b5d1fde319878b8be61a7433646279636189a3b9cb1b0942307c313c5ab1ded16de0128029001a03840e880df095a308a05dc119181a06fc0e08c13023639940128029005e003461485b701c2074406f8c23095212ac2538c1f184a30842ca84fd01761fdc3c58627101a1ace2f185af182902ee0e88c23095630942538c2109fa02ec3e5852a8b6f30a43598119181a01fc73281bf0382304c03087730dbe1f340188d4d184a16dc2ca840f183d16de73286270bc616da6a6c1c118260464606807f037e1dcc0188d4d1d03307c2ca8f0518311dce251849f27f91ace34086b28b6f046460681bf0382304c08d8e65005e16da359c5891852046460681bf0382304c08e811b1cca00bc58d866d0ab216de2d78c15210a00c424c84a31846360460f45af8502412c13d41c1829a047408d802f163609040e08c1f0b5e16dc33641c19636047408d802f048216b461485890232303473283f920a64ebc5e887730d66070461284b10956308461193d31ce11dce2518105005e07440768c23182e129c255824b1842309461383c909fa107c2018e810ee6305437a8787115e10ec1b193f88d672c6c2d693af17a230a425180630b1201fc35953af9852128c03183f900fe4f7c1268c0f182e306461381b5076203c436f874325a9414e58d811d023600bc12085ad18520094014800d01be414c5e8835f01fe308a829c029004a003406f80e11636047408d802f048216b461484a300c6162408c8c0d00fe39949d786b38d66386c20f803d12d539969e88c2920a639949edcc17057e306a732c00d048609241258c1117a2309c1d08e6518454f4e60f8241048616249ef824b18222f449e98c26a7a30b3460d45b3883a4f6c5e845ad8b5a16ca829ce471825362e0dd8d8a9f3b00bc00693d10b123e7411a8c129f3b38b40e881dd005600341658f9d0102020c60a8c21059e07ac2578c1127ee2f4411490319c221b0472e4f9d859612640e881dd1b5538b60db8c0e8e770b2c27885952061001660780e1182e01b40818c19036e0ce400683b11c5a1dac71e80051bf6368c3638e5f1cba1cec4b5cc1100df091c6134005836e04140028f9d27ea01ba1d0c03d03a201b4006824b184e2214213942500e239fc36086c705ee369c38794111832303c58d8c1b03720ea44b58c250d3a414c19c8e3d074211541628c14a0a70b64707802f023604748298240a84b12dc51b8c1ea847092c613542189320b3436d4ee39dc630620fac4b7001a0b4c9fb888503e9507e4428c26a83b0b4c72253df84aa09242de426d858e09b28a1c24b1825380e16480671816070c7018c18890f3b0c2438c270a7a095460b83d31842020c6118493181e03c49ea914327bd121e76183d318420f2c60e802d096a303c032800d0a7a308c2438ca303a2124c2108f8b27aa1624a0e80fd1cfe4fdc36b8c130572421460a541d9846305c3228a76a7b337e481553cf9b3e307a3a0c6ab102d07460798c0e8287105476d400d8286003460b874117a20744609824f183230449d5d2a11835050e60781d1182606cc39287690286302c60c833f18360b2497dc3a90741050e3a093aa801b303c078800d184e074460981b302864f3c60d83ab03b21c343a98c1906764bec2e68360a79f))))) (q (q (q (ReplayFast.packedGroup 6 0xe7c16b8c1b182a0cec1a993ec873f18cc66780de86bf01940338bd11882302a1a2cc170e7a003403482d90b4a4ad49f541718e7a003415e9407278230545e8808905ae019406f4149984e12b4006810102e2162412a85a50b462f446098c1f00ba134429e8c25181e3a340dd80eb1e2630742358c210292020c60593bf00ce3a0a0b8c00d184e12b4080824b18263c2c268853d184a303c0dd825517a205246058067199e00220a4c0eb0b8104161d392d48177107c7c84025801a01a495a8c150d821e1444280df1cfe0b6460b8c290c72127c311401383763f22007c3ab03b10026080941c800b2c6c01883a3183e0014606811f0242002424884a30942126c6148c25184214343c584568013004c0078c25001230a41a2802502e202ec6058e65020a303c0db8e2480130e8c60f8009182616540078c25002600940b880bb181639947168016802705c40048c130746307c05d8c0b1cca05241af80131851052606e81710012304c1d18c1f0176302c08280b703a21cf46118c170b5e0b4c167814918523054377859527b10d7e0b88009182602ec6058e65020a0b5c60d8c1503860d0c74740138b2a004c60d4171801e309437c80bb181638b460d83a3183e02ec60580091826017c732834302e20d7c61483450db61b1471f839f0b1e0ff461390cd09fe4ee4608439f9cca002448e8c1286bf002460983a3183e39942ca891d0746307c0048c130b2a184c0078c25000a303401880810106231460a8c210962143422b85f920f905c60048c13001e30940028c0d0746307c01880dd02e202040418c1518420b5c2868457185217e42ca907d118905c60048c130176302c02f8e650db638fc0b88c2905ae4fa20b8c3a3183e39942ca822c8013002416a8c15010239941688c170e7a02ec605805f1836070c3e78709181e0eac0e181d8801305c40078c25004a00146068121023e02ec6058e65020a00bc58d800917a2303c0db835f185216b41a28241067238221afc3a306be307a004c3a3183e02ec6058171001e30940128e65020a00bc1cf8e2d00110e7e1d18c1f083a003c6128005181a00c40418003184201c4258850d089e1b2c22c93ee8013017c70486e11d260ce43bd8009048216243fc4171801e189a012c0250052003407081d101be12ac611400f801e304c1d18c1f004a00a40068c1b073e05c407081d10e7a308c60b941d05a230a42c1858b284505c660d83a3183e041405d8c0b073e3ae4378877b0dd6003c60981c509e20014606811f00be39940178e3b27da004460a840705aa16241208683069d003e36e8171182e0e8c60f85b71852165420980bb181607142788e65020a160c0078e3a8dbb02eca098c0a88270e8c60f80bb181604141678c1518360d0c2098eb88b6f05c460b80bb181607141d18c1f09e2399408282d30b6e38941a2c005181a00c40178081010630541a28c208d6717dc66441718e7a02ec60581c50746307c2788005181a3994018802f002e165461481710102020c60a8c2105ae0d1625985f70502060422b41718176302c73281c50746307c27881051c49005e7958017080d00160b886b31852001460980bb181606f403f83a3183e399408280250052003416985b7068a037c0808c23092a504c70443458d6630a405d8c0b037a01fc1d18c1f00be399424884b3097212b43708c21184a308c3bd83c909e216cc20041718176302c0028c132826305c60d81710e7a001460986dd0746307c05d8c0b004a00a40068491092a037c61180ff17a2426c60741718e7a1acc6148005182602ec60581bd0746307c73281050062037416b8c1b182a0d0c1b283450dba05c424d84fb184218b422b46b3800a304c05d8c0b0dea305c39e86b28deb1bdc1d18c1f000a304c05d8c0b059e305460d81e306861cec37a8c250df307449d346f78746307c0028c130b2a02ec60586f72826160a37bc0bb1816001460986b3a8261bd22c1c3a3183e02ec6058105004a00a400680e103a2037c61184ab094e30943bb8c20800b0e8c60f80bb181604140128029005e00342c1800501c2074439e8c23182e0b4473f941d1d2e09042538c29184a0ce41258c21184e162c3bb40058b06001405d8c0b0d66306a313d3c3184500161d18c1f0176302c0128029005e003424884a3094212546148c2518460b6474b824101be03fc0028bd08b07189c61386f70e7a160a37bcc1b0c4e309c2d28c29073e1bd61d18c1f09461b7605d8c0b00fe06f40828e651c11189e60d815d0746307c05d8c0b004a00a400685c50c4e0b6436e8491092a037c61180ff212d1b7605d83a302ba171431382d90b6e302c359c1bd00fe017c73281050dba368c1cf8dfa8c4f49dc9c385b90cce048a1d1c3a3073e306a2fac4a9184516be05d8c0b005200340808c1b1cfe0d0c60943a3874612d461280bb181612440e284a9184607440828e65095e30840418e0889ff01c400382268877215c48e44138dda40aa1cfc0bb2816302a1a2c6f71c7e078c137c343044d02ee018839f18520d143fb80bb073e30a416c8c1318360b5c60a826f1dc50d0619d8c1884df02ec1cf8c2905b2304c0308119181a306c16b8c1506ca078c1698c170e7a0d0406e807f1cca041401887211c7e38c437a86db04de05c424d85e308750d1605d839f18520b6460982d7182a) (ReplayFast.packedGroup 6 0xdc039439f83ea2f440e893b480e7309c0fa8bd104a2092c6088c13007a01cc61490491c2208f63609418845710749e5407383ea2f4401e8005001a052425c8c23184a0744202841d27f60ce403940d7806e309c0fa8bd101ae304c1288c19182200f411e8c1f0b2a30a40a48c23083a08aa11ec589047a3244611423d83ea2f4401b8c2704a2304401e8589047a124425784b7184230a420982b1897a108c6518eb3078e4f2c30a86c10ede10e211ec1f517a200dc6138251182200f406b8c13183216242068c1d084608ae9e586c11c224eaa0e0c71d0d91035ea11803783ea2f440068885006e162406b8c1300d20e841218c110382307c2c58c29001216ca0e0c1f517a20e8c2fa40d7806e2214006858d0b1e30a460f82d3056100de01b81f500ce056a039c22b007a500201bc39f185217140fa8bd1001a121c01b8c130b7a01cc36b8c150382020470f8c1b1c7e38443608e5f03ea2f442128c1d1d8a1d9462e8c24806f121c1cf8c29110a07d45e8800d1cfe00dc60f841f01ae308c2538c21079202ec3bd86cb0486304401e807481af07442db8c60806f0b444428005001a201c25a8409184630942d7803701ae08f47ce45af83ea2f441688885001a201c61184270c6e4f2c365876d102e303a243c88503ea2f4400685af18260e8416882431822121c2db8c1f100e0e8c61145b783ea2f4401e880b1842129c2d9ca37184516be1cf8c2903ea2f4400682cb00e61b5c60a81c11c3e384436085af183e128c2c145af83ea2f44a0481f517a201c401f906280e70b2c44281f517a2003406e8491090e160c60f8807096a12bc6118c251842109c74280728b07107c356448783ea07021cfc88503ea2f44006800905a6308c06f81d1084e12dc2598c1f184239d43bd86cb0c4a07d62db8c27110a303c032800d073e305c12782491822306460981f5017202dc0e88c23001230a42c690490e4a1da460d833b25f507d61cf8c170492304c72385b7184e2214006839f182e121c9fb84910492304c60780650b0630a400481f50972308c60f8c250836163c0dd92be8b0716dc6138885001a0e7c60b848727ee12441248c1300c2093c6088c0f0b1a412471f93e1184e304c2c686130106231461084af0b79121e1cf8c170492304c2db8c27181e0ae416982cf1852306c60a858d03721d94842439f8b6e309c4428c0f00ca003439e85f9184603fc2c184a901be0ae41cf8c290b6609146098c1900c216341d885af090e4b54612873f0e86129471f8f290dbd16ce2db8c27073e30a431c888500ca17e461180ff001a160c25480df05721cf416d8c0f182216cc60992b5047230641df8c15055a0ec42d78081050a38e44188df10c3a24fa2d9c5b7184e18e415c8c0f0b1a077c1148e3f0e7e17021cfcc0f0b6e309c44280650bf2308c07f800d0b0612a406f8c1b03720eac16c8c1305ae30540f182b9000a306419d8727044e35f46068725031a1da41cf81828b0717e461180ff0e7a16dc6138885181e0194002800d183e188c2c18c29095a037c16c82d71826305460d808103c6387c1d581b920a21c9424d84a10e1e308461281d7031a225c60687271831160e2fc8c230b6e309c6078639058214f46128c190376160c97885b28c4703fc2db8c27110a0194006858f0b16304c61482d91c8917e66078c190762055c60581b70b6e309c322873d181e076438887430b83203c60d45838e7a303c2c182ec8b6f303c0ab8c0b036e09541268253182e304c6088c19279a0cfc84887250e1e16ce39e93d68b5f4f5460745ad892a105475544ff983e304c27f8c1103be4f7461490471c7e1cfc6078c8b0b070ec460c44ff857a018c0e88491000a00349dd8c29096612e46108c2501060f242d98e85257e1b7c3e786db0b1e37e43608e35184e10049fd833909fe4ee2062cc170c8a1cf425b84af1852308406281e903e230447d48c14818b12bc6108083096a309425b8c290c8a124439e80051d0a160c5e88c0f18320ec40628c8910d5160e213805d01060b0424890390ffe3ed401b83cb01ad0e8e1218c11007a0e8c25b84af185230841258c27084e18dc75984139e7e30721d1c3a10496507a1d0c00d073239fa1cfc3631e350e661218c11007a303c0808c2301c200141cc8d6304960e8460a8e8b184e30a49ff86cb084e1c8c605876d102e383c6124399a84604046118c0f1832501419c8243182201740708005001a109c72f86c10d8a369c60d83a9017e50841d08c2886bf154c2c24353807a0b0439e888d00e2304c36080691c8200341608f93111a305495a8c1282e33c440418c20829330640a48c17184e12b40b880c70192033407f8c0f17a20d4c6098399182a0d7ca0283b10e7a0e7c60e803f1d9642821cfc2bd0e7a0ce477c8c1103d601741d8800500b2489401a8c210796020c60f849b1be61b7c141876b1c7a09e21afcc171832303c5e88c1306be302c002800d02a10e660a48c171832309c0b88c0f01fe2f44256835318260d7c6058005001a0e6419c81508733052460b83b11bea208c39287550d4e0d821afc33f0ff50d4e60b8c0f0762033439e85a5048e18cc60885e31cba1cac3608d631b4e0ce4a028399183505c60b88c18868b0f2c8634171895a134460b873d001a14f46128c0f1d1a06ec1d88345182601840b8858906be)) (q (ReplayFast.packedGroup 6 0x16120a4d20702b504162eb85728207182413a860081af111c77440c981f602b2061c60f191902fe3348661069902f63068215216502ee0ca8df680ef0e241de406f81e63bca035c3851bb900de1e38fa0804b2a244568fb91535005e0299224801b181c78b400788e63f3a002c077000e038406480c703ea2f44002800d1636054419c80c3002e307c0128c17006e304c1a483471836306415f83a727c61b0436386c91b4e1d543a1836105d20bb40358c1103d23e6c60e8f130b9a01ba035c283074e0afc19c8007019a0a1460a81f104f20d8c1cd4037804a005c60f800703ea00dc05d8102806f009460b82bd03ea2f4400b8c1f000a00340a880c30672001c070822d277a160c70880bd184e1b047548c0e804b306c0038017183e0014006815101860ce407081f517a2009460982c91df23044035858f006d01ae00380e103ea2f441648c0f03720404611841d087500de1288c26804b001c60781b9002e307c0fa8bd10202308c20e8005001a054419c80e100ba0e6460c858907524fc461093f30a1e1b043628c291b4e02fca104017800a00340fa8bd102a2030c00380cf1e42005c081929d27cd005e002800d02a2001c07080cf03ea2f4408093db21b9001e01b8c1f0292001c25a9356800f05240038e2d1815001e0828c2301ae00dc60f806b002e009460982bd03ea2f44002800d02a20ce40b886c11c2237d4113822d182a001c2c480891eee103406f8c21183a0b5c1588c2882e304146118037183e07d45e8932f1d9105260828c2301ae00dc60f8017004a304c15e81f517a21cf40a48c1d007e108c3ff8857010608ba0a4c037183e0f2c01b8c1f081600dc60f84af1842020c207858902e1041608281491842020c0b88017004a304c15e873d0292308404181f517a2017406b8037183e16246c2935f183905c606b8017004a304c15e81f517a21cf402e8e9a820b041460d4149806e4f3a06bc077000a003406b4037800a003401b807701af030c0a840c5894e35aa01bc037184603149e28c0e818b00946098037184602ec00b82bd03ea2f4439e8005001a01dc0a88339277902ee2ca858f029230a203bcc0b03ea425a01bc3f9002e009460982bd03ea2f4439e800d276e13fc20e849518521ab42c48037182a022416b80df00ce302c716817100ed00de01b8c1a80ef017403b4037804a304c0f181f517a2107400b802518260af439e87f5004a0d046094025802e0b6c0fa8bd1006e0b6461480c5184600947388c1e804b0314611803718360b5460a82b901ba005c0fa8bd1004a49b460e803f084602ea012c03705b230a400b80c51846306c16a8c1505721cf40fa8bd1184e109c06b823918223ddc01241058372303a06bc08100ba00f414281e100e21b043648e410e863e4c13580d705d20e5430b87ce818b00dc16a8c1505b230a400b873d03ea2f440628c270c7204146088e3901ae178c2f2873f18421b148bb8f191839041600b8037018a309c01281f517a2306c16c8c290e7a08e47bb8c19183e041420f87430ef100960f4801703ea2f4401b82d5182a0b6461480dd01a601a40028c210bca009478c8c1d00b200d41e583d1183e180c20f858b04722a42062c03705aa305460d82d91852005c0628c1f0b523ddc0e88c20818b00dc16a8c150102306c16c8c290572005c39e81f517a2017425180c5045230848bb83cd08d6360c2f192b107e24ecc02c86df18221cbc7c94229806e306c16a8c1505b230a400b81d18e7a0b6c2f2824718320e9c39540c5806e306c16a8c150572005c0fa8bd1183a00fc20c80bb8e7a07d45e8824700e2306460886c9074e0a14841403780d2003401b8c231c4e308406280bb183d031601b8c2300d2003425480df005a221461385a91df902ee01b8c2300d2003405d8c2509564ad406f8c15110a052461485e5110a05246148c270956005c0fa8bd127520d4ca0b40bb806e308c00b81f517a202ec20f8c27029230a474282c10e7a07d45e8805d1e4e1b04123940c8177126c0418037184601a400b873d03ea2f4405d8c27029230a41608e850ffe00f4a0b40bb8792005c39e81f517a2003444280df095a30a470380ba806f01a400b873d05b607d45e8805d001a00dc61388850c8a037c24880c5183e177461484b9096630946108e85010630646b38c1a806f00dc60f801705b607d45e88e71125e30a206bc2bb278d00de00b873d03ea2f4402e85a9048e3e2c6088c25007a125c01b8c2905823a147bb8c210106386a01bc01703ea2f4412383fb1821005e1148c23182e005c03580d7006e309c00682510496304460981d10d823844a019049182a30a425b86d683a307d45e881d11cb908a660b801700d6035c01b8c2703ea2f440068149095230a436b8c15058e092c60981e304a208a46088e11007a08f2039c4d10a7e3b3200bc037184e450c1cf8073183e07d45e88017184235ac60e8419183e00dc6138073073e005c6108d6b183a0f140a483a11851005e0fa8bd118b2005a1d0ce1d2185005e0418037073e052461482cb183e128c06b81f517a2001400686ad2752309460781bb123a005c19c93fa873f307c06b8c23073e30840fa8bd11cea1dec365841d03a2397a1cfcc2300e600340458e7f1826307c0e881f517a20e7c61482d301be380c60d439f85960e7a039cc1f01ae) (ReplayFast.packedGroup 6 0x390e1028e429d0329fc85d8a8e9cff006c27092bd006917ce28d852f0cce198428885f31ce1158600d85609cf74cc453f4e75826239b2738c52f0d3d39b600d921699fb14cc7734cb18c5a1a82656c6a30cc6146c75f851090db18a4811484f803604ec91b47f58a923f2a377c6ef109e32b465841db843a183491c41d5843a0ada05bc1db016e0752033c41919f901961f285450fe9006e436806700ca056c7368fd3003539b61c2886c8527025c1494e658cde181434d4e5b892a100272bc4fb089d349630a876a91ab0e3c055860f056d21d60dd81d290db21b435488d490db21d4353886c996b0cf419d8cb4997732ec692456d8a8a171c2b641f58fa21f6c3ac87390e9e07d2727c66d06e24ba26aec5bf00493566259869e98133f047c5869e96372c6c6048d591ab931ee1238b46987b17ec30082d725d12c6e61e8b1b180d30c66188c7a98873c343ba85211c952a2e5458aed21f22bda618cc43032a063c6184e4798ce06546794e458d260f02720c097000938f61f983ef1c77182c83d4e3993361a9c4cc4e2d8d4e2a4a606c73b02523032714ce2914761a9c51e4e298d521aac54d45098a1212c470a40378f0e00da710c87110f1387653586ab15dd386e21a9150813b124c22e84c51c9e0272707c4351ea138263538a689c0f1f5c40c9088949b13645264e038062225a50ac6a7142937de33684e189c237da6fcc52306c937de26f80349beb280453a8393145d37ce35486a7148d37c61c383bc9bcb126431f84ca9a0b045c86d4cc7a1b64e4c2c24cab89023c7a654c5531a09329629786a4837f2b6c1fe8af4837b06fc0de81b70386331a0dfcca5036a06fc6554ca5995232926eac38104ea396a16ac2d506f5371e25992a890f7022443d4dbd819a03747c24da99cae1a322e4c5c922ad369e1be8372909f0cfc4274cbb867e32ea6c2c12f034d35f628d852d0a2935e62418e7a9ad700ec8504d678716084419b4d4d81020aec36d439f87ce443c1cf4d45891642f42424d4189b2059c3264d2d9b664abc2144d05842a05c2625c5cb0a8a312a664c683198b14bc3514caf871e0e1c47f86ab1251329e31285c2875f059c72687450e9a1d643828da9075e3792651c54523c50d0634c8697068132360e581868553087c1c7829f05523e547b98ee891b7300471488da991718a478b4c89803a4bb2630c085055931760188023027931660b384d71baa0daa620c0591cd92386470835d11e1082e1058213006930a607882e925e20762613cdb1272530963558a2e984741646ec4c21a6b2265260fc75b06d930761c9836a959743f45654c1b888e427a60cc6990d2e16141af92c491eb286447a812912fd25b64b689a114920d5c4f142c585920b146884c179e1a095a60acd6304820b649584c1392aa1442608c4ed181f3fac38e4c0d9fd60c9a605c6291f55300e31385168f071e0c2144bd1a30a371a411c1b5104505be0da816e84df0b241374b1b8836300a55dc4431e452a461c08cc4951302049844a518bbe4b22013c565004d1d5e22d87568877148421d4143892a050a51bc1011dd526f628d936893771564987497395764c9a4b5c03925ed09f60c7827c927f14847a0492f8c0a3b9248ec0fb266d22be3388e20915b0c5491f488d89223512435d0ed224905fe29b817e90b7367c778848a90af25cc90189ae906306dc0ec482381ca4dfa407c77b0d963a2a406c383071e49523fdc5450b921fea405d0e11b651ffe30790348ff71d946d942c389a63dfc16147f787fa37223fac7651f1d1e2e341911d062242fa3c2c12523b91de611d834a8eef183c7a34773a34e0f843d687811abd1dae4dd89bc8ed317242a283e722061d967ef87ac8eab15142e585968e7b18341c382f522251cee09484ec832f04a40cb472f87da0fcc0298d968e5b15bc802871c8e571cac4c989bf06b625e2395c72b13aa0d74500472b86ae0d6453a46ed867e40bc37690cc8e4f14dc351472582360c6a391c05707e51c7618183268d5f44d444141e383c61aba326c4350c9a179a388c16706d51bee303903486bf18141af46f9860e201237bc2050fa61d1c9a6856e8deb02fc2dd46ef9a0234141a18cae8dc347d453e83e315391b7e17d83c08dbb06dc0e946d78a8a19ec32b4385870a0eea364c6810a6618bc34f46ad8b92329a176c4b105d9189e0c181890396144201bc49f006d18961eb840a8c4700bc01991931ea60fca30ec1291e65185e34086a28c0712747d245f9835a013c0d545f59e1e4aca2eec08310b5170602e90b88b6f09948c545b38bd23f841b445af822606122c1c04f2221143e02780ae89ff0f5c20744af9eda0cd2209c601056a12cc81f4025804a435420985d70ba22b9a209d0d508262bba243c531248d10ee32c8ecc8827159486a8a50881300cc13c827f05ae4312202d1d70add0fee304827507020ad21d1d3050d350e861c5923306690e7e1f3856c87371a5c2c24399861204e41994365871e06aa1a9c5810d2e3bd21a4cd411a5a0d9466f43478716084477a4341891e122c176c3cd08ad0b56846837280d3022c03482d9223d0b1e34c83ba8587198c335834e856319bc834423d87fa1672117c60f09a108a621a8f391cb1089e161908483eb0c0c102932304ca20d40c9832683e304a482c84ec83a319c494741718c1a))) (q (q (ReplayFast.packedGroup 6 0x42e62a0901d0d3232ac15a4f338cee19d43548a5886a70d4c34185c51f4a3ccc11b9266a0571aa435391a51c513cce3418fa50d4208dc169825e9dbb1aa4502462f87d24db21a9c6f50b8a1544317821906a518be37a91730c6218bc442905901be1714341823b20aa1544337911b00f63ccc45688c72056420476e880707964a142bf8f53260e436c3458c37202f1a9c80b509f946a176452d509ba5623b3c315844e9be30bc46f8509780a201540d850638aa241541e5917086ab1a0c1aa82371f49265e3059062915722ac2e68996915726642e889b68bd7099499188ab0bd5424616b8fbca11b148c6dc508589c21442841c2191de93c7617a80769e37267c3b5843513590f3e8408f1b1e3a0f3c1888c3ca103086c107803483ab18340ea45318a3614c42a05069829e0d2a831c8850b8a161c1f48e7aa0b31a0c50450538a361a6a828c01f016117fe2fc80b125d507e60fc85fea097300c08985168a17142c3365047879645ba2dec5bd0b7612d494c503f8d5229b281cc11303111bd637a90358bae01ca819c6a914b540be80d84b9207540ae80d903b077e402c25c82d301bd407e3548992a02f1aa447e4fa993460d7452946f58dea00927bfcfa91c991bd644285c51fd61bd4364901b077e14d47bf500b85f60efa37ac23f0dea0efa7ffc13f09f11bd634282d30de90c5618a927a9fd71a9c7f0c6a914d111262968511137a4074224844b22093f7e25c8f189f9f18c431780de9eaf137c7ab4dc389aa04a46e14399842e0e627e6c38124993f2e26b91f71c99074629081d09e2f00f484c4a9395263c5a7e4c3070ec709943b14fbb9f9a09fa7dac2650bd93eae18086ac8ec710d426c816721ee141a32bc7630cad3ea60b391ac9f4b4bd43504fa18fa21f748ed4f9d89b24cd27cdc2ef05ee037a7cad2dd0a813e460b982f09eff0bec06f4f5b8a6a18cc3524f539412062a7a6d001014611fc80e85330a6a037c17990169e97062c9754f418c5235ea79cd3710c493cce12c93f704b93cae333866b194d3a5617d8e949e5303342684f278e62061418c917880e701cc9408e289e471a9c3704cad8a5e32b243dc0f90165006e00d887a9bef006c6fb44e180361382105c01b04150e8600d83a08c47006c311455d80361572713c01b1c4d005e00d80169e3b006c7cd4f1b80364aea004c01b00113c6600d936a9e1f006c7a64e9580363a5218bc01b062d0bc600d82f09dc7006c9654ecb80364892759c01b24653aae00d92089d4f006c9184e9b8036489a747c01b24013a3600d91869cf7006c7a9481b8036206a06fc01b01bd00d600d80349c371fa43ef4dad86164a5a0e8c60f03a1355e2b08f3c9aab14bc7ad4d3d94760d744cc4acb8a5e261478e85149527367c2e14a8f9e9639c2507c2ff066524fe2a2867b22d522fe75385148acf4b7480e40739d66159c74788bf141e38a4297901b13be0c1c49f87790c2e2a549428545099a1a8c03986a50cc6252430989851eb605747f18a98941f159c2978e290d4e22fc7478eb30ace406c4ee8307127e1de430b8a93250a151426686a300e6198c3528947130a3d6c309815d1fc62a5a45fd33d1d1e159c29788bf15361b845074a79a292466a507ca810c2e1fec54948bf8ace14bc80d8e8f1d661a9c53c8e8113be0c1c45f8617004922fe28d852f117e408c436861315320fdc8e0842f09a6144245fc52f2036277c54a85450cfa37f426a8a828ef3196466245d38a8a3eec7c145c9840a04a46ec87ad0f621f5c3a783270652194c89845698ab249f21b5cf5f06d5159e99e8e290b9215a401286810ace2a1c5098a8f09ae0e145658d3d129208145074567804a22142e28e8d0ba62a1426b838515963cc44a382050ef227741ac88bf2392159c877477980361a0480d903b07764de43bc92950c5236bc76281cd24123c922b4ce290b923a3c7598569150e2a6c26b838513360c0c69e8949040a3554507c3bb0d460e242938a0e9aab19cc3408a950a8a45aa507c9051cf6059c5074d3d870e35c400d8659070e222435185350a664d2a2b4ce291d1e3acc1c286a7150a266426b856913ba406c29383bb070e0e244a38903040a059c0948a0f8a0640cc38e456989ae19e41ac91f90d1a36a440985691ecd282e7e98902941314d435149bb847626ea1b3c547086a135c1f38e1b2206404c3d6836721e11afe21a83f68b933aac2e4933c8d0f05a40b58e0c8b933b2c2e4868114123a3c1f38a0b150a2a5c54d84d70a8e1aa451d86bf0d0e47ac80981fd05fe0c0c6d689988d7f10d41f386be94173a6c00d8ecb07da172474783e71416221454584350d92114c32086430c6a355469e8d5725ba0022505c3e7141610d480f83f70c76402a505c6a715311afe35f91a307ed28265078a0b1412284450984d70ba647022e4ce8f07ce3b8c5428a9715362a4c26b85c89d973ae4755933d004a3a3c77183e7150a3b2c5494ee39dc60f9c2b691f11d353c1601791d09d673acc5084efd82ce025c0cd4ee78cc638542848ee69df3025c0b38ffe9de712f44c84ee5a3561e4a771c6a715293b2e8f8906e9d931a5c1dd4eb98d024202759c6a714253aae53c86a714ed3aa65428e9b8d4e2a1a74bc6a714f93a3e5478e8d8d4e2a32081c27522c2040a742c0b51a0601441af4db58e5e36d2741cfeb2205) (ReplayFast.packedGroup 6 0x40e1c081029c7700f48504abb8a3a2aea317c5550c5d38b603093be82bf01fc0af40e7857a039a209c4130bf9177603185dc8b8303b42e04e1981b24a22457cfd5115d188e01086229c1f03c4826406f837601ba6f5c427268d30be3048c2e9bc714748654db981da38620ebc1bb03ad17462e892b6862f461418b47f58cf61fd26a7c6a90d4e29a437b92149a071a9c80f4cc18602378c3464c979a86352420a8d4e990f177c8cf4c658bbe319262ac60b0b0131263318f2a988b0adc15a8c3385de0a02578c2ef04b1294657885df0aa208648d8907b0d2a1a5c7f08a511b424b1c19b866b061a0c3c09c8ecb20960eec2ef907b0c16049435185270d4e1aa453291e514e2383c5234c139caa4a32578c3850d4e076c3548a6914e22b9e5298a5b09aa40840394a4d9d561502525ca4d149529ee7598a7a959f148c932811325d505261c48148952f1a046624a85860e4c8253dcee3005e39b253bc37f1cea435a508d29307792836255928284e30c044e0417d870200c400f83171d1a09c40be80de93d74e8412f498f8a923f8a4bbcc491866311466049638a9210d44ed4947860e3f8a480c6792271235633a88d4909f135c7f945d18ba20d641ad898e8ba327441ae89768b9b174410b820d0b9917461c68f03066e04ec75945cd871a213c75983308b0f015401a43cf8ca215c20edc5c5159e161c01281db159e161c0128219245e0f3c56780250b0e19c42e289010ba217344a38a9712c629dc04b868b1c5237ac33586650cd20c2c7dd91b1142228324b1c0250432265c1878deb1c5117465678e2d079f2b3c01285870b8a0f3c0edc38b03b50f3e5678587004a3f842ec85d1159e258c4918587004a2bc44f58aa9012e17143548a6d1bd619a4185830d23620f3c13f868b1423340c62a49eb8bb2174410c8997061e37ac81f49db860e3ed246ac6770cf227aa455c7350521161e56785c514222b9c03988ab14f6183410a858707be276c48088d505ea38a246ac38f0c1a23524edcacf13b60c041ac8a848ccf146c3334ae794222b3c1a985c50bae17642e88ae7136e27e4560866f0c1a08541ac83010b0e0f7c54289230a4636e481f4a858252449a46ac8d5056e029c9384a11959e22ac6098a11159e29ec6438acf13b60d6403989011c5a4b442e68e290e8a2a5c1be8cad208a427c6e88941150a05746b68a7698272b3c4558a11159e304c643cfd32055304e2ec83530ba227e418083591582175c5738923025240ac893837d07c2427c5544901920217344814a11959e22ac6438acf142229ec5678a0d00e638a456789db06020d6429183530b8a0e2471685cd128e2a5c84f8e3b0712427c2919127064a308c1ef874b0e8a2a1439a87590cce468460946678cc2199a508cc87159e29ec5678a0d13b60d6471685cd120628445404a0d879e173450649db86a6276c2e689dc990f321c56788aa990f17442ec85d7159e0d4c64b8523190e0d641808ae715821aa45368389213e2aa41f091271c77049493281ab24e649a2643c5d10bb22b3c6434c978ba217645678c9706b2248c1e78ac114222b4a64bc5d10bb2321e1a989f894f729ec2e68a7c980b0df43409045195a1a8c3508bff83963c9a464cc8711922ffc2108c0497e3059c9914acf931a02f45f88e9717e226342e285d9159e086483d86a91d92294a567cbf10bb247947e98bf10bb2253c4d1835313ce0d64562898d121e2b3c0fe91370e961cd43408c97153a025c148826304ca28648228da7195a1a8c18c81cb0309325e340894f1346279c0fe91370e8a1d643a5873506022b142a8866f110a1714305862f0a4240948408a19249e48b4132836d2712325a5f8cbf11c7638a284fc66f1fcf182c6b74bf197e2263410c8e3b0b8a26345f885d9233e41ec30591930d521a2c90a922f1fcd3fc66628f529fcf291c5388d0311fa025c6d0827f140a31561328c549fc308649174e3b870a2fc2632c2191c752fc65f88e2917e226341a985c50bb21cac7f08c6517e2176480f4c658bb226342a883530b8a1aa44ea83011fce07f489b874d0f5e31946d9909e9fcf148c8cf907b07be1a5c3059127024a06ac0ae8f1514b6014c7ba84d51b664a1480e87a71fce29927f0d01f0e56154435489d511fa0c04094912718cb0f7c1f0936d148d2fc67e98bf098270994991829102ba02349754bf197e20d4c71c86a713ba240c1ac812925a21d343d78f8115012fc64c6866f17e20e242918ec90d352fc62ec8681131a19bc1a9868b182623944958acf04362fc44cf80b507c2025c9408c6525b20fba5f8c20f0d9224ac3b586810aa219bc2e2860b26da18bc6b7837d12fe09fc132840b20c609145f8841f1a55304e2e28353131a17643458551159e07f460991370e9a1ebc7f085510b8a0f7c764857e9fc318746d98914982723bc30e83df07c24db44f04acf8b8a3b2483d4a298a36300a4c6c0730bae17647f080730bb2175c55e8acf0bb2175c9408a250bb2175c1a9898d14520e144d94a2994223f4c48f4a11a52204a47f8498d870a27d24bad0ed12ea0d6c4c649f593ea26ca37ac55d0b750f3e51485d114210d4e37a88850b8a0d4c2a9860521be24bc98a915f0aa619bc34183cf245a05349b78314879f18142a9866f079d251e2e885cd128d199e333852f182639c285dc38f0561)) (q (ReplayFast.packedGroup 6 0x3a2c5ea90b517ad2f565f9942117ed2f4e5e986a70d5227545aa8def11fa059c6154bd398c6314461690a317a501d603a804304121c5c3618e8b17f62fb45f08bfd1ca22f6a03acc7917aa31c420e807492fb1a64316869d219a1502204c3d712fa10226e7c6a70d5227545aa8a6511fa0c1c6e74fd18d4e1aa42318a469cab39548554f278cd6199461e8e6d25ca1a8a204c3d704320e14221908b232636c4204833300ae3a342b0cecb04f218b44194409870a110c1eb82192116464c6d885530ce219ac332904d00ae01347e890a086971584204803482a7115492a81530695366634182370699280e2b08a030cda00cc6cc4edd86a2054e0a982569407158401a902d0bf6180431682788ecb059c67145cda3ca29948e28a4687af280c1cc83090ce21a0c2e6823b14a218a42ac90410b862a4c1eb869714f517362e68a0306a60e1435386a91fd629945298a6d0a8a479c3b290b69cff1a9c354864b1e4e3faa2e6ccc9140505e6291852f201a05e42e68033004639fa501c3851fd60e142218eb900e61a9c3548a6d14b6280c5294b558d4e3b7249dc93b16a93df67be92dd250943e61bf907c801b181c3408629001a367c2b450f78a5e355689e8d54a09714bc28d904b1cfd41f63038d6e99f3157c340862907ae41f412385b897cf0dd487885ae80cf2f9c67c842300cd43c606c827b06e5121e24380de9d633ddc75885faa1df037412050dd8ce20dfc85750d58a7a43360e78eaaa19742bc29e846d0a21431e199830d05a1430e6c98775119134e692b82fc99eb33d469c83b11a7d42fe10c85df21bd2a2e545857280eb00f403a50a182a2056a7ddc30f03623eec0d580b10196062a3d2c17b0a3e137c22685168adf15142cb87a50add422e10c835e9867157c204c4091e552f8e93981b0843b3f14108821d0c1a418494b830d0cca19ac6198be29cd339a41305061a4f20aba82bd05720c22afa545cfb715153f1610b8fc485a30984168825ca0f7181c7748e3f0bf541861f083e5154d415e1f183e5153d41361af86051d9630f2825c51b221140fe3038d929fa303640658fd0a03317945454ff381b23f544f5c5e113d53eee1858eb308123eea7eac0d901960bf27e8c2fd229d24fe26c893e9f7719a47958eb29f6b11345144f6d94c645942f34f2b888a3ba277bc3e71591263e30a898e9da33ddc77b8832919312147bb88c89d2f00c41f94e698b4a095a6a5cd9f1f8220ca2c6ce6917dd162e2c5858d0b1e352a2c5cd190b16348a746c35f1d963b3a734cd19083a347271fc2d704f12f8e3068be28383169c312407580ea07041044df78ce23da41858df69af31a9c4f042f981da0af4174873f0d8a38fc17c4be3866e04e46d08671043a075415780af019a39a25eecfd119852c6e07581d89193232458d4bd797ae2f8c7688bdc9aeb3af476c800481cf077c073933e998310d48cc4c1f87fa13041f0930c96ef39f48d18e8895cf0b4c3194a618f2a296626083e11ff9293e1f291c31f1d1dce26087729497173c2608a4187c234b251dc6750cee2962413c1fd0521110e22189d48fa70b64350433584323db47b2421d87160cd4413821d20ae0cbc09c87d2947315442ef936c946b15249514a3386ba272a507c3a70519280e1f287fa937b19442754443888643aa4c5c5430b090e86044808505690cd610e860f066a0e843349190874308744138335074219a410f44af9bb242dc09283df095d261e5298a3b148e38ac53244438d52110a4bec2191b41166e08481e28887262c33c89870886076c52886a71c52294c52d8a6d09aa25f42a483fd0f6a1f7c2cd833f09f1262e33c89870886076c3538a5314b61a34409897d94a20864536854912f9110e221867903b61a9c395899314a623f43468de125a1261e70481db0d4e2b9a4bec7a909aa3e044028125141d17ae52b8a4a8887148c2f58137071a0cc491790d71b9a06c40d590970cd61994334830f1d663e340ad80f71ace02c45288f53088626f42088d7907b917ae2f5835926b124f6353872a8fa70fa475945eb8fa63f840ed87d3268619e43468813127a280c4c3860b22da25f42f587a90e8e19e452b88050a8615244c590b707be1a9c2c2910b1325262e4c58a6106461fa60fe90b28bd7076c33c868d10261fa43ad85230a5e1a9c90a8993140a44342f5498783b64d0c33c868d102624f43d48a3320c225f45bb8679152e261a519ca570d4e139c71483e1148d280e2918df9071e021c51a81b0930f1ea426a88050a9228e48d38a44927b19e4346812510261d1c3d490031e551f4e33c81db127a1a3440987d300e644bc704493d8a4619e40ed898714820e340d5815d1466293c013868d140624f44098307183d29060ed8679130e28cc34688130e8e3a32519cf871aea28cc52749878cf2049409b8cc1130d28d604687910cf218347c380a7042a3ed451a8a5b14820f8474b4fb58f5213546d9908b0a863c3c402817712f928ce51f901914653cae7c089888d7f0f9c35f497d860225f2793ca5314f2291a061c88b1d96030a37cc5490df1275635486a713a93b8e04b8e97898211a249eca0304ca24f24bec30712f93a36527893d2392261a73dc41917f10b46168824094ef0c2c53b417d805205f26f2c0f51bc9188e015862283af03cc0eb4e758c5e39ea736c6651989) (q (ReplayFast.packedGroup 6 0x2f9c2978f56835f19c405a90f9026104e6098837f213e02d2098c131026e02d4098838d06620c3c33285250271064e18781399fe206aa098c0b50ce204c41c58d70826301d41c2867102720c2434190591992061c43c8e2909fe083409881af004a17840c9420da0b20e641848d990d0602d43388ddd1eca1a5c2908eab00e6178476990c2835f01d41cc8309016a0e1433882190c1606b443c8f0e835b39542c24139816a01d41c281ad035e147455d8139041a085c297900d21ee39b474784e10ac6261428892fd02ba10bc339817904621aac4a28a6b13ae29bc5398545060e18547f1423195ea2b6c564896915de280457b84d50a8a276a0bccc25140d04e605a81af157614740d6838502f204e4098852f201a05642a080350bc23fcc755823104b905e60d685e102f106fe4948a2f1bea28043888ae4835f01d40d6838500e600940d786ab14d629bc52e806514a906be5648aef07ca06ba0bcc333061a19943e98385218e096403d8178835b02d410c81ad037e147409881390c1614bc8068f0f0a821614235913d1bc506fe05a860b070a086403a86710a42427c0d6813902620cac4cb81bf0b0a273478741bf87be06fc0d7832f0d5623fc4eb8a6f140e299c539830702ce263a19ad15509d50cbe1ef81af26c2280c3398e290d5629bc52e8a5507fa08766968ded1b9106be4948adb145e37d45648a01035e2b920dfc9351272237c4a2895112ae256c1c981af9b66059c1b541ad816a182c10c86711eca0cd433586650cd20c3418783e907d6413438a419383261aac4948a2f15ca06fc3b2419391fe29bc52e8a0714ce059c1fe8ce282f33bac350413b87d61612099c021015902d605a81330616221a099c0b525b605e405a838d0ce2487c09990830c2104ce33880b5071a487c0bc813304321842099c0b50a460e343388337065e04ec0998665061a1f4c7f8869b035e06b20bcc0b50a460e343388179243e182409b8192835f49cc153825683270e341988337042e06ba05ac193016a0c2c94b8da1043208341bf8671043a0dd487881810c220e8a10ec0b50326368410b820d1ed2412a0c9c0b51b420c2c94b90d706fe44ac10c8075070a1e2c09883ed032606140ac8ff284230ff42b74153a0ae3a0205ac153016a01d41cd834704220e2c94b821d061a39b481c86ee895f1a5c60c8585010e3c3a1cdc0b52632054c03a84af199240e442e8683061204c409c80750ce23bfc0c9821921063c3c1cd44af80ea054c1c280b50e36096a0a9c0b502a64a5c7369039061a08441a38075095e1bbe1f685e103263c3416844af82a618241c592971cda02d403a8139068e08448308263070a437c2e284af0dde29d2257c6ab15ca28045178ac9095e3d7c6b2415382a602d438dc52f0a363df489f4193832601ca2b0cef71561054e03a80b5027204c40a99039263201cc1f68193a0ae00942f08c6d17a633840c88cfa82a7422c53d91930ac102d60a98cc902a60c24341839903f6359c05a8f650325054e03a81530e3622546b38bd4912b08647b283370cd61994334830f0d2e1a642c28c03079a11448d48d588e37359c38d8153912a33246b388950d0607ec0a98399016a064e03a83ed00e61784012905717a6327c670819318d9225644a8d6700ea2f56039905707da178401280b3193e31b45e9819519f52f4e49289171222019449048959ace19c42a9860521163c9c7b248658c0217ec3168fbc90bb234c41688651096225442e88b68e370e1403a825b8e361aac12d4a7ba116294684d83cd1d9d25f661d8c8300091f4e3e982408e4f13646fe471b928a23fc4eb8a4914ba281c5338fc914e51c6675a908e8e2f1aac537425b95ee2ac45008adb12d224a45728fc9145d02ce895887b0eea02cc05a825b019a00841204715806a034c7d246ef94de292452e8a3d14ce307c52a44099af61a821ebc699030e072c7ca4233996209e20d7c1af1f7508ae0c581cb0d49082601180210c5a18ac13c844f0c0107eea0a818683ab25a4355894480eb01d41c2834708863ae403a838b04220cbc1868d6703aa0d1c2f0815905a1079e354893a83ab01d41c283470886182462d908b03aa0fa41f58eb3252d075603a8211070a0d1c22186092116316c1c581fb00ae36841978665061a0c3c60a8e8d1d96098c419862b1fc207547cd87270d4e373c7af81e683ab0e2c1088c1703a907ee6b3807483cf1aa44c3407587ae01d485f8a5080eb0f5c10c81fb03ce01d484186990d2e0c247818f63041216142aa8cc921f6013c06480ad090a033c872420987ae086403a8f6303f60c2409883e900ae0e1433882090d0619b466484e283f70f5c10c80751ec6420c34b838503f616141cc8131041321c478741fb80ea1a0c1eb82191ec60c243388c1283cf0f5c10c80751ec6420c34b83091e0636841c2867126c2422c2a9815307d21a0c02b866d245a0d2c1198edd03f6138c69c88930202306a0a9c2191ec6422c02b8da10262464c0a98e8c80eb0f5c10c8da107ae10240f38074837b00f41154075870a110c1eb908b08120fac9b083e91d663d94098834b03ba29ec10c85530c0a3ac42b28671063a05640aa90f7207239544be8f9f0bf6358c235847304ae34e407080750dde275203ac1bd17b201d45e9807d0086082438a871b0e321c5c373870f0d86) (ReplayFast.packedGroup 6 0xbec1304a7b81fe134253bd08910261ea41d282090bc201cc68580b318ce010c6798a77036e06d465c8f8d19bd29de6338cf301ca076438686c50dca1bac75e8bf902ae056465c8c9b020e05147238ed5234e04b2535c2fb05e64df406f49878aca261a2afc55f1e551a1e03f86868553154c1544a3b81e6362a032c5d500c915662ac8c0a946b18cc97a84b30972198c9144a29a2321a7a510c5351be1280e13a8a9110d127f61028faa934f1a9c4d94487a002148c2248486932f09d408193751f9a12cc7c8498fa00a41ca4c3c3e300e5244e1609026921b4dc48164209832602f40a4c149032608241c542798d4e09e23b2c3831f110e2e2ef8765047645cc12e80fd1dd5064e1c5819312170e3c481c60d0cde487a0c9c0750412064c1c581492432332435386a912061e9c4c349079d9642120c9c90703260522483c38b014f19bc302925a80b7029c02d49038d4e43ac354864b16aa17ac4c98895946a29b2215c69f1e1240721aacf330d19048e1c1831102ee04bc0a68d6902450276074809c85ab1a0c188903b06aa3e940a682d705a90a060278280871708240a48075071622542158879119e1a9c87590170d522d546648993148e29b453283030a92059c8fe89410fda46da467c3810f1733243c5442b841247f403a820902920e2c30688cf06be0f7c2a9833907361a9c80b86a916aa416452d899314da0c0c6d98129181a1eb43d387810f663ac46d88c271c52060c1fe8d5f187e10ac64280ef1c01233e1fd835e919b13549514895841201d41cd88878d4e405c3548a5309fe264a1c5c38b0412052466486a7242a38a487590170d52261c5298a4714ca1eb41f08097086a3daa43cc6770cea28ec1ae89a690bb0554937438b8292064c0a4835f1b6219bc188868319920e2a104c20902920efc341903b05a6217497a4715a0a21c522ffc523071217fa42ec6850bbe08ec8318c868fe748b466347858d4e233a3b2c5df191d1c6e0ac8be28e2b148c5678f4a8ddf36647d242099e6205249408193999208220a4c1490956064a0a4c193029201d43378605211a24f20a4c193029212ae7e98442829318140a481930cde42344ea4149832619bc0a4838f0c1a487a0a4c6a70956064c38a8443073619e434688130e8e01d43779003024a499493981250a460522377c3890f7a1ea429186ee8957064c38a8443073619e434688130a4601d49428cad0e360494353875b0e8e400c255471b8a4649949398148895724ac3b5897f04ca12ac0ae832f15951bbe4d6899f13461bbc3b54715832619bc3028715243e0e0c10447158c0a064c337908d06be14bc1ef839b0cf21a3440987910a461a8c331901d0a2212f42178fd08e23288485b8a188ddf46543c28dd88d7b1a9c4cf44ff8252193c84a868c89c31af434644af825247dc968419389fe064c30690e90e7a02f4225c2f51e1a358c12b41938d4e13fc0c980750736112c37786df095e138236fca9d13c21b7c48346ef93ba29f448186df86b24b446f0908889c313844fe89e711de24cc4f883e1086a42dc315d197224513861ac908910261d1c3ad87a920064a0447a84e1121e083471144e182522adc5628bf1129d112e4d188e51256267c4cc83e1089626a48d387ad250a1e5425e8ffc8897267c4d68ee5089512be28d8cad0a5e4a146de92dd117e44148bb8e270062008c25786de889724ac78d9122832713fc9b0835f0c56437c2ef9193182a36c465684e10a3614bc0c9804d08964a1412b81011f09195e12a83be8c5713fc940820888270e0413a84128adf1fcc75e4563857e0eac61444e19b62464c1f784e11f690fee617805307f5156e5608ab307fa29f227fc44306be0f7c03a839b0d4e1cac84488130f5209e63548a5b1b66294a104c60506be154c8c98db1071a18b410482791d1912ae79b836d060e25e2140d0610a1e0334140439b8b8a437c0ed4399953e025c4a84393836623321c6d2b1106609e406e903c835b182c0d6438b8c0a154c0d641f39e0a07ca1bfca17086a288a13fc23304fd0dae34180d91f490d1e3538a6c866f18a49584333a6c2096a198c53d0d45075690a81d4865f12b425586a486571564549430f9f42330a184ca4914e610d4533425b8c5a18ac06f423182ce436210cc36d1e5a085e1318211885e3b3a106c20d12161364486420d89ae135448941d18d56275a0dfc1bf13de19ec4fd41bf8cfa19fc56a41af92ae025c55141938a5e44f451441378b8a24bc0ed40b581b2036c7ad4075816a1a0403a830b06fe3da43388dad14ee221c7e28da121ae00cc2ad8cf91bee2f9a03ac075016a1a14184823b069901d603a838d035e148405a8681110e04dc0c94075835e02d40e88075070a319454b800d02f238740df86ab128a23fc4eb8a5d14ce29cc2f5826502ce0c1c33f85470cad06fe5008adb15ee2b240df830709aa19fc2a38eb4835f0e1405a8075041a02f475c8a97035d083605a86711d722a5c106838d243e3f84308420d80ea0e1405a8eb904b506be70e81af0d5628bc5008adb15ee2b242b083070cfe47ca0d7c9d7149229745038a6714e6295433f8366827319ec10841319d56365a05ac0b50ce208346bf8131041a04e403a81af070a009c70e420d82620834338837f1ae202d2106c1af02620c2c1bf8f69016a148453b83310066)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c2b28073088a0094905805b00ea484c2e9805b0deb1aac537806514b9174e57a920f145e0c0c56d84d50ba5111602d807524161594039805b24261bd42ea86ab128a111452e46f58aca01cc1f28075241e2b6c7c78a4f0f5a17143eb89bb1515199e2a2872c8273081409c45cda0163f3a105c3fd0cf636cc6e487ad0a4e1f8c105869e8abb0f940394445840a293a215cd9f10b612321cfc68321cd02a61888f3a80b7016c1cf80a90aca00740158075044240040598087205200a409e8ccf0f090f7611d9132873f02a416ad02f20b209e202ac055044109e674a83be815301d42b2807304f2016c1a980a884f31a9c7d4420b8c261d52054c3e51a06485413c90e120e5016e03a8f3105aa1a1411d8315041615941cf838f1b9a016c054855d24c2367c7338f0680b70e7c2b283ed07ba084c03c805a87bb0b541cf838f1b9a1a1411d831504161bd42b282d5071e37341f6818d04160a0c1a990591f9e0f7403d8666873f0b542b285cc85ab0e7c16a83e3871e23746e68683088a20a437742d584160e7c2b2835307da3c8c5dc838f1b9a148c3419059243e48ac66482d515ae0aac1f1842b0a663a6a1cfc871073e1484105905911920f8c3d28eab1ca523261cf88dd105215940398683041607f419888c907be2a2c3ec87af04f12326290860f1192364c0ab82451c66197c1a843318d060cc246ec4cf014a0bdc92f46f793520d7452d439f86a61aa41cf8df28ccf028486744458cbe35fa1eec56500e6261c1ee43e3846e2bc21eec3e307ca0f72105c56504162374307844511621782105c8dd1e3a082a1eec35d1339082e2b288dd07da0e3c6e685230dee1a1411d831506a6446c83486c9252a3a6c06f8f9b0a5e39c4333807b190221b430985a304ae05540fe820b21520f742178bdd21d50f8e1f283e3147d23a601c906491bb3cc42b286f70b9b173430785210ff622c611d90690d924a543d247fb803a00b41f989cc8f4b3aac06f8f9b014a497a2e6c0b303fa0d4c66486a70d5217320a7c14f02b51bde2b285e08d7b0d7447e8a5b1f46294a2ebc08918c111162928087005a1af44e640ab801a175c34584430aca02ac1c782830c0e063438a8445215e2c9473c8b08888b181c2928d97091e3c5422287228dc3181c6cb85fb1dd2028c00d45d78d16110c00685d70dc2159434584430dee14f46aa46f7888e181c6da46e18f4a30ca35ed27f07e5175e2b280730bae01d4353864b0d1a204c3d486bd0dee1b8238ac1591f0d1b864ac914d129d1a2e7e9800c8893198c22445ffa1e61a8c7ef86a0826b265c6ea40a9826a02a22e4c389203a079e30b8a10820b17fc38a818a801b079c34581e7001a01d408283591a0504164ea800d80ea4a040f385c906b200343b586a703ce17241ac8565134601cc8ac89a8801b3cc408281e70b920d642b286a700e6268c4d483e5001a1fec4db45c98dc23cc435389f111de24cc4f385c912f11b8637081050a5e4a142668617016a224653583be8dc343dc08241e780ea1b842b288910d52079a448c8910dc222c435486a709fe294a458c6e1202d224668186e18dc2175c430c56500e51b8603a8f310dc121161be85211d4a196432f86071f2e369c8be86a30d42072c2fb8eab0262121444983bc8dc31b8442286a7129e13fc46e48458dee204c84446e18aca1a9c84489a31026405403946bd935a45344d141058aca01d4082468986163cea1b3c0310309041681a8367020a1a2435e80b303fa35e418086a719aa2ab2344ceb906ce041434486bd86b235e2344c0b303fa35e418086ad0d4e2aa20fac1f519850d9e35e81058d5204120f3c1db1d7224ea082d035020a24f408281e7016607f4353844313aa0c043568eb914d9079e9ac810583ce041437080b31e6207f435389a312560f9c8e28097201226b425e928484e30c0c138410580e602cc0fe83e31c0e04120f3d03503ce02cc0fe868906b20d9a344c0b303fa0d9c89b86a70e961f5c2b983e7121d0d9e47483e70ae61f643d7910311d50d6e3d7910283cf1a9c47240b3816608240f38fea85030a0462241e7816637cc354807506b6079c05986a70d12211488d8cc916aa299480b91fd14b6264c1b385c921d6250c304832a908b01d40f3835301660e7e35391fd14da0f9c2a287fb11f20e7a414d05904b640ea36fc3e709d50cae341862904760caa1adc2090166079c1a98e7e83cf01d4059893d03cd0d1e1a3835914650d1e4c4835b12e1079e0f380b31d72110a0f3c0b31be602cc10481e701661b7c35483468dbf08240398e07189502ce05992812582082479886df0d06406c82c852f03f640bc1df900b05e6037c7eb8ff90d4e2114448886110523be445846df9e620f5e43d83be816708244c6807507ae082436f83d701661b861ac8f310d4e279c4f088ef12660f9c09482050caa41ca059c07507ae082405986df8d4e27d2059c6a7041201d405989a31d7201cc4d491590ed50f5e10489a70dbe1a9c1eb46df8412269c79886a704120fb432586e11a0e1b7c1028a79129d269e03a89a70d4e192c4d18a79133d0f5e55e84ff123d02ce7988a7700ea08242f080b307ae2a4c94243d7a5021a9c54e83d707752a7610483ed13ea2a746368cfb1a1a33840c888dd040a2392549c2090bc22a4c19784d0953b1b844fa4a9380f6) (ReplayFast.packedGroup 6 0xd747988521204a252450990f7150e059c0cd82891e6d1c5e1ae83851c710d761fd80750e2e00a442e835d23d9217601489c506b228f238bc6ab13050fee71483fb1415104e1f5835f231d0fee42e83fb153629f44308a8d0b8a0d4c1cd81db125e27740fe83df0e2d0fee1fd8a9b09fe29f21fdca9b00520d644ee40d78c1a154c911827506be104c06b83fa90bb01d44cc475395021a9c5414725805227641ac8a828e2f0c0460646f78aa2177c35ecc55041118ae3649059252a037a0f6c1ed0e49176e031808309361b6a2d6c58901cd08ce119931c8a7700a42e8452d83d601d41104135870204d450144a19b3e324479f84848557081415543e39e72102a1b4c205060609947db91ef0fa21f6c3ac8739141e0da2155c07512f50146028883d25fe0aac29d43b588c2363c2d643a38b463f021b0c41f0bb508ee249845b103d0056373877109e2128400a90a6844700fc038932f01d633a20d4cf0503dd065e00f8e9680cf2f7c66e841d19b5016e68c84a11a3d00a603a80291c42019a014c02900ce016c7fc88c2805300a411d86850bbe41549c680668053019c0cb8f3100ce00b4014801d0056016c45c8221107e21fc82185e103520ff445241a9910a02140448d3318de0a246874197a6c20354069938480cf01d4033414d8cde06a20a4c3fd2619019e03381971e62052435386f68293019c0a48215017a3cc40cb8209029a21e43538fa909aa1bbc1f186a9044629b218ac6830c1a085433785850cd20c52111cd0321d62d5447c86bc829b019c0a48215032e0534104419780ce052405e819715b626fc57a8a9b0cf62b2426a822315ee15243778a2f06064a8c8dd87a707c213a455883e31eb9088e56d8a9b159202f457a83fd0cf6085465490df07be1714341882911ba0bdc03d8ab104ae469c1118dc90f5a149c3f1869f0c2608f20cbc0671e62052405e819706c10c5646e852120b21a6c6cc80df1d563c94664853323aa1a7a0cbc0671e62052405e83e30d56065c4ca414d91ba20a20a4c06700b63cc405bc0b702473fac99240b791d62bba033ccc920b21a0c1d18067016e052410d814d024608ec2ef91730aa2446c18a90631f9e3d4c03d857f260e0a9c4634123816e0b5403383a3029a1a0c0a4820f03fa0d4c09191fd1a060ed441485530c0a352c119886500f629442178ffb048e09441ae86a71c5237cc5aa86f714ca29b41f083fd1a7630446938cf719e2374a05bc2d500ce0e8c0a6835311621a0c66480b7024647f468183b590f20d7452b86a70dee34f45368a71140a0ff42a4830316ed05361d1866f05aa019c0a680b3043647f434180b32256340c90a90171be604a404b8005027a2174916414d87460b54458814c87470b54033805b1fd50e2e8d383e10c550d3e3ca86bb08d20a2c324423184a61612033c94305aa19bc03386850476177c8b9838b0aa2415430981fd0436083c45680350c5e0f541e58f99220215fc49782ff0d2a1a5c82c8fcf00f6231c51b82a7250a15049258527069e26bc473892d134226043b5923b04610d3e1a78adb1592370c494434f873e1aac52e8dc311fd019e03389bf05aa4d72033c94305aa1a0c82c806715b62a6c57a8ac914ea135433d83fd069e048c517830307462ac41f08dc92026149c1da83b30a921a7c80e8af71f82096c0808cec874728bc57a8a9b15b60ff44b486830c1602dc4ac840915ee0994675434f95b62b2426a8a7512d224a47ae814d15620f841da8dd680cf250c16a834f00ce0d861cf83610e2d048e29190590cde0c4437792ab02460e0c30283a286c3486c0d6c6ab0359019e3058959073e1c5c3558066816f33248b6860b0d0619bc41485531866028c2678f451bd23a9c72a866d02423612033d16d1992454c305818d067228f452e8361140e0ff42e7867b0ea60c0c38680b719fe0cc480e85271b9239f41ef85430b0a094c033439f8d5629521a7c2d5032d071654a896512662aac4928a610f5906b651e8a4907fa292a0a6c6830cde427c1c8831119920e7c377834f0aa605340d68e55048e24ba0cbc3391c521aac52a8a6f14ba0d849ce88ff09aa0ff433d875309d21c343d687a70f621f8c3d987070fea41b427c8a730a5a0714414819701c207624accf7719223cfc967494f8f6e3ffa4a1c05b05aa387249ec77510f644ac130493b8c0a4232499ca9515aa2b0c8d38aaa91fb152474448f98a923f1a377c6830ddd23ae4d9835d14d123263f385b69163177c2a8862f24e91bbe18886ee835314940d448839d96122a438c6550ae5216e4938129158d1f66561812912491e964a8812911bd1e163648e9a8ad318a42b4475182ce26ba2e9d117110514b61b087511c2d1116296843f117d082e30380cf088213346a240a987ca082a02dc0a9010a00a400e802b010e01d402d8565088a4004798882d25e6088409e8c30888b3884054c2d5015107d628d852d222a35f209cc20503e902a603a805b088a0c4488d8d990aca01cc81d86130d06009497a80a90272174c3c2806524351e1656a8f59149d04e656189a512a204e455a47558d562bd237ac9bf0b8e26e2222c44500b61594341807324261bd42e9c3e515b6082c57a44458476111402d856520b222c403986c9252a054c7cd80df00f6231c12b85c503fa15cc3ec87af24263e3c90e444580ea)) (q (ReplayFast.packedGroup 6 0x3840a4827319b201c41398d19094604c468f81011a260b0407f8bef00ba03ec628807d19ce0384360821d0f9e06d466842738262347c0a48d170202344c16080ff17de017407d8c510072339c6cf8d1b093e117c4128cd1043a3af2098c1011a260b0407f8bef01f6314401c807d19ce0384098423792d62fba10ec6c10202344c07f8bef00ba03ec628807d19ce087410fce0f1a29087606580cd018e128c24f8d191a363aac6c341498292346425181011a260b0407f8bef01f6314401c807d01c23a4c67381bb02e314f468f41498202344c16080ff17de03ec628803900fa339c0708ec51a3e04c625281bb1d2504765a0869a822318bc8408e74814b08540529303017a427c79f866f0c1a04441ef93150a86437c10b8075023a0e6c221802906aa352440987a90d4e0fec2ad8131122a0ff449141319b661cec4d4411d87021a641ef8283038a32bc222811d09760f7c1cf83fd0cf6173c10e411d9b362b244df8adb060646ea088c38705ea0bb2052cf31014a198435081110cde3f9c65780bd023a05e405285530cc219a42a182830d463e94293852f05b2454c1a681bf04e61aac4eb8dcb14cd04761c0909e822302942ba85530c1a148479889cd062a110a052c215017a1834337821f02e20fa409885d705da0e1c177814905520a7c052811108863a9c2ab803506d61a0c06f866d046e047485441f18d562b6a088c66f0c1a08540b8813105da02f40a4847b014a0a7c10b8075022232bc0e28f3f07020e1c1ef81592172149c216844503e20ff41998c98885b0714014835d12de0d1c0df87f6822319bc306821502e204c417680bd038a052423d80a508e60a7c79f838707d20f7c10f821700ea10b49c98e99022248b485c86730a4e11c4014835d12de1fdc1a34471995e0e041ef844517ca019c03f81f107fa34dc6958d471a1232dc15d888d10422fd2216c66f0c1a08540b8813105da32bc05e81c5029211ec0528473053e0aa41778381070e1a642eb83df00ea085c21690b90a4e11c412b815b027e073406f8237037e12043da84f709770d1c0f844818f52139c56389e90df2286a238c4d30a2e454a222c3871c5107c60f88ab4885b42e49428c8c83e3287c0f889aa84e7366c6fa8ac915ca31645004149826205243518215055a237429a801b0d41052646e80bd042a04c415684451ac6095c177866f0c1a05c417685c500ea198c1568381070e1a642eb814901be09cc16b86a50a5e14f41a0414980da0f7c29a928b02ae073c25e846b02ba14440a48471085a38a2238c77f0f021d6c3d4881906aa454c2738a5513d2307450d41498ba20d744b783470292215a222c21502620ab40b8866f0c1a0bb41c085d711ba11141269266888b095c4148ed685df19bc306821502e204c417683810d32175c10b82ef08e2036c06e8eab088a10f42a0447188823a7c41942ef842a05c423d84730cde183409882ed053e033c05e8f3f05de12e485c4333a73a1aac18ccf5d137d0bbe29984ba85db1a6c24082b682630bb4306866f0a423f9c152848b0a7a04c43524297866618ca098c2ed05ee0bbc05e860d0cde0a5c1998ae701aa148434d82a502610a5e17682ef017a036c3198ecf052e427a176c2f7042a05c4306866f011611c4235869b052e0bb42fe928b04b50bb605e82ed09662b9a176c21502e2022c35282ed096214dc7cd42178cde35fa0fad2910e8a37443ac8f2d042e3cda0e2c1c50eaa29ba081c10315223afa0e2cf311fa6249403a89b9038a2ba47ac81f515e62b0c8a083e5152907d67e98075137224cc4fd8301038a2ba47ac81f500ea07145748f59126627ec4dc83011fa62b0c3ec83270e9a1ebc87b8dd915c107d656187d921a20c9c32a874d0ae21ebc4de41c580ea26e47e9892512ca07d44658af30aa607141be909f15563a143ec8097000a331c18c81131f2d071651581c515c23f4c492816715aa24cc4fd807513720c044b28ac30fb2250e6e18dd90f4e1ec43ac870706da0a247a148cb838a2b8449989fb00ea26e47e9892512ca232c5158167150a1d743d58ac30fb23762465c96515aa3f4c49281c515c20df484f8aab158610d41c58a9483eb07145708ad5126627ec03a89b9060225947e989250c0a182c5798aab0ec64a0451541c583ea43dc0e241f5995a28ac579896515aa24cc4fd807513723f4c4658ac30fb2135427487a70eb22a140ae80b503ea09e20e2caf51fa60714561493b8cde24ea499c0bf1265084613182110a0d24ce014928114562bcc8648f3112ca09944998d2f205e2b9c1df4933a0761a0c16b8fa491f303ac75b48eb8af60fb2463c02912dd230e478812913d121c609488709173196435148ad805225d21a3c029068e26ac4f7835714b9229628692c291130f1c22f860323f6026a37ac6f5136921fe0408ede905f00a44fa8aee8f4b4c7c65a8cba869318dc26340bfa5023cc41dd83bf0d2e0b5403a8029010e00ac044801d010a022c44293610c02088405f824b0692497441747178f4a24b21aec3fb0d4e222438b835d077e0eec17d869910f213449458e9490f30cbc729471780e61c5c430c6a707f51c5e1ae871710bb0e240a647178ea600a44ef867f14fe1354482871702520c043058dc309d207f43d387b121661d6435a8707152a152454c8a7f120a1c5c094860b0cde) (ReplayFast.packedGroup 6 0x47c00b421d9a2a01b46738ec51a320ccc07c8d130262347424a805d1c1e1b0410e411b80da0174673800306aa04c468e80e10196046c0a88d1506260554649803b1d8a01c468c86c1092a0ccc07c80171a26087e68d80831c1d08765f781c186aa3982008c21d1925002e2d78cd08007002c68c81c118a2000c008821f1a2d0bb6691863f07f5087e03181311a3a12542308d1519ce03f4689807d06aa04c468e80e1057e06e47078e730d9a19141768d208023000c0e08c510262347402682ef000603f468981c118a204c468e800b1a3212541aa80e10022340460086d50eda131c322821e8023000c07e8d1306aa04c468e80730af60044690436b82b2324a001c0030382002c68c8ce7066731445f781311a3a12541aa80e1037a1c343cf83331a2e1314411845908ba0d2666892e71a350cce24a8461098907061aa80f717de339c73086c10016339c07c8d130262347468c849500c60d5468a83ab1c1e0efc433401399ce03e468980f717de04c468e8d19092a018c1aa80e1019e033401f8f1300e2162436086cb0d8a1dbc3b680130c7e348c3198d150bc606e49f687571a2217dc68d40138262347424a835501c2132a005c003019e2dd4005801318a203dc07c825e80272dd40678003001634847628d1706aa04c468e80e108c2004c68980fd17de0e7c1998d2303821a748e3433389320d220e0cd1702623474230808d00060d540708b750b56070468d849309890706284903f07b1004e00181311a3a2dd4067800b1a420d54008c64507f5002e0e08f8a8007347c0058d1900063144673801100fa018c0988d1d092e0d5407080cf0376004c51d806f0db61b643cd81bd1c6213145f7845908ba118407e8d1b1a2e344c026864506663482009c01317de03f40f54013837604c468e849706aa038406781bd0f3e1f24262845908ba118468d8d17207a13ec29540118262347424b835501c2348c0088d1301fa2fbc0098d1b08ba0e7c26240139a46004468980fd17de339c031835502623474009836b102e0e7e0de879e86d700446898ce7037603f45f781311a3a125c1aa80e1019e186c1da8d17037a1e7c3e484c50a56116411bc4fb207906f61aa848080272fbc673807d026234741aa806f0d8225aa008c07d00c604c468e8355058218fc51d8ce68007002c68c80631a3e0d540988d1d01f2344c67380031a36020c0088d23058218fc51d40119a3603dc5f781311a3a347c1aa80130022345a009c497007e384a008cd1b19ce06ec07c8d1301ee2fbc0988d1d06aa033c06680111a220aec35c85890c663b3c039401180a6346c67380f91a2603dc0988d1d0022004c14e8eaf0a59004e5f781bd1a0100460dd80630262347424b835501c21b0436386cb00261c3c3b684cb05c20762001cce7037603e468980630262347424b835501c22dd400184c52792379422c8d211a460dac68882bb1a9a004471a823686d7371c78885a12059004607c8d1300c603840678011078a1b6468b8e3100a60cca11bc3550262347407c8d131bca348c24b80e1098a11644aa8ce7037603dc5f780cf01962dd420087f909e216246598f111a222a243e5852b09f63854227866d00621a0c0a8400399ce03dc5f781311a3a0d54070800301f207ae2388d12801704c468e8d1f092e002c1cf8d1b07a607ac62880f701f22fbc68982c1057610346918d110f3e371c3628473085907ae68f800b073e346c0988d1d092e0d540f586d10daa1b143b6840d1a2603f411b41eb9a3e002c1cf8d1b07a6031c1b58bef01fa344c67382c10576348c6888dc70bee11646d78c01111e14746808c93260207ac2c344818d8a25aa1b5c1311a3a125c1aa80e1019e1204365876d06d512ee0c88cd089030d544b5439f8262347424b8355073e1e7c36284711a2603e407e823718a111c615f8d14885b4cbc68b439f86aa04c468e80e1098a117422d8c511a2e03e468982c1073d002e0988d1d1a3e125c1aa800b18a203dc07c8bef1a2610b46f293c9081a348c6908d1b068a08ec68b442d97de339c0988d1d06aa0384001c05d0f3e1e6c362806f000601c2206c355026234746f293c91a464eb4690400b8016339a1cfd3c91a460d14690400b80fa04c468e8d1f092e0d54066839f0ede01bc02e800100162fbc07e8d131b3e346c22e809d08720a0c14582870bc6340479a8d10873f0d540988d1d01c2033c3cd836b898a11841cf435582623474067835506d63484210839f9e42345a1b5c35507460d540678d2306d60e7c68b840d0b4e1a7a1f8c1951c164a7a1cfc1311a3a1264070842317de03f407b8d1318a218fc230921105d90dae0988d1d09320d540708ec51b3e345c68d84230106116c5f780fd01ee055c6738d1318a232cc17682c100be06dc4714355826234742c68d19082a106c68b821f843e348218ac1b70699087e07e8d1300c604c468e849519ce03dc628807d062a087c366434d82ae32ca199c3cd1b8e11441f88d110bc615ec7c98d00862b013417682ef88b211747b88d1a85db30041298d00826303ec07f8c5117de04c475e421d831a06446688113216104c60988d2301fe040410e83a304bd0aa60dc8d14843b03fc5f7805d19ce03ec62881011a26087429e805a84e73a4468a421d8d8201f410f4149802a0554659413181fe2fbc07d8c510072))) (q (q (ReplayFast.packedGroup 6 0x124c04180f30016324c000805f036e2fac62880851886063436e8eb70e161c4c15c87870eda037c3ab84c9096e1864691400fa65e39ac11d400b8016013c0078d1700ae0f2c733928d0a42182c215400f802e05645f7804f18a200e407180451a3a14f46738d1f0376014468d849d078e117c04e8cd101ee2c6c007809f0f11003e1d28d1b001e10dc27d85af1a2a0eac7ea8d1281ef1c3404fc6c51d7902760c88888808b002c0ac8bef008a124c0084017802e346c028cd9f0015005e0288d1d0506003c0ac8bef009e314401c800b0926027402284271a2e348404f801680a30a0c000800f02b22fbc0278c510072002c5ba853f0a7a12a46738d1f045e06ec04c8f47032233446cf8d8102260f54313404f8002003c0ac8bef16ea45a4287860f00a2340401e804f1a3a14f423790af19ce347c68d82a5053e03ac0dd849d0106344c68882bb1d25013e25e8001001e143c29091690016013c6cf8e4a809f0144007804f00160f2c00b8f3f013e38f2028c001001e143c290916916ea38ca005c15917de34640058d1d0b1a1254077805108b21314086879e80a3011468b80ef001e000478f928d18a20f344b58d1b0d9611749f7400b9a32003c0ac8bef0a7e14f46738d1f00a2345c02b891d18a2055465984f10ea6002c20f928d07da36c461391931a4200b42bb890711d6437405981890976245a028cce70a7a347c0ac8bef01d6346420c803f00e205243604045801e03dc9978e6b103d003e0c6804518a2067c6738cd1036a014468b810b1a3a03cc0e9870d0d8a4cbc007410b80a2345c0228c5119ce067c66881b5034a06340008b7502b22fbc01f80eb03a61c34362807119b212a4268847f215d01460228c5119ce067c66881b5034a013c0c68001021611ec7df800f16ea03ac0e9870d0e1e1b140288d012836344c098c83b215d0146737847b16ea4e8c14e80511a26344402d8a888217003c0228c5119ce067c66881b5031a347407981d30e1a1b140d2800116ea042c2d88d010906487a085c06d026101160c680451a2e05645f78ce702163474098811581c625ac08a86c71a3e1c3c43a410b821633440d08ce702b22fbc07180451a2e06340008b750a7a42bc68f847903763efc1f681d31a3215942bb86050e1a134469081db0fca12b42c583608217339c0ac8bef0072038c0228d17031a208c386870b0d8a1bac367896b01361164098853d251a347c0aa83cb1966346408590a682634074762858c808b0114071800e808b05546598159008a0f7c0c6800117de226c68e8ce70dba1c3438586c50d9e25ac04d8cd908b23efa08bc96b01c63bb208ac0f3007225ac36186c70d9e1c3c04d8fa7104611641a4410f81e639dc3cf410d9cee2fba07bc00108b211842878c5080172fbc23d8c5108d6346c005841f09360f240718c5308b203dc2038ebd036e1b0497786e70ede20040a38439021a043c33e85490c3e3a1a07bcbef01c600e4407409f822e04541e58b750b3e103a00bc075272500466cf8d1a801f05645f7400ba69225aa001c0e92722026a000c00118a203dc5f780f91a26004468f8ce7037604c468e835501c2002c68880030506158c68a400b80ba06ec24b8d4d0d8a3982001c00118a203dc5f7805d01f2344c0088d1f19ce06ec0988d1d092e000c33486650cd603840668b751c9e334468a807f07563812000c0111a3e339c0988d1d092e0d54070807d002e13143ce879b0f421b3c387800b03ae026c0008043007201bc6808bef049e344c16e809e801706f46498ce7001e032c0c681910015005e0988d1d08c2005c68b41bd826234740088d1f19ce125c1aa80e1008206540fb8d17002e47fc04d4017801e04c468e80cf08b2117481e8d1a801f13ec0e0800f19a2005c628819119cd005e00880030cd613ec00785130a3a1a6434a851919a207040c680c719ce063c6498115009e4c649ca832d06163acc186844d0501003e0e0818d026234740088d1f092e000c065811f030634541b881c71a22003c62880f701f22fbc6898ce715120eac3878b1a801f000c0e0818d1a2a047c065818306e234440088d1f038e04c468e849701c2003c68980fd17de01740de93ec801f34540088d1f038e03846738017001d07060e08ce683ef11848ff88a68383004468f81bb01c2074c00bc0111a3e06ec0988d1d092e1c24009c7c70a5500461aa813101c2339c15480171a2e07045f782230d8e1c3c0e980171a2e0d5409881c117de088c363870f19ce0aa4070801118a203e468981d907563452008c0171a2e0d5409881c117de088c360876f0026339c0018d1d019606440088cd11a36047c0c284fb1131070667380f718a207040ca836a8027005c68b8ce706aa04c468e801303ee03f407b8d1318a24c1c2308de91a2a0efc1d58a3083ef063400b8d1719ce0aa41aa813101c22fbc76382228027063400b8d170006339c15486690cca19ac1aa81311a3a03840668b7503ee2fbc02e822311361b1462880f9002602840518d131c9e361c6888d1b092635320fbc18d0383005c68b8ce7055204c468e80e101fa03dc6898c51114e1b4c3878272802f005c03d8bee80230654008411b82de334200bcce7023632cc0db806d00ba000c0988d1d01c23b1468c8495066603e468981c10d8a353468881f7043a020c03f8d1b19a2) (ReplayFast.packedGroup 6 0x1b415c800b1a2e001c00080151a3212a46c0802d01be026c0ad40158016324c02380b900e21b0415c80131a3612740008f13002a1624659809b013e12b414b8072813f348c30d83fa8137004c68d81c92572026a027c0b90016324c00b8d17008e004c68d804f17de027c68c8cd90be9027e25484110ea61094690805b9a2a168c1668d22809f0d3406082b90026346c00b8d17078e002c6498047000e12740dd8083020e4a7c75d86e90f0e013c5f7809f18a207ac02581dd0026346c1278d0103c2344414c8fc304f611642f18438809f368c36380ba802f016c659800b1926001c027929f0dd61c3400b80e501721b72072c00700b632cc027800b1926041c0098d1b093a06ec0418b751c4a42b407280eb1a2631445f7804b08f620f4098404f89e2013a02dc15717de03ac0058c93002e35ac363870f01ed013e7788d188077055c5f740178016324c0c68195123a3142008c45f17d1001e68f80131a36004468c80630936005c0b88d1d0b1a105420d83151a2e348412a82531a26340468a80f3000d005e68f853d0016324c68f804f17de00ec07580710d961db436086f30dce1b1400b80131a36004468c849b00c6020c68e804118a2014c0858cb3020e06dc6fd87cf00b6072c6688d15072e05b2085cd1f002e010462880531a3a004468c800b1926013c5f7803b01d601c436086cb0eda1b140e682a900b702140098d1b09360f243b8840300c6020c00087cf057211c406f8d130972348c43f861b1a2204ac263404f802e14f402740418016324c0ca8040802f345c0098d1b0022346424d800b192614f468e80f308b6003c2628bef0f3a1e84367870f111e3144621818d02ae067a008c53d0021004e6cf801318a2339c0058c93032a010408a8d17008e042c22c805b17de336408b40138292339c009846f1a3a002c649801719a201fc0da818f021e050c00082b91a2a0b3416282bf1a46344c2fb8299026609ea0a1c00b1926339c00b8cd1031e06d403f801308de347423a8115111606ac1c1810f1a2a0b341628d230bee35ea087c49500c603cc75b4017802611dc23a8b75246a005c000810f0a1a225c646801f02fa02b2087c01308de347408a8d17082a125467380f308b2347c262879f021e38d40a18bee802f004c2378d1d022a345c20a849519ce03cc22c800b192612c421f8d1f02aa06ec0e984c5031a063c3cd8cd1002a4274659401399ce045468b800b192600040858d1d01e6005c06d84910962347c0aa81bb03a606340c78f0d015e33445f7801f265e061436084fb0025005e0a4819100162dd400b8bef1e1a49cc1c7853906ca48ac28691b2802f042c68e81151a2e4cbc363870f092a018c0c88ce701e6022c0058c930002005c06f82b90326334428688a508a600c401183db04b608ac79e80b0832701fc0da818f11f10646673810b1a3a03cc08a8d171a3e06ec0aa81d303b206347868bef0846043c3a041558292045468b870d0d8a4cbc5f78e351a3e050e02881428293367c68c412b88b23f0a08dd0a709e21bc43bd8eda822b002c6498f7318a20554020819519cd03a61c7922a8137002c64981c90236339a020c0410016324c0c9809a80832fbc0058c93034a347407480411d161b0c3678fa71a3606440a4409b9a3a03a40058c930082026c5f781151a3638bc7d3411581362fbc6cf858d19ce347408a81a4813706941ef8d1d0016324c0268ce702ae32cc0de8d190136346c1e681b717d611641f7409b892a017c074804100fa11741e4809b17d21b4436686e50dd61ac43b7812b253e0c1421c84ef09e6153c80941bd99ce055c65981b71a3a002c6498d9f1a3611745f541a59a3a03a468b889b114e2fbc369870f02ae339c0cfc6dd1965064e083834c832300046cf80c50b190556235810a8293339c0058c93032a04520a2ccb3013e06dc0058c93028a345c0a3c45f17d505166598ef11a3214f4952409f836e002c64980e507e1016e237809f18a21b4436986cf00fa0394375870f104633449f2853d00b5043694f8cb280b73464031800b1926000468f805b0376014436c8145057232cc0e48e268217129c00084d081ef14f40e981bb1a3d02ee0058d6b1925027e0058c9308b211bc4478c50813b13ec6c140579966041c85340078016324c00080bb0756158c62881d90506001c10f8708809f347402782551a2603d4129804d0022346424a875300a2347c02b809d0b12177c1f683f308b20f0c2628d8d080502760008d15013a14d400d409d9a2603d4680849500c634440f08285013a131422c83ed032615dc4a48445055d027604082bf0f3a1e8c3cd8e310e861f3c135839505d1015e68982ed1a39013e008804f1a310146278834c809f3474690841b009e0f3468d83d100020fec31b86451a46344c1278ce701e6014498a85811d923baa028c41b092a0fb401284590b1213146c692de809f013c1fd804d07de148469088850002347431b86451a46344c169928b01bd013e02683ef0a42348468e83fb0c6e348c25c8540802300441e58f3f0d92102a022c45908ba0fbc0298c50802f002c64981cd039632cc6738cd1031e1b72008cd1d1a2e005c00881b31a2e34740058c931b3e346c22d8ce717d6314462185232515005e68b8d1d19ce005c008cbef001e004200bcd9f069a345c68e8d1b08b6)) (q (ReplayFast.packedGroup 6 0x79c298412d870e14bc28d89850a2a28a432e84df1ae612cc0968450826f0ca438e8029138504ce69289be8263096c6ab40c1818224d2096c387245504ae71f838c809f013c414411b95320ff456c41178732025c999411588860c2442b896d086a1dac1ab89fe821f49442c0410d918625ea085c37f145903de2aa858481e7244448b8909002e2902072c16703e9035e34d865f06e5030615589f681771a4c32f8378815f19c482f406f84ca0c1c33e85490c2a16dc2cc85b280b71ce414940578602370c60683e10e49011634f81050cc6121a01dce031149002e681805b0f6e1eac02b804500de002c01d89b7134626644d48f811b660ff461f812507be04fc497835f013f094c0ad405b80de25fc02b8045017e25e4183805b135a268c04d81671276239204dc7bf0eba086201dc66f0c524a5443686810075002e02b8387056208540054045813600a43958f3100de25fc02d89ad013e23940b3809b005225e418386790ed6268c26b892b150a1d743b087ed0f8615240228617136d026e3b5806f12fe016c4d680571346340c04d8979013e23940b380af0eba1efc54291951256267c05cc387213d02be0ed88152111027e68181db0ed601bc4bf805b00ae19bc846885d0c1a082478d892b249e15e41328d35236646bc80e409b9a06076c037897f1346016c4d684d700ae406c293908910261ef4281850102ce3c6c42e88e480e3085406b406fa502340a02dcd03195a015c28d8d0300e224ac037876b12fe099402d40718cde41aa02dc07111ca25fc037876b00b6015c10481fd133e268c495809705221ccc325852f1992185c4bc89a9136e0c1c26a8fd880e325fc037876b00ae016c10480711256493c132806f00b6076c02b82091346267c3378d03211a15f42bc8d3107c20fea038c51f2176015a037c0570c0a19bc28d806f1b4a407a037cd0300ae016c104866f0c0a414c03788bb085e24ac4cf89a3211a23944d4838b07f501be6568d0280bb0f7c09b405ba1ee147402b860b0cde016c8128d0280b7015c664844310ba25fc6648979060e19e4221897f0ed6147402b866f13463b3449582650a5e185c4db80b50a9226a445f84d5085e17b202bc9b300a226a44d1805710261ea47c783fa80af19dc87e868c80a300a4345872a809f133c6f440458a4e14bc28189ac808300a4395403b8c0a0cdc989845518924ba200bc91707fa241200ac3ff0a96165a009c03300460882008c9b10de9002e29085230165001e1818c468003339c0058c930002001c0dd80111a3a01040798c51002e345c00a84591e3e06340e9870d0dd6004c68c805100ad004e0088d1d002e345c00a80131a360f2c02240158076017c00a403b800e004468e80f30026346c24e81bb010600ec03786b70e123a7201dc0171a2e00ec659804f00a2411c04f40518022346402881570b1901460098d1b07921b1471a80111a3a03cc0058c931cb6016c9218bee809f00440208c51002e345c0298085000e347407981bb0a4e004c68d800b19260004386879f03a607646ca818d031e0b840568cab19a2344c14c82a302324274483904f0a2100ee00880071a3a03cc0dd803b1a26014404d8d23009e1bac3868e9c809f002c6498107002e345c027800680a3002c6498107002e345c008804118a2001c68e80f30026346c24e81bb09921e7c3d187a10dd61f3438790a703a634640c68f211e7e224c25b85891a46335c310403b8016324c08380171a2e001c0088d1d01e6004c68d849d0376020c4898d23007613243cf86eb009f429c8238d188077002c6498107002e345c00380111a3a03cc0dd864505c234840ec83450e1a346437590a6802f00440208c51000e347407980131a3612740dd808308b6003c5f78017084210546908d1902ae09546598d1300be244c1d18d22802f0f7c07984c50f421c3c0e9818d1885004600b8d17000e06ec0098d1b0016324c008814718a1005602e803b1965004600a8017000e06ec0098d1b0016324c0088d190176176c03886eb00a10046027801080e300540058c93002e345c02380070376004c68d80bb0bb638d436280712566016c5f7404f802600045ba8d8107aa008c01884a9009e02bc23e869b0346189c7a380ac815f12a402780af107a487a027c47f045e3dd2008c0110026346c00b8d17078e001c0058c9319a213f413e86fd0f1a180c22c845f07c231440b78bef1e1a37e493940118016324c00b8d17008e001c0098d1b00223344084818f09fa013c0964011802e345c00381bb0026346c0058c9316ea051c628801101d603c45f78d13009620ec85782a5017100460088cb302ae14fc00a800b1926005c68b80470026346c003849d0376149c0418bef00ba23e436d818d0d8a4274038851119b2137c6c040118a7e00540058c93002e345c02380131a36001c24e81bb010600045ba81070dc60044712818d18a213c468c8d810062008c1ea8627015e1ddc056405199b2055c028810c8177005c68b80131a36001c24e800b192603ac0788bef1a26055c12a8cb31a42041c20b811a8173068c3ba404f999609f200ac01517de013c02d8d191b02008c01980131a362dd40ab814518a2345415f82c51a264d8c406813080b70144003401580da005c68b8015084a336469084a900b6104204fcd2301370b3468a4015802e) (q (ReplayFast.packedGroup 6 0x243422b42a98d4e050a0e7c251077d044e0a581cf0226056a0e0ccf503820e9c1d48cec854b19ec466429f89b2084214bc1291b8909f60e286a715a504ee09d82088103353c681407f8d0a09f414b82830cde1544188866d00fe02040229175262e09ea14bc0bd04fa4a0490a427d916209f413988130e8e00a414b820903fa392450a429784fa00a413988130e8e08240fe8e490f521a9c50c8a1d052b469c1fd42819c922d5213ec075015d09ce1a980292111071e49c86a7126d06160c29147038d09be33787f284d736c48c9831a811f196c3378b4680d701ac047426980d63aea133c06b20e908fe03585c081d701ac075423b80d61ada00cc06b003108be03586da845701ac358422380d636aa10fcd431cf63522108c7591ba2059c1088f36843b04a47ed421980520d644f8420b8d52299209ac0cd019e3a6a081c135020507de3558a6683eb0e0450141eb8b4617820f3c36f21a907868ef894c83af02dc1f288c683a7075c85b87a71ba23bec29387ad0f2a118c25e901d03ae07840e941d783ae2b920f0d0b70f5a1e540f08929237e24120f0d0b70f5a1e543d38dd109ae374c0b39107145e46fc50941d783ae1e548df8a8683af1eb48aa84e683a701d47d790b709ae1eb43d387b10f5e1e543f38dd10e9e118c77d84bd0a4e074c0b88af70082075c2f386130d3e2b6c34188091401075e03a81710ca60c9480e831883a73ebc85b87ad0f2a46fc71441c7830e061400f81c68393059c7a793228303059c93187ab013504d61c48135014309d44348fcd01420ddc0e5825a81bb26844738097125901f635381710c962074194406b80d61aa403e408186221d941bd87310c2d01fe2a8866f0d060374318823f194d01f603e81fd03a501f60e4806b030201f445e868b00ea2134014807f0102376c940885e83a70724035818100fa22f43458075109a1a0c014804500fe3cc47e99281108607ec1028ccc80fb07240e9806b03ae422403a884d00d60d4c1cd885503fa085403e884283af01ac03a80290392075c1ac817083af072442a407d80d601f404082911d4644a20e9c18110261d6c0e4928110be22040e6c07502e10726353806a830301ac353886e80d701ac43b86ab11ad02ee2378f74810709d41bb406b9fa620ac03588d111ae020c424889f039a01fc03e80811e861c0c39a87e721c60a3a041c1c9070e020c46b806b11a202043f78f492316184c8da88c48107074c44f406b839a3f4c415807f00fa0c74172806b06fa218c44087610e0a3d0c44f406b80d6212405d8fd3105601fc041807d20a622d43dd889e817701f404086710d1e1a4c3378851113e23040e98737106901ae7e9882b00fa02041c38609113e074c3b0806b10c609d40eb90530ce202ec590885103024e540948b3483af20ac03f808300fa22d479687c50e0e3d0c344885080d70e1c7e9807f00fa02041b1888106da2144183867110b2414c77a806b20720ee471b82951869074e7e9882b00fe020c03e87050f863d0c7968851116a19c482941cd80ea21420e4c07505c9071e18b836706ed070e3a88980838334dc69f83ab19dd06fe59c869a837b255c34589528373263c8e441b5881e104401990ee835f0b240e183431d4209ba0d2c5c70b960fea0d1c2f512b906860e280290d1614ea0cfc9310d1624d20c9c033218a46020c8c02911c1005633d8014831f1484105417996aa05e20c1c02912d905fe014886a82fb00a4876417591aa06fa0b8c00b137d05be5ff8c8c828f159454540eb81d638b20a1c02913e904b609484d71fd23dfa049c215014a0822047c43502ce37047b08e4d03721d2c3a2874d0fce37443ac87051ada141479b819b0ca2136c26e826704d2024c04785e7094a383206cc8a91cb1031698d8ff4815f1a9c00540699b522d52022ca97194a4a140a3804501b204b496e4045a01a3294942851b015e051c022852f0286331433186830a2226147c680c50bc201a2062c06902b6094c07f8a7b018a11b42c241438cc23312034c42f0c26056c07f825b00d23e14062844326da01cc01287a5028505b60d78916828f14bc28d84a7095a2a3a057d285194a12b403a80af194a05b4942814721ee160c28d852f008a4c047c28c27027a436c96e810100420d7c05988bf0d66178401281530bde0ab45dc939a815f051c652862d02da4a1487b851b1cda05648068cc902fe0024057865d0cc6304c03a8d0506be27aa057c51b194a051c29785110bde02bc0b69285201a05fc004862d199217cc0ac9301198e27aa0a3c52f0d4a4a140b7851b0a5e133403a816d02b24c04785812d05b2051a0b7c16d198a4a14297851b0cc6144403a8c5d220905b6942852f0a36331433186590a2226140d090cb201e05b465292850a3614bc3318511094e3ca451a416d8bde32920aacb1702932f0420c8bb8828f436c12b41458d52460a0a1c1c5250e28044f787f51c363db2022c52f0d4a01141df412da1ee18ca022d285008a14bc806851b0202002430b80b521ee3e1201cc039007e31b2022c12d0a5e32b428d80dd019e036c94284a7099a12b402288be825b14bc28d913d0a2204b42539284825b146c0968145070e050c3bc922a825b04b4297900d203a05d478c851b089228320a2c51b0ef23b320a1c51b0a5e32b4096913d0a220e1c22880310306) (ReplayFast.packedGroup 6 0x44ec3d3809f052a2ac204fc04515b601d40b8813b0d0207148a98683140244ec3d388090f720c0433986610c160fec1fe91bb1f0213e41ef8125027e4db404f8584800f01d4003810b023604cc496843b26b904ce02291530d0207143418133014a24d2099c5490ce60c0440287df014a255c3fa8948823702944b3410b8216459c08580071e62259a085c045000e454c34081c500ea1a0c339810b02363cc4496411b821618542a4804502360c0440187e723163dbc13189d30e7a07840c0411b808a046a085c045021604cc08dc9f30236278a099c5490602200c3f38f6f0d560c22085c07526b9001e02291530d02071403a86830ce61994003897b135e04cc3b585490216268421a864d13b605744c08f9726b9042e2a4804500ea427c355899510ba0df447381c3128e2602003c04522a61a040e286830ce6042c94389f30c2a046c4f1909f03a21a040e285490d0621741be88f1000e270a08dc6150a923fdc21a87eb0fde1fb43e186ab0606275c88389c2821701148a98681038a04ec3398665060205bc0858aaf15b22a6408d8a4a8217152440186ab0fce462c7b785b704c60c246d3810a82df0c0402291530d020714339909f02de2b642a488030d561f9c52e85b706fa287a0b7c60b0a421a040e2816f0c2a2a6408d84a10b9e06142c89167008a2b8c84f868110ba02d41be8927030e28b40b383bf19c6092c6694185827601145718681038a32fc3d386ab1f0229cc42e885a82df0c0434081c5008a454c339816f03033aa457185cf07fa23f20b7c5210d02182c250909f060201148a981c5027619cc0b785cf07fa1aac744854911a629cc42e80b506fa249c0c38a2d02ce0efc155800919c905be1808a9906ba152465f88031c521d143f3885d06fa4b442db88f28277011403a86830d0219cc08281c522a6269455a89e915920c0409d8ac70a9220143ef87f514fd04ee09d810515921964302816f211a06020b7c13b0c0a04140b78ac91142198435593452502061443281cf058e434c15d4185820a04ec564816f12a2011455c8075134a2444355934522a64a0450d821114fe1e3c1af83df030a3b8c54f418582760d7c1ef8681020a0714564868302de011455c8075134a2444355934522a64a0450d821114fe173c3be8ab50a42063c1df8a6b24b24a2a0b7c10502dd060635593448277041409d816f9e62484a09dc681020a07140228ab90d0627a455a8075134a2afc2a28cbf0fa2254410291cd14fd041603391fc81b717143b989de81a3454c55a80d10ea5034e2a2854915d903464f78ad10602328a065c85d243903260f987d2817f248447389171f3a23c203ecaef02e228bc907866680cf0614049818501a602fc2a8806700fa14842aa80450196217430586a31f4a3674066853d1a8902fe0c2807d017e019c068852101921bdc05a8279099a394a064c07d030a217430580bf019601d413780d10cde032406d815b049e0efa06dc07503da48f2064c1cf022102fe033818500fa2174065866f008a0df4351904502de1a82033c0bf2502019c0c280db06be0f7c03e885d00ea011405783590d4e0b1410c827113ce2704094818080cf01d40c2807d10ba3ae406d839b0aa604141af83df18663b44305813b0d7a1a9c1fd818500ea002c2a9807d10ba032c305826f008a07ec34688130f521c4432b80c9156e243c0b38067186d032627f90b71231019e0648066820b19e433a89e5120213fc47640db830a01f42a9860b10ca036c0c2807d08824d8429a827881b7032c351407d81960614337804500ea082494080d300fa18142a988651dce24340f7827f213501f60c280452502034c10481fd043a033c06d810500ea192c03e421d830a4a0406980d1041207f4065804500ea1a8c35085350b9a2354573807700f9034e0c2807f01a6032e940821d0196061410486050cc221940e78ffa843b0a9c03a8683030a032c10481fd0ce6011403ec6a7001609c403e82c504320d6410e89e680fb002c0ed807d1b5223d2153c18501960824340866f008a0e2449d8523243e4a0484b80b515420a9c03b40cb830a182c33080cb0afe08360e7858481970efc0c280cb0d06427c6a8852110f2093c1f49081041a29aa15dc3bf21020bec179824f10f2037c106c5350225032e34081851e7e0f7c341909f06fa148442e86730cc2011403a839b0576032c29a928b016a42f435284bd1b063b3c83d861308aa00bc1df818927260b6c10686a700160b14138835912ee31344f389ed13f2164c8dd42c580160d64477420d8d1a30dc4098819041a1ea435d864909ce243a15dc68305560cbc44842ab8a421a0c2a08533112108c63028231125d0aa68bd86a2830b3f4c15482ab0d16061401286a7123e01d400584ff15790aa6155868b00ea0aa2155c683030a034e16a80d3017e3e920c2c18505aa061436482ab005a102c9c541859e624a5402291b50c520aec1be861717a214d40c242bb808a1a2c8da862903b63cc434082ab03f63d04353891f15ba28945758fdd12bd0ae6364861726f62882156ca0905e10aae2f09281055a1a0402280751e621b2406883bb1d921a4c34c83e30ad20aac15c81cf01650ae634082b1090a01d496c872e85634a543408a091d550ab62f0804520364c5c1df82d5077609440428697016614f421e42ab80ea))))) (q (q (q (ReplayFast.packedGroup 6 0x2c03f809f1d72017403f809f00ce3ae403a800b0c960e6c0fe8068812701fc08280930d4e026e03380750016010481980ab0d5248544ea8a471d064722049c03500fe027c05380be80ff00d413988130f7a01fc80d8383223a149c0ae86a70126140c6df84d71565024e02280818d4e019c105407f80ce01d468186a700ce020403f827310261d1c014820903fa0a0203fc06702f2020403f80450c96019c13988130e8e20440148035000e3934724812503fa104c04986a921d617ac44a4093a6c219bc41485531866133c0518ea7203a142c0d3408180ce01d4139881306a600a4040403581260d4c04d80348127026c03a8067008a1a9c3548d0313aa405c04991fc8137019c03a80ca81270a5c53240578a421fea01ac06700ea221a00bc0931159001e01a801700ea1a0409d8007038a26ac4d08171133646243b94007802e001c09d8ccf006a1a040e2807500ae26d44d5817100ca266a02bc04500ea26bc4d5868312f6181c330805712762114473898103860c1c04d87ab1b660f7c106892e80af01d4905403580ea02bc00bc0070276011434186810ce6196403a801700ce00d405a80570df601a40fe839b06be0f7c06888130f5242dc353820a81a31a34065c6a7008101a681589d506b201a205ac659006a005c033813b008a1a0c05a8d7f001a05f43548a5f139e0a5c47d40bf8d52019c7044035806a005c003813b0d061a0432c80bf244202cc0fe86a900ce032c06889c713961da44e840d18d520d6418091290d5a1d34522835b04f9032e03380451486297c4e791290e9a1ebc7158072817f00d405ac01700ce01d4341868100bb3fac35386a9242a275402889fd14d900d600b8067000e04ec02280750d0619cc32c8605041207f402b925b0d4e2d5401a89410082139c02e8da880af005c033813b008a01d434190170d4e1aa44ea81290082371453240358f621d3c89489d4802f001c02280b5006a015c1af8a512326005c9408f310255005e05a800700ae0d7c1ef8045006a454c34081c50276199405f890b1e76005c09484eb0f4e3ebc1088178817f1a0401a8007016a011402b835f14a2437c2e291931e7e0f7c3029153038a04ec03a865902560d8c92d8c271d0a005c09484eb000a1eb43d3816d0fc602fc41992e50d4902fe34081c50ce6184c3d98e2907fa08f464e84f903ca06ba02bc0b5006a085410d820f03fa0114003860522a61a040e2813b0d06198432c80bf04a6073c02b801724b6487c432842f01960a6c71f80cd0d4a02c429380d1024a49aa068cf511f5d032e00380b50c0a198410a865902761a040e28035008a1a0c8a981fd017e094c0e78057002e496c432821b25621a7480e80bb24d604942748c0f02f1015e094807520ee0d1c020818300ae036a05fc0b5006a08540fe80070c0a1a040e2813b00ea198432c892f1ff60f7c432925b2502309c74280170252001430e816d035a010200bc9171252242400b8a4b120900d629080bf0d3a150400380bf0c5a1a7405a860526c201143308eab006a157c7678d830b0a08c40899080806b001c05f862d016a4d84052909f0c0a19842fb80cb21be18bc087803510c9032e00380bf0bee1a0c3408d630a4218b405a9361099e029484f86610cb21714068835f07d60fa401a907b005e011405a800706be0f7c05f862d26c2133c25e8613014a1a046a58605038a04ec32c80d321aa062484682fd1c52032c1fe81c1261a299a069c3df22a6055c12b82db09ce1eb43c086bb0c922b6c6af83fa806b3aac13b81e7029600d2068c0a50c0a086c432857b206e123205fc0bf0a7a1a9205fc521017e2b6c3558a5d25160aaa05fc007016a20cc2178521008a1a040e2813b2516150429382ab017e41b471440bf8f6a1ef477d8fae816b02d434081c502761a0c0398d89004a0ff405f815307da36cc6a987ad1f8206d43eb8d5b1a5241bc2c8813e817f02d434081c500e60ff40128d89000e04ec02280750d0619642908607094203440698197021602fc0c686fb186633fc8a583f31a1e013493f8c071f1a3c5c65e40bf87be0ff49c98db319421e9c7d78129017d042e0cb85210d02001c30384a108b2196403a83a5211a40949c98c3319fe32841f98ed500a631ba069c0451aa60f945778adf024642348128921144e04a40b38ca12072338a068c13b0d0207140398d89004a02d429080070c0e128432c907d07fa01d421d8d7f195e04a46508c5d0e4635246a983e502fd02d60228681038a1a0c33980d0800f042c34080070a7a1a9478583be800f042c0038681016a0aaa003c683013e001c039811b0d020714069804522a604ec3398153027e04cc2e58dfd06020c7c52789ee827f27dc8de8ad082371a0c04f80750ed604ec00389b513561a040e291e91335042e341809f000e01148a98681027601d4339810b26ba048c04f81c501a6171c08d83010aba37f208dc09f03a1042e341809f0d02071400380d3008a454c09d86730cb2046c0e6810b0c1e35bc657812914023de453a4133808a027c1f285cb066a473c3d3913b250d042e3408683008a027c8a98007039a0714069810a82371a0c04f8045000e04ec57b8aef15ca2ac42b0843503a5042e5778a0115b629d47568968813f019c22140078276011403a86830d0207148a9800715ee05c45008adb0a92) (ReplayFast.packedGroup 6 0x15bc597407f8cde0fb422c802b006a109c20f8bbd009711ec2b78b28806f01b40588148805700d4337865b0cb219c4141802b0026093c8a58251048645c420780b480570a0c0158083009602146c08d9f1de232440118589015a2be45808b0d16223dd422c807f04960e8c5818b190326412458280370e4101fe34983bb00fd032e2ec8142815b02146c0802319223bc408080350176032c29e80d1084a2cbc5e680ad16bd034629e8101164e2d645db80ad815a06ec0c68ee100fd032e1d186590d4102ee01f803d16d1021602580350d2602ec04293648177018473780b582aa02c605890a5161d02c620b841f161901865978b29083e2be2025c66f0cb6196412a8249011216fc030804b004a2cba025c04b0175018632c865b0b7e19bc01286910d261a3c5b88b2f17022f045e38e6f00c2077c1e48bb900920342044c24904aa196c32c8693192216ec042c3bb146d020e01582830d221a3c0348083010a0954124927301122f24045c66f0cb619646ae4085810600ac0348283006a022c5898bbd083e2f2412580b11749020e0158069050600d4042808b20ce0a0c0158069010a00d433785c5049602c404185e081630a0c015806901f21a4401480b122c602b400f92410a8102c6141802b00d2022c07c80350cde196c32c8671203a149c7e98eeb118e02dc1a385c309aa0f946ef81a0811703e4348868f1b3e45fc24280b110f6008c761901c810b1a44347877524e60214044cd9f22fe1212042c24904aa19bc32d86590b7e02140128bc0810b095401a86910d261a3c338841b1752056408e8fd3139201ce1fe853a80d300d4348866f0d1e2cac0348b2707da10ac2458b29079a10741f9804d15f101a601a842108462cbc12a8af8805700ac0468283006a1a44337868f00d20224042808b08560fb405a80bf00e62c3205fc42508422c4a05ac66f0d221a3c0468283005601a40448085011610ac1f68d9f0d2602d40a980b302b206c205ac2830d221a4c3388bb51766117438d81590166242408b8b3a8117171401a86910cde1a3c5de8421084e2ec40458b0e810b171401a866f0cb6196405f80851762109405a8b0e8113032c04440bf859e0074348868f08564b74403408980d2023401a86910cde1a4c347808917922f0421583ed1772108c0a98b170e3602ca044c069011a1a44337868f0ce20954044848f017e2c4c5848b0d08c2054c0c18fd3016502fe01a86910cb61a3c8438d9f074617ec8c080331d861502044c08d0d2219bc34783ed08b210ac2458b0f16d60f340718e5d0e461b0c59e86cf111e2d6a034c2cf011a00d4348866f0d1e0fe4044806d01c6107c20c841d01964d545da8b6d04960fb42458e5d079a1b041f98e1100424be40344089811a022406580be81a3056429e8157023a2f345af8b4d0376041c278826881970404167869307760bf205fc3f9059e00d4348866f0d1e02fc12a8b13082a2c341f6848b079a0fcc010827b0bee4d9205fc0350d2219bc3478bc9162e10540458bb88113023401a86910cde1a3c2e28417083602245da8b1301170fb40cb8623009a220a044c035082e17141fc808d0d2219bc32d86590d2619c40428b0d16d209240ac85bf16f22cec0d88b590b1e065438f4085859e0074337865b0cb2197c349868f07da188c235925504f617ec00493110d4500ae04680350d2219bc32d86590d1e02141f6842b005602242e2841f011602d61248d5c81172c141448b008113023404280890016022c01a8671016a2d9c463834709aa01048109166816b19bc3498671077602da045c6910d1e19bc1f6842b006a196c2fe855f0c02111c25983f308d601349aa85590bc1021604680350d221a3c05f808b085600ac20b8084811719bc063408996ca0a245c24085817e00d420c808505122e3412a8b04810b4d445b8402b96d60a245c4401d8cde19c40158089003a00b404283f3016a088404580cb017e2c9a065c66f0d1e1a443fd80c78016054a05fcb6905122e1a045c0b50cde1a3c044865b011618044428035107e210441c9159106d02d606a802d081619bc34786910ff6221406380350d260e842688251049e4d52034cb7d00d241245e540af974e13c45a240ab8886076c0148ba881430cf44eb409f9742026e20f8034812719c44968087a2ba2512041c589161200045b280ef083a39745d086c10b4638448248baa80ff3f5463e865b0cb20404004924505f901ce2138bb480d32df45e58595177901965818b0f0b2a2c6201ac8610069017616d905c806b38a41ae838513363f4c4828a7f008a001c543812d2502284a00bc383010609d41c18609006a0ad41098dd505ee021c00b403587060214050401782ee05cc098400b806a002c00b83530052148c85d805d00e5005e0338035001601d40348523013e03a475c90bb0bc201cc5d488c7002e01441a38065034101a6291809f1d7242ec012405d871e373429190bb000e01745d48d7f07da01a480d8311055214f43128c9680d32ea46bf9059008a04d43158c09043e325c5068a7a80bb416429190bb008a178494a911b0f09002e353800b00ce0114105400b80fe027c0228067000e01d404986a70c96002c082805d013619bc30280ab03fa06a411980688157019c03a80410c960d7c1ef84e081370414033807f01363faa02ec06700ea)) (q (ReplayFast.packedGroup 6 0xfb48bf805917961164595802b16d900c600e866f1626191401a80bf08362c3458783ed22fe399c2da845915f2016458c8b0100570b0446d401d803a1714015401d8062149c00e80090cde196434f82611cd21782018c031003a14f401a80090cde19645e68b6f0d3e2e5c2f0800f0b4a16245df8b7f0832039c5db933b165900c63378659162e178457f853d162a00c42d2869e806306ec3378b170bc2162400e8b0100122c1c58180e704ce2be424e92e1162100ae00e800904c100760fe84bd0cde19c400e802b00622c3401a803707f22d9c02080b70baa00d43378671016e1e0c2b94037806a00245c880ed0cde00dc12385e116f2162415e929b16b21c3c1d881d90a7a06ec5db40318cde19c402c932900622c3c021801305060fb422c804a8063012402c803116220f2424d8009160e4ca401581fd0d2219bc32d86590d261a3c338803507da452c22c87fb08f6004c1598af904c601842e2824718f62c0c3098b6705ae02dc18784391d561e341c940618cde19c458b8b6700e5012633783ed0cde19c4015804300260a0c02c93290012116423d856f006a2c8c03082470bc22c7c2c48b1d07620be2021c05920fd00c633783cd08d60fd2015c01d16122e7c02c802b048e2ea4994809e805700745cf8b09001219bc338825f11d6452c22c808300260a0c2b7401d8cde19c45b3802b161200745d4842500690076584803f003a2eac0048b8f048e00040188d9f174614f424f8ba716ae06ec11f40318cde196c32c8c7a803b00745b38030803b00745848ba1083200d2018c66f0ce200ae05b88c700470f9401a401d801219bc007825f0b6a07a443e8029004a2ea2007c66f03d50026348866f0d1e19c401a801d001e019416980690b8a002401584b722de3c840118b0d017e201c96e842b04ba0a8c009402380ca00ac8b783c3004600c425b8f211f8216246cf80090d22196432f86930d1e19c41278043011229ec783842b027a0a649cf804503f601fc5cf8001170a2d945a781bf0092166a03fc02b0086022417a8069006a19bc33880738082175405b4043849e00ac03284b71e42367c1fc8069001e00d4348866f0d1e19c42428043265a2db45d2856b0196054a021c0650056093c25b8f21001201a401a842116f22da45cf815902ae2cec5a486ed175900ae00480690b8a022a004c06900ca003c015801d006a19bc338940f0492090c58780b11602106c1f681971626116423d800915f206cc57f804301322fac0c6939315f501a6034824b00d2003c1248b1680d3019401580350cde19c40348fc100da2f045d4802900e60bd40de83fd03422572039c0350ce201cc1a3406d8cde1782034c00f005619bc034825516122c0c014807f05ea01b40cf407f805219c402086a703a2003c036c33b161501a601a866f0cb6196433885bf22e20f2c5dc8ba900d20bd40eb4069801e2c5c07e80650d260eec775406580fe003c01a80650496090c1248069162e2c2405880290c460b42032c07f0cb2302403f866f004a019412a807f005619bc3388bc1179e2e045d485950a7606840d14065801601fc00786910d1e071403684a100c901fe007802b0d221964347858900fe09441258255011e2c645808b031b3e077c8248b110e4238c41368b05001601b4215917f053212140c98d8080ff196c32c85bb00d24512036c00f0cde01b2034c68f0cb6367c2fd800f0d2219bc124824316322c5c58081db00d210ac036c3ed02a62c32034c1db001e367c588866f22fe36ec5868b050ad61794576400f80fe01a4348868f001e10ac8bf8d9f010a3c1c338801d090a12a47cd8d810062008c09e806d0cb2053c920869e80ff00d403f842500d21a3c6cf8691001e10ac8bf84851b0200c432e80851e0e197c14c939f0c4e0a8c05d80230ce204f41e184a10b121a4c1d185b5170204745a9859b171901fe034868f1b3e1a44007842b22fe12146c080310cba0214783865f05324e7c31382a30176008c338813d078612842c4807f170e2cec5a885b50212078c5bc408580d21a3c6cf8691001e10ac8bf84851b0202343378671002602b203fc0690d221a3c007842b22fe367c5d9866f0cb617ec5dd807f049636ec5dc9019170d01fe03486910d1e003c215917f1b3e2ecc5dd849f090a12a42508589011a007432d86590b762de412882cb015a3e6c0d980eb16b1003e034866f07da003c128824b0746228c042909300fd0216337803500d2003c4518d9f0d1e196c1d185fb04a2108c0a98ba5016600a4255407f976a2da45bc8bbb01de4e5a007c66f07da01a46cf806d006a228c0078427017e2ed2007cbc71792003c5dc406980560074337807f04a2092c0348b6b16f602d42f093650b12002496e845916b615bc71d808516521b0414c8e1128062e2205ac07f04a201a45b5824b16f62e8401e8bbd01de3a2c3608e1125422eba034c07f04a200ac01a866f0d1e107420c80b516da2ed45d2803d07da065c01484590ade01a499c872f01a605445a5806d0ce22d740ad80d12131034e3388ba5005201b434881b316ba1504244924101a3063462e40b5806a106420e807f04a21714015801d05b619bc33893650c26002496e84590ade021417a8083016e010446386491ece1ff2041cb9f08f62c9203fc06d005600d4337803707da116403f935508f6) (q (ReplayFast.packedGroup 6 0x3e007800d9172000400180090d2219bc32d86590cbe1a4c34786711d8a3e2c6cf84b5006a14f42fd84851d8600b41e0800d002609341a8844320ae2e7c5da8bbb0c7e0102009c0351172000432c85bd0d2600241e0868f0d221214000865b0bf6000c337865f0ce201ec1ee80ab0472415c06f8b9f176614c408a400d80122e440068b8e801f00040018659049a023a000c00b0006056400080190d2600241e08003006a00343488f1502ae004c2a0800f0cde4cea009c0030002055c00c86910d2606ac78a867100120f04463801300f619bc05b8035001a00a432d868f097214f40e5800f01be006c1f6933905b2035c38a86e11686270c04989ff12f60da44eb40198ce21a4c00483c100324e7433880010d2600241e080388033000c00086710d2600241e080790cde00741f983c3032e4e4c7338029118e02dc01a800d166e2ccc59e80f10762018c4eb899511fe0c040ab8c0d068e2cc41038201028220c43878018803b19c4000869300120f040018035001a2e445ac83b1273a056459d40138cde1a4c34780571b9a3224457400f805200245c88b5916922eb41d880a08003000c337800f174a00d4000842108362e7c9958ba0800300245c7800f174a03d4001866f1752178412682530b12168c0008b6517420af40ef84950446055c5ab81b71689003e256800301fe00245c7866f09a2004c129800f0bc22d945d0824d0b1200040739341164a020c39492e1078a1dec5d1849b0a7a055c0578406802719bc3478691000603fc25684d10ff6116432d86590d262ea40128013173e020c02693290b7e0b6406f8159036606fc5f58b56802719bc5d480250b12000c07f84ad09a200d400486910d261a3c3388417174216d40ac800104b206fc0ab80471b0210ac5a283c300260a7408381e317090036337867103ad000e01a80030012095c3378031001a2c340cb83ed0042007458980f500062c0c348868f0ce2452c02c803307960f340098b0f0916030c14e849508364e545828b1715f6178458485890052272411381b302a2490457e84f11629003600e803116260084004866f0ce210542108b0f162e17842d18b190c7e2c240148041105e01dc1f2800d159100c60108003003a19bc0188b7d057a00dc5da8419017e2ef45e485e10b12168c5da803f00124d3c348865b0d1e19c432e8ba500523a2c3608e11045a0cfc5a58d9f1f1a2f1424285fb0a2e391408a4037803a000c0188b7d00124d3c348866f0d1e19c41f68197007a2ef420f8bc90bc2162401b914b00b200cc1e680130916030c14e939317162cfc70f8dff1db100de337801d179217842c4800316fa00249a78021006e2db201ec66f07da00740018b7d00421a4434783cb22fe452c9b98b2b0b5a2db2018c021000619bc211841d084e00c45c08b7916f60fb48bf8c41068a116458f8b6117060b0431f88da806310742118021003a00243378671007a37ac2f0858900862e7c84385a3177618fc01840438d2219bc347867107da065c8a58059188200cc1e680130916030c14e8c5d17122cf470f8dff1cc500f6001800904ad00de81893408043000c00e80090cde2e545838b73269e00843608e11006a108c20e842717222e4c5cc8c41068a17845b18b9b25a5008672f8009265e2e44337841d17260f2c8bf87231ae9000e00e8003004201b40048261174a00a401b402180120084001806d04c100e6355804080430084001801d001200dc0148b8f048e00a45d4800b1bd607a4322803d050600e414e8b9d164a0afc474403d8cde2bbc348868f0ce24b343cc8b9f091e158201cc24700522ea4322800b038a25cc338866f002207f43378aef0a8a00a43498f89145e39243a282a515b500de0f480030cb21f4a010c01d00121a4c3388b071626008458b864516120ee40204021803a2c4c0048b0700061a4c3478671048e2c2458080291ac62c141578285006e2c6416c824100160084017892d007a024a01bc63f0057002c4b44003803a002433786930d1e19c40158037000600e458b8b130b5216941238b0f163200d458482b71602105431f8b0d02e201040cb8053007b0c8403b93828073000c1418037003a00e42d485a5048e00d4030803d17962e9416083b31b7100f6338841d17862e84160863f1b720e940204039801200749a78003050600dc0158bc900722f3c2da80428073196c32c8613058218fc2dc82eb007a1cfc5b886c51bd6397a001c235006e00ac00e86910cde1a4c3478671009601242d485b517922f3c16084990c7e00f45b88deb259a1e6402a8ba900722ee4597848f023a20bc83284610006014408b403d8c7e0b04337803d08462ee41f6917f08b2236c597403d807a4ab4365876d1bc9012600e804b006e00ac02185a5048e00d40308049178610745e54061a6b62db2024c0350cde196c3478049177a128c20c8bb528360fb436086c308b21dbc3678c0116564ce42fd8bc51b6e0f2421c85e5171501263378671083a18fc0248ba0809700dc015801d0cde19c458b8b130b4a091c58c8b09160218fc024c82f00a2483a021d355006900de015801d00122e645ca8b070b522e4c20e803480633914020402b801200ac583801d172a109c01a402b803a00c401586390c8a2f2c2da809b177900ae018801d0cde00d405f841f084e2ef45da8e670b6a) (ReplayFast.packedGroup 6 0x3f4c06e80fd1e623f4c1eb80050262013403a81430bc2261c6138c6c803703f402680751e62050c2a2805d031602d416a8f3100ea013407e801b20061d2c3eb89870ad90176798804d0a8a03f4014800b033e030405592d70326062402e8404833f3cc42a280fd060219f42e9820500c2261c393809e828715144a580d50286038c0c580290ba60c0407341978056062c0b84195800e1a820c9c0ab012e039a0c7c5b70261062e102900700cd062602680c10e5a02ba09dc13b038d061e07e8e4d2006227416a80ae82c701fc276413b812e02ca080d19502ad03f67e980fd02c604a4080813a82c701d4082813b82fa06142998278821b3f4c03a810505aa0434030809902ce03bc798813b150a1d840be87c302c503f61df80fd030a3a54299817c830b14d40be4181837215cc05f880b01dd05fe2908a4c82fb001c351406982e2054c030806901c60044064809902ce02fc003817f0ed633f40828007070e05f202fc6c91916017c72b417f870e05c40828435232a1f043f38f6f02621b240bec2ad077901a60b8806902a500d6214803482f70ff401a41778baa00d20b7c4fb09c505b627d845282bf13ec0c3415989f6062a004c4470011055e0bd800882ab147c00440f38a360022022c2b9008901962a98230809703cc01a4049a31a17fa022ceb9009100461c08043009601340718155011205c40228009086a019409880110c2a261c1fb404b809604c4032c1710572054a025c60d000e05542c48381008a012c0328fa482ab04140b8810302a71aac61041518f2a3b3c2178464829f02e4034934480f701ec04d40c5840a39243a587e70189052e1818301015d046e095811b01ba315a0a4c6350265051e32a92630ae21ec432991208087183c021414381c608144a54141a68a1aac036407981aa1aac06b400b801601e203dc00b00f50136005804c8037002c00d407d801601f206ec00b01b904fe00581f0821b002c08640c18016030209bc00b026d04f6005816c8277002c38b40f3801603ca09ac00b118504ce00583188263002c0e2412b80164922091c00b241d04760058f5c8237002c9a94117801637d208ac00b195d044e005939c821f002c979410b80164832084c00b1b35041e0058d90820b002c4294101801620b207fc00b108d03f600588a081f3002c46c40f7801621ca07ac00b15b503c60058a1e81df002c4d540ed8016281a075c00b14e903a60058a9e81cf002c4f140e38016268206dc00b1545035e0058a4881ab002c55840d380162422068c00b1251032e00588de8193002c4c040c3801625ea05fc00b134902ee00589d68173002c4a840b78016251205ac00b109502ce0058a168163002c51740af8016270a056c00b143502ae00589348153002c50040a3801623fa050c00b11ed027e00589568137002c49640998016239a049c00b122d022e0058910804f002c013916d00990226005808b124e011400480750ed6024c516816715b22b1c42d80071f021e9c6e880888127002c7d9928114e5023e0228dd90011022e0058fd31f61022600586a302c62b62043c60b07d203da042c3110041020e1c7804a809f181c02740778d924a5482c80450a4618ac7558076810317c481d407f87c200d203cc0791e3a013418e80790052231c02280010032060c08a83e703a501ee014808680f3013418e8fd3118e001c1a3831d006a0f940548f8f03421eb475c87d7028e01041028eef12cd01de05183411541013670e807700f224842928389009a007402292810b923d3429a8aa080f32b449408a27008a00240b38075136a0c0c7988961157e04a44a140779fa6248403b9281144d01de03a89b5157e04a40228f3112c22a9c04b8aef0012059c0cd870314c200d2039c611009501b60058ac880d3183c290802c80cf0814194406587023862031ca5b0d4e2972030c04500110006000922080bf00044864059800203a202bc00107c50156000922a80a7000483e40518002304a026c0011d49012e000921e80930004602404780024232021c0011add00fe0008c3c807b00043ff403980024b6201bc00124b500ce00091c680630004812402d80023692010c0010cd90076000869a8037030450089f70d5e25ea00cc0011afd003e2e780348013020457280091fa607da004c009001e3eba009c4c10069003e3548fad0013019c00488b705a90026004800f00262b7c03a89af12362ae475483e50baa21c41028f3112b5004e0078019154a182c03a89af13e60c0448d8013157204a456691530cfe3e046e187a703fa41c2009c00f00322a94009837d213d004e000800f123601d44d78019154a00d400d8ab9025215d41ef89f30bbe071433e85c50c160024009895b060222cc51180071e7e07ec1378acd019246e41fe8dc30a9a152c6968c95190a080c25f84c3044a057a00dc001001e177c0e28019154a182c03a89af13e60c0448d8521157240945118acd02523e046e187a703fa262c1524019801e004c4ad800f15723aa4007891b00ea26bc004812914b20f843c987ab0669004e05c80bd042a1cf4225938e801f1a9c004400d87ce0f3c36f400980ce2b92001c26f0009000600081570005000645c800d001e14f40009145001219bc01a8025179e2d345cc8bc917820b0424c805f0c7e03d420a8bb907da11645af81b70475)))) (q (q (ReplayFast.packedGroup 6 0x61c0bc405980263ff423283df130e10bc21a804d01123b3c1af90911065007e7e98178803b01840598011038e01d406480b1005202bc1ab80ed01fa03c400984d9015a01fc27587ad0f2a3ff47e980a08023016403e8f310021005e05480eb0cfe3de2008c061002e0224008860d009a01e421a854700ea007430985e702821fac3f784d707ce1afc3d5879723961b7c3208132803b151c00380750d3e039c08585270f7e474c3ea87ab02824d9c0a486de8023005c467807500220e04044801d015610d40a0801f02061fbc086861301ce1efc3d58162821b10d45318ff7009a02f605e8130820701d40088017119e0e0400e801f015605043d78162803f01d4099801f0269039e003869f02164672055c0d5003e039a02cc28300ea182403e801107020164087801c80fb3cc40bc40598c123f94081403f81521aac05d400d863a02dc0899345040a0f9c19386550e9a1ebc006401f8a4202aa00dc06108b2006c036803d08b2049426b805900fa10bc000801f0d2e00fc27e807f01ea322c09880fb8cf605ec6e4403f89ae00fc281401f824a148c0d881ab02ba140c293901d1eea007c2b3815880fb135c2918efb0a0e149c0ae8df9034e06ac34b8dbd203a03ec7c292e1095a07e202cc03d0162148c3df87490f56016403a812b02e239240fe8123009a3dec1af401b824a03540368523011210d403e8383003606c43e0808d0f2a01fc233407d81aa022421a806d09ae03f409280b1027e1d1403a800702e2010407a8e4900fa05747f88121023e465401087c10f86150c3f388090bce4324054407d83fa05c418185231bf206ac01581230d2e0994026810d00f904fe06a84350a4637443ee8efb232a149c0ae8df9034e06ac01586971fde099480e804d1fda39bc97f898a803700f41c18089003606aa095c0751fa60102086c67b21e9033e03088290aa60d7c06680cf046e07e430091931c7d04169a2807f09cd03ce03084d9026203f4002893b020a012e22c804a80af03cc030903b01fa03d405484d90cfe015c0988963011224ec068810582ce025c10886ff0335015e1b1805681e746d400240578d921a0481d807500ae430205fc6130329012e009800f0095029e05f8565020a14840308145184203f400286c905624a54945817f01de149c6ec87a71ba236fc0ae816710360262017c02f007f149c0be402f86c600bc09886810c1601840b880bf0216029c2178c8b011204ac20481530aa21a0430580610a420d8c08282b110ba0434945809904de057c0b38c7e805f026c0308171021600bc04485b70d561fbc61087c310ba140c0b38098805f018405f810b000e182c1b18c330aa6029c217907b007e00bc0b740a780c2140435587bf18421eac07e84e8807b029c01e40ab80ea03040798075000e0c04055804d00e2050c04480d7268a10d426b8147027e04c20a3c5491eaa3dba09fc5230226035c05186952166154405e912b04de04fa055c07901e6050426b80750a460f9c35580ab022602240bb91ce82871aac03a85230d320354068806d008205c409980f3075e135c0bc878b015201fc257410f800e02ac03a85230d5603440368041005603cc09681f502f102ae03a8071009a148c34a80d701d603cc0038113268a135c1f386df0f5a1f5c2b681470262081498e832b016e09d402f40718156043c34a80750aa6148c003826f0146044c06b80ed00e23a1409fce41016d043e055810f00e205e209bc0a1025202b2087c0e50d2a01d42a98523000e09bc74286ab02030354068811d1c8200aa072c075018102ae03a80ab0183051461040ab80ea148c07980ab118e060c26b80c1025208443d3807f24c503060518357032102ae07985230156030435580a2818303cc05ac0e5028102ae06880e500d902063098fcf04b604c47fb808880fb42cc098405b8bf2016a039c16f004100f603a8037004e013400b838300c201cc02e807d007a02a40b88041024644dc180874f01ea136436b8eb9026100f600b8383006e009c039805d02a600dc1c18017004e01cc03e805d007a013400580790d5602ec9a283e702ee06e203ec0810ec9017675c800480b7148c9758f752039012609f8062804f005c3038026807b005c0158fd3004b1aac05b4017807a016c1c1911d02ae057434183110092009402680170a8e017480d405b9e6200f40ca805b04c6009402680170a8e01d400886130bd21fac3f787c3015605740ab807d016a193435584d901e902d607391e101b501f603e80d681570094026801700b6184c1c183750cca1a8c29380ab02aa007415093068157151c13185e90fde1f0c05580790d564e6407a40ab81ae213c9a2407da32a4d1202dc025009a005c2a3838306ee0dcc0ae81570cca016c78086a300bb1a842938613240a01e202dc38306e619941bb817326ee0aa47cd4017802e0222012c3831205006e0ae8100800b04c4026854500ea0094002810500c24a0416a80ef0192030c0ba84d9060e37f401180be800b013409880051e62009400d820500ea043c2a283a500c24a0416a809f029605d426c8dfd0046053a00dc54501fa3e0c39687d10fb61d3c030928101e232fc09b4005826201340d28f3100ea04c4026854501fa050c002802b00fa05c4091819706fa3e0c00583c10fb6034416d805a800b3cc403a81310036) (ReplayFast.packedGroup 6 0xc06a8061001a01d40b8830301ea1364000802b002a0344008809702ce1d8c02b80fd0336022431486ff0422001200ac00301aa006c7e98075000605c4006804100c20354036807f1f950006001806109b2003403a8171060603547988041002200044858089009a10d42a380151c9a1d2c3a287e71ba21ad45318e590ce6468a00ac0031e62004400d80d48023000c03a804101d60184006817101a204cc1d7400380223cc400880030d56018c0448015009a01d403c86ab184201842a384d9003a477c8e980bb0a4e406a00ec0610112184c30a863b0262408c29389870451005603c890b011202f400680610a92185435580a31a820122008c00300220224030801f00f1004e03a81528023000c044800d00ea004400a802900c2004c04d80e3018603bc1838fd30ec60262009c0fd00c202240068fd30026252c06580b9086a059c03f8dd2802700340448033002600743f887ef0e0e1e5c77e91cb00fe022a019c0d3039203a200ac003002900760448435001a09941b185b71aee04c430986812182177c20490ff0c6a34d200ac00d00ea022403080fd002a099400e80e31fa6026406e8efd0e061cd43f3828f0c7a35da00ec00d04ca03f403083031c9a1d2c3a287e70eb216dc1b6813102ce46d43098d771fa6034a00ac0fd00c2003403a809b129603fc05f8e4d086a1d2c3a2806b0fce374406585e70712148c32885010a0e149c0ae805a80230014001800d06c61a0420480750c220134044806101fa011c1eb810b07da031c0bb91cf023602e409c808a80070054001801100c201d4014800d06c6007400280071d92017a00ec04d00c201d403d8eb9026203941818205127e0d1a008c07500060134006800100d20c0c7988eb9007e04c2001c015000618142a9806100ea00a40068363003a0614798804702be252c05c83d70196001c008807f04de25f200ec55300c201d4014800d06c601ec654801180ea001c01c8db104d601ca001c60500c201d400a8029001a0d8c141800700be04c4001818300220e44463803b00fe0d1c2e2801302f64c2c01a4003802a01d40068363005218140308283000e017c0988553003a061407e804702be0f5c13780031a9604f4079817b189a034a00aceb9002a000403a8069026200540308033001a0c0c01e8115016a013401fcfb90d56151403080d700c619ec26c89871bf900f6141810f00a900ce7988015802a007400680fd1c9a1d143a687051d7204c4002893b00c2003401e804b0066084426c809e807b034c14f80da806703f40308efd0095007602e80fd00c201d4071809b001a0d8c49d809901ba059c0cd87030f2a016200ac07502a600cc0068363003a00ec2e28014807718142a9806121be24bc4328237013a3cba00ac00d002a39243a586bb0d5602dc07b801d00f202fc03083030026192417382df007601fc0a0403b8e8a1d643a587950c0a154c1b1846908c60a1c04a842f086210cc1b688330c021a1c0ee8e3e802b00341b18eb902621aac05b80f7003a01e405f860526c2018418181fd040607fc1af90df07be1714009834f0ebe033c05d80150c921ff43c8846908c60244144843108660db476083970d0d00561a787c10ebe07fc1018061001a0c0c17382df050a0a2c1b6846902d205ac3c98c390fc2012400a8d610a521a1a00ec00d06060072019c00d06060d8c03a8391002200760268eb90262390c012401180e23992006c061003a003401980d1007a0044940807900ea010405592190152050400d8dc48067007400692810d56028c06b803d0112007e355806309b20504009810500fe3302006c011003a063400f800d00521a0c188803b0056035407a80eb012e13643c5903b20360aa434b86130a4e00fc028815d02c205941bd826309ca036404280890a120cac0198011005603ac16e82e301aa025c03a8171031a0eb41db8081033a4764380804d0e923a1419481fd00f9020603a80a102e101f66358c4f18d2080c0ff85dc80a30edc0cc403f803a003480d90590d06063401f915b25c61cc408c926f010900fe00e800d0076406c293903b0c26004407a807502e2035401583110d0600a400f818d04c6036403e808903fa0814026835f1d0a0144080403b803e0044012801d031a00343c58697207641649c0801f015600fc3df87c10faa1cd43ca87e700f2025c04080cd0076191c2328ffd086a0f7c044832b026202bc953804c815f1cd40a8835f04c6209a01dc097003a06343c5869720361a0c149828f03fa0814131804d22b642cc01d8ecf1f4902ae00f80e4807f007c03c801d001a406c293818d0f161a5c34182a9207641649c0831100520ce400f8011012e1aac03180f71b7e358472c815d02c20594218843301120dec12d832b04c603840988033007e01f414882df0e6608bc3a483290646049c182822a80fb025c14787330e920284194403f840608140ff822b009a1d9c742839d02f631a2006c01f00ea030400f803f00fa0d5c00f8075008201e400880a103aa025c02484d906020634006804d0006022421a814702621b242ef816d127a31d431a86430c8231dc62f8a3718e5000e00380750aa61814742800280fb007c03e80a18252050203ed0030e9a1ebc6ec8140803f4a0400ec01d00c202cc00881c700ea0324058801f014204ec02c87930e92)) (q (ReplayFast.packedGroup 5 0x1eb43d387b10f5e1f8c3d9874f003200a405d83010cfe2024193854303fa0814026835f0b0242cc1ef85c5026200540bd863b09f20cfc2ce4019a5a2019c192864f0176013417f901b0aa6008429382c2801f003c14180030d56028c9a28013001a0004003806100a604b4083400f8d564d14009800d005202ec180800100c23ae405284d7026205d402685450b8e008c6fe400d8d56000c03a800101124d140518c210226018402480091bb2018426b807518421ec43d7874f101202ec014929102f2002e88d86ee8013194c2a38549009a04c430587e91b85000e000800d02f2001c00580090052000c303860f0c160224072804d018a0092001c0750016054c006800b001200a40018e490e961d343f387af02823884355801900c202dc85b83df009e022403b818e800705040fe83030016002401480830d56018405b84d70092081402690b3026219ec00183df0059002e000800d01620064005400d804e00da005c02b00ea05c4036800101d603e400480290606002c724874b0e8a1d3439a87590f5e03d46d983df009e022414683ad24a5002e03a806d000200240fe8123009a182c04390b30262000430580f920b203d433d817b06623d1480e8ea70a4e14cc6cc8dc91bce037a004c00906c600dc013800c801305e40728001000e0024036800b009a006405480eb005644b4030874d09ae008c808400b822e02a4075831d008200040a582170056018426b80490cfe308c092800b03fa39243a28dd10eb24a8c92985430061002e26b860b00161e9c85b83df0b0a0d7c2a187190111002e30587592546494c7608c1d0a860224131815d0b0a41e4767400982820394003800102f2052c71086ab0032018405d80b709ae018c33f800b0c1600cc004802d21660f7c098801502f612f44c88dc8801300040a6867f00c2135c00c821b041e003c0448eb90aa622ec1a58131025e05ec01a80650012056c4a787be806b10bc1ef84731ba605746c2400f83fa099400781310bbe28e42a8862f022245c41ef812f048a139c93587ad011a22aa007c00f00dd00ce000860b0176018c33f806109ae006405b814b00060f7c01681fd1c921d2c3a287e71ba24a8c2a1857f0066177c0984033800216dc018c009011100b62c2835f0a8615440448803119204c2001c4e70f5a1e9c3d887810f661d3c72481fd216604c40bd80031de613d2005c31d009a002c102817700460602004c60710ca10bc0048fe91df5007e03a8040803b01d4290802d008601840208115025a042200dc0ad026e376200acdb3255e000a008c12d012500160008521006201143058004800705ec00780348003) (q (ReplayFast.packedGroup 3 0x1e003800302fa0614299800980522242003c00f0016000c003806100120042007c00b0006022c07e8061021605f42938f7e801b3cc4001400b9fa6000a004c0fd20b5000e00681cd00060a0c006806d0002001c307801c8007000c00680d101d601b400f81cd023a003c044800100c2135c1d780f5001202c40058016801f0034015801f00da000c08e800f009a019c3a687af011d003e001800d023a007c00783290e9a1ebc001800d023a023c036400f8c0a154c006806d03fa0d7c2c083df0bbe04c400386a301ea149c07d400d80060034009831d0d564d140518113001e02dc000800700c2181c26b80491bb2) (ReplayFast.packedGroup 1 0x3400280750002001c00180c8800f00bc053804c80074a040014005800e002c001800500c205f40c2853300361ec43a78009030d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33330 : (runProg 6 (evenMask 217) (s33330,get4 s33330 0) p33330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h64 h76 h80 h84 h92 h95 h100 h108 h112 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u76 Z2275 76) 108) 112)
  have u106 := (R u112 (R u108 (R u76 Z2281 76) 108) 112)
  have u124 := (R u112 (R u108 (R u76 Z2287 76) 108) 112)
  have u48 := (R u112 Z2454 112)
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
  have good : Claims4 f s33330 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z873,(R (R Z5506 u120 120) u124 124),Z873,Z873⟩,⟨Z1787,Z6858,Z1787,Z1787⟩,(R Z2770 u125 125)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4499 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1075,(R (R (R Z5677 u100 100) u107 107) u120 120),Z1075,Z1075⟩,⟨Z1968,(R Z7058 u92 92),Z1968,Z1968⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u71 Z370 71),(R Z4997 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),Z5974,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7491 u92 92),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3454⟩,⟨⟨Z644,(R Z5338 u124 124),Z644,Z644⟩,⟨(R u126 Z1535 126),Z6442,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2608,Z3656⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z915,(R Z5563 u120 120),Z915,Z915⟩,⟨Z1830,Z6895,Z1830,Z1830⟩,(R Z2846 u63 63)⟩,⟨⟨Z287,(R (R Z4584 u106 106) u124 124),Z287,Z287⟩,⟨Z1112,(R (R Z5722 u107 107) u120 120),Z1112,Z1112⟩,⟨(R u7 Z1995 7),Z7156,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z431 65),(R Z5045 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1302,Z6054,Z1302,Z1302⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z7595 u92 92),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3500⟩,⟨⟨Z684,(R Z5371 u124 124),Z684,Z684⟩,⟨(R Z1578 u63 63),(R Z6542 u92 92),(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2644,Z3692⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4240,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,(R Z5599 u107 107),Z969,Z969⟩,⟨Z1900,Z6931,Z1900,Z1900⟩,(R u64 Z2895 64)⟩,⟨⟨(R u7 Z312 7),(R Z4687 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1139 7),(R (R Z5780 u106 106) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2042,(R Z7294 u80 80),Z2042,Z2042⟩,Z3351⟩,⟨⟨Z509,Z5243,Z509,Z509⟩,⟨Z1352,Z6162,Z1352,Z1352⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R Z7739 u92 92) u95 95),(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,Z3548⟩,⟨⟨(R u7 Z720 7),(R Z5428 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),Z6646,(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,Z2664,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4412 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5627,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1937,Z6987,Z1937,Z1937⟩,(R u121 Z2955 121)⟩,⟨⟨Z334,Z4937,Z334,Z334⟩,⟨Z1191,(R Z5830 u124 124),Z1191,Z1191⟩,⟨(R u121 Z2128 121),Z7375,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3390⟩,⟨⟨Z603,(R Z5301 u124 124),Z603,Z603⟩,⟨(R (R Z1419 u12 12) u20 20),Z6350,(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,(R u121 Z2551 121),Z3595⟩,⟨⟨(R u1 Z817 1),(R Z5461 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1723,Z6778,Z1723,Z1723⟩,(R (R (R Z2713 u100 100) u120 120) u124 124),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3839,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z888 u20 20),(R Z5524 u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1803,Z6876,Z1803,Z1803⟩,(R u126 Z2807 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4508 u100 100) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R Z5693 u100 100),Z1082,Z1082⟩,⟨Z1973,(R Z7069 u80 80),Z1973,Z1973⟩,(R u64 Z3078 64)⟩,⟨⟨(R u1 Z392 1),(R Z5010 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),(R Z5990 u92 92),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2332,(R Z7524 u92 92),Z2332,Z2332⟩,Z3469⟩,⟨⟨Z650,(R Z5343 u107 107),Z650,Z650⟩,⟨(R u126 Z1542 126),Z6466,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2613,Z3665⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4112 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R Z5578 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1839 u44 44),Z6900,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u127 Z2862 127)⟩,⟨⟨Z291,(R (R Z4610 u107 107) u120 120),Z291,Z291⟩,⟨Z1119,(R Z5744 u120 120),Z1119,Z1119⟩,⟨(R u71 Z2010 71),(R Z7179 u95 95),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨Z459,(R (R Z5054 u120 120) u124 124),Z459,Z459⟩,⟨(R (R Z1314 u30 30) u58 58),Z6074,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2412,Z7610,Z2412,Z2412⟩,Z3506⟩,⟨⟨(R Z700 u80 80),(R (R Z5387 u107 107) u120 120),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1612,(R Z6562 u92 92),Z1612,Z1612⟩,Z2649,Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4247 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1002 84),(R Z5606 u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1908,(R (R Z6936 u80 80) u92 92),Z1908,Z1908⟩,(R Z2901 u54 54)⟩,⟨⟨(R u71 Z319 71),(R Z4703 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5786 u106 106) u120 120) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2054 u48 48),(R Z7299 u80 80),(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3357⟩,⟨⟨Z519,(R (R Z5256 u100 100) u124 124),Z519,Z519⟩,⟨Z1387,Z6202,Z1387,Z1387⟩,⟨(R u57 Z2518 57),(R Z7752 u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3566⟩,⟨⟨(R u71 Z742 71),(R Z5433 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),Z6682,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2668,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4447,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1041,(R Z5640 u120 120),Z1041,Z1041⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7002 u95 95),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z338 7),(R Z4956 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1203 u20 20),(R Z5855 u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7418 u80 80),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3424⟩,⟨⟨Z615,(R (R Z5310 u120 120) u124 124),Z615,Z615⟩,⟨(R (R Z1469 u30 30) u61 61),Z6370,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2570,Z3610⟩,⟨⟨(R u65 Z840 65),(R (R Z5471 u106 106) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1744,(R Z6786 u80 80),Z1744,Z1744⟩,(R (R Z2741 u54 54) u61 61),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3858,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z901 84),(R (R Z5529 u100 100) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6887,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R Z2821 u120 120)⟩,⟨⟨Z263,(R Z4544 u120 120),Z263,Z263⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5698 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1977,(R Z7075 u80 80),Z1977,Z1977⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z415 65),(R (R Z5019 u106 106) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),Z6006,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2342 u125 125),(R Z7568 u92 92),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3473⟩,⟨⟨Z654,Z5348,Z654,Z654⟩,⟨Z1547,Z6502,Z1547,Z1547⟩,Z2626,Z3672⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4201,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z944 84),(R Z5587 u100 100),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1873,Z6918,Z1873,Z1873⟩,(R u127 Z2869 127)⟩,⟨⟨Z296,(R Z4640 u120 120),Z296,Z296⟩,⟨Z1125,(R (R Z5750 u120 120) u124 124),Z1125,Z1125⟩,⟨(R u71 Z2018 71),(R Z7206 u95 95),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3321⟩,⟨⟨(R u76 Z469 76),Z5216,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1337 u92 92),Z6102,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u112 Z2431 112),Z7665,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3527⟩,⟨⟨(R Z704 u80 80),Z5403,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1623,Z6602,Z1623,Z1623⟩,Z2656,Z3715⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4307 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1009 84),(R Z5613 u106 106),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1920,(R Z6961 u92 92),Z1920,Z1920⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z324 71),(R Z4715 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R (R Z5805 u107 107) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7322 u92 92),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3375⟩,⟨⟨(R Z545 u107 107),(R (R Z5275 u106 106) u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1391 u92 92),Z6262,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u121 Z2535 121),Z7798,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3581⟩,⟨⟨(R Z779 u12 12),Z5438,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1695 65),Z6713,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2674,Z3775⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4460 u120 120),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1051,(R Z5647 u120 120),Z1051,Z1051⟩,⟨Z1955,Z7021,Z1955,Z1955⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z342 7),(R Z4964 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1210,(R Z5863 u120 120),Z1210,Z1210⟩,⟨Z2207,(R (R Z7448 u80 80) u92 92),Z2207,Z2207⟩,Z3430⟩,⟨⟨Z625,(R Z5318 u107 107),Z625,Z625⟩,⟨Z1490,Z6394,Z1490,Z1490⟩,(R (R Z2585 u54 54) u58 58),Z3642⟩,⟨⟨(R u65 Z849 65),(R Z5485 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1761 u100 100),(R Z6819 u92 92),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2749,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z905 84),(R (R Z5548 u106 106) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1822,(R Z6891 u92 92),Z1822,Z1822⟩,Z2829⟩,⟨⟨Z268,(R Z4575 u106 106),Z268,Z268⟩,⟨Z1105,(R (R Z5703 u100 100) u124 124),Z1105,Z1105⟩,⟨(R u7 Z1987 7),(R Z7130 u92 92),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u65 Z424 65),(R Z5033 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),Z6026,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2347 u125 125),(R Z7590 u92 92),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3491⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5360 u100 100) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1574,Z6526,Z1574,Z1574⟩,Z2635,Z3679⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4220 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z950 84),(R Z5593 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1894,(R Z6923 u95 95),Z1894,Z1894⟩,Z2885⟩,⟨⟨(R u7 Z305 7),Z4676,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1129,(R (R Z5766 u106 106) u124 124),Z1129,Z1129⟩,⟨(R u71 Z2023 71),(R Z7255 u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3328⟩,⟨⟨(R u76 Z480 76),(R Z5233 u124 124),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1341,(R Z6130 u92 92),Z1341,Z1341⟩,⟨(R u112 (R u108 Z2481 108) 112),(R Z7698 u95 95),(R u112 (R u108 Z2481 108) 112),(R u112 (R u108 Z2481 108) 112)⟩,Z3534⟩,⟨⟨(R u7 Z713 7),(R Z5410 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1654 u92 92) u95 95) u128 128),Z6622,(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R (R Z1654 u92 92) u95 95) u128 128)⟩,Z2660,Z3722⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4363 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5620 u107 107),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1924,Z6975,Z1924,Z1924⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z330 71),(R (R Z4724 u120 120) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R (R Z5812 u107 107) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),Z7341,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3384⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5289 u120 120),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1398,(R Z6318 u80 80),Z1398,Z1398⟩,⟨(R u121 Z2544 121),Z7810,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3589⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z5445 u100 100) u107 107),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u65 Z1703 65),Z6757,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2683,Z3782⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4464 u124 124),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1070,(R (R Z5661 u100 100) u124 124),Z1070,Z1070⟩,⟨Z1962,Z7030,Z1962,Z1962⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z363 71),(R Z4982 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,Z5954,Z1222,Z1222⟩,⟨(R Z2213 u44 44),(R Z7463 u80 80),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3446⟩,⟨⟨Z632,(R Z5324 u120 120),Z632,Z632⟩,⟨(R Z1498 u125 125),Z6418,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2599,Z3649⟩,⟨⟨(R u65 Z856 65),(R Z5500 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,(R Z6846 u92 92),Z1765,Z1765⟩,Z2764,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3833,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z881,(R Z5511 u106 106),Z881,Z881⟩,⟨Z1788,Z6861,Z1788,Z1788⟩,(R Z2771 u125 125)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4503 u100 100) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R (R (R Z5678 u100 100) u107 107) u124 124),Z1076,Z1076⟩,⟨Z1969,Z7060,Z1969,Z1969⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R Z386 u80 80),(R (R Z4999 u100 100) u120 120),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u57 Z1242 57),Z5978,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7492 u95 95),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3455⟩,⟨⟨Z646,(R Z5340 u100 100),Z646,Z646⟩,⟨(R u126 Z1536 126),Z6446,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2610,Z3658⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R Z5564 u124 124),Z917,Z917⟩,⟨Z1831,Z6896,Z1831,Z1831⟩,(R Z2849 u63 63)⟩,⟨⟨Z288,(R Z4599 u107 107),Z288,Z288⟩,⟨Z1114,(R (R Z5723 u107 107) u124 124),Z1114,Z1114⟩,⟨(R u7 Z1996 7),Z7158,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩,⟨⟨Z436,(R Z5048 u120 120),Z436,Z436⟩,⟨(R (R Z1310 u30 30) u58 58),Z6058,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z7596 u92 92),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3501⟩,⟨⟨Z686,(R (R Z5379 u106 106) u120 120),Z686,Z686⟩,⟨(R Z1579 u63 63),(R Z6546 u92 92),(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2645,Z3694⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4243 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z997 84),Z5602,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1902,(R Z6932 u80 80),Z1902,Z1902⟩,(R u64 Z2896 64)⟩,⟨⟨(R u7 Z316 7),(R Z4688 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R (R Z5781 u106 106) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2049,(R Z7295 u80 80),Z2049,Z2049⟩,Z3352⟩,⟨⟨(R Z514 u12 12),(R Z5244 u120 120),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1358,Z6182,Z1358,Z1358⟩,⟨Z2507,(R Z7746 u92 92),Z2507,Z2507⟩,Z3550⟩,⟨⟨(R u7 Z722 7),(R Z5429 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,Z6650,Z1659,Z1659⟩,Z2665,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4415 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,Z5628,Z1023,Z1023⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z6992 u92 92) u95 95),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z335 7),Z4947,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1196,(R Z5833 u124 124),Z1196,Z1196⟩,⟨(R (R Z2131 u106 106) u107 107),Z7381,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3413⟩,⟨⟨Z605,(R Z5304 u120 120),Z605,Z605⟩,⟨Z1447,Z6358,Z1447,Z1447⟩,Z2556,Z3596⟩,⟨⟨(R u1 Z823 1),(R Z5462 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1724,(R Z6780 u80 80),Z1724,Z1724⟩,Z2719,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3840,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z891 84),(R Z5526 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6884,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4515 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R Z5694 u100 100),Z1088,Z1088⟩,⟨Z1974,(R Z7070 u80 80),Z1974,Z1974⟩,(R u64 Z3089 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z5012 u106 106) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),(R Z5994 u95 95),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2334,(R Z7529 u92 92),Z2334,Z2334⟩,Z3470⟩,⟨⟨Z651,Z5344,Z651,Z651⟩,⟨(R u126 Z1544 126),Z6474,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2619,Z3666⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4115 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z941 u20 20),(R Z5579 u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1842 u44 44),Z6901,(R Z1842 u44 44),(R Z1842 u44 44)⟩,(R u127 Z2865 127)⟩,⟨⟨Z293,(R (R Z4612 u107 107) u120 120),Z293,Z293⟩,⟨Z1121,(R Z5745 u124 124),Z1121,Z1121⟩,⟨(R u71 Z2012 71),(R (R Z7193 u80 80) u95 95),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R Z461 u12 12),(R Z5205 u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1320,Z6082,Z1320,Z1320⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z7645 u92 92),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3517⟩,⟨⟨(R Z701 u80 80),(R (R Z5388 u107 107) u124 124),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1614,(R Z6566 u92 92),Z1614,Z1614⟩,Z2651,Z3710⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4248 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1003 84),(R (R Z5608 u106 106) u107 107),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1911,(R Z6938 u80 80),Z1911,Z1911⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z320 71),(R Z4704 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R (R Z5793 u107 107) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2055 u48 48),(R Z7300 u80 80),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3359⟩,⟨⟨(R u76 Z520 76),(R Z5265 u120 120),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1388 u92 92) u95 95),Z6214,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u57 Z2521 57),(R Z7753 u92 92),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3568⟩,⟨⟨(R u71 Z746 71),(R Z5434 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),Z6686,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2669,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4457 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,(R Z5641 u124 124),Z1044,Z1044⟩,⟨Z1951,(R Z7003 u95 95),Z1951,Z1951⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z339 7),(R Z4957 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1205 u20 20),(R Z5857 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7427 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3425⟩,⟨⟨Z618,Z5314,Z618,Z618⟩,⟨(R (R Z1470 u30 30) u61 61),Z6374,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2576,Z3611⟩,⟨⟨(R u65 Z843 65),(R Z5476 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,(R Z6788 u80 80),Z1757,Z1757⟩,(R (R Z2743 u54 54) u61 61),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z902 84),(R (R Z5530 u100 100) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1817 u107 107),Z6888,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2825⟩,⟨⟨Z265,(R Z4547 u124 124),Z265,Z265⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5699 u100 100) u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R Z7097 u92 92),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u65 Z418 65),(R Z5021 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),Z6010,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2344 u125 125),(R Z7578 u92 92),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3475⟩,⟨⟨Z657,(R Z5349 u120 120),Z657,Z657⟩,⟨Z1554,Z6506,Z1554,Z1554⟩,Z2629,Z3674⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4207 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z945 84),(R (R Z5588 u100 100) u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1876,Z6919,Z1876,Z1876⟩,(R Z2874 u120 120)⟩,⟨⟨Z297,(R Z4641 u124 124),Z297,Z297⟩,⟨Z1126,(R (R (R Z5758 u106 106) u107 107) u120 120),Z1126,Z1126⟩,⟨(R u71 Z2019 71),(R Z7217 u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3322⟩,⟨⟨Z472,(R Z5219 u120 120),Z472,Z472⟩,⟨(R Z1338 u92 92),(R Z6110 u80 80),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u127 (R u112 Z2435 112) 127),Z7671,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3530⟩,⟨⟨Z705,(R Z5405 u120 120),Z705,Z705⟩,⟨(R u64 Z1624 64),Z6606,(R u64 Z1624 64),(R u64 Z1624 64)⟩,Z2657,Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4308 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1012 84),(R (R Z5614 u106 106) u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1921,Z6965,Z1921,Z1921⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z325 71),(R Z4716 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R (R Z5808 u107 107) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z7325,Z2083,Z2083⟩,Z3376⟩,⟨⟨(R u76 Z574 76),(R Z5279 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1392 u92 92) u95 95),Z6286,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u121 Z2538 121),Z7801,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3583⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z5439,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u65 Z1698 65),(R Z6721 u92 92),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2677,Z3776⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4461 u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1053,(R Z5648 u124 124),Z1053,Z1053⟩,⟨Z1957,Z7022,Z1957,Z1957⟩,Z3018⟩,⟨⟨(R u7 Z343 7),(R Z4967 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1213 84),(R Z5864 u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2209,(R (R Z7451 u80 80) u92 92),Z2209,Z2209⟩,Z3441⟩,⟨⟨Z628,Z5319,Z628,Z628⟩,⟨(R (R Z1495 u95 95) u125 125),Z6406,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R (R Z2586 u54 54) u58 58),Z3644⟩,⟨⟨(R u65 Z851 65),(R Z5486 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z6839 u92 92) u95 95),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z2757,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z906 84),(R (R Z5549 u106 106) u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1824,(R Z6892 u95 95),Z1824,Z1824⟩,Z2832⟩,⟨⟨Z269,(R (R Z4579 u106 106) u120 120),Z269,Z269⟩,⟨Z1107,(R (R (R Z5705 u100 100) u120 120) u124 124),Z1107,Z1107⟩,⟨(R u7 Z1990 7),(R Z7135 u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z427 65),(R Z5034 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1282,Z6030,Z1282,Z1282⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z7591 u92 92),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3493⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5361 u100 100) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1575 u63 63),Z6530,(R Z1575 u63 63),(R Z1575 u63 63)⟩,Z2637,Z3689⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4223,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z952 84),(R (R Z5595 u100 100) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1897,Z6924,Z1897,Z1897⟩,(R u64 Z2886 64)⟩,⟨⟨(R u7 Z306 7),Z4679,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),(R Z5774 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2024,(R Z7263 u95 95),Z2024,Z2024⟩,Z3335⟩,⟨⟨Z483,(R Z5235 u100 100),Z483,Z483⟩,⟨Z1346,Z6138,Z1346,Z1346⟩,⟨(R u112 Z2482 112),Z7705,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3545⟩,⟨⟨(R u7 Z714 7),(R Z5412 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u95 95) u128 128),Z6626,(R (R (R (R Z1655 u80 80) u92 92) u95 95) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u95 95) u128 128)⟩,Z2661,Z3733⟩⟩,⟨⟨⟨Z87,(R Z4364 u124 124),Z87,Z87⟩,⟨(R u84 Z1019 84),(R (R Z5622 u107 107) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1925,Z6976,Z1925,Z1925⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z331 71),Z4932,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R (R (R Z5814 u107 107) u120 120) u124 124),Z1182,Z1182⟩,⟨(R u57 Z2100 57),(R Z7355 u92 92),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3385⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R Z5290 u124 124),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨Z1401,(R Z6322 u80 80),Z1401,Z1401⟩,⟨(R u121 Z2547 121),Z7817,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3591⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R Z5449 u100 100),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R u65 Z1704 65),Z6763,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2690 u20 20),Z3783⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z4471 u100 100),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1072,(R (R Z5667 u100 100) u106 106),Z1072,Z1072⟩,⟨Z1963,Z7054,Z1963,Z1963⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z364 71),Z4985,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1225 84),Z5958,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2295,(R Z7466 u80 80),Z2295,Z2295⟩,Z3447⟩,⟨⟨Z635,(R Z5325 u124 124),Z635,Z635⟩,⟨(R (R Z1499 u95 95) u125 125),Z6422,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,Z2602,Z3651⟩,⟨⟨Z859,(R Z5501 u124 124),Z859,Z859⟩,⟨Z1771,(R Z6847 u92 92),Z1771,Z1771⟩,(R Z2766 u125 125),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,(R Z5518 u120 120),Z882,Z882⟩,⟨Z1790,Z6864,Z1790,Z1790⟩,(R u126 Z2803 126)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4504 u100 100) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R (R Z5684 u100 100) u120 120),Z1077,Z1077⟩,⟨Z1971,Z7061,Z1971,Z1971⟩,(R u121 Z3059 121)⟩,⟨⟨Z387,(R (R Z5000 u100 100) u124 124),Z387,Z387⟩,⟨(R u57 Z1244 57),Z5982,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z7522 u92 92) u95 95),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3456⟩,⟨⟨Z647,Z5341,Z647,Z647⟩,⟨(R u126 Z1539 126),(R Z6454 u92 92),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2611,Z3661⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,(R Z5574 u120 120),Z935,Z935⟩,⟨Z1834,Z6898,Z1834,Z1834⟩,(R Z2850 u63 63)⟩,⟨⟨Z289,(R Z4600 u107 107),Z289,Z289⟩,⟨Z1116,(R Z5730 u124 124),Z1116,Z1116⟩,⟨(R u7 Z1997 7),(R Z7173 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩,⟨⟨Z440,(R Z5049 u124 124),Z440,Z440⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z6062 u92 92),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u126 Z2394 126),(R Z7603 u95 95),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3503⟩,⟨⟨Z695,(R (R Z5380 u106 106) u124 124),Z695,Z695⟩,⟨Z1606,(R Z6550 u92 92),Z1606,Z1606⟩,Z2646,Z3696⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4244 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z999 84),Z5603,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1903,(R Z6933 u80 80),Z1903,Z1903⟩,Z2897⟩,⟨⟨(R u7 Z317 7),(R Z4699 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R (R Z5783 u106 106) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2052 u48 48),(R (R Z7297 u80 80) u92 92),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3353⟩,⟨⟨(R Z515 u12 12),(R Z5245 u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1359,(R Z6194 u92 92),Z1359,Z1359⟩,⟨(R u57 Z2509 57),(R Z7748 u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3563⟩,⟨⟨(R u7 Z723 7),(R Z5431 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),Z6654,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2666,Z3741⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4416 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,(R Z5629 u120 120),Z1032,Z1032⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6993 u92 92),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z336 7),(R Z4949 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1197,(R (R Z5835 u120 120) u124 124),Z1197,Z1197⟩,⟨Z2145,Z7382,Z2145,Z2145⟩,Z3415⟩,⟨⟨Z606,(R Z5305 u124 124),Z606,Z606⟩,⟨Z1461,(R Z6362 u92 92),Z1461,Z1461⟩,Z2560,Z3606⟩,⟨⟨(R u1 Z825 1),(R Z5468 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1726,(R (R Z6783 u80 80) u92 92),Z1726,Z1726⟩,Z2735,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3841,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z892 84),(R Z5527 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1814 u100 100),Z6885,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u126 Z2816 126)⟩,⟨⟨Z247,Z4531,Z247,Z247⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5695 u100 100) u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1975,(R (R Z7072 u80 80) u92 92),Z1975,Z1975⟩,(R (R Z3095 u44 44) u58 58)⟩,⟨⟨(R u1 Z401 1),(R Z5013 u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1270 121),Z5998,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2336,Z7544,Z2336,Z2336⟩,Z3471⟩,⟨⟨Z652,Z5346,Z652,Z652⟩,⟨(R u126 Z1545 126),Z6486,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2620,Z3670⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4116 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z942 u20 20),(R Z5582 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1844 u44 44),(R Z6907 u92 92),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u127 Z2866 127)⟩,⟨⟨Z294,Z4627,Z294,Z294⟩,⟨Z1123,(R Z5747 u120 120),Z1123,Z1123⟩,⟨(R u71 Z2013 71),Z7202,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3318⟩,⟨⟨(R Z462 u12 12),(R Z5206 u124 124),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1322,Z6090,Z1322,Z1322⟩,⟨(R u112 Z2429 112),(R Z7650 u92 92),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3519⟩,⟨⟨(R Z702 u80 80),(R Z5394 u120 120),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u64 Z1615 64),(R Z6570 u95 95),(R u64 Z1615 64),(R u64 Z1615 64)⟩,Z2652,Z3712⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4303 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1006 84),(R Z5609 u106 106),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1914,(R Z6939 u80 80),Z1914,Z1914⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z321 71),(R Z4711 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R (R Z5794 u107 107) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u112 Z2058 112),(R Z7310 u92 92),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3372⟩,⟨⟨(R u76 Z522 76),(R Z5266 u124 124),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1389 u92 92) u95 95),Z6226,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u57 Z2522 57),(R Z7758 u92 92),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3569⟩,⟨⟨(R u71 Z749 71),Z5435,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),Z6702,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2671,Z3756⟩⟩,⟨⟨⟨Z141,(R Z4458 u120 120),Z141,Z141⟩,⟨Z1046,(R Z5644 u120 120),Z1046,Z1046⟩,⟨Z1953,Z7014,Z1953,Z1953⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z340 7),Z4961,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1207 u20 20),(R Z5858 u124 124),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7437 u80 80),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3427⟩,⟨⟨Z620,Z5316,Z620,Z620⟩,⟨(R (R Z1472 u30 30) u61 61),Z6382,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R Z2581 u54 54) u58 58),Z3613⟩,⟨⟨(R u65 Z845 65),(R (R Z5478 u107 107) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z6792 u80 80),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,(R (R Z2744 u54 54) u61 61),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z903 84),(R Z5539 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1819,Z6889,Z1819,Z1819⟩,Z2826⟩,⟨⟨Z266,(R Z4548 u124 124),Z266,Z266⟩,⟨Z1103,(R (R Z5700 u100 100) u124 124),Z1103,Z1103⟩,⟨(R u7 Z1984 7),Z7100,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z421 65),(R (R Z5026 u107 107) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),Z6018,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2345 u125 125),(R (R Z7588 u92 92) u95 95),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3488⟩,⟨⟨Z663,(R Z5350 u124 124),Z663,Z663⟩,⟨Z1556,Z6514,Z1556,Z1556⟩,Z2632,Z3675⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4215 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z947 84),(R (R Z5589 u100 100) u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1879,Z6920,Z1879,Z1879⟩,(R u64 Z2883 64)⟩,⟨⟨Z298,(R Z4643 u124 124),Z298,Z298⟩,⟨Z1127,(R (R (R Z5759 u106 106) u107 107) u124 124),Z1127,Z1127⟩,⟨(R u71 Z2021 71),Z7225,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3323⟩,⟨⟨(R u76 Z477 76),(R Z5220 u124 124),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1339,Z6122,Z1339,Z1339⟩,⟨(R u127 (R u112 Z2437 112) 127),Z7676,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3531⟩,⟨⟨(R u7 Z707 7),(R Z5406 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u64 Z1625 64),Z6610,(R u64 Z1625 64),(R u64 Z1625 64)⟩,Z2658,Z3718⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4359 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1015 84),(R (R Z5615 u106 106) u124 124),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1922,(R Z6972 u92 92),Z1922,Z1922⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z326 71),(R (R Z4722 u120 120) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R (R Z5809 u107 107) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),(R Z7333 u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3380⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z5282 u107 107) u120 120),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R Z1393 u95 95),(R Z6294 u80 80),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u121 Z2541 121),Z7803,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3585⟩,⟨⟨(R (R Z781 u12 12) u48 48),(R Z5440 u120 120),(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨(R u65 Z1700 65),Z6730,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2678,Z3778⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4462 u124 124),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1058,(R (R Z5650 u120 120) u124 124),Z1058,Z1058⟩,⟨Z1959,Z7025,Z1959,Z1959⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z344 7),(R Z4976 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1219 84),(R (R Z5866 u120 120) u124 124),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2210 u44 44),(R (R Z7454 u80 80) u95 95),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3443⟩,⟨⟨Z629,Z5321,Z629,Z629⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z6410 u92 92),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,Z2589,Z3645⟩,⟨⟨(R u65 Z853 65),(R Z5496 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1763 u106 106),(R Z6841 u92 92),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2758,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z908,(R (R Z5556 u107 107) u120 120),Z908,Z908⟩,⟨Z1825,Z6893,Z1825,Z1825⟩,Z2837⟩,⟨⟨Z270,(R (R Z4580 u106 106) u120 120),Z270,Z270⟩,⟨Z1108,(R (R Z5714 u106 106) u120 120),Z1108,Z1108⟩,⟨(R u7 Z1992 7),(R Z7138 u95 95),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z428 65),Z5042,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,(R Z6042 u80 80),Z1288,Z1288⟩,⟨(R u126 Z2382 126),(R Z7592 u92 92),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3495⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5363 u106 106),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1576 u63 63),(R (R Z6534 u92 92) u95 95),(R Z1576 u63 63),(R Z1576 u63 63)⟩,Z2638,Z3690⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4231,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,(R (R Z5596 u100 100) u124 124),Z958,Z958⟩,⟨Z1898,Z6925,Z1898,Z1898⟩,(R u64 Z2887 64)⟩,⟨⟨(R u7 Z308 7),(R Z4683 u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),(R (R Z5776 u106 106) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,Z7276,Z2030,Z2030⟩,Z3337⟩,⟨⟨(R Z491 u106 106),(R Z5237 u106 106),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1347,Z6142,Z1347,Z1347⟩,⟨(R u112 (R u108 Z2485 108) 112),Z7706,(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,Z3546⟩,⟨⟨(R u7 Z716 7),(R Z5413 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z6634,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩,Z2662,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4408,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z5623 u107 107) u124 124),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1928,Z6977,Z1928,Z1928⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z332 71),(R Z4934 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1184,(R Z5825 u120 120),Z1184,Z1184⟩,⟨(R u57 Z2102 57),(R Z7357 u92 92),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3386⟩,⟨⟨Z599,Z5298,Z599,Z599⟩,⟨Z1407,(R Z6330 u80 80),Z1407,Z1407⟩,⟨(R u121 Z2548 121),Z7825,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3593⟩,⟨⟨Z811,(R (R Z5451 u100 100) u120 120),Z811,Z811⟩,⟨Z1706,(R Z6764 u80 80),Z1706,Z1706⟩,(R Z2691 u20 20),Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4491 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1073,(R (R (R Z5669 u100 100) u106 106) u120 120),Z1073,Z1073⟩,⟨Z1965,Z7055,Z1965,Z1965⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z366 71),(R Z4988 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1232 u120 120),Z5962,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2310,(R Z7469 u80 80),Z2310,Z2310⟩,Z3449⟩,⟨⟨Z637,Z5327,Z637,Z637⟩,⟨(R u126 Z1530 126),Z6430,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2605,Z3652⟩,⟨⟨Z864,(R Z5503 u120 120),Z864,Z864⟩,⟨Z1773,(R Z6855 u95 95),Z1773,Z1773⟩,(R Z2767 u125 125),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3837,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,(R Z5519 u124 124),Z884,Z884⟩,⟨Z1791,Z6867,Z1791,Z1791⟩,(R u126 Z2806 126)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4507 u100 100) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R (R Z5685 u100 100) u124 124),Z1079,Z1079⟩,⟨Z1972,(R Z7068 u80 80),Z1972,Z1972⟩,(R u64 Z3076 64)⟩,⟨⟨(R u1 Z389 1),(R Z5009 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),Z5986,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7523 u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3458⟩,⟨⟨Z649,(R Z5342 u106 106),Z649,Z649⟩,⟨(R u126 Z1541 126),Z6462,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2612,Z3663⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4111 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z938 u20 20),(R Z5575 u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1837,Z6899,Z1837,Z1837⟩,(R Z2851 u63 63)⟩,⟨⟨Z290,(R Z4607 u107 107),Z290,Z290⟩,⟨Z1118,(R Z5741 u124 124),Z1118,Z1118⟩,⟨(R u71 Z2007 71),Z7176,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z457,(R Z5052 u124 124),Z457,Z457⟩,⟨(R (R Z1313 u30 30) u58 58),Z6070,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2401,Z7605,Z2401,Z2401⟩,Z3505⟩,⟨⟨(R Z699 u80 80),(R Z5385 u107 107),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1611,(R Z6558 u92 92),Z1611,Z1611⟩,Z2647,Z3707⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4245 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1000 84),(R Z5605 u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1905,(R Z6934 u80 80),Z1905,Z1905⟩,(R u64 Z2898 64)⟩,⟨⟨(R u71 Z318 71),(R Z4700 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R (R Z5784 u106 106) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2053,(R (R Z7298 u80 80) u95 95),Z2053,Z2053⟩,Z3355⟩,⟨⟨(R Z518 u12 12),(R (R Z5255 u100 100) u120 120),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1381,(R Z6198 u95 95),Z1381,Z1381⟩,⟨(R u57 Z2512 57),(R Z7749 u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3564⟩,⟨⟨(R u7 Z725 7),Z5432,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),Z6666,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2667,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4423 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1038,(R Z5630 u124 124),Z1038,Z1038⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6999 u92 92),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z337 7),(R Z4950 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1198,(R Z5854 u120 120),Z1198,Z1198⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z7413 u80 80) u92 92),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3422⟩,⟨⟨Z609,(R Z5308 u124 124),Z609,Z609⟩,⟨Z1464,(R Z6366 u95 95),Z1464,Z1464⟩,Z2563,Z3609⟩,⟨⟨(R u1 Z827 1),(R (R Z5470 u106 106) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1729,(R Z6785 u80 80),Z1729,Z1729⟩,(R (R Z2740 u54 54) u61 61),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z894 84),(R Z5528 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6886 u80 80),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u126 Z2818 126)⟩,⟨⟨Z262,(R Z4543 u120 120),Z262,Z262⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5696 u100 100) u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1976,(R Z7074 u80 80),Z1976,Z1976⟩,(R u126 Z3204 126)⟩,⟨⟨(R u1 Z402 1),(R (R Z5018 u106 106) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1271 121),Z6002,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2339,Z7550,Z2339,Z2339⟩,Z3472⟩,⟨⟨Z653,Z5347,Z653,Z653⟩,⟨(R u126 Z1546 126),(R Z6494 u92 92),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2623,Z3671⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4200,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,(R (R Z5584 u120 120) u124 124),Z943,Z943⟩,⟨Z1871,Z6911,Z1871,Z1871⟩,(R u127 Z2868 127)⟩,⟨⟨Z295,(R Z4639 u120 120),Z295,Z295⟩,⟨Z1124,(R Z5748 u124 124),Z1124,Z1124⟩,⟨(R u71 Z2016 71),(R Z7205 u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3319⟩,⟨⟨(R u76 Z467 76),Z5209,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1336 u92 92),Z6094,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R Z7651 u92 92),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3524⟩,⟨⟨Z703,(R Z5395 u124 124),Z703,Z703⟩,⟨(R u64 Z1616 64),(R Z6574 u95 95),(R u64 Z1616 64),(R u64 Z1616 64)⟩,Z2655,Z3713⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4304 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1008 84),(R Z5611 u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1919,(R Z6950 u95 95),Z1919,Z1919⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z322 71),(R Z4712 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R (R Z5804 u107 107) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u112 Z2071 112),Z7320,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3373⟩,⟨⟨(R u76 Z525 76),(R (R Z5274 u106 106) u120 120),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z6254 u92 92),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u57 Z2525 57),(R Z7761 u92 92),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3570⟩,⟨⟨(R (R Z754 u80 80) u95 95),Z5437,(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨(R u65 Z1694 65),Z6710,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2672,Z3763⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4459 u120 120),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1049,(R Z5645 u124 124),Z1049,Z1049⟩,⟨Z1954,Z7020,Z1954,Z1954⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z341 7),(R Z4963 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1209 84),(R (R Z5860 u120 120) u124 124),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2204,(R (R Z7446 u80 80) u92 92),Z2204,Z2204⟩,Z3428⟩,⟨⟨Z621,(R Z5317 u106 106),Z621,Z621⟩,⟨Z1481,Z6390,Z1481,Z1481⟩,(R (R Z2582 u54 54) u58 58),Z3620⟩,⟨⟨(R u65 Z847 65),(R (R Z5479 u107 107) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z6808 u92 92),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,Z2748,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z904 84),(R Z5540 u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1821,Z6890,Z1821,Z1821⟩,Z2828⟩,⟨⟨Z267,(R Z4567 u106 106),Z267,Z267⟩,⟨Z1104,(R (R Z5702 u100 100) u120 120),Z1104,Z1104⟩,⟨(R u7 Z1986 7),(R Z7108 u92 92),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u65 Z422 65),(R (R Z5027 u107 107) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),Z6022,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2346 u125 125),(R Z7589 u92 92),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3489⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5358 u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1564,Z6522,Z1564,Z1564⟩,Z2634,Z3677⟩⟩,⟨⟨⟨Z35,(R Z4216 u106 106),Z35,Z35⟩,⟨(R u84 Z948 84),(R Z5592 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1893,(R Z6922 u92 92),Z1893,Z1893⟩,Z2884⟩,⟨⟨(R u7 Z304 7),(R Z4644 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1128,(R (R Z5765 u106 106) u120 120),Z1128,Z1128⟩,⟨(R u71 Z2022 71),(R Z7250 u92 92),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3326⟩,⟨⟨(R u76 Z478 76),(R Z5232 u120 120),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1340 u92 92),Z6126,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u127 Z2443 127),(R Z7690 u92 92),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3533⟩,⟨⟨(R u7 Z710 7),(R Z5409 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u64 Z1626 64),Z6618,(R u64 Z1626 64),(R u64 Z1626 64)⟩,Z2659,Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4360 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5617 u107 107),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1923,Z6974,Z1923,Z1923⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z329 71),(R (R Z4723 u120 120) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R (R Z5811 u107 107) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),(R Z7334 u95 95),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3382⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z5283 u107 107) u124 124),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1395,(R (R Z6310 u80 80) u92 92),Z1395,Z1395⟩,⟨(R u121 Z2542 121),Z7807,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3586⟩,⟨⟨(R Z782 u48 48),(R Z5441 u124 124),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u65 Z1701 65),(R Z6749 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2680,Z3780⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4463 u124 124),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1067,(R (R Z5660 u100 100) u120 120),Z1067,Z1067⟩,⟨Z1960,Z7026,Z1960,Z1960⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z361 71),(R Z4977 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1220 84),(R (R Z5869 u120 120) u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2212 u44 44),(R Z7461 u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3445⟩,⟨⟨Z631,Z5322,Z631,Z631⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z6414 u95 95),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,Z2598,Z3647⟩,⟨⟨(R u65 Z854 65),(R Z5497 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z6843 u92 92),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,Z2761,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,(R (R Z5557 u107 107) u124 124),Z909,Z909⟩,⟨Z1828,Z6894,Z1828,Z1828⟩,Z2838⟩,⟨⟨Z271,(R (R Z4583 u106 106) u124 124),Z271,Z271⟩,⟨Z1110,(R (R Z5715 u106 106) u124 124),Z1110,Z1110⟩,⟨(R u7 Z1993 7),Z7150,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z430 65),(R Z5044 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1296,Z6050,Z1296,Z1296⟩,⟨(R u126 Z2384 126),(R Z7594 u92 92),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3498⟩,⟨⟨Z683,(R Z5370 u120 120),Z683,Z683⟩,⟨(R Z1577 u63 63),(R Z6538 u92 92),(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2642,Z3691⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4232,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z961,(R Z5598 u106 106),Z961,Z961⟩,⟨Z1899,Z6926,Z1899,Z1899⟩,Z2888⟩,⟨⟨(R u7 Z309 7),(R Z4684 u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),(R (R Z5777 u106 106) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2036,(R Z7293 u80 80),Z2036,Z2036⟩,Z3341⟩,⟨⟨Z493,Z5242,Z493,Z493⟩,⟨Z1349,Z6150,Z1349,Z1349⟩,⟨(R u112 (R u108 Z2491 108) 112),(R (R Z7734 u92 92) u95 95),(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,Z3547⟩,⟨⟨(R u7 Z719 7),(R (R Z5415 u120 120) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R (R Z1657 u80 80) u92 92) u95 95) u128 128),Z6642,(R (R (R (R Z1657 u80 80) u92 92) u95 95) u128 128),(R (R (R (R Z1657 u80 80) u92 92) u95 95) u128 128)⟩,Z2663,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4411 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5626,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1931,Z6986,Z1931,Z1931⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z333 71),(R Z4935 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1186,(R Z5826 u124 124),Z1186,Z1186⟩,⟨(R u121 Z2126 121),(R Z7360 u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3388⟩,⟨⟨Z602,(R Z5300 u120 120),Z602,Z602⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z6342 u80 80),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,(R u121 Z2550 121),Z3594⟩,⟨⟨(R u1 Z814 1),(R (R Z5452 u100 100) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R Z6769 u92 92),Z1712,Z1712⟩,(R u84 Z2696 84),Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4492 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1074,(R (R (R Z5670 u100 100) u106 106) u124 124),Z1074,Z1074⟩,⟨Z1966,Z7056,Z1966,Z1966⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z367 71),(R Z4989 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,(R Z5970 u80 80),Z1235,Z1235⟩,⟨Z2313,(R Z7472 u80 80),Z2313,Z2313⟩,Z3451⟩,⟨⟨Z641,(R Z5337 u120 120),Z641,Z641⟩,⟨(R u126 Z1533 126),Z6438,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2607,Z3653⟩,⟨⟨Z869,(R Z5504 u124 124),Z869,Z869⟩,⟨Z1779,Z6856,Z1779,Z1779⟩,(R Z2769 u125 125),Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33330 ok33330)
