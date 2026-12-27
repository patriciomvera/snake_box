import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s43731 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 15704342580) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 1026937269984591924) (lf 114912455614601) (lf 114912455614601)) (node (lf 61029808136231) (lf 6789068428839538032652) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 79174032212100) (lf 3359083) (lf 79174032212100) (lf 79174032212100)) (node (lf 3154468903) (lf 136355548954736) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 1080973869248479290) (lf 16040714439) (lf 16040714439)) (node (lf 110620845065368920025317422) (lf 7969687075554907602964) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14026940553) (lf 15436177510) (lf 14026940553) (lf 14026940553)) (node (lf 9076653868811560468630) (lf 1080989262411497500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232775720983) (lf 9150611993433217990732) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781975) (lf 909811794104107034) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236557) (lf 126450683084811) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111478853827) (lf 1117018059967332392) (lf 117111478853827) (lf 117111478853827)) (node (lf 122060489244826) (lf 666607518621007880) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326231) (lf 936839988938145830) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204357) (lf 3440973) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 15301640250) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 900819985864540214) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1108016365720617126) (lf 7453178237092054122508) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 80999653353768227677749252) (lf 3424627) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 116553870049308) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178595533) (lf 7822338331533634011208) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040943823) (lf 6789149498030877360148) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013723795) (lf 125353654517800) (lf 12013723795) (lf 12013723795)) (node (lf 1414162721943142426) (lf 119852807651368) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122609976631495) (lf 9150666041026793046100) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577847487) (lf 7231871364596804927524) (lf 16577847487) (lf 16577847487))) (node (node (lf 10805829787) (lf 360476) (lf 10805829787) (lf 10805829787)) (node (lf 8412634141899923931268) (lf 1116992771199516716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967038111) (lf 6272631650169745866760) (lf 14967038111) (lf 14967038111)) (node (lf 3211559) (lf 7674728336952530599984) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 13690994764) (lf 57727112224777) (lf 57727112224777)) (node (lf 1495239061920104516) (lf 7896161326730020814902) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 66527500738601) (lf 738667311682322444) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1187979) (lf 1138716) (lf 1187979) (lf 1187979)) (node (lf 3959873587) (lf 100059450884124) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 8486466154184659615816) (lf 6107619411) (lf 6107619411)) (node (lf 16175186096) (lf 972858890352525332) (lf 16175186096) (lf 16175186096))) (node (node (lf 116558232961156) (lf 126450682724363) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564833) (lf 136347495383080) (lf 1564833) (lf 1564833)) (node (lf 66526426882133) (lf 8855464095949909688410) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260675) (lf 8781442902787499622436) (lf 3260675) (lf 3260675))) (node (node (lf 1297089471455674384) (lf 12214255656) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 127008023044291) (lf 1035944469373550636) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504023779) (lf 7453277314084833198088) (lf 15504023779) (lf 15504023779)) (node (lf 3522861) (lf 8191327247407931654200) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221666949) (lf 3342687) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981793255562) (lf 131955757547606) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6376005711) (lf 1053942375477149750) (lf 6376005711) (lf 6376005711)) (node (lf 1630361895557480490) (lf 828739304229896204) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1140957193) (lf 13691347020) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091751) (lf 1053952271081603100) (lf 105015777091751) (lf 105015777091751)) (node (lf 1531272257522516036) (lf 9150611991234194735176) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1728691) (lf 6272613645666841002010) (lf 1728691) (lf 1728691))) (node (node (lf 963870385950048390) (lf 109960491696200) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15235326147) (lf 1035944469373550632) (lf 15235326147) (lf 15235326147)) (node (lf 1117012018962530504) (lf 9150666049822886068324) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3162383) (lf 792724800862027814) (lf 3162383) (lf 3162383))) (node (node (lf 29139809902627) (lf 14227767340) (lf 29139809902627) (lf 29139809902627)) (node (lf 48933166964745) (lf 109955995090996) (lf 48933166964745) (lf 48933166964745)) (node (lf 1603338648727093284) (lf 891787499989942280) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3309881) (lf 999906876395864132) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 548869) (lf 3227975) (lf 548869) (lf 548869)) (node (lf 56628540203047) (lf 109963377180726) (lf 56628540203047) (lf 56628540203047)) (node (lf 119310502109321) (lf 1035945568885194804) (lf 119310502109321) (lf 119310502109321)) (node (lf 108203214782563297027211302) (lf 7453151215494289850380) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 109960827576454) (lf 3506539) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449468967) (lf 3892641820) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418185) (lf 963886874261880890) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090855) (lf 6789122476433113088020) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7674638256168252833928) (lf 16643981323) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 66524279136297) (lf 1117024657037197340) (lf 66524279136297) (lf 66524279136297)) (node (lf 65427317907527) (lf 8412679184486756958292) (lf 65427317907527) (lf 65427317907527)) (node (lf 8121147481) (lf 6494001599448057430048) (lf 8121147481) (lf 8121147481))) (node (node (lf 1279038238836817932) (lf 136347495694347) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377182403) (lf 1117024657037197352) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690034775) (lf 6493929528659879837704) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277083) (lf 7305703380186586021930) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335431) (lf 3178833) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 16643981370) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410282221763) (lf 1080963973643714614) (lf 120410282221763) (lf 120410282221763)) (node (lf 57731273498697) (lf 6051252709085342334988) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 79174300680324) (lf 3375481) (lf 79174300680324) (lf 79174300680324)) (node (lf 62125695672361) (lf 128649974349852) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178579089) (lf 8486421118188385828936) (lf 132505178579089) (lf 132505178579089)) (node (lf 8855513644349823500462) (lf 7674611227969055965204) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7748434236364146507923) (lf 136348770959400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1432179320012849182) (lf 900819985864507432) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 122609976533143) (lf 1026938369496318038) (lf 122609976533143) (lf 122609976533143)) (node (lf 16510730430) (lf 7969741127546529169444) (lf 16510730430) (lf 16510730430))) (node (node (lf 10671579287) (lf 13422362652) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 136347495383084) (lf 1630279) (lf 1630279)) (node (lf 6510338129) (lf 7674584199774221926408) (lf 6510338129) (lf 6510338129)) (node (lf 3326247) (lf 7969849224932702535736) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3342681) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999369) (lf 119860995244116) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912724082885) (lf 8855392018564662329398) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129453998121) (lf 747674510937079820) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1695889) (lf 1105964) (lf 1695889) (lf 1695889)) (node (lf 1387139475112869924) (lf 100062001020956) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14698586323) (lf 8412697192288196706376) (lf 14698586323) (lf 14698586323)) (node (lf 974947) (lf 6272631657866327261206) (lf 974947) (lf 974947))) (node (node (lf 47832447049751) (lf 136348770959412) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515697) (lf 109957605818408) (lf 1515697) (lf 1515697)) (node (lf 53332287332425) (lf 1035953265466703968) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178761) (lf 855774096133701668) (lf 3178761) (lf 3178761))) (node (node (lf 2885984291) (lf 14227767336) (lf 2885984291) (lf 2885984291)) (node (lf 8486466154191170060422) (lf 119853210615852) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15772475619) (lf 7305739390291907379208) (lf 15772475619) (lf 15772475619)) (node (lf 3260721) (lf 882809987549134910) (lf 3260721) (lf 3260721)))) (node (node (node (lf 319495) (lf 3424613) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 126458467762266) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 9150611981338590085174) (lf 7449731147) (lf 7449731147)) (node (lf 129207851638955) (lf 1071933684510949388) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 2214731785) (lf 14362402902) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841255) (lf 981901273039798300) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311307530437) (lf 8855491107652069310536) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147479) (lf 7453205266386399789082) (lf 8121147479) (lf 8121147479))) (node (node (lf 32437673631771) (lf 112159514951756) (lf 32437673631771) (lf 32437673631771)) (node (lf 14161633475) (lf 1026938369496236072) (lf 14161633475) (lf 14161633475)) (node (lf 136354006204616) (lf 5682227753418909384712) (lf 136354006204616) (lf 136354006204616)) (node (lf 3293455) (lf 7453313359374526644262) (lf 3293455) (lf 3293455))) (node (node (lf 29139809902597) (lf 16107044908) (lf 29139809902597) (lf 29139809902597)) (node (lf 44535120437257) (lf 954873077803057204) (lf 44535120437257) (lf 44535120437257)) (node (lf 125909249589412) (lf 8191291192222633558024) (lf 125909249589412) (lf 125909249589412)) (node (lf 3473723) (lf 972886378143219782) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 286731) (lf 3162443) (lf 286731) (lf 286731)) (node (lf 88859811120685952419553286) (lf 131953610063926) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 972888033719779464) (lf 125351037239348) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 135805726941383) (lf 666609717644263436) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 352267) (lf 3260783) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 6442778652) (lf 12819243183) (lf 12819243183)) (node (lf 53331750363153) (lf 1117012562409111610) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194343) (lf 7674566191972782178324) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422724115) (lf 9328918556) (lf 3422724115) (lf 3422724115)) (node (lf 16711622839) (lf 6442811432) (lf 16711622839) (lf 16711622839)) (node (lf 122610110882003) (lf 8486484175180238897236) (lf 122610110882003) (lf 122610110882003)) (node (lf 66527500640313) (lf 792721502327144480) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 4228128799) (lf 1117018061242564708) (lf 4228128799) (lf 4228128799)) (node (lf 125908377215173) (lf 117653515960364) (lf 125908377215173) (lf 125908377215173)) (node (lf 12913153249393756454942) (lf 7010456377123196321800) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3490077) (lf 7453340383171314171946) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3293521) (lf 1597579) (lf 1597579)) (node (lf 31338833174537) (lf 119860189937736) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634058124478226456714) (lf 7896107283534492270646) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129454243881) (lf 7231844329804901122060) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 253969) (lf 3539321) (lf 253969) (lf 253969)) (node (lf 16174686383) (lf 112155286732828) (lf 16174686383) (lf 16174686383)) (node (lf 8855378520966094717072) (lf 8043735289215570313288) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7584211025) (lf 792714905257377812) (lf 7584211025) (lf 7584211025))) (node (node (lf 46732801187861) (lf 136347495268363) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819292335) (lf 100062001020968) (lf 12819292335) (lf 12819292335)) (node (lf 8191327264458147414166) (lf 1117010363385905238) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 991345) (lf 7305676355290286866468) (lf 991345) (lf 991345))) (node (node (lf 14966579351) (lf 786460) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 109957605818412) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332287299617) (lf 6494001586253917896712) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195179) (lf 882806689014251576) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9463472261) (lf 3473755) (lf 9463472261) (lf 9463472261)) (node (lf 32438613270563) (lf 128657088397396) (lf 32438613270563) (lf 32438613270563)) (node (lf 114362968260804) (lf 8412679167994082541622) (lf 114362968260804) (lf 114362968260804)) (node (lf 108807751488355205487591464) (lf 765688909446594572) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1302663) (lf 1138740) (lf 1302663) (lf 1302663)) (node (lf 1499191) (lf 117653516009500) (lf 1499191) (lf 1499191)) (node (lf 14430134467) (lf 9150566955237920948296) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 7453250300183650320406) (lf 811059) (lf 811059))) (node (node (lf 10256777044239291965446) (lf 9328918586) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 104465954111648) (lf 1080973869248479272) (lf 104465954111648) (lf 104465954111648)) (node (lf 12691792317210438565960) (lf 1053968763756265568) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3293449) (lf 936838889426518052) (lf 3293449) (lf 3293449))) (node (node (lf 12013838499) (lf 15301640232) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 128649974775852) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772442787) (lf 7305793433487435923464) (lf 15772442787) (lf 15772442787)) (node (lf 3391797) (lf 7969885260326791331908) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1368199) (lf 3359079) (lf 1368199) (lf 1368199)) (node (lf 1351106279510458380) (lf 15301640288) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027448523) (lf 918844280247222330) (lf 14027448523) (lf 14027448523)) (node (lf 129207784521898) (lf 6051225691885624573972) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 5436088337) (lf 14630871130) (lf 5436088337) (lf 5436088337)) (node (lf 135802505322663) (lf 117654187327516) (lf 135802505322663) (lf 135802505322663)) (node (lf 118761551708356) (lf 8855392030659290234956) (lf 118761551708356) (lf 118761551708356)) (node (lf 7986667575) (lf 6493992588950267789338) (lf 7986667575) (lf 7986667575))) (node (node (lf 85232590957989897410068490) (lf 116557561462868) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505183301) (lf 1117012562409111592) (lf 55530505183301) (lf 55530505183301)) (node (lf 1558297154224275482) (lf 6272523563778688778248) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227925) (lf 828753597881057318) (lf 3227925) (lf 3227925))) (node (node (lf 88255274378863047984037892) (lf 13422362676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333810761) (lf 1026930672914726964) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273482311) (lf 1071931485487693832) (lf 57731273482311) (lf 57731273482311)) (node (lf 3244351) (lf 972891875701358672) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548899) (lf 3293515) (lf 548899) (lf 548899)) (node (lf 819750800901554310) (lf 14227767354) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50033081294923) (lf 1117018059967332404) (lf 50033081294923) (lf 50033081294923)) (node (lf 1108016365720846534) (lf 6272586616372495335436) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1400971) (lf 3408241) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 136347495235612) (lf 16040452267) (lf 16040452267)) (node (lf 101553901350691461298487312) (lf 131948912312378) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175194287) (lf 7231862348601457147924) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403094675) (lf 9328492584) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 136347495268392) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804653084887) (lf 1080980466318442580) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712122552) (lf 1071944679627227168) (lf 16712122552) (lf 16712122552))) (node (node (lf 6375596059) (lf 1117019160754192486) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311429) (lf 900819985864507436) (lf 125907840311429) (lf 125907840311429)) (node (lf 122610245099679) (lf 6125039683181291503624) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277089) (lf 909820590197129258) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7158066364012550996100) (lf 3473749) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 128656283091016) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921925) (lf 8855337975369133785142) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642341) (lf 6125057699778824273932) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 385055) (lf 3383707) (lf 385055) (lf 385055)) (node (lf 3691421747) (lf 6442876956) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 8634031099575349706824) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 7969885233938512265236) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10000416900) (lf 117653515960331) (lf 10000416900) (lf 10000416900)) (node (lf 12819292335) (lf 1116992771199516712) (lf 12819292335) (lf 12819292335)) (node (lf 9076798001593970114710) (lf 1035947767908532314) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3187075) (lf 7305703376888051138596) (lf 3187075) (lf 3187075))) (node (node (lf 53328528777233) (lf 16107044892) (lf 53328528777233) (lf 53328528777233)) (node (lf 127007083520195) (lf 963886874261880876) (lf 127007083520195) (lf 127007083520195)) (node (lf 6913040483) (lf 747672311913824264) (lf 6913040483) (lf 6913040483)) (node (lf 3375405) (lf 8781541992974418231352) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000375941) (lf 3244383) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 14362083414) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114362968211596) (lf 981884780768084022) (lf 114362968211596) (lf 114362968211596)) (node (lf 58830516477995) (lf 7231952416195958210572) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695903) (lf 475147) (lf 1695903) (lf 1695903)) (node (lf 34638307581975) (lf 981894675969933340) (lf 34638307581975) (lf 34638307581975)) (node (lf 8043744303020015894674) (lf 1080973869248675912) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023635) (lf 891795196571336726) (lf 2023635) (lf 2023635))) (node (node (lf 118209782145171) (lf 954873077803057159) (lf 118209782145171) (lf 118209782145171)) (node (lf 5033746499) (lf 963886874261880872) (lf 5033746499) (lf 5033746499)) (node (lf 119311441764553) (lf 1117024657037197408) (lf 119311441764553) (lf 119311441764553)) (node (lf 3244301) (lf 7453250308979743342630) (lf 3244301) (lf 3244301))) (node (node (lf 15235080355) (lf 16643981352) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852103) (lf 100062001020980) (lf 48933703852103) (lf 48933703852103)) (node (lf 1603338648727339076) (lf 8191237149027105013768) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3522869) (lf 7969930296323065118788) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9740205138888510980100) (lf 3178857) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719403) (lf 16643981408) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 109957605818426) (lf 13893198023) (lf 13893198023)) (node (lf 62129856897071) (lf 7231817312605183361044) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11879456909) (lf 1138784) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 125351037239324) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118761551593620) (lf 1026932871938179148) (lf 118761551593620) (lf 118761551593620)) (node (lf 16712130743) (lf 7969822186842263846938) (lf 16712130743) (lf 16712130743))) (node (node (lf 119857371897994) (lf 1117010364661170262) (lf 119857371897994) (lf 119857371897994)) (node (lf 97926090784102505085681668) (lf 131948912312360) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122610245066907) (lf 5903624711100845686792) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211543) (lf 882796793409601574) (lf 3211543) (lf 3211543))) (node (node (lf 125355399856260) (lf 14630469684) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912455614661) (lf 954875276826345524) (lf 114912455614661) (lf 114912455614661)) (node (lf 61029942616103) (lf 6051198665889813790732) (lf 61029942616103) (lf 61029942616103)) (lf 3547567))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 90117) (lf 90117)) (node (lf 30239724216359) (lf 16107044916) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125705) (lf 1035944469373550644) (lf 119310502125705) (lf 119310502125705)) (node (lf 108203214782563847118798886) (lf 7010429357724455305228) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 900799099506311300) (lf 3391851) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243499) (lf 2953117724) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 1117002666804314170) (lf 16040845519) (lf 16040845519)) (node (lf 13503521126143666798638) (lf 6051252713483388846100) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 11879587985) (lf 15704612970) (lf 11879587985) (lf 11879587985)) (node (lf 1515577) (lf 1117018059967332380) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 9150639015030982262860) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781943) (lf 936833391868379162) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944730714125) (lf 128652189450336) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907571876035) (lf 1080990361923141672) (lf 125907571876035) (lf 125907571876035)) (node (lf 120410617757850) (lf 5682272789415183171592) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162395) (lf 972868785957175334) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335429) (lf 3457357) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 15435874362) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385855918090) (lf 981884780365168694) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9076870067985174806694) (lf 7674539165976971395084) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000833945388945089052676) (lf 3506547) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 117653515894812) (lf 1450033) (lf 1450033)) (node (lf 132505178595529) (lf 8043699260418551283784) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040943791) (lf 747678908983590932) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161207443) (lf 128652189450280) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 6442876968) (lf 1564735) (lf 1564735)) (node (lf 122609976631447) (lf 8412697199984778100822) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577716415) (lf 7305658340891777351716) (lf 16577716415) (lf 16577716415))) (node (node (lf 10805829783) (lf 426012) (lf 10805829783) (lf 10805829783)) (node (lf 8412670170696942895236) (lf 109955995090988) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1004422578034032798) (lf 6493992579054663139336) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3227943) (lf 891809490222497840) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3178841) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061833) (lf 131955086458956) (lf 31339370061833) (lf 31339370061833)) (node (lf 1495239061920104460) (lf 8043735279319965663286) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 57731139051561) (lf 6494001588452941152268) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1187975) (lf 1105960) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 900819985864507420) (lf 12282388643) (lf 12282388643)) (node (lf 5839151171) (lf 8855401035659521736776) (lf 5839151171) (lf 5839151171)) (node (lf 132507124760752) (lf 1071938082557460500) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14228299908) (lf 126453166161972) (lf 14228299908) (lf 14228299908)) (node (lf 12819308721) (lf 918844280247222312) (lf 12819308721) (lf 12819308721)) (node (lf 53332287348809) (lf 9150612001129799385178) (lf 53332287348809) (lf 53332287348809)) (node (lf 3318163) (lf 7231952429390097743908) (lf 3318163) (lf 3318163))) (node (node (lf 10805821584) (lf 475176) (lf 10805821584) (lf 10805821584)) (node (lf 127008023109831) (lf 1117009263874179116) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772459235) (lf 7969786148149640167432) (lf 15772459235) (lf 15772459235)) (node (lf 3178801) (lf 972878681561825336) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (node (lf 128654538793098) (lf 136353804124246) (lf 128654538793098) (lf 128654538793098)) (node (lf 7449747535) (lf 1080963973644025910) (lf 7449747535) (lf 7449747535)) (node (lf 131407411962059) (lf 7969876222341210996748) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 2214731789) (lf 14228185172) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091735) (lf 1117002666804314140) (lf 105015777091735) (lf 105015777091735)) (node (lf 1531272257522515988) (lf 8634112164368642523208) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 135255098540210) (lf 6789122479731647971354) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 963870386419851398) (lf 1035937874518523976) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 13624729795) (lf 1117009263874179112) (lf 13624729795) (lf 13624729795)) (node (lf 119311374647496) (lf 9150666050922397696102) (lf 119311374647496) (lf 119311374647496)) (node (lf 3211535) (lf 7010591501604692099110) (lf 3211535) (lf 3211535))) (node (node (lf 55528894275619) (lf 14362001452) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729259986953) (lf 6442926132) (lf 57729259986953) (lf 57729259986953)) (node (lf 125909316706469) (lf 7674755336560062316552) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359035) (lf 1071964470836527172) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155655) (lf 3260743) (lf 155655) (lf 155655)) (node (lf 88858040197222780681601030) (lf 116560447045686) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119311039013001) (lf 1117010363385823284) (lf 119311039013001) (lf 119311039013001)) (node (lf 131407143526599) (lf 7674512144379207122956) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 109960827576452) (lf 3539307) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449600047) (lf 112155286634524) (lf 7449600047) (lf 7449600047)) (node (lf 44535388905489) (lf 116554675683386) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194347) (lf 7231844334202947633172) (lf 16175194347) (lf 16175194347))) (node (node (lf 1204243) (lf 16644137080) (lf 1204243) (lf 1204243)) (node (lf 66524279119913) (lf 100059182366760) (lf 66524279119913) (lf 66524279119913)) (node (lf 52232641372183) (lf 8855401042256591503444) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121032793) (lf 6789149504627947126816) (lf 8121032793) (lf 8121032793))) (node (node (lf 1302559) (lf 136348770959456) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 100059182432300) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332690034719) (lf 675614717875765256) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293467) (lf 7969786166841337839658) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597575) (lf 3211601) (lf 1597575) (lf 1597575)) (node (lf 31339370061863) (lf 112163608428616) (lf 31339370061863) (lf 31339370061863)) (node (lf 129207314784459) (lf 1116992771199549494) (lf 129207314784459) (lf 129207314784459)) (node (lf 57731273498665) (lf 6125039685380314759180) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 918813498284261508) (lf 3408249) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11215841098488869093392) (lf 136347495268380) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132505178546321) (lf 8855355999663247949896) (lf 132505178546321) (lf 132505178546321)) (node (lf 1974385) (lf 7969759133148945661972) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 9328558124) (lf 1220629) (lf 1220629)) (node (lf 1432179320012783646) (lf 918834384642424872) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 135804653068439) (lf 1035945568885276758) (lf 135804653068439) (lf 135804653068439)) (node (lf 16510599358) (lf 747687705076613156) (lf 16510599358) (lf 16510599358))) (node (node (lf 12819095707) (lf 14227767324) (lf 12819095707) (lf 12819095707)) (node (lf 56629748359235) (lf 918844280247222316) (lf 56629748359235) (lf 56629748359235)) (node (lf 53332689952801) (lf 7969732104954111623176) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408169) (lf 855785091249979448) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 2483200005) (lf 2483200005)) (node (lf 89464347826477860678582308) (lf 14227865684) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 114912724082829) (lf 9150539923744552026166) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500509225) (lf 7305676342096147333132) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1302667) (lf 360459) (lf 1302667) (lf 1302667)) (node (lf 1387139475112869908) (lf 1035927976698888220) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14295916739) (lf 8486484168583169130568) (lf 14295916739) (lf 14295916739)) (node (lf 974931) (lf 7231862349700968775702) (lf 974931) (lf 974931))) (node (node (lf 10256632915856606773254) (lf 100064887046198) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1515681) (lf 1026930672914726952) (lf 1515681) (lf 1515681)) (node (lf 66526963769429) (lf 1053967664244621408) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211529) (lf 7674728330355460833316) (lf 3211529) (lf 3211529))) (node (node (lf 2886000675) (lf 14362001448) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489772093574) (lf 1117012562409111596) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15504007363) (lf 7674674271766769500168) (lf 15504007363) (lf 15504007363)) (node (lf 3309873) (lf 891817186803892286) (lf 3309873) (lf 3309873)))) (node (node (node (lf 581639) (lf 3457381) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 128657491050586) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 8855473083357955145782) (lf 6375989319) (lf 6375989319)) (node (lf 130857656139978) (lf 5682272796012252938260) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 3288473609) (lf 14362001419) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841239) (lf 116554675683356) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307530389) (lf 9150639012831959007304) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147447) (lf 7969714100451206758426) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738724379) (lf 1117004865827602443) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235375299) (lf 1117010363385823272) (lf 15235375299) (lf 15235375299)) (node (lf 1794139) (lf 5903588682303826657288) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 7674674288259443916838) (lf 3326223) (lf 3326223))) (node (node (lf 55528894308389) (lf 16643981356) (lf 55528894308389) (lf 55528894308389)) (node (lf 57730333745221) (lf 963880277192015924) (lf 57730333745221) (lf 57730333745221)) (node (lf 125909249589412) (lf 936823496263729160) (lf 125909249589412) (lf 125909249589412)) (node (lf 3506491) (lf 1071965570348154950) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548875) (lf 3195211) (lf 548875) (lf 548875)) (node (lf 88859811120685952352403462) (lf 136351656640566) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972891882211819656) (lf 126450683084852) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 135805726941351) (lf 8781316788803793485836) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 614411) (lf 3285391) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 125351036780572) (lf 16040468655) (lf 16040468655)) (node (lf 101553901350691461298487368) (lf 125351037239354) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 132507192058063) (lf 7969714097152671875092) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5570207763) (lf 125353654517788) (lf 5570207763) (lf 5570207763)) (node (lf 16644513974) (lf 125351036813352) (lf 16644513974) (lf 16644513974)) (node (lf 119311441748167) (lf 9150566961834990714964) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496543862660726840) (lf 828750299346173984) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 6375612447) (lf 1053968763756265483) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853765) (lf 119852807651372) (lf 117111478853765) (lf 117111478853765)) (node (lf 12913153249393488019486) (lf 7231817306008113594376) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3178785) (lf 7453367404769078444074) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335443) (lf 3342673) (lf 1335443) (lf 1335443)) (node (lf 57728185999399) (lf 13422559304) (lf 57728185999399) (lf 57728185999399)) (node (lf 8634058123378647646346) (lf 8043681236124437119030) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66527500755017) (lf 7305631306099873546252) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (node (lf 16174686353) (lf 116553870114844) (lf 16174686353) (lf 16174686353)) (node (lf 1080978823360118928) (lf 954873078608461896) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 62129856716849) (lf 7969822183543728963604) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182836931262867980292) (lf 136348770959404) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564855) (lf 1026920777309929512) (lf 1564855) (lf 1564855)) (node (lf 9076798002144061571222) (lf 9150611998930776129622) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 991329) (lf 7969759141945038684196) (lf 991329) (lf 991329))) (node (node (lf 14966841503) (lf 15301640220) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821732469624815622) (lf 1026930672914726956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510288929) (lf 6789149491433807593480) (lf 6510288929) (lf 6510288929)) (node (lf 3244331) (lf 7674737348549831868472) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 10000343173) (lf 10000343173)) (node (lf 58827831877675) (lf 131955623329876) (lf 58827831877675) (lf 58827831877675)) (node (lf 936861435992506508) (lf 8486466144289054965814) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 108807751488355205353373736) (lf 7305703363693911605260) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1433735) (lf 12214919222) (lf 1433735) (lf 1433735)) (node (lf 34638441930791) (lf 6442926108) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134419) (lf 1026930672914923592) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 7969822184643240591382) (lf 679987) (lf 679987))) (node (node (lf 84023517546408279781031942) (lf 126450682773515) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1597507) (lf 1117002666804314152) (lf 1597507) (lf 1597507)) (node (lf 12691900403601495457864) (lf 1080990361923141728) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3326217) (lf 972867686445547556) (lf 3326217) (lf 3326217))) (node (node (lf 15235063971) (lf 15435874344) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 131948912312364) (lf 48933166964805) (lf 48933166964805)) (node (lf 8634112179769926238370) (lf 7453367386077380771848) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424565) (lf 891820485338775620) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1630343) (lf 3408231) (lf 1630343) (lf 1630343)) (node (lf 1351104630041640972) (lf 15435874400) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027448519) (lf 954873077803057210) (lf 14027448519) (lf 14027448519)) (node (lf 1071985919098699946) (lf 6125012668180596998164) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5436219409) (lf 786439) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322647) (lf 1053959967663112220) (lf 135802505322647) (lf 135802505322647)) (node (lf 118761551708308) (lf 963882476886474828) (lf 118761551708308) (lf 118761551708308)) (node (lf 2040055) (lf 6789149501329412243482) (lf 2040055) (lf 2040055))) (node (node (lf 120407194820755) (lf 1117009263874179083) (lf 120407194820755) (lf 120407194820755)) (node (lf 55531042054213) (lf 125351037239336) (lf 55531042054213) (lf 55531042054213)) (node (lf 1558297154224209946) (lf 6493884492663606050824) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277077) (lf 8781478932684030279718) (lf 3277077) (lf 3277077))) (node (node (lf 88255274414891845003001860) (lf 13690830900) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933703852041) (lf 1035937872303685684) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731273482279) (lf 5534689831825006821388) (lf 57731273482279) (lf 57731273482279)) (node (lf 3277119) (lf 999913473465630800) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 14362001466) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829174317131) (lf 1117019159478976564) (lf 58829174317131) (lf 58829174317131)) (node (lf 1108016365720846502) (lf 6789095450437302304780) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1663115) (lf 3482023) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 3490021404) (lf 12819226791) (lf 12819226791)) (node (lf 101553901350691461298454544) (lf 136347495694394) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040943847) (lf 7674584206371291693076) (lf 16040943847) (lf 16040943847))) (node (node (lf 12013707411) (lf 100059182333963) (lf 12013707411) (lf 12013707411)) (node (lf 32439015923739) (lf 100059182432296) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610110881943) (lf 1117009263874277460) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905708208312) (lf 6272640672762163413028) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 4228112407) (lf 1117021359777448042) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 100062001020972) (lf 125908377182341) (lf 125908377182341)) (node (lf 14967070927) (lf 6493974564656153624584) (lf 14967070927) (lf 14967070927)) (node (lf 3326241) (lf 972870984980430890) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1089541) (lf 3490133) (lf 1089541) (lf 1089541)) (node (lf 57727649128485) (lf 131954818023496) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388921869) (lf 9150485880549023481910) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454227529) (lf 7305649320498383061004) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 647199) (lf 9328361479) (lf 647199) (lf 647199)) (node (lf 3959857203) (lf 125351036878876) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 8855392028460266979400) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488242360368) (lf 7674755343157132083220) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 116558232961156) (lf 119856096297012) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819292319) (lf 109955995090984) (lf 12819292319) (lf 12819292319)) (node (lf 1777753) (lf 1053962166686449754) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 7453277329477995986980) (lf 3195139) (lf 3195139))) (node (node (lf 1297054836638056464) (lf 16643981340) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 127007486189767) (lf 981901273039798316) (lf 127007486189767) (lf 127007486189767)) (node (lf 7181475939) (lf 8781397851398063046664) (lf 7181475939) (lf 7181475939)) (node (lf 3391789) (lf 7674755362948341383224) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3277151) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267570048622602) (lf 125358687682646) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 9150566945342316298294) (lf 1695823) (lf 1695823)) (node (lf 1630363545429098570) (lf 7453313345080875483148) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695919) (lf 1138746) (lf 1695919) (lf 1695919)) (node (lf 93696104730989123407855654) (lf 109957605818396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 1117002666804510792) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 972859989864153110) (lf 2023603) (lf 2023603))) (node (node (lf 118209782210711) (lf 954873081494143048) (lf 118209782210711) (lf 118209782210711)) (node (lf 13356277955) (lf 981901273039798312) (lf 13356277955) (lf 13356277955)) (node (lf 136903762043093) (lf 8855473108646722584676) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260685) (lf 765703203097755686) (lf 3260685) (lf 3260685))) (node (node (lf 12013887651) (lf 426028) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874311) (lf 1026920777309929524) (lf 57729796874311) (lf 57729796874311)) (node (lf 1603338648727339044) (lf 882780300735184904) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3359031) (lf 8191291225207982391364) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605864921497911300) (lf 3228009) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719399) (lf 136354743648356) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 1026930672914726970) (lf 14966972619) (lf 14966972619)) (node (lf 61030076833871) (lf 7305604288900155785236) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14026940557) (lf 15301927012) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925142) (lf 126450683084828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 1035940071327137868) (lf 1761367) (lf 1761367)) (node (lf 2023655) (lf 828747000811290650) (lf 2023655) (lf 2023655))) (node (node (lf 119857170497674) (lf 119856096346202) (lf 119857170497674) (lf 119857170497674)) (node (lf 97926681079912863791333380) (lf 136347495694376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 122610245001371) (lf 6051198663690790535176) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 7674737338654227218470) (lf 3227927) (lf 3227927))) (node (node (lf 125355399856260) (lf 786484) (lf 125355399856260) (lf 125355399856260)) (node (lf 119310502125765) (lf 963882476215304244) (lf 119310502125765) (lf 119310502125765)) (node (lf 57731273252903) (lf 6124985642184786214924) (lf 57731273252903) (lf 57731273252903)) (lf 3178821))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 155653) (lf 155653)) (node (lf 56628003282983) (lf 16643981364) (lf 56628003282983) (lf 56628003282983)) (node (lf 119311039013061) (lf 1117009263874179124) (lf 119311039013061) (lf 119311039013061)) (node (lf 108203214755541699262988326) (lf 7231790286609372577804) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 900799099506311300) (lf 3441003) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468971) (lf 3489988636) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 112156629106746) (lf 1712209) (lf 1712209)) (node (lf 13503521126143398363182) (lf 6125039689778361270292) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14027071633) (lf 16107233392) (lf 14027071633) (lf 14027071633)) (node (lf 31339772813353) (lf 1053968763756265500) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232641470535) (lf 9150666036628746534988) (lf 52232641470535) (lf 52232641470535)) (node (lf 16577650871) (lf 972862188887408666) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143888187405) (lf 131950724382816) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289283) (lf 1117019159478976552) (lf 117111747289283) (lf 117111747289283)) (node (lf 999919527894007962) (lf 6051207670890045292552) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195163) (lf 8781623047872106397734) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597573) (lf 3490125) (lf 1597573) (lf 1597573)) (node (lf 31338833174565) (lf 15704342586) (lf 31338833174565) (lf 31338833174565)) (node (lf 99740291233317385788735498) (lf 100062001053750) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454243941) (lf 7969687071156861091852) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81000834017446539126980612) (lf 3539315) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189365801) (lf 6442811420) (lf 26941189365801) (lf 26941189365801)) (node (lf 132505178579145) (lf 918844281589432392) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040911055) (lf 6789167512429386874900) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 131948911853575) (lf 12013756563) (lf 12013756563)) (node (lf 34638576148527) (lf 136347495333928) (lf 34638576148527) (lf 34638576148527)) (node (lf 118211661586583) (lf 8486484176279750525014) (lf 118211661586583) (lf 118211661586583)) (node (lf 16040845503) (lf 7453232293481722200100) (lf 16040845503) (lf 16040845503))) (node (node (lf 12819112095) (lf 12214255644) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172895966150788) (lf 116553870164012) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332690018385) (lf 6789140484234552836104) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260711) (lf 972874283515314224) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409392645) (lf 3227993) (lf 1409392645) (lf 1409392645)) (node (lf 57728186064937) (lf 136353133035596) (lf 57728186064937) (lf 57728186064937)) (node (lf 1495237412451287052) (lf 954863183003811894) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 66528037642313) (lf 6789149493632830849036) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1302673) (lf 327691) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 954863182198259740) (lf 12282388627) (lf 12282388627)) (node (lf 5839151123) (lf 9150548940839411433544) (lf 5839151123) (lf 5839151123)) (node (lf 132507124760752) (lf 6125012669280108625942) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1237015) (lf 128652189450292) (lf 1237015) (lf 1237015)) (node (lf 12819308705) (lf 954873077803057192) (lf 12819308705) (lf 12819308705)) (node (lf 66526963769431) (lf 9150639022727563657306) (lf 66526963769431) (lf 66526963769431)) (node (lf 3350935) (lf 7674674287159932289060) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 13422362664) (lf 1335331) (lf 1335331)) (node (lf 7896134315035445444742) (lf 117654187327532) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15369789635) (lf 792708308187611144) (lf 15369789635) (lf 15369789635)) (node (lf 3211569) (lf 999900279326097464) (lf 3211569) (lf 3211569)))) (node (node (node (lf 73735) (lf 3375461) (lf 73735) (lf 73735)) (node (lf 128654337392778) (lf 14630518874) (lf 128654337392778) (lf 128654337392778)) (node (lf 5302214727) (lf 1116992771199860790) (lf 5302214727) (lf 5302214727)) (node (lf 131407411962027) (lf 891789699013197836) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288473613) (lf 14227767307) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 963882476215304220) (lf 101717107859607) (lf 101717107859607)) (node (lf 1531270608053633044) (lf 8855473093253559795784) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023543) (lf 7231844337501482516506) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551422750854) (lf 1053952273296474184) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 14161600707) (lf 981902372551442472) (lf 14161600707) (lf 14161600707)) (node (lf 136354006221012) (lf 9150666053121420951658) (lf 136354006221012) (lf 136354006221012)) (node (lf 3244303) (lf 7231952430489609371686) (lf 3244303) (lf 3244303))) (node (node (lf 29140078370853) (lf 786476) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933703852101) (lf 136347495383092) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369781444) (lf 909801898499457032) (lf 15369781444) (lf 15369781444)) (node (lf 3391803) (lf 7969930297422576746566) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548871) (lf 3293511) (lf 548871) (lf 548871)) (node (lf 88859811084653856798556166) (lf 119858981978166) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 972891882211819716) (lf 119853210615860) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 131407143526567) (lf 7969660049559096819724) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 106507) (lf 3162479) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 117653515862044) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192781) (lf 117654187327546) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090831) (lf 7305631310497920057364) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1543675923) (lf 9328459804) (lf 1543675923) (lf 1543675923)) (node (lf 1405154423445291048) (lf 116553870049320) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 103367511432038939215151174) (lf 9150548947436481200212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121032761) (lf 7674593220167616217120) (lf 8121032761) (lf 8121032761))) (node (node (lf 2214846491) (lf 1117018059967332359) (lf 2214846491) (lf 2214846491)) (node (lf 125907840344261) (lf 109955995041836) (lf 125907840344261) (lf 125907840344261)) (node (lf 12913153249393756520526) (lf 5903651732698609958920) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3375389) (lf 792726999885283370) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3244369) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 116561655005256) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043708269824413548682) (lf 7527172402059630149686) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528037642343) (lf 6272613637970259607564) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112159850864778) (lf 3449251) (lf 112159850864778) (lf 112159850864778)) (node (lf 91882494582086001678942224) (lf 100059182432284) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1080978823360118984) (lf 9150503904843137646664) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856913489) (lf 7231916391796985692180) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 29139004465171) (lf 6442811403) (lf 29139004465171) (lf 29139004465171)) (node (lf 1432179319744348190) (lf 954863182198259752) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 135804116066455) (lf 1053959967663194198) (lf 135804116066455) (lf 135804116066455)) (node (lf 15973728446) (lf 8781397866791225835556) (lf 15973728446) (lf 15973728446))) (node (node (lf 14966579355) (lf 14362001436) (lf 14966579355) (lf 14966579355)) (node (lf 56630687899719) (lf 954873077803057196) (lf 56630687899719) (lf 56630687899719)) (node (lf 6510338081) (lf 738665112659066888) (lf 6510338081) (lf 6510338081)) (node (lf 3457321) (lf 7453367412465659838520) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 4630683653) (lf 4630683653)) (node (lf 89464347826474012186542088) (lf 125358553464916) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 112713566560397) (lf 8043744286519220420662) (lf 112713566560397) (lf 112713566560397)) (node (lf 108807456308923179341512744) (lf 7453250294686092181516) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1433739) (lf 1138732) (lf 1433739) (lf 1433739)) (node (lf 1387137825643986964) (lf 1080963973643681820) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14295916691) (lf 8634058121173113978952) (lf 14295916691) (lf 14295916691)) (node (lf 974899) (lf 738672809240461334) (lf 974899) (lf 974899))) (node (node (lf 10256777031044682629126) (lf 1116992772475125814) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1450145) (lf 1035937872303685672) (lf 1450145) (lf 1450145)) (node (lf 66526426865737) (lf 1080989262411497568) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227913) (lf 882795693897973796) (lf 3227913) (lf 3227913))) (node (node (lf 11208532131) (lf 14630469672) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 125351037239340) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504007331) (lf 7969822176946659196936) (lf 15504007331) (lf 15504007331)) (node (lf 3326257) (lf 972881980096708670) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1122439) (lf 3506533) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 131956025983066) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 9150620988537844842550) (lf 7449731143) (lf 7449731143)) (node (lf 130857656139946) (lf 7305586274501646270484) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 5435957257) (lf 14362435670) (lf 5435957257) (lf 5435957257)) (node (lf 100617327796375) (lf 1035944469373550620) (lf 100617327796375) (lf 100617327796375)) (node (lf 117112149942421) (lf 9150666034429723279432) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798679) (lf 720660609754202138) (lf 7986798679) (lf 7986798679))) (node (node (lf 85231410240267290920763402) (lf 1117004867103031372) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 1035947767908483112) (lf 1613893) (lf 1613893)) (node (lf 52232909840411) (lf 6051162634893771505672) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178773) (lf 7969822193439333613606) (lf 3178773) (lf 3178773))) (node (node (lf 55528894341157) (lf 12214255668) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166948361) (lf 981894675969933364) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369535652) (lf 972852293282758664) (lf 15369535652) (lf 15369535652)) (node (lf 3522875) (lf 936859780147445834) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286739) (lf 3244363) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 13422362682) (lf 127005875298467) (lf 127005875298467)) (node (lf 972891882211803272) (lf 131948912312372) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 131407143297191) (lf 6051225687487578062860) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155211) (lf 3309935) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 128649974317084) (lf 11745452199) (lf 11745452199)) (node (lf 101553310987325458780586000) (lf 126450683084858) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507192058031) (lf 6125057704176870785044) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1812127763) (lf 136347495137291) (lf 1812127763) (lf 1812127763)) (node (lf 34638576115755) (lf 126450682658856) (lf 34638576115755) (lf 34638576115755)) (node (lf 119311441748119) (lf 1035944469373648980) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775325369) (lf 891800694129475616) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2080595991) (lf 1080990361923141643) (lf 2080595991) (lf 2080595991)) (node (lf 125907571875973) (lf 6442876972) (lf 125907571875973) (lf 125907571875973)) (node (lf 12913148743045081579550) (lf 7674539163777948139528) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211553) (lf 882798992432857130) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 125357748158536) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058124478159274122) (lf 900819987475267638) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66527500754985) (lf 7453205258689818394636) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (node (lf 131953275027600) (lf 117653515960348) (lf 131953275027600) (lf 131953275027600)) (node (lf 1080978823360086160) (lf 8412670170690432434248) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7584161873) (lf 828743702276407316) (lf 7584161873) (lf 7584161873))) (node (node (lf 10182981046450943836164) (lf 9328607284) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564847) (lf 1035927976698888232) (lf 1564847) (lf 1564847)) (node (lf 9076770979996205891734) (lf 9150621006130030886998) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 925793) (lf 765702103586127908) (lf 925793) (lf 925793))) (node (node (lf 8191210140627843104918) (lf 15435874332) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217821735768226848774) (lf 1080973869248479276) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6510223393) (lf 7674593206973476683784) (lf 6510223393) (lf 6510223393)) (node (lf 3260715) (lf 7969885253729721565240) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074084997) (lf 3539291) (lf 11074084997) (lf 11074084997)) (node (lf 32438747488291) (lf 136353669906516) (lf 32438747488291) (lf 32438747488291)) (node (lf 114362968260748) (lf 8634040096878999814198) (lf 114362968260748) (lf 114362968260748)) (node (lf 1925227) (lf 7969786150348663422988) (lf 1925227) (lf 1925227))) (node (node (lf 1695879) (lf 12214255627) (lf 1695879) (lf 1695879)) (node (lf 34638441930775) (lf 918844280247222300) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698569923) (lf 1035937872303882312) (lf 14698569923) (lf 14698569923)) (node (lf 1666396739890462770) (lf 828744801788035094) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 100615985488019) (lf 136347495383051) (lf 100615985488019) (lf 100615985488019)) (node (lf 4765294659) (lf 112156629106728) (lf 4765294659) (lf 4765294659)) (node (lf 12691900407449987498056) (lf 1080992560946430048) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3178765) (lf 1071946878650482724) (lf 3178765) (lf 3178765))) (node (node (lf 11476983971) (lf 15704342568) (lf 11476983971) (lf 11476983971)) (node (lf 57729259987013) (lf 136347495694380) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 7674728314962298044424) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 7674755369545411149892) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1122313) (lf 3424615) (lf 1122313) (lf 1122313)) (node (lf 1351106279510409228) (lf 15704342624) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966989007) (lf 963880277192015930) (lf 14966989007) (lf 14966989007)) (node (lf 1957999) (lf 6272586620770541846548) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 1106016) (lf 9731940489) (lf 9731940489)) (node (lf 135801968320663) (lf 119853210615836) (lf 135801968320663) (lf 135801968320663)) (node (lf 972894631594852500) (lf 9150548943038434689100) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712130791) (lf 6789167515727921758234) (lf 16712130791) (lf 16712130791))) (node (node (lf 86871821664394) (lf 1117009265149542484) (lf 86871821664394) (lf 86871821664394)) (node (lf 55531042086981) (lf 126450683084840) (lf 55531042086981) (lf 55531042086981)) (node (lf 1558295504352788506) (lf 630578721601978376) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326229) (lf 7969849215037097885734) (lf 3326229) (lf 3326229))) (node (node (lf 11074289796) (lf 14227767348) (lf 11074289796) (lf 11074289796)) (node (lf 57729796874249) (lf 1080973869248479284) (lf 57729796874249) (lf 57729796874249)) (node (lf 65428391796839) (lf 5682263784414951669772) (lf 65428391796839) (lf 65428391796839)) (node (lf 3309887) (lf 1071971067906293840) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 14630469690) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979623499) (lf 1117021358502264884) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071983720075411622) (lf 7231817308207136849932) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1155085) (lf 3359091) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 100059182366748) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461164236816) (lf 1117018059967332410) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 131407411994831) (lf 738671709728833556) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161191059) (lf 9328607272) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814629418) (lf 116553870114856) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 135804250415303) (lf 8486529211176512684116) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905708208312) (lf 6494001601647080685604) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 6375596055) (lf 1117024658312331376) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167502018) (lf 1026920777309929516) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967070879) (lf 720650714149552136) (lf 14967070879) (lf 14967070879)) (node (lf 3195173) (lf 7969822198936891752496) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3539285) (lf 872488965) (lf 872488965)) (node (lf 31338833158153) (lf 136352864600136) (lf 31338833158153) (lf 31338833158153)) (node (lf 42336231399437) (lf 918834385984782390) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454227497) (lf 7453223273088327909388) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 647215) (lf 229383) (lf 647215) (lf 647215)) (node (lf 3557187619) (lf 126450682724380) (lf 3557187619) (lf 3557187619)) (node (lf 6107603027) (lf 9150539933640156676168) (lf 6107603027) (lf 6107603027)) (node (lf 132507191877809) (lf 909808495569223700) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14228299922) (lf 9328918580) (lf 14228299922) (lf 14228299922)) (node (lf 1564857) (lf 6442926120) (lf 1564857) (lf 1564857)) (node (lf 53332287348821) (lf 1080983764853325914) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227907) (lf 7969786163542802956324) (lf 3227907) (lf 3227907))) (node (node (lf 10625756950164884652048) (lf 360488) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 127008023060679) (lf 116554675683372) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181492323) (lf 6494019600652427411464) (lf 7181492323) (lf 7181492323)) (node (lf 3440941) (lf 7969930289725995352120) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221601413) (lf 3293535) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 126458199326806) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 1026920777310273590) (lf 5436465227) (lf 5436465227)) (node (lf 1630363545429098538) (lf 7674674273965792755724) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7600842271574581133446) (lf 13422878792) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 93696104703966975552176150) (lf 1026930672914726940) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 46734814781461) (lf 8486529204579442917448) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 6051252716781923729434) (lf 1859795) (lf 1859795))) (node (node (lf 819742003734659206) (lf 981894679258415176) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13624713411) (lf 116554675683368) (lf 13624713411) (lf 13624713411)) (node (lf 136903762043081) (lf 9150621013826612281444) (lf 136903762043081) (lf 136903762043081)) (node (lf 3293453) (lf 6789194543922755797030) (lf 3293453) (lf 3293453))) (node (node (lf 15235113123) (lf 475180) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453641) (lf 1080963973643681844) (lf 44535120453641) (lf 44535120453641)) (node (lf 13134550210374361710628) (lf 7674737322161552801800) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3408183) (lf 936856481612562500) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9740205152082650513412) (lf 3309929) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4228259887) (lf 136354877866086) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 1035937872303685690) (lf 16040714443) (lf 16040714443)) (node (lf 61030076833839) (lf 7453178241490100633620) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10805715081) (lf 15301959780) (lf 10805715081) (lf 10805715081)) (node (lf 9076626847213796245654) (lf 128649974775836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106587207) (lf 1053954470105055308) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023639) (lf 7674728324857902694426) (lf 2023639) (lf 2023639))) (node (node (lf 981871590588432522) (lf 1117012563684425818) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97926681115941660810297348) (lf 1035953265466703912) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 120410684874907) (lf 6124985639985762959368) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 7969885243834116915238) (lf 3277079) (lf 3277079))) (node (node (lf 125355399856260) (lf 15301640244) (lf 125355399856260) (lf 125355399856260)) (node (lf 110514274869385) (lf 112156629106740) (lf 110514274869385) (lf 110514274869385)) (node (lf 61029808365639) (lf 6272559594774731063308) (lf 61029808365639) (lf 61029808365639)) (lf 3195205))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 286725) (lf 286725)) (node (lf 56628540153895) (lf 12214288438) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912455598217) (lf 117654187327540) (lf 114912455598217) (lf 114912455598217)) (node (lf 108203214782563847118569510) (lf 7305577262904345001996) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 109960357789828) (lf 3457387) (lf 109960357789828) (lf 109960357789828)) (node (lf 4228243495) (lf 100059182333980) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395977) (lf 1080976068271767610) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503516619794991923246) (lf 6272613642368306118676) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14027202705) (lf 16644104312) (lf 14027202705) (lf 14027202705)) (node (lf 66524279136309) (lf 1117021358502264860) (lf 66524279136309) (lf 66524279136309)) (node (lf 47834326425623) (lf 963886874932985940) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 738678306798600224) (lf 2039929) (lf 2039929))) (node (node (lf 1279039888305635348) (lf 136347495694343) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125907840311491) (lf 1117021358502264872) (lf 125907840311491) (lf 125907840311491)) (node (lf 1826911) (lf 6124994647185017716744) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 1071947978162110502) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204359) (lf 3539277) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 16107044922) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416455883) (lf 1026920777309962294) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500755045) (lf 693631315408535564) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112709673787525) (lf 3252619) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055115281) (lf 125351036813340) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912724066449) (lf 8412634141893413404744) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040911023) (lf 7231889370199221420052) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 131948911853579) (lf 14161240211) (lf 14161240211)) (node (lf 11732412989545260630046) (lf 100059450884136) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 135804653068487) (lf 9150566962934502342742) (lf 135804653068487) (lf 135804653068487)) (node (lf 16510730462) (lf 7674593222366639472676) (lf 16510730462) (lf 16510730462))) (node (node (lf 14966595743) (lf 475164) (lf 14966595743) (lf 14966595743)) (node (lf 8412670172896167501956) (lf 6442926124) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 53332690018337) (lf 7453223270889304653832) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309863) (lf 1071953475720249392) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3277145) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128457) (lf 117661971955796) (lf 57727649128457) (lf 57727649128457)) (node (lf 1495239061920055308) (lf 8486457137089800208438) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 66528037642281) (lf 7453232280287582666764) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1433745) (lf 1138728) (lf 1433745) (lf 1433745)) (node (lf 100067571941522) (lf 963870381587218460) (lf 100067571941522) (lf 100067571941522)) (node (lf 14430150867) (lf 981894676372734024) (lf 14430150867) (lf 14430150867)) (node (lf 16174940336) (lf 693636812966674454) (lf 16174940336) (lf 16174940336))) (node (node (lf 47832446984211) (lf 136347495333899) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819243169) (lf 981894675969933352) (lf 12819243169) (lf 12819243169)) (node (lf 66526426882121) (lf 9150666044325327929434) (lf 66526426882121) (lf 66526426882121)) (node (lf 3383707) (lf 828752498369429540) (lf 3383707) (lf 3383707))) (node (node (lf 2617548835) (lf 13690830888) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 1117010363385823276) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369789603) (lf 8781442887394336833544) (lf 15369789603) (lf 15369789603)) (node (lf 3244337) (lf 1071957873766760504) (lf 3244337) (lf 3244337)))) (node (node (node (lf 188423) (lf 3391845) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 125358956118106) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 8486529194683838267446) (lf 6375989323) (lf 6375989323)) (node (lf 131407411765419) (lf 972854492306014220) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5435957261) (lf 14228217940) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669479) (lf 963886874261880860) (lf 135802102669479) (lf 135802102669479)) (node (lf 1531272257522401300) (lf 9150620998433449492552) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8121147495) (lf 7305631313796454940698) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 1117002668079775816) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 117654187327528) (lf 15235342531) (lf 15235342531)) (node (lf 136354006221000) (lf 5460866824533992112136) (lf 136354006221000) (lf 136354006221000)) (node (lf 3260687) (lf 7305739406784581795878) (lf 3260687) (lf 3260687))) (node (node (lf 55528357437477) (lf 15301640236) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729796874309) (lf 918844280247222324) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369781412) (lf 7969930263337716285448) (lf 15369781412) (lf 15369781412)) (node (lf 3440955) (lf 936857581124190278) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 155659) (lf 155659)) (node (lf 88859811120682653817520134) (lf 12214599734) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 936859236700815496) (lf 1117012562409111604) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 127008828350631) (lf 8191020978444014092300) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 221195) (lf 3244399) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 119852807553052) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192777) (lf 119853210615866) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090799) (lf 7453205263087864905748) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1812111379) (lf 9328558108) (lf 1812111379) (lf 1812111379)) (node (lf 1405189058262908968) (lf 119852807585832) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 103367511432038939215151126) (lf 8412697198885266473044) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8120901689) (lf 747685506053357600) (lf 8120901689) (lf 8120901689))) (node (node (lf 2214846487) (lf 1117018059967332363) (lf 2214846487) (lf 2214846487)) (node (lf 112713432342661) (lf 116553870114860) (lf 112713432342661) (lf 112713432342661)) (node (lf 105784551419033653416149022) (lf 6125012661583527231496) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440925) (lf 828755796904312874) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335435) (lf 3260753) (lf 1335435) (lf 1335435)) (node (lf 57727649128487) (lf 117661166649416) (lf 57727649128487) (lf 57727649128487)) (node (lf 8634004080183119200394) (lf 7822320307239519846454) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129454243913) (lf 6789122472035066576908) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112159649513604) (lf 3473785) (lf 112159649513604) (lf 112159649513604)) (node (lf 11216124826914795094032) (lf 109955995041820) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 941365585509941392) (lf 7896161336625625464904) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 62129856913457) (lf 7674638249566820237332) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 29139004465157) (lf 9328918572) (lf 29139004465157) (lf 29139004465157)) (node (lf 11732412989545260630046) (lf 963870381587218472) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9076798002144061571270) (lf 1080981565830070358) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135255903944894) (lf 7010528450110397169700) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 12819095703) (lf 14630469660) (lf 12819095703) (lf 12819095703)) (node (lf 98530627489893313900199942) (lf 981894675969933356) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6510288977) (lf 8781388844198808289288) (lf 6510288977) (lf 6510288977)) (node (lf 3162411) (lf 7674728341350577111096) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3440987) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 126458065109076) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 963870382258569270) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807751456828358694338600) (lf 7969759128750899150860) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1695883) (lf 1105972) (lf 1695883) (lf 1695883)) (node (lf 1387139475112755220) (lf 109955995090972) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14698602707) (lf 8855419050058031251528) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 6789149499130388987926) (lf 811091) (lf 811091))) (node (node (lf 10256777044238822162438) (lf 109960491499578) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12416589985) (lf 1053952271081603112) (lf 12416589985) (lf 12416589985)) (node (lf 66526963769417) (lf 1117018059967332448) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260681) (lf 891802893152731172) (lf 3260681) (lf 3260681))) (node (node (lf 11476967587) (lf 786472) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 126450683084844) (lf 1646665) (lf 1646665)) (node (lf 15772442819) (lf 828737105206640648) (lf 15772442819) (lf 15772442819)) (node (lf 3375413) (lf 7674737355146901635140) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1237127) (lf 3539301) (lf 1237127) (lf 1237127)) (node (lf 1351106279510458404) (lf 136354072559706) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449862223) (lf 9150639002936354357302) (lf 7449862223) (lf 7449862223)) (node (lf 130857655943338) (lf 7969669061156398088212) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 3288604689) (lf 14630469643) (lf 3288604689) (lf 3288604689)) (node (lf 105015642742935) (lf 981902372551442460) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307415701) (lf 954875277631717452) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798647) (lf 6272631660065350516762) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590831888008332066826) (lf 963886877818667092) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734412161093) (lf 1053962166686400552) (lf 46734412161093) (lf 46734412161093)) (node (lf 1558297154224275530) (lf 6124949611188743929864) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195157) (lf 8191183122324250886182) (lf 3195157) (lf 3195157))) (node (node (lf 88253503491431971867082756) (lf 475188) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729259970569) (lf 109957605818420) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 999873891047030792) (lf 1892455) (lf 1892455)) (node (lf 3162431) (lf 972888577166475338) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 548883) (lf 3260747) (lf 548883) (lf 548883)) (node (lf 127005875364007) (lf 13690830906) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 136347495694388) (lf 1663051) (lf 1663051)) (node (lf 135805189808295) (lf 6125012663782550487052) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1269899) (lf 3342703) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 131948911853596) (lf 12819226795) (lf 12819226795)) (node (lf 101553901283135817486237712) (lf 128649974775866) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194319) (lf 6493992585651732906004) (lf 16175194319) (lf 16175194319))) (node (node (lf 10134659219) (lf 136348770959388) (lf 10134659219) (lf 10134659219)) (node (lf 34638576115739) (lf 131948911886376) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610110881991) (lf 1053958868151566420) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712122584) (lf 972865487422292000) (lf 16712122584) (lf 16712122584))) (node (node (lf 4228112411) (lf 1117019159478976523) (lf 4228112411) (lf 4228112411)) (node (lf 125908377247941) (lf 136347495333932) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967070935) (lf 693629116385280008) (lf 14967070935) (lf 14967070935)) (node (lf 3244321) (lf 7969885246033140170794) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597603) (lf 3391829) (lf 1597603) (lf 1597603)) (node (lf 31339370061861) (lf 126457259802696) (lf 31339370061861) (lf 31339370061861)) (node (lf 1679437) (lf 8633977046484216512566) (lf 1679437) (lf 1679437)) (node (lf 57731273269289) (lf 7969714092754625363980) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 385035) (lf 3416479) (lf 385035) (lf 385035)) (node (lf 1466419) (lf 119852807651356) (lf 1466419) (lf 1466419)) (node (lf 1080978823225868432) (lf 8486457146985404858440) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7584161841) (lf 7969849205141493235732) (lf 7584161841) (lf 7584161841))) (node (node (lf 10182981059645083369476) (lf 112159514787892) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564831) (lf 1053942375476805672) (lf 1564831) (lf 1564831)) (node (lf 9076798002144061472918) (lf 1026940568519573594) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162371) (lf 6789194542823244169252) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 15704342556) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 1117002666804314156) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859683) (lf 7969741112153366380552) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 891813888269008952) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3162463) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 119861129461846) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713499443340) (lf 9150548930943806783542) (lf 112713499443340) (lf 112713499443340)) (node (lf 61030076604459) (lf 792710507210866700) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433759) (lf 12214951990) (lf 1433759) (lf 1433759)) (node (lf 31339772698647) (lf 954873077803057180) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698569875) (lf 1053952271081799752) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 882787997316579350) (lf 2023651) (lf 2023651))) (node (node (lf 118208171532435) (lf 136348770959418) (lf 118208171532435) (lf 118208171532435)) (node (lf 5033730115) (lf 1117004865827602472) (lf 5033730115) (lf 5033730115)) (node (lf 12691900407449987481672) (lf 1117021358502264928) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3195149) (lf 6789167522324991524902) (lf 3195149) (lf 3195149))) (node (node (lf 12013854883) (lf 16107044904) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 1117018059967332396) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731139018789) (lf 7969876220142187741192) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506485) (lf 909834883848290372) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9740061023700435124228) (lf 3457383) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1433647) (lf 16107044960) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 981894675969933370) (lf 16040730831) (lf 16040730831)) (node (lf 62129856929895) (lf 6789095454835348815892) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10805715085) (lf 786443) (lf 10805715085) (lf 10805715085)) (node (lf 7010591510958326464662) (lf 1117012562409111580) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 117112082825364) (lf 9150566957436944203852) (lf 117112082825364) (lf 117112082825364)) (node (lf 16712130775) (lf 7453250302382673575962) (lf 16712130775) (lf 16712130775))) (node (node (lf 981871590588432522) (lf 117657073090646) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97926681115943860034904130) (lf 128649974775848) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 122610245066955) (lf 5682263782215928414216) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162391) (lf 7674728331454972461094) (lf 3162391) (lf 3162391))) (node (node (lf 15302172834) (lf 14362001460) (lf 15302172834) (lf 15302172834)) (node (lf 57730333745161) (lf 1117002666804314164) (lf 57730333745161) (lf 57730333745161)) (node (lf 61029942616135) (lf 5903624713299868942348) (lf 61029942616135) (lf 61029942616135)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652230) (lf 786490) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99739700883462732043010058) (lf 1117024657037197364) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108012517094375590) (lf 7305604284502109274124) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 42334217805837) (lf 3391859) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583343) (lf 109955994976284) (lf 16040583343) (lf 16040583343)) (node (lf 114912858317001) (lf 1117021358502264890) (lf 114912858317001) (lf 114912858317001)) (node (lf 131407411994799) (lf 6494001592850987663380) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10403111059) (lf 9328918568) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371814629402) (lf 117653515960360) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 119311441649815) (lf 8855473099850629562452) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577847519) (lf 6789149506826970382372) (lf 16577847519) (lf 16577847519))) (node (node (lf 6375858207) (lf 327708) (lf 6375858207) (lf 6375858207)) (node (lf 7822338331541218279556) (lf 1080963973643681836) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967038159) (lf 6125057697579801018376) (lf 14967038159) (lf 14967038159)) (node (lf 3162407) (lf 828759095439196208) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3359063) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999397) (lf 117661435084876) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388872717) (lf 9150503894947532996662) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500738633) (lf 7969732107153134878732) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81605370723245044590002182) (lf 1105948) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557187603) (lf 136347495333916) (lf 3557187603) (lf 3557187603)) (node (lf 5704933395) (lf 963880277863219272) (lf 5704933395) (lf 5704933395)) (node (lf 16175186128) (lf 7969930269934786052116) (lf 16175186128) (lf 16175186128))) (node (node (lf 116558232961156) (lf 125353654517812) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564849) (lf 128649974464552) (lf 1564849) (lf 1564849)) (node (lf 48934106603593) (lf 1117012562409160794) (lf 48934106603593) (lf 48934106603593)) (node (lf 3252619) (lf 792723701350400036) (lf 3252619) (lf 3252619))) (node (node (lf 10625756950164884652048) (lf 426024) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 127007486173379) (lf 1026937269984591916) (lf 127007486173379) (lf 127007486173379)) (node (lf 6913024035) (lf 6789194527430081380360) (lf 6913024035) (lf 6913024035)) (node (lf 3457325) (lf 936849884542795832) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (node (lf 95668988559498) (lf 128657222615126) (lf 95668988559498) (lf 95668988559498)) (node (lf 5436465223) (lf 1035927976699232310) (lf 5436465223) (lf 5436465223)) (node (lf 1630363545428901930) (lf 7969822179145682452492) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1187857) (lf 13422911560) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 1035937872303685660) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972254741) (lf 8855464086054305038408) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859763) (lf 6125039693076896153626) (lf 1859763) (lf 1859763))) (node (node (lf 963857191810515078) (lf 109957605818379) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 14161584323) (lf 1026937269984591912) (lf 14161584323) (lf 14161584323)) (node (lf 136903762026697) (lf 9150639028225121796196) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326221) (lf 7969786164642314584102) (lf 3326221) (lf 3326221))) (node (node (lf 1351717) (lf 13422362668) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 1116992771199516724) (lf 57730333745223) (lf 57730333745223)) (node (lf 1603336999258325028) (lf 7969885227341442498568) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277113) (lf 972885278631592004) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9740205152083120300038) (lf 3342697) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7449485359) (lf 136355146301546) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 1053952271081603130) (lf 14966972615) (lf 14966972615)) (node (lf 13503521126143666995278) (lf 7674539170375017906196) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 11879456905) (lf 15436144742) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651826838) (lf 131948912312348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232775721031) (lf 1080976068271931468) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023607) (lf 882790196339834906) (lf 2023607) (lf 2023607))) (node (node (lf 18143888236565) (lf 125353654517856) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681115943860034904068) (lf 1080989262411497512) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 122060489244874) (lf 6493920521460625080328) (lf 122060489244874) (lf 122060489244874)) (node (lf 3293463) (lf 891803992664358950) (lf 3293463) (lf 3293463))) (node (node (lf 15302172804) (lf 15435874356) (lf 15302172804) (lf 15302172804)) (node (lf 119311039013063) (lf 116554675683380) (lf 119311039013063) (lf 119311039013063)) (node (lf 65428391780423) (lf 6493920523659648335884) (lf 65428391780423) (lf 65428391780423)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p43731 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x436e05f90db0299202605f87610eca22cc4538749101201e400483ae886b026c21a517380e20a3c06e517187d212528b7c07f220344040e0516b832e023c8b5516d85b242f28b5c11522d30b6487d51678baa07e23f9c03d01490cae44987f30655453e0758465229d458e22e806506b2458a8b2c06522c70f741d8474d8e9a229c8b0c7c7055d457e075846b0bf6453a8add15b017d45764148496a2b71d9487f807a8ed71dac05f515980ca05328abc657084945561688218a2a716ac8095151a1fe20b28a7c24707c61cfe032873ea29b1d8405f514b8f860aba8a4c3190655451e855820ca28b410c157489f916e227c36a514380be04e28a0c065044e010403b513f86320c9a89ed0ff0f8d44ee074822d04f642f289cc06500860fbc03c51378b56126a89ac18b065942f603290e710be1e9c1058015000e42f2873c0650ea21dfc87350d9a1b20842899c8930fe544c686e87868f6f217c3db512f80de06c428d815e8fff229c3ff480f8fee203a896c7f52257217c3c55129a1164422893c1cf03e91d8e3b180bea02702fc24d90130ec1449601f806501d205fc03c876f0265448e88081baa19f07348675121839a07d288fc06501c2028403c911da1fe1d6288dc1150295095e18c8256a23313042c48570a13b01c484e51178122095a3e8c8b70fa11f9645b87e4a22b43743cb50e580da4392889c8330fee1d7a3aec7b710be1d72879c09501f243ca3a1c7431065444650089b794a204c44db510f851e08623d6c89b0f594276147909c909b22dc42647698ed202fa41bc8b7106d443615d82caa2170aec18f50e581fe4392884c2bb0591428607b90a08edf1dbc45a874aa20f11dc06e50f981ea1d12856c06f035e42b2861c2bb21f11ec605f90c30f611ebe45987aea20b072c3008212a207229c3d151018f2e43fe453874ca1fb05fc0dd50fb80ce02fc86d8152a1f30b24841831e8fc722e43f147c58f621f1415647d18fa20b223abc8b50ead43de85282aca1eb176c858c6d521622192879c05b015143ae45a87b0a1b343643d150d580d243aa3cfc18d030202fc051876111661d523a2c09500a202a23a1c0bf0e8a1daa39cc79f0f4e1ce43a18749101a4352878c765017d1cfe05f87610eca1ce439f87491012435686a807aa1df229c40450ed8f4e217c40650eb83960832874c3590a160eda873c077000a052a3e2c8b50f8943960298080a1c7026c870c47101b9437e86d80bea1af435c05f50dd914e1dea86dc77b21b3229c3b250d78ece40dc0a547cb8e861f2a86ac0090761428604a90a08eef22cc3bb50d380ce010407490d180ee428e05f90a30e91433e14d807105c208623c4c8930f1143361fc83a0a17342e43cf50cb832a052a864c79f0e721f0c15550c791661e7a3c2c8b50f0920164598804a18b02fc3c290c3916a1d8a860c793037905e604b8178a17f045c0ae477d8efa224c3d250bd829601dc85dc777217322cc3a450b7837604cc85ac795216722d43b750b1917222720ffc09903fd40be04d902ea15f1d0c3d34883916e220a856c2e302b942ae3d380bf0e861da20ffc29704c507de0fb802303fd42a6204808682fb025c0be50a78396082a0bec11f02f9429605f87c3214722cc3b050a180b202a284fc071053642760e68218810f01b4043509b804a00dc0fa500980ae402284cc22b0c05425e07e8080a12b025c0be50938d221ca2848c38b09e1420e84187e2a11f075c0ec86e2a11b157c38b508b9156422645b87d0a10f1be4188871aa10b074c01c47db91721f6a841c8b90f9d420625e84e2a0ff0ae410382da9143228436a507d89521b0a83dc6f30e5141e609286e2a0ef1bcc38c484b8de61c5a3a3c747109615ba83ac6f50e320d0c36250738ae20c7c838c85310c61faa837c8b9109541b60b58320a0d715c4834c6d5109e22b4450483f917220fa833d0610dc51e3e3c787d3915a1f4a832c2b305620372831c4c10ae1418601980350ba5417e0ee829904c1417614b825ea0b70a5413044b7872e1142256c4ad019212da82cc53f20af12ec2705055804200d41cf5053839e097a825c47f2095414629485210251413e03680ff0101413608d81388a6f0d8c29b504b8a2e40a2824c09b08f20d8c21a5047a08e379c1ed8ddea08f40f46f583df1bb9411615690438f3e22cc3e1504188fe06c429485a28fdf22cc3f7503f819203640e1503d87e20f646f05035a05240d429a503b80e60f1c38083c4810701b407e8082a073202c81bc8930ef940d637e9028a067033c06a803883a707440e986e2a06301cc23c83c4a05f11ec21a502d89060372815c4752053069c2d1471d8dea1c72813c0fd0346070a812c0fd204701b4040502181fa01b4204808290af22cc42b501f822e04ea80ec6f30e35406e23a84b4a03301b407f8084a02f125480ac805202722cc4144537813611e421645318a6e1b642985011834e070a807c5330a621c04806500781360d74803500d88e601cc1fc835b078d402e036847308020f1a804c06d0202101c0415007889211c4216500588e610041e250038532098a800c1d504bd219e45b88669fff18547fd4177824e05da685cd0b1a3215046974d0b8a8a152c6854ffd8996133401c4ffb83aa0a541104ff98b123fde260856e98633fdc618854f189d3fde2a285471869) (q (ReplayFast.packedGroup 6 0x48c614881b322a948be0d9902ca45b1724338522b8ab2131c84852298b621252913c355075d1a3634680dca44b13ec0af5223822e0592910c063073d46e60d7806f2371487e2f783c6a43b057c01a83c4a43706f405192198eae1e5290bc2d72195485610680190761484e13d85f90d5e1a02816c29f2059484623f85290795483e2e18670a41b1dc43ac520b830206ea904c407095d481e23f83c4a38743fc3b890dd238601e2902c2bb0639480e21f80a2a40311cc1e251ff8b6206f28fec14d003740dc00d51fb889e47e623984aea3ef1d3403d51f586b60e7a88ac5a70a0206f488a814ca08b09ec2fc86af208a08328f9c20d0f421ea43fe880f10fe0df41d985410c9d47c62858152a3df218c860515d90c645728f6c4df026947ae42f8682a3d3146c0b151e786b60f328f2c1d303f9478e87f807aa3c312041ad83c6a30303ac1f99180a3bf1d043e75159a2b21eca8eec6b3055d476e2fd91d986aa0ec28ebc4730799475637e8726a3a70a7c8e8c48101b9473e25286c68f8b09e43e28258a39b10043b351cb90521252420c841113947263a387cea247448c03c51c78eb61e640dd51c581f6113c05551c3826a14fc0a651c18ea21f2c155519d86c20d7c371518d8332218a8c5c0772176432a8c0c6b308c6125a8b8c7db0f9d45be029902285ff0bfc0af516b820a12ba8b2c0552045457e08b9142a2b3440c8bf42ff8e0a0be217bc2f70db60bfa876d0ed07610c3e388830e8ecb01c43b2515780ca45ba8a3c069228d436603490d88f3f038c3cf512b845a44aa8a7c0f323154536049914ea27709ec8af473980d61ce2869c18f21a5095e0488256a26f03b48b8512588c244da88fc27d055d44160499156a1d3024c8c0503d88de165245cc28722d522de0359104916b119c87448b3821e4492456c08d223d229e0c7919c914b01cc8c648a3831e4562450c18f2275226e22f91648fe702343f9489780be07d244ac3f3207901ee032807a80ef019403b407d80ca01f203cc06500f101fe032807e82db023c0b6420b80d2082a052c08d01490966048825882df023c0b74171811e05c21d9c06b07650ec603583b0814302340504421812610821d7c06b075d0ede03583b6876b01ac1da420f80d2083a109c06904250836034820c842301a4108415380ce054a0a6c0670299053e033814e82a3019c0a8414b80ce052a20fc093083d108e0498422814702340514893891a110212ec09104b91096049842484b7024412d488d915a228243ac8ad10e921a64568868903f22dc40f47bb916e1eea39ec8a70e7921ee453887a908b229c4224771914e1dc2431c8b322991cde4598736902322cc44647f9916620423f6c7f90fd91f663fc87d88f831fe43e0485390c6214a420c863108120ee431883a904b218c412479190c61e42443c89b110d21de44d88769047226c411486b913621aa3a0c8b90e81220645c888090e322e443847f78fee225a43fc7f710fd21863fb886090931fdc42448338fee20ca401c7f71005217e42f889490fb217c43e47e190be1f8242dc89310b5211e44988468fbf224c3ef479991261e6239dc8b50e751ff645a87fc8f3b22d43ce46d5914a1b5244ec8a30da91d0644e86d480371d0400d473d8e7a006a39dc73b00351cde39b801a864f0c640cb8283064d45fe034917ea197045403390caa36f06348db510f80e2443a8dfc6f52119417e04c905ea0b7026482d505d81324172829c09920a540160399004a37b041480d442d813610b2057c095015d3ffe0388ffe843301c410c442f813610ba219c09b086508860388220843b01c410e421b80e2086a10fc071043d097e04c825e84c3026413042638132098a800c0992001099604c8264878f01cc1e3415d80de05720b1c06f02c505960378164811301b404440ab812a02aa054c095015102b604a80ac82c301bc0b0415f80de057a042c06d010905de04b817682eb025c0ba417b812e05ea1e4c07307910f2e03983ca878b01cc1e251bb8dea1c5a818c3632061406602a9018a043015c8104ffb80e23fea8dcc29f220d42fe0d1806f217d46de047810f02fe05b28b7c5b107e645ba8dac5cf007146ce13991b18faa1efe44d87bea35f01bc0d1815ca35b1574747c6f70e2d38d671a818102fe382271ace3503063a3a8d5c27d01de0aaa3bdc06f03461dea88dc19700d20b6488d51a98e6a07028d3c79303810f3603983cca34b1a2c39651a3a1ce1fd642f87f4a25703ac85e47f1850e01a43f847a7a2561e9a853c2d721791fc60cb8319214e0cbc3d1c7a3114e1fc28d0c19b2179206e3fb881aa33f1294228478391661e0a8cec10d0295466e04b81ad22a9466603881a305ca05728cbc1a301b9465601b83a4a327120c8b947b18f620972801c09920051d9e0368055010902fe3b380bea3230154812518f80aa413a8c6c10708e603728aac107212f11d406e40818052008c040477b82ba008484b408b80ae022a3b9c8930ee51d9603280bf00ca1d94453877b22aa052a8c5c3dd23131acc24b5187812243ea8c2c8050e9121ce44f88728b5316a424d5183a22a07028c0c35922ad436686c80bea2ff0a04853517d820e45e28bdc807102722d4409517981320a3406e4431813610c23b0c065017e1d84459874900f6001c8a351778206070a8bac5a90b21) (ReplayFast.packedGroup 6 0x1da2764c1ed1c293b1e74181811bf13b16060923c9d0f1a443604e6b83ce38b62dd85da9c33094c6c8c0991c3236440c081831d0d364670c8095013237f40bf8e2c92d31ccc4b44d8f9e5e3b2416c8f1a9b0716ec129865c91db10742b748d7819a00bc10c925311da39ac46088d71f2200b400f81390182408c18180cb11a2236c46388f102d6360c6c78d9103864e026c1c8c70182007c81180971d8a360c11a8ec69b230b6411390c29b1f025404b8d8f1ad20b640c28d91068a3632747c55b1d1d39ae46088ed1f2200b400f8139019a00bc10c830324a6235c73588da9f23026c04b938891db239c47688d691cf2304468813111cd23b647388ed11813d6606080cb038523b646d802d003e04e4066802f04320c0c92988ed1cd70b0404b88d111e20b2c0b587cf1cd639cc3f182d9063d23b69b782c1060623e446882cb0fae20ec97588ec827700b400f813a9da3094c20e8f911da20b647ac53918b76094c20e8660a71f138c9c6c2cb27171f6441e4ef1812a026404b8e151dde09a477853898992160a9c3c01f005e07d2929c0cb24a54e1601e8076a707161c3955381812a025c76f8e73030a385a711c99d1316033c0608095012e25b42598e22a6ff094c190865d26fb221c3f44e23891a027c7114ee190d6176273ac1e725d9386604a8099012e386477081851ce94a9623292a4a6f7033406082b4a6f3026c04c9238a6ef1ccc49749858e661cc44c253758612247a9b9c73312f54dc63998910a6df026c04b936d899e160a9b5c03d00f244743f953698dee1c6a4a8c73312a138de0c18e369df33acc77c81831cbd4d9e14a81d504354d962eb8b4aa6c744e49b0d0bb02954d7e14793588a1b1b24367850ca6bb076c0ee86e2a6b7024413c8768a6b3073410d517b88ca0d641db917b08494d5e08384b2a6ab11a41ac8601076d4d4e30083b4a6a3045486d534fa5ce10d29a6c09308ce218a9a5c247266e3dc29a4c287033e43c29a3c5a50b254d160d58174a687040c9a0c1a501b94cfe081933d834e037299dc48107954ce61469052a66f4cdc6e282311ec14cde122822b048636e299ac63f0c723392999c62d0c66189c66f53318b76177a997c43b08723812948d291075d4cb62408726a657041407b8e0aa543117c1ee92a107694ca628b83670e4e182c1e353278cae1f12992c03d264710ec051532187ba0ed298fc56d083d1d76134875ca63b017c09f475d81421d7488b531b8c2a088298cc7890eb6028a98bc195022a05b298ad151092d4c4e88e80a0a62303b422e90daa3db01348f6530f8cae1a0a986c099052e0372985c66d20914c268038e08a60f137c2a8476f87da137c3b78078a60b043408a8df48edf1dbc09a5303824a4252980c73b0e95436e03390daa5ff018c01c52fd839209ac88b47a38f460cb297dc2790392099c12c52f988da17dc1d852f781b6032410d802301094bd60d4811f02c94bce28b92f188fe0f2a96ec47925b9437e0c790df02a14bbe07c80aaa5db16e42ed52eb897614f427152e990e2219287ac5b921e94b9e2678580828704640ba413d8286008409e52e5871613e2971c6dd0bc94b862649090a5bf132427852dd86c60f1a1d3c5d910d222121cec39d004a0e9a96dc7d905914b6626484f2a5af132427b52d58e0a14e2969c70505f54b4626384f486bf1b742f385e500c60d7c1cf52cf898e13ca966c8810f714b2e1cb85eaa593420c88652c78b8619aa962c3910bc94b0e2e38038a5831ff441552bf8b8e171401c52bb899215fa4c0c69901b9197e32f8980932f04c40c449538f8209ca4a0c5c30bcd197e04780910cbe222c3f689531282265615d83208cbf1ccc4cb8735132a4aec32f87290e320d0c36052bd839e098295dc6f30e66265a32fc093012219d4345865e932716ec330465f8cbe264a2bac4bd0ae94ae637e872ea56f01a440690ef215e43c4008820ca56b024c2348862a567025407b80dca5630b1c957c02103e94ab61ad83fb078921ce4398602a557017405552a980be07ea953c757100d4a961ac83e325470ec4950d18500f54a7e23f81a10a4215e42d1529d834e041484b48b580ce142c45a903902a54a6e3bb8754a533010c075824707de01ea94bc5c90cd54a56072843d00920292949c04307ae0ec4948d18500f14a3e02880aaa51b0a4c35e84770d5146be08f91aea517133c2bf52898352047c0ba52878af205da942c6ad0bee1a02941c6fd0e514a0616a814aa433028490c81bca4ff06a40ae527d83360b640a5520786b614a4903527b81ce012421f80a4a4f30fc43888650a4ef05d40bc81270afd1f1613381c90f89497e14081cb06320b6492f527588160222939c50102a546d635e84b48ba317448da5271806a046c08e83cd24df182c30886e2a4db0b64193526b86ce0d943715269901e0eba3d8c09105060c643d85267a172083288dc2d922361df41055265a33a0e7a931c473078d4986446884f0add497e8ac825ca4bb1a5c393525b85261ca292cc4030109495e23f83cca4ab11844315253805a0572928c7351339493e0198138a49b00f41f4843f249701e4924d11d0145491e0d8815ca48b1a843935243a15a49060109022a47f1ddc860523d803e408a91dc5c30bc948e6345866ea32f01bc8cb5237850a43c291ac0db095d48ce18c819702d9))) (q (ReplayFast.packedGroup 6 0x387e36e86d70a69083e1078db88f3f023c3cf4d8d90261e826bcc28722d9188631086d70c3935de0c78df2919f06144674d6b9ad63b9c0c18e329ad706140bf8e1e9ad31ddc0a54907885619aa482c01d0e66241a0fdc6fb03f523ee1e7856891d30d6420f48e3832a4d4246ec8dd1af2359c0c08d7691bb23746b581831b1923760c2817f1ad1234e0f685e0919f028c906813481ab006400392a2803b212c29d80d5090a01cc036802b003a41dc18183111186233c46982b9120a23742ae855f081e23a4471836d09761bc42708835107a1f6447d83a51e4e179c2db874091f7233c1c688fb03d60b22482d07701aa121448293e986921b1a9f2c04300f24f8e1bd93df8ffa1d2a949c5b90bb1477e95380a2a27b125439a84969ef71be41888718920b23d424789049b8b0d549494dc3a3be0b226dac223044e370a4a8c95125d936a689e82ac91ff0ae40f585b925da1bbc85848c98ffa0de206ac6f301aa1c5a45fc2130efa054a107c2231b8907ee03980710d22188206ac8c320ee232418886f300e2007401488dd11a603546d48db503f63dec9f18f81040e23fa06ac8dd01aa030c038806d096a083c360869111fe081c31b93e51ec236e447482390ab622fa7bdc07300e20f8c11a8f7a9b6b01cc038806d1bba37ac6da85fb0c8623fc9f188fa9b3708bc6d148c98abe23244614d999b3208bc6cd4f09846a091c78448c9a7d24f7c45f88c9119d22fe013801d027e01b401481f5117e3ac674b8e9d048e35ea464c1e5119135fe7588d7f046a3a7a9f5d38b22194fa64618da91e4f007401481f49b5301c403693e927d63c9c11a8da8a7d701c40368229048236d29f4c07100da37ac7c082271ea14f9e11682271e6d4f9603980710c6e0eb47bf53e380e601c49f0c5c10c3d4f7e06980c3056a083e35e907b0de60d0c38c41f3838e201c406879d215e21f40f9820f060e193a9eed02327b7008c10c53d98e9e202c1ee83af001201e29ebc6670cd218629eac27b228d1ce639c820ca7a706a428f815ea7a30d541e983aea79f071c9e6c28904194f2e24a91e3a3c620b29d3c051274d42a602b90a8a79300940158031006e3ff427a53c788ba10e420f8379278b1ffc40a53c389020f1a788cf11045a3c3a9e0c44d277f0d7421653bd821e060c0b753bb8dfe1ca29dcc27f01ca43c23aed08f0431095e18c826904ae05b400280150eb9095e3c587890f6e1d6c12b800701414ede12282aea76b15b40b8432f833e0a2c197475d84f21d729d9c195022a054a9d8c067033a1da29d7c36b0dc54eb62bd8536a7570a0410953a9824614940b253a781ea02129d2c39b00be17aa9d1c6e3274311f4331836b085d2226443885090a722043e746cb8dce1ba437586e50d961b243998731274222244298c631a5e3bd42c385971a7a15c457f816b19314e866a98c6306661ca433a869b1aaa19745e9939f84a632624d9c9fd136604c452648bf917e238c09888cea73b01bc0af802d01b94e6e038821b005e0372835c2c102d641aa9ccc691271f1bec39352db898e499e38286e2a3af10448eb8414a4a7014c04350918abe4242928c5bb0bb13d0e36586cd271d3bd637f83330e553bc6267857f25ba14e2777c1a526193b2e2e085e49d4b1104412886c9d131c1429743a78b760e9c32d4e2387060e5401c4d8f80ba02ba4cecdb31eca0f5c7b349999eae3da432b8f7292f716ec2ed8951a5b621ba48bd26700f524464888ea512a2255a488c9110136025404c8ea5126625ec7c8897d133225b448b899b04a6107477a8e4c922f2444752897b13323e444be8933122e05ac9bc8e2293333e444be8933019e030404d8095003e026401789991336483c337899108ae11541c584b50d7a245c4a481fd02d607b477849999266094c7c8897d1266026c04a801f013200bc04b8457072e245c4a481fd132205ac0f68eee92f72444752898b24a22444752899d131625ec46b92530136025422a89751b1e24cc16080cd0136026401784a512ce152410c8ecb241e266c1298f43106a3a243f185bd063a26649cbc32321271bec8494f4381360254270836d08ad3a2612982c1107220d444387e30e823a2418e86e51e430c8c3944ecb9252259c4ba89330062007c0178991074607e41b98eca9d1319d41298f429b1f026c04b84b9097a160c4be499d92223a94499897b133a033c06084b326f2266c129896d0582494c066801f013200bc7448f210d820a8c13782190f721f8c18e832303ea363a790c253272e09cc77ac09f122d3a264888933125207944a4499da4a6235c488897b1d4a24cc4c5809b01323bd439a899d12523c84907899b0d7e1b1c12982a3272e3a24137823f04523d5a9cbc6750f7222047a1c65d0b7a1a444cc4f21925225b44ba89330062007c0178991074a07e41ba8ecb83ce3d0c76582d71e414dde0f385e0a6d315749b453758dea1c6277ac0cd005e0862752c8d720ed25ee48888d720ee2532488c7331296235c9bb87331d4a24447c8897b130a4de44c1497b92f605ac77a4ea591ae4ddc399802d003e02644888971130a4de44c18253028224f409883071d493bd604c809704a64dd477a5395913a4e4e41d84e09eb720ec44e4e899f1e3d6c115822504dd39de7448e77030238029c0c5db247b21ac3ea4f2f85720b2a78dc68510be) (q (ReplayFast.packedGroup 6 0xc1c16453af86d24ebaa2cce330c421b14a2c909caa2707ac58855118e061862a87c5412a1b152c694550b813e1112a84c47d01b9222e4458992a93b5274130550780b602aaa82c4850885540e16d91711e5d540601280aaa9ff20ec27354fd980a53ee3998bfea9f30c8c3ed82daa9ef10bca5bc471296d53d60f592eca9e711c421754f18dfe1caaa77c37520ad53b63808618a9d70d8c23c842ea9d3103402b84129a5b150469654cda99a0982a73c44908e213c426584c9086942fe85f8530a9cb1bf437154e388e212d2a70c6f50c45532e06380c92995309e88682cb0572309aa6fc64b0c662df2a6ec43508e21162a6dca710a9e28d2a6cc38b027213da690cd210e6a1cc468d4d219a321ccc69054d782020212a6ac4a701b9534e1b58434a9a31bec31154cf86d60d742f254cd83ba073c2f354cb84c200dc21a54c98a96153466b54c78a96153466c54c58dba1b5c29754c3871a3b2a0bec1a902f953064559089106e0b2ca5fc6d309c552f608284b4a9771704a5cc6f50c313f9626986e2912b3f9444a54b788fa1b0aa4ec28d293952d64ca9083a1064422a59c38d0bd552c6253838f08b152be1838f2ea95b223444254ab83420372a54c6331a91437e03390dea94f04c44d854a58fda0c82a51c5490a9633aaa50c30706162702a03d40709cd527e37b8562a93b0a64360549b87fe1882a4cc6f30e55525e08c8140a92b15242a5853d1989291e2a28a46a9271ccc50254918a92152c5fb548f8c4a25429e5c0ed2795095e13e8256a69701d49a553298a3a4ca290cc0e3243144560c991148f63065c3d8515781da455aa36c04d28d951460769450a62711f4989541b81de506a9ecc0ed27b14f1e07e8088a14f08c485353b784fa4eda788c357278d3c267848f10a77302349dc548d81e647729a4c0692691522e07481bca68f11849a352a181da4a8245ac19d116944fe141913ea50b11b4942511b850e446a938c48124e141161179044a25709ec895514f88c6453aa2dc48528b540b604a902ca827043ca0953ed808e4fb29f3c23127cd505e0349416a7ff0a3c9ee4ee787c63b9a7e8d3ff1fa14ed60cc93b4a4e70674939535388da4d4a99ac6272669480e0739202a6870a449a1528183364a02926c0e7249944960789124a23f03bc88f548988d24412874c46521d140f60cf903c916f0a1445b48ad807a22b2a20c45d2881521e0d6942ea82b0114a0a54858346057a9e9c11f27a54c6e14e931aa4ff047c93f48a780ce229a3f9c0e10fe5520e14b9052a50f06b4943505f8cca417a800c29520015206218842f09920d7427b461d8c02187432f547f8c0203522d6c5ad03793cee047809113293706241829901b9369e6e08da7045a3cea6e0c223044e3702a3ec47f0a2e4ab2a3dc1ed04e551e638c87170c36186414d82e108fe145c95685e912a7073410c488b92a6222a85fce89217d51de2ac84f0a8eb19d4a39c333277539d63158e74a8e30a3c10f546f849a4bb43d5c8670f5551b626f8136901320240018013252151ae0e6821ca8d3218c00983aea8cf03ac06a512180aa4482a32c3550765518e07d80aca357099c8d5473988fa0a6433386a881ab035439c5461838e089410553ab83964eaaa2fc6fd099e165c2974eeb8b2e4b9a71bc375266138967128e371dd5515631d9454a8bb18ec31786451ab9516e1ee8fcea8b31c0c2e08618a08f411c31686471699411e5a9863119cd3f967f29046912b3f946f588951bd94fe65f88cb502622b727f2d3f91fc9515ea2a8ce10c8e2d2aa2ac6490c8a2e02a29c6250c7618e4673533399c24ccc66e4abb807a2aea816c06d01ea40b2a28c3f30b62126aa27c0bd0176082ca26c77d02a1512e20593a6a51f03d4947501f80a6407a0fcc1cf03f151262648580a88f06b40a154458dc646742e68038a8870d6c900544186ae10e420f53138cce4d3a82dc1d520b52aee070931300ed2a9e02783e70bae0dea54dd44115762a6c0f58aa6957707940f38abaa8832a0c54981ed150950fe310861905ea1c040b2543d839a0882a1dc28f0435404e13e80f30d72404aa1cc05d015150de0448087019250d601283c4a79b18049e6541b830a506aa19c4bd09c14fce0e393f2a86315ac2d1542f8af64252a16c18f01de436aa15d1170f6e4d6aa14c3d71fb938960c2817f1c49509e32a8260a84b11242575423833a5086285814ca83f1124803941da5b20e7aa0dc26d01413f3e7e783e907de3f9aa0cc4db0269241648288f4a82b0614a0a54178122072c39d541581c6028aa09c045030604d2a08c7710f0d233e02280e3119d503e2f2940d8dba13da773c3db1dcd502e16c88a0a7db09b40524fcfa7da3f3a461c235118550262c788610f011d0e3a18498a80f20f43ec82cea80b1e044308592a80703ac116827b10c6436c3a4800500ed50061ef83eb1ba13ef61ee8fbca5470fcc7d94fd1a5463f441fb8fd2a5470fb495153ff87ae0f8c1f08fdea7fb072c8a353fba47a17829fcc3e107c60f747f850d5850243529fbcde107a6376a9fac017076d4d469a88ddea7e7088c9ea53f1831e07029f7c69b0e514fb61fa8fd2a6a3375c1ea8deca5470fbc7f44fe59fca0fcc1fa8fe89fcb3f941fb8fe6a41b1c4c3a088a89e4f202c877903721e2003c0a64ee787aa3752719c5c10bcd) (ReplayFast.packedGroup 6 0x39412b56738dbe1b5c17d56718f0a1d2ab37c6130dc559b625e84e49a371c0c30f4c4b9a36312ab35c1a1212959a62e385e689a31c1426856679ea637b41138f8284df094c137566584a658dc429c8530cb9598e3ec88b10e2559461cb84589f170e2426584f69e671a243364e5581365942727ce3f1f1639541358f3c9c7f38fc133826d1c9d38fe71f82691e65499eb1084cf24cd3ea6b038fa8acc30a34149866cacbf0a3412f565d84a60c72b2dc057010d568606295a0acb306a40af562d8b86179cb29962ca407012490155a38dbe0744ad15657818e036c25786c2acab06ac84a54b584a652d2957c033255d594e03185e4aca30d7401c564f86ba52dc216564d96ba081c68a564b829a59260078862ac8f04340a65645852e0982b21cc1d172d58ee1b4842ca4670bf417c81af02bd346e68d854f2c753e766e68f9d045a3db289fc29b043544b60879233225a44fab20c47f078d3c5e78b8ded1f4a3b6c4508f82ac7f0c644e142ff85fe0bdaa9fd58d0b053436686953f1a2558f6a5b8430ac7730bc61a854b187555de38196210dc54f9e01f80789b7f36fc6d293e71e3d55d6abb9574ac730794125563783ca4422b1ac2fd2c67048c3714c1d97ca094c60e563187b60fd46e4562f8a2214640e94fe58e0a3f92b16c5c30ce2449c2f35621858658b28e2c05d2389582eb058d069b7f58846df562d858a00e2b15c475095d5896b1286c6ac530a7410d5627945a152c5195625895e11dc36056239f363f3418c8f04a80701a4a0156218472088c6d9561f9b9e3e7c1168f70ac3b1c1426982c50dc53a26744870518cb1b8417c4c4b98ca312a6dfcf5d27ce36fab0dc2c70dc520260358808ac33018409f5337a66e092412282331b61585e08d811d0dc5585616282f8ac27583c7ae82351b7d584615d82b918491ec60e587b0ac1f08bc1238db2ac1b0a3415a560b93c215344ef54c9a9922942b04c9e10a82278ab03c7010c3558169fd82c8ac0707b4ae387bd04dd580618289d88a5f14d4923852e957709b455d55ff8db213c2afec6b30e8557ee0f681eb163157e61ad83c8abef16ec32d55f58c52358aaf9c63f0c8218e45a855f186ea57c2586c1eb161956feadf8274abe30dcc656537786e2190c9bb55ef86ea0dcc6514bb9897a2ee2686c4bd09823432aa4d54913f957b62a28a5aabd71b4cab04889a6620b222b9c65b111215caaf4c6b921ed467e1c5919eabcf161c39655e5870a13daac4c5872b11571e43487d3059e0b2409586d12b8e13daa7fc3bd081938de1ba94ff1c6d578e8898494abc31a449cc86c124621afaa4ad06f292950ae13c942aabbf03cc359827f21ed5776313864116e9370e15c83071b85576e2a08a58ab27564c3e755d98de20ae444e55d786ea0dcc65555d5909621b429d883b28654cc691e9330aba70dd41b98ca4aba311d42d147478e8e2192ae7c56310953d6e7ad84e4ab9b02fc42d858eab975264adb85a2961f07ac58755c985721bc444655c786da177aae2c5bb0cb9570e8d882ceab8309cc71695bf8f8221baadec1e7137d56ee0f6897aab73081c30155b7a0f6120ca4c55b588f6168aa6ac49f29a956ce444865aa3a301cc8e855b1806e1362ad7c62925d9110620e8440ab5b07b4a9555ab8d8e463c20755a9a4d60f32ad3c3752725569614e875cab47179403181f4ab43036425754798b8251e2acfc6750b0e548aacec0db05325662acdc4830b45566694185a30e59565e23d843089a313443715595a166201aac9d06f0ae1527e38c949f203954e615c81e52a7156462c3865b0cea548aac7ce230bc9563623d842eab1730343998c0eab1319d439355878d2e128c35f556b839e55aaac2c5c10bd153b61de94ecab0712f420e854906de121c2708441104620e2a4ac4bd0ae152460118037073d46862a5854d1465311e37586e7188d319663285491875305e15c86eb05b530168d08bf7182e152460251a1a34252442a78be8a3432fbc2a68bfe9a3731142a68c349a0f29e451e854914a914fe29f94952aee295229fcd07234214fa683cd071a36151c65951a18a82153465f4fa9878a1882698ced31eda37347ce8fa9050e0b6407591a08a7f336c29f8d30ab0315145f5557f88f611f4a91557d8e623052abdc9fb0a8a27daabcc483205155de2a2854f145d55d6519854714b155ce06485a2a623024c988557181b6032415a556f94be107451f556d86461caaa6ed4dd08ad55ae1468260aad31ba43758c4eaacf0e5cab2c35d085d558e36c84e90e2d55860f282c8aabf0854aaec61f0c36556e24083c4aab3074c0fa5557a1f2103aaaac35d0865554e3dd88aaaaa311c4aa7d4cf085d544e0f69512aa9b0a3c360554b806a009409c5549860e0c2c5994b0f83da2c3aaa3c7d310d20b342ef836d025613daa22c70328895516264954380c6017c27b4bb989822ee2aa0c1e516bd4e4e928939310d954fe25d8d26aa7b217c406553b8432188aa9cc305059154de70395358a16383a9ffc0ff27fd4e369c684e6aa6721f440654ffa9fe21b2a98c023221d54be29d884aaa5b0ae43778740a58717b42f38399258554ae15c82c8aa5315342a58adaaa4f1c342ed5525894a1afaa91c6f30e4d548633a86beaa3f07945b9551d860641daa8dc7d3059254661818718aa2f016c05755158572)))) (q (q (ReplayFast.packedGroup 6 0x226483b8a789e4319d4790577da11e5df2bbfc69b0c315df614d82e904315de6199909291eb23e447a968e8d771aec44c8a79109641dc18185c10bca0e5c29d8a4b1c66077c1b689fb294e501a35dc8f511f25a3c53b86bb2ef151e634d94728d771aec4259077235a46fc5258a5909760c0c29d8f7b13f6283c4e782b913ca55843eb883b294e138a44cc8f511f25a3c3988a768d7723d447c968f14ee5de4bbe8a4111ea23e4b478a77146612244e7864920ee51e433a86bb113242241818f7b13f6273c50782b92ac22792bbec8f511f25a3c53b89cf05522792bbdc0fd038551e683d94792a455de63988a78aeef0e5c2785679acf200e2b43c4832d0d5dd634d9522aee71bf42d0872aaee3120c23d9296aedf1bec34d861aaedb133cb1d576b840e0b0416d420faed6083c6d6576baed608b41138f3eaed73cac11c8f60aed303ac12386b92e2d06fe2d581be9e9301940758279017d3c1eb94823923813b367838f2b1d9a36b4a058f48aebf548c918907aa78b0d5c21093c506f51d1e25e85bb06ea176420e87469e67018427848ed898223b2771c5c91e65386ebaf8e1b03063b8a864c26d01ca4322bb3c119023a1602a3bc4c728ed5d963449296aec70b4cbae576181320a64b45575f830a386a70bc18502fe385abaec2870421319636c8c64a8ff11b4a3f575b8a065a6abacc53b0e2240745ab53e380860d5c21e93e32eaf038403d5755832203c43b557538d52120c3954f3785320982772c473079508ae7728f3704563e7c1118f709e6f3cdc11d82291eb93cde79b822f1e3d3b967728245047e08cc78e4ee58456089411b8f609b7f4cdc6df422b9e7e3cac1158f469c635a143954331ae360cc49dd4e1d9c3a060c0bf8e309c3b38740c28ee49cf739ec7034e739ce637ea749d2011d0b00940424e819c1a3a040c08e929cf73a340c08e7a9ce739cc0c08e849c5f38146fd8e0708da071c1aa83d321d9386e717817f1c35358e5ce8d629ddb06140c18eec9ac7358c5c08b890c4a2e125edc1e503ce30625ced7532eaa2dfc3168b7c97172e2c5ed81e517392e2e0f581e717155d56313863917055d4e31a86410c8e356aba8c0552ab1358e6b18d610c6235726b1c62b0c7a358aba7c6431ac15d361168e48ae530104b94574b848e01faba4c04100f15d1e1169696ae8b4abc09c5743843e086c173908eae8300f4050573f822a0532b9ec5c32cc24552b9dd35d04bd5ce623d857b277d5cde0d59276a117151c374864b06161c4c8459560ae6b11ec9df57338ad64252b98c26904f20aaab97c36107415cb69ae905cae570b640a85729847201dab93c3f928855c961ac846507615c8e01e8078ae43048c0b2556588e25592b8fc09f13d50c7e160831eae3b06b40ba571b8362058ab7bc06300720e24b7b50a584fe4294a46525f9c0637cc6fa8dfb24be37f2b8cc18f2306052ab8bc279055d5c56401875ea4eb040493a51ff81e247fab89cac91522081c57d571183aa0a5410c5659823e596268ecd491a3a152c6ae570f88f20d8c1e6487f8bf24f3c3d4887f0c9907ce2fd81f307615c3695b83b12e17004c00c9146ae1309046be522987b248a2b83c35d2b195c16a9e8680ae0711bc343401b85ba5bc4033801aae030a7410f56ff835e058ab7ec1311e5d36a60758da900f55bee14e943ca32b018c8ca81fcadf3117424b56f780c607f2b7ac21503e95bce36e85810b060dacac656f185b60b740cd814caddf11ec21656ed8b92186ab75c66d049e4812b74c0631ca941c68388570adcf15b477956e58c0217e47db546784f6519a870c1a1012e041487056e381e646228adc06522b55b86847821cace300fc087817f01d205bcb388078954f10e455356df833a1404b2356dd88d64f42b6dc45f0a064f4209bc779216604da84bc10100da06cc84b56d981320a5406e56d788ca0d641d756d587f2481ab69c10f031a05ba925c3ed087a492a0eec26304be077433556d18b4e064ca4556cf823e521a3b7c03f0edd5b360ca814ca3e306748f856cb86aa0f4cb64c4df06f15b1e20581012c555ad62e1866c8c131824b5a82dcad8b1a2c36056c38d1619b2b60c2070c0d5afeb5d910cad7b3cbcb5dd38b25d54e0e1919382ad7303ac03d488983d62222a47c1eb291d5ade3a78078ad6b141c3a0450fa06e0532262c10d098a143ab59c2090c055ac6333842ea24703a489156af899e165c29c56ad9ece142c7b756ab85761d02974d2e90c094c06980807aad53142c94856a78e06346c36f8300ad4b0e4476556a385325a869ae8260ad3f1854b14541b808a506a9ecc45f27b1523613f948ca2570b5c895502d836640b29f6c0e527d95a7608b9484a26b0a2c89a41f3847e07ca86bc06721ad3c9e0338f26a8f31bd4a3c53b784fa1da43e593b6a1db180487693ccad37063cb23569987d2010c03c56978f4a1d3c03b800704194a469ec83dd206e228c00b80052521238e04788e2ad2b0154842569380a60212b48c6fb0d4e1ca2b47d5e121255a36098910cad17041488349818d2e2602b44c4270afd5a1e149933ead0b0cdc19a80dcad0711dc39346238cda40043115681acc20ad2b3fc0950136115a9a8cfd126a159f60ac85352c8214cab3dc4670ada23a2b3cd6211fc91a5634a86c4acef1b6436d8128aceb17141c485e484af) (q (ReplayFast.packedGroup 6 0x37ec8678e03032203cc13f845f00d62034877885f21e24a1404886552fcb416c6fe57e38bee09fc359845f2f1b1f0c4088684ae9b20343a892f9001201eab7cc1af02c6146c70683df1c21589e8048e04ac3f1c94709536ba4fe37d40c681971bee0d1470153379c224c5e114918f1bf14c3e1458463078a0f1c27d85290a3e17bc7078e0d033e4b26342934710b622428f1c13b0d5a1abc7058dff0522229288bc60106aa11b41db41ef8392099c0f7911722174b248855131a76644c498b51a181ba260492e907388ea1b0a683cd071d5b589c8d0854f149539de4d589b10a9626ea70dce1b1ced3a9e74c8ea704ce3ab27e7c51d0a261b8a7acc5210a4e423a784c0231dd303148114ebb8a5a1b8a74fc15b0e0a14ca4f0c9e1134204c44ed4e819d023aec21e8e0a9d0310fc21c8e089cff0c6412e4e7d81da478c6cd4e7b86aa4be2721c4812d3e185401b83cc9c6f063c71ac50302a1389622f85b107b2126a710c025078d38660488fce9b871ccc5b94db180c60e926d2c0e126d5367e21c8d9b0cae367641588130841366e21c96f89b330a2411a87609b2303b41f9849b22a201e26c0d113092d35fe21b91f89afb11bc8694d75889653aa6b9c285261d35be34496ec930b436c793897f802e0eba4bbc9711e8e3dc41138dce92e325c411a82291b4925c678f82411b6525be4b78f2b0492367a4b7c23d047e36e24b4c96912de35cc1178d6e92df08d41238e4292d3395cba68d74928b4cdcb09961e92873c246cc8d9c927f568c0fb493ba4ea083a49bc229046a36ba489cd7f122636041168ea2926b04940ba49139d3e08bc6be420f841e244c73d8d9a92570404b49492389be0f4c51649218bae32d2489c20f047609041148db0921f598434786c0921b05ac8394903860a2712480c3dd07a2376a47ec0ff011523c607f808891cf008c01b83a2803b4de400e978c91c30aec2de816b26fd235e3758dc2919b23342a0854b12ed23364b7854512e1124e25d854109c504fe48689191c32238209dc9851eb204fc46b8099092604ec4878d91125624d4129894523aa3b8c49f86271285124e4738493027e3d6446b802d003e026409c893f119a189c771894291cf124c09f8f59005a007c8ea8139119b24ec4878937128a107446644938926026c04a84548927235c2528733092523067128e808927235c4b0864b123d04fe4c28f5911ae026c016801f027e3e444608139119a124cad9919f11fa18fc46f48e192464754490449391ae026447888e1083a240c8ea8492919b026c04a80971c6a39f477481851c4123069b888d6827f235c460813f12261904486413f91ae1c2c09f449391fa3b8c3138900827f261404d80992472025c7ac8095003e00b409f88e71d0239f4460898511ae1c1c46685690aca13ec249873312fe260c4b88e37083a4dbc0f68bc88927025c04a8e811cfa1aac04d8969094a114c73f83fb08ba35acb6b90ef105a1ccc2494e7f812a025c7488e7f0302382a466c8d70e0e23ea460cf59003e00b409f91d51182240c4668e1911b539f604d8095012e38d473e55b3872e59fa4c2c98511ad04ee7c8813a91af235c48551b1883a56cc2b74fcf8506435a74fc235048e3a7a76ec6db0dbe1862223c09f088d3b1e2de84c12a593a0e1f18fce9ce33b1c7384e299c523b740c18e829e3b033c0658f910ab6168a73dc235048e090478e4e2bac6e09be8d8826e9b47060c7154d71a70e38ca6b5cd6b1cf535b66b88da31ada099c6b94da384d209ac6d157e19bf2175c7024d9b9b36367a6dec1810379368687783b091af235c83b4d719ae236841368dbcaeff1bec2e4977e91af3dec46b57df899e1612beec4a5071a11642f690f3239d5f6e01b8035058d196e260841d2b92221432d540d872e503496544d5806a1354b8ec5832e3a15fa8eac0990136483a15fc59723a904b615f812d05955f66399873118c55f5e2d5819303815f5639a8a78afa729e42468a44941727b4505813113495f462409196af9f1ccc4fd57cd8e662f62be5c733139d5f26086819d02995f1e0e6969eaf8b15ec81457c3964630440f38b94aa3f544ca8f8bcc8fbb1b4416447d18fa21f72be0c80510855efeb8283b4af7b29342a58a7094e71aec53957bb8e6a2a02bdcd1852dad12c622580fb08e212c2bdbc5b9216342c42ec57b58e62280abd9c27b04195ec63ab9414af5f32cc0988adaaf5b1d2403b57ab99761cc465e57a9908e15443998552af4f14a4b8751df81ce5b5c21d91deaf4b066cb2357a381da5a62bd0c13115c55e7e2cf925caf3b1cd466d579b940a07b453d57998a9629cabcbc54b14ed5e5625586c6ad970134b6550a581e64292bc9c703060115ce20e8572af230aecbc7c253064156e637795b8af1b1a2cbc5c6bf2ebe1b02bc4d70128e21b02b75d57f2a9d180e15c86ef040e0c14ab0860310e21f3a47ac5c90d3619b244cc1b30b451aee44c869b14ea5e2450788f514ee1aec53889cf0c7a5e1c4fd48998df61ca41919789141e23d453b86bb14e2273c31e8899060627ec50f81eb2f0e442453a87cf0b921f8cb7557898d7629c44e7978903d627eabc4c9fb2f1251e453a578991ea29dc35d8a71139e18f444c83031c5a21bc3ec9109143d5e1e0f58305057225eabc2c51720615e0e14d875caf030da42bb84349133) (ReplayFast.packedGroup 6 0x37fa8bec27b050237fc8be8dfcb08349ac802583f86c64012c1ec23d044e38041728dfab077092470852ffa33a4bfac1cc0712e5201dc6fc803b039a010c01c919d1c0960de1d892f90bde17ec7098dfb010258a2c1ac0f307a220b46cd86b91c2160ce0c5818f031a37cc6fa851b023e057ac18d12f1c1960be1778dfab05b06c40af580787a2381402b9806b05717ec708582784820104952581b82ca37cabfcc4631c2554d60e68df928c20202589cdfd1bf237fc1338b12a8c3008c01b81d903ae518407e810101fe54d46ff4b1384762c4aa9ac1d51bfa099c7068e0b1bee16c4708823b162151862018fcf078a032404253f5a45e54d211bc23727e9513e23597f91c1d4fd69fa8dfb3036518405980b9017a09e413f81511bfa384c81b874f2e52359ca278e0b07b25b5cc0c8e08b03701c4405880f206e1d4c9d98e37029e05446fa8df7000a02c40cd819d012e01dc7018e0f1ace0a6c07e9097245e3844c138e0aa8c34fd46fd94611ace03ac1f097290e921ddc0a78151002e02ec1d75461a8c2117c1ec80f3075e004c86f98231bed5186705944f017611b423581511c26383c3bf829d2ff21fd41968e02a89f4f44b1353f584f60b5c9fa81c728c2384ca2787a50f52431c81b880f0e924ecc71b814f02a237d46fb8017000a02c40cd819d012e0ebc03b8e031c1e607c6b3829f212e382aa99c08104354fd613f846d3016180416b82110f4a1ea481b880f27ea053a960c0210105013e1aa981f08be04ecc1381f30bae37fc07986b92a6617ec6fd829d009e0ebcc0d847d1c12366c9608aa6b03703f4036919701ba37cc0d39534809f175c0278355100e1ff45538e09101e1d4c406887d303e60a46b3982703e611f46ff86b930361932c14c0ed00f5606e2fb8e130bf637ec14e8071101e1d4c877813b08be01ac07992993036359c07e80dd03160694878827d1c0554cea9983b083e7609cc118e0d204238141aa80fd303e117c8c78df92fc2013c1a78e01047e07cc6fd9023004658a4ac289d0b04f608c70690211c0a0d5470990130d5a37fc8c78df9302e08fcc12c34f1c01608e07e83a9090a14ecc11840d0111608e02b9024b04303cc35c849ab03f0f741ec83d11ace607670690211c09606e0498e09012237f480985fb1c2637ecc0cc66720b5605e2fb8e052fc20f5497c9533aa661932a98d531010960564a98df8b0230f3c1ed9810b02756a47035811a062381ac07c35906ae381c702980d87fa022a9fec09127f945860809161079e1d9a8b0d16101de46446fb51619c221abc144980b30124582c05c22f1c216026300846d21de440c1d880192799601e1e78086b00b03cc144822d07ba51fac01ce052acb1124ab2580181de064cbf857ff80da0404bfed22f2ff704ec70857f988ca117c7048e0b0136425abfbc4491c095916b228dfd21aa1ea43fb86810caa195c70497f58af64122b22c47f036601b498680fd1bee063c9448df2a39b02c42fc822f21aa1ea43fb91450caa195c70491cd209147de0e281cb2c8a37f28a2c6af045e04ec13d921308c611bc7058e0f228a001c0e58dfd052e425c8fb8d66a28b1abc2fc822f04f6451410657f18d5e17e4117827b2fde02440088dfd041a0a5c3d482630fee195434057ef84f6451c9f981cb1bf2520c6fe4d998bf21a9c6cc51cd845e062c05d96f3090a41149958df7031a064cbf8504588f201cc35785f9045e09ec9868dfd0396435482287a9218e099c3fb87491bf21a0432a94eb0892381494c91cd1acd5bce05d8e0b2026381cbf797f32de6380abf9c19f032e5fc6707857b1be95fbe1b184790d5e14dc21a84370caa125c90997ed90be20c2b79ce0b2026381c1b180730bf202ec0c5813b04f65fb46fa8195033237cc70785290aee5c3c0af816300420b44abb82110b921ea4b798833086e5b8abf6c57b1c1e06746f997eb823e4d1292fc7f70d09245e6fb8109032248bc70146a78006004448b438f8bde069c23f80730c2a37ec708827b045e04ec353929d01ba382c07e8d6707ea5fac704838f24bd5fae049845d0ec10e3e7088e0b01fa359c1fa86151bf608bc2f781a70e4a380cbf58df3071e0b64702975d21724a62bf5c3b9077a04ec117860b0bde01cc9d482d12eba431c3a4807b0076057c0919576a4bf11fc0d380731c2204ec35380dd01fa359c30a8dfb045e09ec81885291be645b48958c879c060d14700469f833637cc2949658871f0d6c30a8dfb1c2201cc09d96871bfe08bc6f9838f2b1a4eb432a86670682497a1c7c6151bf601cc708813b2d0e37fc13d84370892382c07986b90682380c0cd809b00e65a1c6ff8e110c2a37ec117835d034e11ec7018c871bea15ec9d68435071e1a7c8b680dd01fa359a643ce03013601ccb438dff1c2218546fd822f06ba069cbf5838f2b1a1a243338dfd0632321abf5d16d1ace015c07e83fd01090e3e903860b00e60d7404d838f07160ef49d49577024615dc26c53a982ca4ea4090926ea2db45b46f957e9ae2237f2bf3d0131c215f8e9b38dfca91b08e46fc501384fe1acc079845f00d60f6cbf1948d048e0914117823b1ace38046fd8df92322433c6fb8e0303225f9c97c835300260d643b5901322ba38243fb85ab086e4a1470786552b195f9ebf1948d047637e41238d67048a38048c88df7045e))) (q (ReplayFast.packedGroup 6 0x5f4635c8d9a90ff0b648bf87a9101e140ca3242d3a042383402b80fd010a40241fe8e0b3046381a041cdfb1c2203f40418e1305a637fc8c78089204637e41e7805704525f84027887f1c1a1ab471791f38802382a169c2d31c0e3844357822f01fa02248c883cf07fa07ce6fc97e110fd020e6fd8e1101fa07cc6ff82d31c0e020c044919107fa3a26bf085ed16250b4e708822f009e3834c118e0b201238141aa83df0bf609ec07e9023232200ec6fc97e1038e47ca027ce1101fa49d404491911c16100c6fc804f1c0d07ce70880fd05a649d40448e0b080607cc70342d3852637ec708813b01fa0b4c1a7834705ee5f4474442d39c1a38441a7901d068e380470182d304661c4459c4e8980da0bdc0d19025003e0084b438e8902bd194e3299024809f013cc11981ca7b71abcc0b46539c220a6c011821905de37cc168821b0bde01b407e81a5003e037422d80571c0a01546fc93db1c02194cbf0823f2b0a381c027835507aa382c1d88b4b253a202c2058e0f206e38340ce8e34a7b70a6c17093db2049194e03680fd034a04ec14d80dd08e6382c2408e130d5a11e4704847f1c1e116c1a38dff0d8a091407986531c1a40842018e0508a64cbc1f38caa8ca71c441f885a5093620b443d865324f217bc9ac97e107fa3362939c3cf07de0f1c1ad8e048107120407e806d01323bbc14c8e0301ba465c14381a7034237cc7078df505b24c14041877f215e61f40e3820b04523842041d3b324e613ec706840301060094aad51d3827617ec2fc8e0723a6384ac3ed1911bf161ee2f782951bfa0a3c6ff829d1c26019c13b935b10be1a14c3cc6af1c2161de14a8dfd01220a3c6ff829d1c26019c13b80f308c61acc78d43c19c261acc23180f30bde09dc06d84fb077a0f046f9806703364c3c6fd82951bfa4d6c42f8684a61f066c03382d9117e43c487d9103002a084a45fc00f002222fa1e0c3c1261d61d613b828f052237ec70181cb05b260ce109877d2765514670980db018e118c236846f08d2382c7038e0f1c120ef4a288ee3096951462cb9048a753063c0c892a19be61e761778e0283e3024430a8e0700d6384406f80c9018a031c06081f11ace040407e984b1c1637dc6ff845f0d7209e4133823b21ee0ab40c987cd1c1e20ccc198e251c1907c60e481df0c2a381c70885ef01be032402083e3048201ec95287490e961d4470487af25421e743e58dff04f2099c97d81f1055a1954bf086b906ba382c224842ea543041c70592a108be118c70386151c254a860818df7020e382c06f80c5008217bc04893a91c0e4a8427d945105060a147018e130c1a184cb198df330e3142cc1ec7251c1d58ce17781652c3f0484b19545180ca434c4318df3031a06446fa8e0305de4bd29d4c1031bee041c70580df0192010403280910c2a384c708828507ea434c43198291be6064cc2e85ef03be1d243a88753218e21f441993a91bf618547098e1104820fd4356864d28a25f849568e0ca75307241408227041942e607f8d670082041c70580df018a02f422e845f08c2118c7048e071c1e384c1b185292ab65c3c1e793a90c2a0b44c1e8dfb041642e403d41d781fe359c0818df7020e382c06f80c730e237ec0eb98730435075e06f80ff1ace040c6fb98711bf6031cb0f8e0703ae086ab0fc1031bee03fc6b3818f012201940838e0b01be0f74948850b2e92383c3a490ff10c6610c142961f1c05075e06f80ff1ace041c70581031bee61c46fd81d703b200dc06483c7079a3f3c1e78e0d2e9216c43a7879927e161ce22e845f08c238247038e0f1eb25c3ac38c18f0502089c8538d7930df3804c36c3431c0561ae0ae8df2b0d309e41338f06b03713ec285981aa35f06740cc81931be637d48d78df6b0cf0a6c019812530ce1b8c7f287010441619e019829b0c1a086ac32c8050eee619416882ef02a237cac32cfff1ff6381c2f783b530c70f8c70858619c1a380438d871113b1617e1518485036e532c084585d8a52383a8a9c46122a5616e1e780df1c1604046b39859ae963842c2bc4631c15615694382970e465cea83cc07320f1614e853984f86863802a65c0ff1bfe5094708822f048a08ec6fd8e01219e37e2a12c0fd1bee040470584031c1a16c44e75079a50e11fc0d9930d284a3824818857b2996149c84a866920f1509623f81b3261a037c14b8067012611743b5881b284a3834a3e85171c0a4cbc1e28357084200dca13542581be019c22e8093017e1e64287c5b1038107be27d82890202143ca128e0708e607bcc2798518bf238420f7c06d0f421e94875879d206e05440a682d705b2001408a93051c06025c3b381ab261a37e406e8dfd052207bc6ff584fa79e1d9c6fc542589f6143c08082890c02613c9aa91171c1238142389424b09f202c4069037215e0534876c0150419143e1e78401080e381c702835508da445c876880b002a143ab95c06d09f637cc0c797fb20123814c278401081638447038531045e445c6ff880b24625caac27c101309e0212b95d0372e56380ac27c0551bf2088cc26c8f11bfd592e416882921ba592ac25c06d01fe0372c24c19104fa218a8c2c3e304920ec48c2807eb08f06440488283017e44cc193984582ea37d2c21c091050643c21c7c0b50176117c22e846108c6381c7048e0f1c26026cb879687071e) (q (ReplayFast.packedGroup 6 0x4d94701818b01ae0344065806521ce09041248df91c0207344a98e8926be0b4417382df1c0e183c371812725fe381489c93632c921d22873ce0f08de439c168909d1bf2434e86992c9ae2202446fe50e79c0603a40c590e7226b1fd489a51a381d2091c8d1832c9d1303a40c580c501ae0f8c285846b10124a44145827d1c16384c6ff86bd056906d69b2818b1ace023c0da8e070bee11b41f1873f26d209040e68df8836b06dc0a28167036a023c9b280d90cea359c964803703b207340ea8f591bf20f34120861721a6423c2348e891c114b2608a936501ae359c9b4846308d2382c70493db25914fd635782aea7b70d8c0c580d901ae034409d8d6712a60b449b18e0500c640341fc8e552c42183c7f283c4a6d30454047818b01ae1d929b2c0d71ace02cc142828b04fe37f47018dff03aa06bc0d58df31bea4ce4964cdf9008209048c5921385a208628e9c065051217e48e6d1472327218c00397aca08b01cc09d80dd261a09dc14d82911bfa37ec6ff80910396474c10680eb27aa1ea48e687f707ea484c7058657208a38228c2c28908b61a126bec1a5036637dc6be8e0e9d1319b4bc04e35a046359a5b4c1d51bfa07346fc802f00522da430a81f127ea381a5b4c4fb006e2ca4c388e06965f07546fe81cd1bf213ec01b802f00520a147098995245e383c2858e070c2a2ca624083cc932b0a1470982791bfe07c40eb481d903a17bcb80485d835e059240ec0b3103a37fc84e98271bf1207613c97e88f4704ec3c68e030f4637f405e80b304ee041c8b988a508ee11c47038e131c1217dc1ac867f1ace5c443f0c2e1230a380233fc1d52e2219fc11f478d84fa0a2c3c647a384f20a143c6cdff1c26041c23b91728e2311ec70744338336610a11fc0ff051e086c81187031be6013c6fb93a91c22009401d805500ae5f84ac2823f05c2380c3888e051c22382c1f3804f1bee03c403380ff01121e342018e0708be0d54c1b8807101643bc3fe885b30860dec6fe84371d024f5cac684331c1e15ac2d5850b0b1d1e367058df71c1a16c4538471180ae38142f7804f1bee03fc70882d124ea38341f580890802381c2818e372072519211fc05700aa5f846fc823f1c0119fe8048107051e38441728e010102086c33f80551bf25f84ac2823f847e274233fc1072045194e08191968b53117c02083f530521d4c419875110fa1d24408880501da16a470986ad0bee4be424b864d22c60d54222881d110219fc3428285132516a622f804107ea60a43a9883301da120c70786b50b510ee607697d6865f11741ab842086530a7424086a8861b38141f2846301e216c4186879b10660b4c24d430d8b6203c49f842d38d5a384211bc2371c160b4c16ac23f1c210b4e035804f1bee063c22f80f105a637ec16a83a9065e202c1dc877f21ba1fd43f0879730860c340dd8dfd03aa0a54194808f017e0a2c70996290c2609842f793d71c2238241ed835907610ca60c4878d0fc6265419443b9809e37dc0c7806b02a2052c285800f260a383c05f8097035a09f41458dff1c2603fc8c9432f809e37dc078818f0f3216d40e042d385aa071c112828704161e94881903721e2003c0a5423785aa013c6fb818f081608dc6fd81c7044a0a1c3d1820a846f589c0808323028a0c0c11b967306da077c70885e9047e0f549b242378606013ca988350809f0cbc1698e070106384409d806d009e3834c118e0b201238141aa823723224094bf08023004246646f985030772194c10d9629051e384c9ed8dfe8ca7085cac2929d0a622da21dcd025004638441698e07065e013c70698231c1640248c897e101065c449ff821d2b0a2c4a11bce1105a6381c197804f1c1a0f7c04186531c06380438882370ef637cc28182d516522ce49b48b2e846f3844197804f1c1a380438882d31c0e608c70590091c0a020c3298e03027601b416891911bf25f8411b8df3204a0bd4011871b17025614b148b850bee384a11bc19b0a0638d411b87811bfe203c14796dd253a383a197ce11065e380411f987c865f0ee470842d39c220b4c19783b9a32237e411d834f1bfd0cbe169832f0106194c708813b01fa01b4700823f048a37e46ff805526be42743b3861705f60ee4b10432f810638443bd919105ca37e411f8e0085a7020c708813b01fa0cbc0d182d31c0a21746ff828f22e6013c452834f08f2383470084531d025d6242ec2a3065e020c3bd82e51c020cbc0418e1101fa013c3bd90250112383417a802308021c4438d969f1c161b1470986ad17110cbe708808300da03f41978e0f034e04ec23f80dd053a384c8b98dff0d5e5b646fe9191011237e420082670d8a2c5a197cdf325923a242f780830ca6380c2c3819b01fa013c7068501302e0cbc42e93471c1635ce2008e8520150cbe04193671bfa4b24709846f1c22217c197847308f2382c70486ad1ae50cbe42f87f501064d9c6fe80912592384c23786531c060a2c0cd80671c2204ec07e953522e608746ff82d10d5e0cbc3418d7304a63824aef83632016382a964c0832a6a5a7a744ce1308de020c3298e030516161c6f9819b1c22013c7068501302e3a242398e0b0d5a4b22744c46f0106194c701828b1c2204ec07e806d22e65b646ff86af0d0a224442d93471c16100480487671d11605e041865301ae54d410d86170e5d) (ReplayFast.packedGroup 6 0x10c1f7807b0e92431c86a8dfd27ba412426796a0a7bb1724333861a96d302046fd8235016a4fd470784671c122da41e783ef28412da69ee8e13016a4fd4707846b1c0e2da4a1ac74900fd50861dc8e04a7eb02046fd818b036206cc6f98d791c054f7605a80bd010237ec0c5846f1c1e06c40d993dba2da380a9b2c0bd010237ec2fd846b0422383c0d881b31be6439e16c8e0296d3431c3bb80bd010237ec5b485ef21aa08341088dfd038a00548738df305b2380c0d281b31bee383c451846709f61404704903107fe3832873c0d70362383c2338f099c1239fe333826096d31ddc3d780b5010237ec0c58e7f1c062da470781b11af237ca73fc1a5035e06ac0d98df71be64c1470788a308ce13ecb878e0896d302d405e80811bf6062c06c858708ce38241b1970f22da06a46fa934f262619546fe81cb1cfd1fbe1f783e31c0a381c30a900c89af0fd45b443b988925682196c0ef01d60c366fb804f1acd0b560c581af035606cc6f993052842383a11bc27f27e906d603b807d01da0fbc1f18e0b1c0a403470340d183460684068415b835e06ac068d3651be5020604081b101a2359c77a82d481a3034404081a31bee03a403281b11c1e06bc70181b50316031406b80770ea243fc3e5815b04325c440e68dfd1bf246acc218dff08de118415a8e130d7a382a0adc08103623bd2068c08101ae03440658041008637e470281cd0436086438182ed02aa4bfa040c1b51be6056c7098237061a020426b4237846e0ee470342379c220b54168804f1bee056c7098df3036a062ca9a823f1bfe03bc13f86af065a08dc0a882af0f961dfa196ce1304fe013c6fb82d1036a062c1708e03223e1f0c3f7832c87730b54168804f1bee056c7098df3031611b4784823f1bfe03bc13f93db21ce380c1708236861b37cc0da818b1ace135c07483b91c1a0c340a890370e9e01fc9b0c3f71c21056e0da815b018a008c8118df309ae37cc1dc96491c1944d61fa80ed16d311848ad44d79bee069470181a11bea06d406b84d70432056c1688e13219644d43bf44d79bee069470181a11bea06d40ea963f1bf90ee66b381b501d20ee4709815b039a37e402080770e921ddc26b818b03562da4982814c8773359c07481b503164ffc04083b90006001402090d71bf209fc1428d7d9bfe4ce46fe43b9836a0204074818b077201dc0079360877301940da818b01d202048c590d11bea0a2c0d58e02861b38342808e0f2a62384211bc4fb018a08dc70685032046022470380570802390c705830d1c2508de16a81451c0213ec0da80d70772381c2858e0f0366380cb3982371bf207349ac815b2a210ee606c80c5080650d404242d5818a035c9ee41b5818a035c0da93dd036a0ee46f980c505ca3804811805505aa37e21dccd7d077206d26bec0c501ae086401181cd2046577c6b34531835a1caa1dcc3b9018a08540a28e11047e37fc11d91651bf10ee606280d72a6506d67088d6701ae090412482471bf238046ff895305ca0b846f981b5069e37da0adc0d704363844b4f8e0704320b442f7818b018a056c2988d6707c62714a988e0f08d60ee46f9850b1afa40e40a843b988d6068c6fb80e91b8a01fc702874f080a1e641dc8e0aaa6306c40d981a71be606d46fb45319c22408c85480552b0a5f844e8415bad3e381c06b821b1c2238341ef821905a217bc062853102b6383c0d881a71be637dc0da85031c6e408c3c08057101e5194702415bad3e381c06b821908d613fca9889cb02b637ca298ce0d035e06cc6f985311c1e14044e556499ace062c0e68df90082577cb248e03034a06bc0d581b31bee37cc9828e0f01d2140403b90bb029959266b381cd2bbe07546fe96491bee0684b1f8df4ac930c8c6b381cd2bbe589c7078e11036206d46f956278b4e273aaefcdf904823842a98c5010316035c10d82192d3e17bc1688e071c2205441ef8781101e35f22c9c59310b6202a9ffc46d08de118c2348e071c1e382c70483ff2f0935f628583b481030b4406280d704325c440e68dfd1bf2024414293ff1afa02046b353ff85a2035c10c8023018a408c26b53db83160a2c23690e70a16383c0d68df5260a4c2604790d6a1cf3c9c86f80911d13004c6fe83b70bde4d9a26bce11036b359c0748e030316035c06880cb036a384c87393db048209246fc8e01039a254c9af97c705ce0b7c16885ef0c1a381c37183e31d12383c0d68df5260a432c9b18781206e3814407874f25fe01e426b800911360ec4705846526114f6e87381b51c26359c0748e030316036406b806527b60b4484e8df900825c0410c971100ee17bc3098615038a37f43a490ff211e381c14198430f5e4a942358e091c1e5e040d686551cfe37d29edc1b51c26359c074818b01b24f6c6fc8041231601dc6fa87490e9606b43bb87fd1c1e05440a584fb0a16140400b8e071c1a185499d92ad2e1e0ffc7028e09154e382a9edc1b51c26359c0748e032f8e381c1f18e8900fe383c3a481ad26d31ddc9b2d0cb1be9439e0da8e131ace380c0c580d71bfe09f478382d123453c1e6b382471c0609f407489531bf2010478382671bfa07547ff8ffb04c2381c2f78667254a38220dacd6701d2380c0c580d726ca06d46ff86af048e468c88f82d10f8e254c87f97291bf106d66b380e9036a37d40d68e0f08de))))) (q (q (q (ReplayFast.packedGroup 6 0x203c3a483b1001201f2553c09104ce43da327cf27075d07be080808881073844041836306b638140f78e0b08a63a041f38a2a83df020c0808e84810711fc0278df72c820f1427d85170a5238346f980831bf618547098e1102760ee406881ef1c15034623180d08773005413b827f0c9d07be708813b00da005408090090ece5b648b995852fc22c4a068c18f00ce0c342d886ad07e2592c24d40839c2207bc0418e0b08fe013c6fb8015027603441dc827704f6193ec258dfe877359042f7847f078a13ec2948df3031e056c701830d27fa238c6fe90791be907be0418e0b009e37dc23f83c50a5237cc0c784fb2c8217bc2318e131c2203440ad81b58e4a380a0adc2d9289a5d72068c229045e37e480c8dfe8107013c6fb847f078a14a46f9818f09f659042f7806d002a04040418e132ffe3844701813b05b203740a882990efe37f405bd0af2755020e0278df71be6063cb9581ee802b020c6b38015079e06d2041c01501a2382c040c3f51c2100560688e0b061a02046fd801508c2383c0418d6720164fd2041c0d11c16005422e8e0908c2383c1dc8e07010638342019784810702046fd80d11c1600542308e0f0366380c0d88df305b2069c6fb81ad260a0c342d89718802b0344705818b010637dc00a8e03035e06ac0d98df3260a383c2d580b71c1a14040a687811066212489287310aa902de3278d670772381c20181b4802b0344705830d02b6193c6b380b7010637dc0408dfb00d2062c14380bf0f3200546f981b11c1e16ac0e04015810237ec03480d11c160c3405b818b050e43c488182d90426005486b40b781a2382c18683b91c0e02046fd80d90126023c05b8e091bea0d8c0d481ab035a37cc7018e0f261e13ec28083c508063832327c0831bee0344705830d010237ec0c58e11046a4fd470785ab220201fa2c9c7990381020e0688e0b061a056c0408dfb0316020c0d081a51ace37d4701808f050e402c3b0430d81da03c4186415b8bde0ee470380d11c1602046fd815b1ace013c6fb864f07fa100c7088e051c1a17e42d88e130b260ee470380d11c1602046fd806903162a9cb8784fb1c6e02fc431885b1052125421b85370ad616642c78e0e9c6f0ee47038363010237ec14382811c0637f40d581b326252a9e0688e0b010237ec034818b01ae38247408357092a20b441588290ffe204c4318aa708420a046fc8655257a37f2327c3b91c0e03640628e85078d056e2f783b91c0e02046fd818b01b2056c32783c725ba0d6c7048e050126010c805915a82b702046fd8287041208147018d7d02b5193e2f780811bf638dc7068e11046a193c00193da9c6f0ee470380811bf6062c1fd8e111c0a08d4021915b0b27024c0478e091bea5c3c0d59772877302046fd83b91be606bc701828701a2382c0d18df701e2164c6b383dd08be38dc06a900b846a38422c9c59303692da61e892268b270344705845f077237cc0d48df5011e062c0408dfb00d2068c6fb80f1035e380c14380bf10b643c487781b11c1e2da470684ff268d0ee60688e0b08be02046fd818b077237dc07885930a16383c0d981ad1c0637d4982828705b24c225b4c3cf081238448ed8e048b27034470583b91bee03c422f80811bf601a40c580c52522359c5b48e03035637d40478e370b2643c487783b5079e02222c9ce3701a2382c1dc8df716d2380c0d98e0f0b56117c0408dfb031609ec6ff900b079e164c1da500b81a2382c1dc8df708be03c494888f11acd38de040982b1bf52da60688e0b077237dc22f80f1010237ec143982b261d0ee60688e0b08be02046fd80830342069c0d28d671bea383c70180ed0a1622e216ac797038103460408dfb01a2359c708911b1bfe4c5c0688d67009e37dc8e98e0d07721e048058df305aa381c2008b6885ab02046fd8e3705aa439a805d11b1bfe03446b391471c2202046fd80c5035e463c7018df920460a1c0e38025201608328e9d11b1bfe03446b3840b11e1451e3d483b9901e2da470880d11ace02046fd83cf081610042038e0d1c0e38142fd946509fe140c1dc8e0ea23738440688d67009e37dc0408dfb031608bc13d80ef16d20f3c2058401080e38347038e050bf60d54b86936508d61ea4707880f03620ecc2818df2a01717bc2fd900b1c0d2da606881b51acd0ee60d88df2836b031404440d19c2202046fd8235077203a46fb81a3034206946f98df51c060b64068911b0efe40dc00390af0e9e06d42f7975c87732da40408dfb046a062c1dc8e070bf60f8cb8682871c060b546bed0bb00fd0ee6a8783b91c12024c0408dfb046a4fd47078b690316474c70995112272450403b8e051bf2001c80685ef228e4f541408d7caa2302046fd8069031603640628749269a09ec8da8dfe8c9f02046fd823527ea383c1fb864eaa1f0ee47048093010237ec11a93f51c1e2da41e783ff1c1a193e03f874921fe1ddc9a48e03035e06ac6f98df50a024c14b6643b9810237ec11a8b6903160ee41e783f91c0a01fc021874b0ea21ff443e94211c264f6c140827b1bfa37fc333864f25194f6e0408dfb00d2062c868808f1bea06a40d593daa84308d41448d988c9f0ef42f783f91c0a0ffc70683cf29d610dca619421039e5f84327950f06fd508606b826087730d8c0408dfb046a036406b92dd206240ec2f783b91c0a) (q (ReplayFast.packedGroup 6 0x47c6fa819705ea37ec0a2810b004e00b401980151c26183c06f830d01ba382c239847508e2381c7078e090c0215b40dc8891102e5c0c874903f8caa09846fe41b9861a382c23a8e0f08e238242b680b50f12216c0b78591037240fc6fb460f9c26047c6fa819705ea37ec034808f028a183c81780bf21e2216c877967309f65c64703911726a638141e7965b30c6359ab8cc4fb023e37d40cb8035004e00b400a85290a3e383c706903d268e15ac2b68e0b1c12498ca6a8536ace7047c6fa808f028a065c17a8dfb00d240bc3b4885f215e59cc707985105ea37ec0a28033002a5c0c32a82611bfa4eac1688162ace740bc01a92571c0e5c6c17a8dfb0c0201a408f8df5011e05140cb8769215e0b449d5821321b237f40e3980b1bf24ce46ff502f8242047c237846d08d2383c7038e0920a25c3a307c0150c1e1c0438181628c1f384c08f8df5032e0c8c17a8dfb00d2023c0918121028a042c01a80330dc617241308dfd03960c64307825d0cae38243da80bf0f1205c42b5902f0e5d1ed6090811f006a009c016801508b611bc231846d085e383c7058e0729aa4144900460f811e051408587b521d61e243b1817108da11a42b58e072092382217ac11f1bea023c0918121028a59cc16882f505de0b943718e031c02065c3078e0700d65b34b2485c91c26416c2368dfd06325c64ba4c7690fea0c9ab8cd05b1bfa0084013802d002a037c18680dd2046382c2388d671c1260ec32b8b3e8c1f59cc090812305ea1b8c019860f0435185e30786170dc55a8ea138424ac7f382c08381011bfe359c1f1974a828b5a8c70981450d3658fc13b96cd8066086ab51c1452c7e09dc01986752d464a5c10d56a3ac7e09dc0198219028a0a146fe86690516380c33a96a32c7e09dc01982f10c32086a7f2c03500664c6c30a8663058a3f92b51d63f00665a8c16296cd1c060bbcb8c8e13050a5cae82e8dfcae3300d430a8b2909a6619c09456cd858a0514b1f803505160a0c7098dfd0c2a19947f2cfe516515a8eb1f82772ce700cc10c4145ac7e051470982852fc907c6b518152828b58fc13b810b006607c423b8481090611f47058e071c1e3824b39822105a25ae40a28df30a1647c4b51d0392dad0516019963f04ee59cc110812305ea0bbc70196a302895ae61ee98071acd59ce35281f0acdf22d46f941f1ac7e02f40598277006a0084013802d0066005406e82611bfa09e41418dff1c06612c6b3821b0bde183430a81f11c22381c6fc90cf213a3804168957705de1f8412481271be600248c58df4ac931834b37563f9bf60a1c70182811bfa00cc82e517d8512384c00a847722f954ce39086650dc554c639386d70cd5544642d8594aa1f0d0c6ff544d88fa198c9a753f5868a37da985cd6707e616949858dff1c220c349fa974900fe37e411a935f1bf54fd6230830d0e921d4c42b8833092a10dc29b856b0b194c2e6b383f30b4a11841868e112e964544c105185802a057a6cec463090a382474089170cae0d5c6ce51538326454a8a0c5f9051208d410687a90fee4612014c033002a61ac231830d0b9a17bc33a803700ce00a48a08dfb051e075430b875d1bfa384404882850d5a1da4431885f10521a0432a86571c1211e4985842f099e10dcc088496a28300a418681c5005e005414493f50122024c6fe8e09051a073c23c8df93096359c113820d218e1d248a053f58512019c231830d038a43c4881821327b70b5c16c986e805300bc014819d031e066c7078df71c0611fc9a153d58512142c3009832a6cb019c034982f1be5468e231846d08d2382c7038e09013622923f7cdf7031e0b4406f80c11bfe005403a81090fde38041708e030f1a468c70847ef831e0b4400a8243262e052c81b874f00fe1fbc7085317821605d49824145850637f2007c19b21fe019c18698431bfa1d244028145001e005c431828704fa37ec6ff93171ace4d9c2f786151136381a98bc1d5047e5c42721c19b00ce0c348ed93130e9243fc402877702a2052c27d800f002e474c7098e431c0e117c44d98430bde5f8a989c30d2613020403c51db8336019c186800300120014020814b1bf21e0486e935f101e17bc44d8e070c2a384c8e9c463051643c28a3c22d2d71446e11e8df885a7381c16985f71c210b4e703835508be0f3c1d890ef105a0b4c89251079c0a381c1aa845f00d6026c1e7830d002a11ec8838e13223637dc8a3806d01fe612c8b99179052237ec6fe8e030c0206446d09842a28f1214207511b9c0e117c1e7830d002a013c0818d6722e637ec300828901aa08c4c12510788f6121400a82933096103a87bc80f1c0a0f3c2d8830d10f6381c035845f1c4a0d549e886ab0d660ec427f8e130bde383c39c87251bfa380c04881913092469a43dc3cf0b6221ec707846121cf6084708487b86c60f3c2d8853b061a121470884150d72608424e8463086e384ca75853710f648ec2bb8df921ce2ca43089750a1cf015429391e4922f0c342428e091d02117424a487b836e121403982a31c2204ec43d891721cd21ee708823b0276077c1e7807307fa3814bf0887b1c06617c917487b8d7216c41868485223e1f1c3e487cd10f61e64419864d27e212742f78df32f4e3a02873cd670472455a83cc481002a0a4cbfd984a9e4f0a4c8834e8581d201e271bc7a9218e) (ReplayFast.packedGroup 6 0x43c48778769215e005475d8e070c024f3486c801905a20edc27d81629d770cc40dc80db002a16541e7921d1c22147c3dac3f71c191656a108e1083e700d401080330b2a118c2368469205e382c7038e090bde14a490096d5307e0f3c7028d671c221abc94c81f30ea221f48b3864c8b2b01a41968331023e37d404781450ed21f2c2ca8e030f6a359c0278df7111f61e488f47b5866201a408f8df5011e051487881b901b600d400a87b51c0e1804c0490d907c20b448f48e0c8f6b14a41e683c50bde0f3c3b04595865a108ebf88e10866306e406d80c7023e37d40a28027005a02c405d8199031a065c7078df71c0648bc02793430536384c6b38dff1bf608b41d08e0728fe0f84706851b06610e8600a82f5a08a38420dcc11f1bea00d4013802d002a0bd46fd83a101ba037c75d84231c26223c70485951c0e1ed46fb81050ca637fc0dc81991c1e14a41e283cf2de638420dcc02d004e00541d080dd0f6a37dc99584231c26194c6ff84631d76037c0dc8e0305ea37ec08f8df5011e40fcbf747b5911e38242118e1305ea44cc81787b522eb1724bb75133823e37d40c6903f0846384c75d802d004e00541d080dd01be0bd46fd8069011e05140199132a07f108c70982f530a237ea2cac88f1c12108c7098ebb005a009c00a83a101ba037c0dc8e0305ea37ec034811f1bea023c0918145006a1804236903f1bee06343b4859510be513432a8686911f108c7098ebb005a009c00a83a101ba037c17a8dfb00d2047c6fa808f028a00cc234888f1c0e180481f8df7031a44ce3b493fd10be37f4a138686a07f037c027932b303e51fc6b3488f8846384c2348ebb002a0e840dc8e0305ea37ec0918121028a00d481f83cd0bde1bec37185c91c22478c342888f220647dc106503f8846384c234802d004e00541d080dd01be0bd46fd8069023e37d40478121028a13ec8288e0f033215b4a8880be8b2b023c86c970d05a25be2211cebb005a009c00a83a101ba037c0dc8e0305ea37ec034811f1bea023c0918121028a00d401987210e4a1b8c707819908463824233934d0ada02fc3b587c310b6206c2ca84fb207e09846fe93fd0bde1aa43559065055e37fa81fc6550b92109459483591c0d3aee01683a105ea2dbe6fd87c98f623842211c66328990e860dc8e0305ea37ec1d0980b1bfe4cdc6b38231309d0e8617a8dfb1d761f246fe811f1bea048c2118e0708fe11e42408e0f0b0a382470981990ada195c1d08b6e884740fc70582f51bf63aec3e48dfd08b601a408f8df5011e05142118e13090611f47078e09033215b405f885b22e9108e0e5845b023e37d40a28021279a18043d493fd101e06642118e0f06b211ec704503f9d761f246fe845b019206e470182f51bf6047c6fa8145005a11cc8dc84751c0e384c707860103324ff275dc0c90372380c17a8dfb023e048c186860f1c1611d423885851d7637d41868e0b08e2382423a8e0f0ada11cc70986211bf60c3470584731c0e18045b64ebba016359c9218e01046638423e4c45b0372380c17a8dfb023e37d40a287c9033206347078df7090611fc23a804f1c26381c7058d670c02607c06a82311c020b8c9b547c988b60bd46fd8069023e37d404781450ed21dac42f881b0a5a384c3e4847908e2381c7058ebb0caa4a147084ebb80660982211c45b01920ec444d84228f93047c6fa808f028a116c17a8dfb00d21dac40d852d00660e8413044239ace0f3c04243a19c12384c22d808f028a01a43b5881b21e243fc877876910be195496383a10ada383c23f84751c0e382c30083590d020ec424484208743116c01a8021084a108c1ac8357086e381c70283a1079e0ff46b38e110ccb08d403f452d88b600cc240848308fa381c7078e090ada0d64b5141b985ea37ec034811f1bea023c0a2810b0066065c0dc860f0f921e24296845b0902120c23e876b1c0e383c704881b0ada4ed41ac8319207e1092296c7c90f1206e4307811f1bea0bd46fd8123024200b4019852d0bde49bc7038e110f6222443328dfc9123065c0a2810b006a072c18c93fd21aa05c423287a10ad6382487584350caa09723d8c015045e08d46ff984b1acd199634d82608a5b00d40dc852d0c1e047c6fa8145032e0bd46fd8121024600b4013801501ba22443e491330066199413091491bf9199603486550e3e1b8c33287b08a5b06e4307811f1bea023c0a2819705ea37ec03480350242048c0168027002a0374448876b10361f243c4810b0066383c75d8e090ada4ed418c8dfd04c2199432a86e3084a0d64703852d16513aee6fa8ebb289b160421a4ebb80d2195433387b18f6237f2448c8911c1e11ac2338e071c1239fe594944d1d75224640b8e0708be382c44884651c112246b3984a90d16563240bc52916511f260dc860f023e37d40cb82f51bf601a404781230242051401a8027005a00543a780bf08b6037440b8e0f0f92117c22e8e071c1214a4937970e8f9300d4090812303721d3c08f8df5032e023c0a282f51bf601a430780bf005a009c00a845b01ba205c70787c90f4a00cc7059155020237fc6b3822d055e1aac4488e0708ca3824b3985ef21aa39fc6fe56738d524d4e331871f0dc52246937985b2785205e230846b1c16381c083926f2786616c6ff460f804e00b400a80df061a037423b8e0a8373))) (q (ReplayFast.packedGroup 6 0x8d448b8e031c020d0c0844989806a116c08580bb024637cc3a48777029a13ec1e280d1002a0ffc70685011c1e168c96c884b0d7614f42a28a54922f03442f7888f024637cc013801505b24354701930d1bf922460918df3004e00b400a898881a3048c6f9810b006a22441e683c709f6034470584011ace245c05d80b5029a42ec87b4917806a22441e380d11c1610046b383f91c0a010c0918e11079e0f3427d8df30216009c0168015122e383c0ce814d1c6a40dc06f80eb0e9e03746ff807d051e08d46fd491781a2382c448888f024637cc013802d002a245c6ff8989a462041c701917305b237ea48bc03511220f1c0688e0b0802359c70881231be6009c0168015065a091c71a818f033637dc701932b245e411470940d1806a22441e381231be6009c01689891c1e034448b818f033606546fb8e031bea4d0c6ff98551bfa359c18683cf1c225d2c3a887cb2ed1245e01a8891079a048c0688d67061a0f1c1e784fb1be60514085814d1c6a4c4481b8e090e9e3f9403f887ba01637ea068c03511220f344c48e0f0a2e38341e383cf09f6048c6f981450216013c1fe8df71c2238140c785b101a20534709878120f220cc6ff887b122d2626186803511220f1c1e783cd09a613ec0918df300ce05140858587033a118471a8d67009e100c6fb8e111c1a14cc86d964b224a169c37b865f0c5a262271ac03511220f1c1e783cd09f6048c6f981450216053486d903700065ada448c1231be60514085845b08fe11e42398e0f1c12382c0ce8093061a436c2398e0b061a048c6f9806708b611fc707819d028a11e4704809310c61d2401a84fb0a020f2470683fb08063814b4c8d66911f048c6f98067028a042c01a888f08b611fc23c84730902383c7048e0b1c260674049830d0ed643ec41984fb0a02383444883c9079e0fec7028e110d5a366a448c88f08fe383c0918df308b606742398e0b061a051423c8e090126019c3b4885f0902384c2f78e110d5a1a12447c0211122223c7058e3529ae359a71ace351bfe00d444883c509a613ec1e381231be6042c82885171c1e06740a99037065a17bc0918df3028a5d1c6fd86170c2a04947098df508de238a828ce351bfe0cb401a8891078a383485e90370e9e38441fb974a9c6b223c705803511220f1c1e28027005a005471a8107114a3c9c8bc9450911f00d444883c70bde0f140a2830d20a2383c28b8e0d0106359c86290bd07e637fc3bf9037111e42bc3a78dfb00f2001c10950c5806a22441e290511c1e145c70690bd206e0fcc3a79132a0a30c3401a8891078e17bc1e284d309f6048c6f981450216067423090fb011e22fc6fa8dfb024a185a448c3cf112240dc3a790c51ace41446fd888f1bfe44ce1969858a1ef0fe470891391c093f96091803308c611847098e0f26363f9416297f52f0204a2447c033002a38d4147888ea0a343146b38891206e1d3c3bf90af079e051481f90511bfe02d471a50c591221e0441983cf009e10041fe84031bee382c7028e0d0b62245c87b8dff1c6a41e4bfc5051879e05148058e7f9cfe01ea81fc22d228e39fe003820a9123048c6f98035002a39fc701903f0176063c0ca8e351bee37d46ff804f024a049c6b388911bf608b485e83cd20a249bc99582f585ea384a85ec1231be6042c27d814ea0a338d46ff8145006a0f342f7926f0422384c3d486b324bd224614d8890a07f048c6f9810b029539fe0918df30216066c0a54e35824637cc0858e3505260a3c148828d1c2637ec7018dfd1c2217e49d590af0efe49f23bec77d275538d60918df3028a042c013802d002a0374452984b01be040c7058d671bee063c0a590d7206e000c3a793089123048c6f98033033a063c0ca8e0f1bee37d494f81250c2e086a447d1a31c26185410d47a7851e1e2e0199212866338443d890bc84bb43ec0f9c2d1043906e63c587f524d9048e0a2810b006a047c09081231bea023c0dc833103e6384c149829f05320a746ff8e031bfa37ec196831900d21e9c12e8e07102e383c73f8e09276a119c862425d837207cc709829d1bf6097414c8dfd0396051401080c7052637fc195982b04190cae1168e3484bb06e40f98e13053a37ec034811f1bea0a7c70182991bfa0c640e582931bfe0cb419880db011e051408580350f42440c875878521e209740b884650caa0caa3d3c1b903e6384c14e8dfb053237f40e582931bfe0cb414f8e0301b6047c6fa8123024205142f7926f1c0e384411788910f4e08320f9c1b903e637fc146828f1bfa37ec44787a1207e17bc86a93372016359a81fc1b903e637fc1478dfb023e37d41488e03051a37f418c903f1c0e1804511503f837207cc6ff811f0522048433a80db006a0f3482892b8911f047c6fa81b903e637fc1488e03051a37f418c828f1bf6072c19880db028a042c01a90eb0f0a09740b886550cae0cae2b584351c1107ce0dc80db0246048401a803303e637ec1958e070c2e0f340ac821c8657047c6fa81b903e637ec14d8e03052a37f418c8331065a023c0a2888f1ace0194236832b017d3aee1238e10911f06e4063924083e7602c19683310372047c6fa808f028a07cc707846f1d76359cc28804f1bee01a419687690f964ff46fe8297111e380a817c32d0c024fcc6fc97e722c2382a75dc33100d2047c6fa808f028a) (q (ReplayFast.packedGroup 6 0x4046b3852d09f6168c2bd8e0901261d92296c1f31c1e02fc6fa80831c0e048c6f981450216436c404809307ae3824702857b200d108e013802d002a037c18680dd08ea382a0f9c033084637ec296829b2426108c6fd852d0536048c6f9819d0106381c28580bf1bea049c0928145021600cc8f88781101e07cc87d80910126004c6fe8e09076e17bc82d82210cd20bc437141f3806607ca296c4231bf600cc296877d065a37fc14781f383e617bc10d477d9c061df40418e070216048c6f9852d23e21e0440790dd084637ec0ce850b017e37d40928067028a00cc87d9843002637f41db82950bde088437f82fa8efb020c703810b024637cc29691f10f02203c86e84231bf606742858067028a1df487d98431d111df605f8df5024e0cb46ff828f2e8617bc0f9452d884637ec3d38dff065a0b440918df3033a00cc10e987b0431108e0918df308460b643c58e028847108c6ff80831c0e14b470986010efa048c6f9819d0a16051408581f3117e43ea3c5c4231bfe048c6f982d7309d1df60418e07024637cc085828d052237f470182d90efa47c2296c4231bfe0a4c307852c8ec30d1c701460f806602440498f091bf914b62118dff0526183c0918df3033a020c703850b028a042c86d4423824637cc0ce80831c0e142c0a2810b065a108c70990db006602440498dfd1c12199c79b4423865a048c6f9819d0106381c2858145071f1804c0581b8864f60ac0dcd2b72e160eda05fc1b9071e384c05f8dfb024637cc0ca808f0106381c0a2810b004e00b400a82930c1e0c9c06e984b020e359c70590a708be380421190d6864f0e3c70981231be6065404780831c0e019c0a2845b08fa120c23b876b1c12383c705880f06b2142cb5c83ae8373048c6f980bf1bf606e416b8e0105b20cf470141b99bfe06e405f8dfb0106381c0918df3004e00b400a83271c0614b422d845f289e03749958d67114237da296cdff064e380c196838f1c26048c6f98195011e020c7038145021661c487d432783720cb41c78e13017e37ec0918df3032a023c0418e0700ce051401980150ec21d8c45c8327102613ec2858dfd1c1e14b413086550cce38241ac943108491d860418e07024637cc013802d002a116c22f80dd1c1604049958d67281637da0dcc32d071e384c05f8dfb024637cc0ca80831c0e042c01a80db053e0a647018dfd05b20c640dc832702e211942b58e090d4610d21c7c0bf1bf6048c6f98195011e020c70381450c0211b43b0878b1bfe0cb4817838f1ace0b6443d8e028f171d8406d80831c0e02fc6fd8601024637cc0ca810b002a0a341488dfd1c06072cc3a831905b24f5427d88b71c1e1e843c2943102e11d860418e07017e37ec30081231be61d8419681f327b637fa3b0c0831c0e11b405f8dfb024637cc0ca808f00ce05143b490af0ec237fcc05902f279a464c6b34761824637cc05f8dfb27b60e3a211c2d930d90e3e0418e0708da108a0f9c0831c0e048c6f9810b004e00b400a80df061a0374705847508e2383c45a8e08817f00cc05f81f3065a50ec6ff41f3817e0e3c0198761052a0a6c6fe8e0303e60c9a3b0c0bf2d990e3e0418e07024637cc013802d0066005422d846d08d6117c7098e0f1c160a74b4591550442037408087ef1acd02fe0418e07006602fc14d838f04320b44211846d08d660f47094423824637cc0ca808f028a042c86b438f8bde020c70381231be6042c013802d0066005406f830d065a03747058dff08ea11c48878e0f1c120b4445a40bf817e3842193c1231be6023c0ca814500ce5d2205fce0302ce020c70381231be6009c0168015071e0a7430780bf08b6117c06e8e0b265658fc08381011bee1d246ff877721960b4478340bf8246020c0b3838f053a183c2f78df3032a023c7038067028a042c013802d002a1da43b58863017e1fd44078749206e1e2c8f88e0f09060374b1f83db07620d647048327303237f21c7d6771dba186436e812881a311cc7054083911e048c6f987b51bf60b6416b8e031c02020c0c793f481071ed46fd81231be6223c16c8e0305ae3804a8781231be60e3c6b3808301a217bc0a2810b006a0cb4116842309025a5c81b814d09f60f141e786a70ec1108e1968083024637cc44782d91c06108c709487b85220a5c6ff8dfd065a08b49fe47b5871e359c04180d1111e0b440918df300ce00cc30a910f2e2208647098e111bfe37f414d86af065a091c701819b26b61f2cb8b438f81a217bc44782d1024637cc019804f1bee063c3da8e0305b237ec1c78219080261dc70547b5871e048c6f9804f1bee063c04180d1004e00b400a83bb0802532c7058e1101ba0c3414f82910536384c6ff97f11bf50e3e010808681070e3c0418e02871f0e3c6b380bb01a217bc44782d1024637cc01a803305b237ec30a971104325144c3b90051c15020e1c78d6708b6034401a8027005a005404180dd261a0a7ca288e13200a615a041d4cb0202020c70584611c1d0e3e1c7845b111e0b440168033002a1ed40638e11048e08d46ff91731bf51ed610c887a871f0e3c05a80bb08b603442f781231be60514085803500fe0f3c1e284fb029a40dcb4b8dfb0c2a384c70893ff0f690e3e03a80bb08b6223c0918df30216009c3a48777218e053427d89891c1611741c78e091fca37ec70882d905ae) (ReplayFast.packedGroup 6 0x17e411a90d502b6381c1f18e3684231014257415b9ace0cb46ff828f1bf608d41498e130bf20a346fe90d50f4a216c1488e0302b6054e013801502be057427d852905a2383c81e87f10ad6054a0adc0e91bee0cb46ff8df3304a0cb46ff828f1bf608d41498e130bf20a346fe90d5218e1d243d290370522380c1868e0b0162056c94084fb000a01f41e783ef288638120f9c0651ff650f46fe8df901220a0c02090d083730a3c10c82e11c0206e4703821b0bde00541aa83d7008607cc70991a30762203c3a9983b00f907ce2f78071002a38440f9813b016e382a0f9c30d08be1f820dcc28f04320bbc6f982e11c020ba410d870305a217bc0388027002a5a7c93586171c26384411f91a30276478c6b388a500720924705803b061a0fd4989918b0ea21d4c6fa887d106649e432684971c1a175421b81b91c0a3a0423c857d085906e61fd84e90739054e84a8df4829f0f8c97c4145802a01c43a887cb027603748b9829d1bfe384c1968247046d048e0c9934c81a70fe470280431c2204ec1e7847300e6121400a80dd114a535406f932b1bfe53ac03d8df70d5e19543a4875110221f2c8a2911f1c0502fe0418e0f08d6381c2338e091ace02fc1ff84ad1c22112470283ef138902fe6fb96271c1902de0838f26810737dc6b38083016e37fc35e80d301860ad2041d7fb002a020c1499154816f01c405b8dfa810737dc6b38dff0106116c00a80dd016e37ec39287ef1ace020c7838e10816f502c0da4083853a0a7c6fd940b1c05009e01a80831c0e02fc6fa8125024e009c22d846d08d611947098e0f1c1215ec9a98434804f02fc6fa81231be605140858027005a00540f98e0f042202dc0a98e130c1e120c06e814f1c164cac8cd8df7285a37fa0a7c14f037237da0a7c0831c0e053c6fd981f005a009c0a98e1303e6383cb438dff0426013c6b3982b28cd084e0a98e13029e37ec0f98e0f004e00b40dc8df7009e5a1c6b3822d1bfd06e605b81531c26183c0f98e0f084608440918df3028a042c0c790da82a707cc70780b70846084405f8df50106381c0918df30042009c0a98dff2336382c0dc8df72522413c6b341b9816e07cc70781531bfe08440918df3029e37ec21181450106381c300930f0ec1054e0418e07029e37ec30081f31c1e02dc2118211024637cc0a28027005a602c0dc818f1bee013c94e8d67300a382a05bc211029e37ec0418e07024637cc0a28213016e09747098601261e380c14882971bfe37f4c0597e721aa382c3d4880f26aa445c70490071c0902de06d8211029e37ec0f98e0f0106381c0918df3021602c4186832d1c1637fc4488293051a054c7098dfd0efe180405b425d8422053c6fd81231be60514085829f0532380c6fe819b05b2461a109c211029e37ec0f98e0f017e37d40918df3028a042c2bd8e090126084c12e8e13053e380c0cd916884bb084c05f8df503e6383c2bd8e090ad608440a78dfb0106381c0918df3028a1804987917b1c06195c14b8dfc8427036c10881f31c1e048c6f9810b01620c341968e0b1bfe2244149828d02a6384c6fe8779102614b2108c14f1bf607cc70780831c0e005427d8211061a0cb42118e0b1bfe036c4488293051a168c7098dfd0c024eac6c6852c8423020c70381231be6053c6fd81f31c1e009c0168211031e066c6fb8e03009e1c946b38e13066a4a747059805068e37fa108c1231be6053c6fd821105ae38041098e030106381cc15825d3016543a12ec14f1bf6051401993fd2e5508460418e07029e37ec0f982111c1d084e0418e07024637cc0a78dfb03e6383c16c82118422084c709860f090660ac0a2814f1bf600b43e490d8842708440a78dfb03e6383c05f8df50106381c0918df300ce0514013860104ba43c486c90ef2206602c1098dff0032071c8cd83b11bf2382c1ee918f1acd09760418e07029e37ec300867503e6383c05f8df5006a0244049865f1bfa382423d857b086a19a4a684211829e37ec0f98e0f017e37d40418e07006a036c1088091012637f470482990af610d470986690c39084612e8dff018e053c6fd81231be6019c0a2802121e2440c1088e13053237f4195917e8423020c70381450c02602c108425d829e37ec0418e07024637cc033814505260a347098dfd0c02024485593aa829f053c12e828f1bfe0cb40918df30536380c0cd987a84bb07cc707814f052a37f414e8e13012205141478dff065a048c6f980670536380c0cd876b103614b406d810b0066005412e84fb0b4514b605f8df50106381c2b5857b21d238220a7c1f31c1e02fc6fa8127024a048c6f98145021600cc2118765029e384cb24860f04420b4487d819b0369053e3b2852d0106381c0918df3021600cc3c58d6707ba5b342f783b5101640dc10c82d1029d1d9629681f31c1e108c05f8df5024e04940918df3028a042c01987651ace013c6fb818f0f16384cb24860f04420b4486b478b8106381c09180330432384411f90131bfd1d960918df309f607cc7078423017e37d40a2810b00661e2c3b2818f033637dc70187a71c1200cc10d80831c0e0d640f98e0f084600cc2f78e110fc208623d3c47b2f891e2e0f98e0f017e37d400a80931c121df623d857b0b4514b60f98e0f084602fc6fa81231be605140858027005a00cc00a8e0b253a11d46fb80dd031e)))) (q (q (ReplayFast.packedGroup 6 0x7bc080813b002a2c4c388d173051e0ee625182b483df0b4c0f78e0a85a7054c7038e11202637fc47883b91c1a054c7038e11202637fc1ed86ad061a013c6fb84091c0a142416990ef1c1e20b488387a487731c4432f81531c0e38441ed86ad061a11b4035813b009e37dc712882d106643bc1d883b506b213ec27f8e091c1e1df423d83b90ed51c460a98e071c22404c6ff80ff07b61ab4186846d0cea04ec0278df7002a18848b987a10fe238142048e0d1c4a20b487783b1076a0d6427f87111c111fc60a98e070cea18843d08e11027600548098dff01fe45cc1ed86ad061a013c6fb850905a643bc707882d08f61e966cd8e088f433844809984c82a738440a980c908e611e47058e090f4237fc3d283bb2032022c7028453265e5614bf083e7194d1e960a98e1108e6382c356804f1bee11fc70785ab1aa6054c23995208f43054c23c8e090126013c6fb847f1c1e064c2398e0b0b563844356830d08b6032433a82a304fe1b143d08b83124a0eec3a1808b265d1e8615184731c16032406d8e11045e08ec6fd8df90f6a0eec3b341539c22054c3d08dff045e08ec6fd91211bf11e860a98e110276005407f9173266e37ea0a9ce11027600540a98dfb0f4237fc07f91728f43054c6fd9535009e37dc3d08e0f0f4a380c0c887f71c16118c3f847f78202100404447f19c221abc15186751c161b14493892521491e9670886af054619d409d804f1bee0a6c84b82191c161b149d4936508c61e923d0ce110d5e0a8c09d83b90cea013c6fb806d002a11bc0c987a11c060a6c06e821902024d9470586c50f4b249c85247a188de5e3488f41539c2204ec1dc804f1bee054c70781930f4a380c3f88dff065a1abc3d0911e8fe3054c707804f1bee064c2378e1102760ee4036801501fe45e46fe90d527fa1ea418687f71c161a1420086ab09691e962378e110276013c6fb8015300237fc148984a82a7384409d83b9009e37dc00a8153017606440c68e031bea478cb2241539c2204ec1dc81531bfe0cb4357887b0f4301a4708813b00da009c3e387c322064ad410693cf1c1207146fc836300aa00e20a9ce11027601b400a80ff22f2612c6fe829121aa380c3d2885b0f420b640a98df28f4343543d0881301fe009c00a87f11bea42542b5857b1c1211a4c07910490f70cb415747ef84f6117c1ed85fb304220b4877910324291da622f818f07b2140c3b4801313091da61ec87688fc311f4149984a8fbf009c8c2477d9bee00540c9818d1c1e1df46fa479d809e37dc01385ab0b6260c47074769831e140c327465980aa021a284c45f07a247621a7c04f1bee117c2418e0f300e16ac87342139c0e37ec13d830d08b65f9c709847d0906382470796b9042660acb864213804e00540c9819d1bee37cc02782131ace5b5c406880f215e1d4c1a78e7e8a0b064c6fb43159c2611f470484831c1e5ae41ac8093038a01ac186845b004e005410081cd03aa37e46fe827904ce1f7c553876921e250ac35c87b721de4bec1d783b10cb2606c28485050a1621cc6f983150f391f7e3c591ae8f6b37fc35c832d090211e47098e09043607340ea8df91bfa08ec993478b833a067c950451d8eca383c230830d26be37e4020878b090211e47098e091c220fd412086ad00f639f43a487531c0a1ddc419835b0936169470683fb079213ec28f85130a3a37cc847819d04420b440a8478b83ae00549cd4765802a11fc3b2828f03ae4e6a3b2c7651c1a0fcc23f8dff0f160f3427d85291eb237cc89987490eee087410d82d1053605440cd8e028f171d9470683f3061a00dc1a9835b06c63814704845d26ce58a46fe8e130d66367a3b2c47f28fa020428b8e05079a5c3c02180311c1238443b08dff048e1ae473e4761802a075c8b9461da75203a41688065004e005430e8dff051e1d94700984723461d847098e0b3076455c22f845d08c238347038e091c1e185428b970e8ecb18746ff828f050602449d480e905a201c400a82e5061e37cc705876121be3864982809723362294a9b4761820e005422d97fb22e5187612782a31d7615f69d482d11bfe0cb401380150ec21d942be82e505ce0b7c6f9861d307115f66ff87610afa380a3b2ce031bfa025c6fa831912391d869d4832d004e0bbc17882e91be61d8446398388ec30b4400a861d8e921ddc98b814a8afb06dc191835083af51c49af8df90082040c6fb81071c16019406f80c727520c3c700823d00ee43fc10d936730e637f4c2181d725410c3e16882e505c237cc7218e0283e715f46ff830f048e380406393591bf21d443e580270c3a380c3b08df305ca46640f981911bed1d863a4861d1c06031c9ac8df90ea21f2c3bb80c9033607cc16882e705be054427d8503302507ce06f80c703e608847fd98731bfa4cac8d58df68c3b031c9ac8df901be0b847fd860fb0d237f2187cdff048e15f43a787df018e087c168830e8afb031c29693591bf114b602080df1d0a01ec6fb8239020637fa211c22d065a43fc03f434f85a20572195cdf3033645b216bc5c30bd509769a28df4847f06440e04213804e005491240b582760cb46ff830d1c16005403a815b114a381c0748df7016a037c1a3834f1c0638041098dfb00e23c9c8aa872c842709241f185fb1c6e5d8a0adcd67065a37fc05a8293051e0a347098dfb1bfa) (q (ReplayFast.packedGroup 6 0x37e40a9834f1c0e229428e8e0a86d3423c10d434f809e359c02092a51c1211c4144c5a91c15084e0348e130276013c6b380150512072c8bc80dd1bfa056c86a90c70e92084c703846d03dd084e0278d6724e6013c03f8d6683970a2409d804f1ace005406d845b02a607bc70388a51c161ab48a081cb1bfa4ce40e38df883df0f8c06a4153809e02d46b340698276013c6b38015016e0a4c70580dd061a0fd4240847d1c0e38248b1880f0ea6054c0da92a5008237e49af80691bf506d60278d67046a09046fd935f1bf1054e00a813b016e382c0278d6708fa38242408e0722c6203c3a984831c1e0fd418680691bf6184c03c804f1ace009c0028043008238146fc909d039a4bfc16882ed2cdd01a602786651acd013e0f785ef009e01a42e58dfe80d3013c0f785ef00d2381c0a98e131c2204ec0368027002a06d4705847720120374702829d05320a7c1ea83551bf637f47019275045e435470687a910fe203c6f99225076506d602781ef0bde01a470381531c26384409d806d002a117c1ed86b904260a7406e847d069e382441683591b41013e0f785ef00d2381c0a98e131c2204ec0368027018e03fc0808dff1c16117c1ed867f1bf6184c027823b048a37e4700805512a6073416f80392c924bfc1a983691c0a0ec470490ef3069013e0f781531c2619fc6fd86130c1a384407f8dff0202382c35c80691c0e0f6c22f85ef009e37dc00a81b51be61e74c10882d106243bc3e583b5223e13ecb198e02836b19fc6fd8e1101fe37fc0808e0b0d7201a470383db08be037c0f785ef00d6013c6fb806d004e063c0da9821105a20c441490ef0f960ec428483b5223e004c1ac8e051c06218c7048057165e39520dac1ef02a6384c0808e0b01fe37fc06f85ef00d2381c708804f1bee16ac707871104fa06d2388c18f07b6117c0358711100a218c00983b08e231ae41ed88790e66194233fc0691c0e38440808e0b07b6117c07f8dff01be032406381ef0bde04ec0278df70f6209ec38887ee83df01a47038e110276013c6fb81ef1bf617ec33f80c70192037c07f81010f6237fc70587ef04f6117c1ed87118f3a35dcb86467f80d2381c70881ef1bf617ec0a98e130276013c6fb806d002a19fc1098dff016e0a4c3f08e0b01ba382422f83db09060d6470783b1202a4492109cdfb00d2054c7098e11027601b400a822f0e22037423b82131c151c46708822f00d2381c2fd81531c26013c6fb8299053e37f470190d52086447a33fc0691c0e38440f78dfb0bf6054c709813b00da009c00a85cb1bfe1ae41178e0b08ee402406e8e0505320a7c1ea8dfd1c0649d486a8e0d0f5221fc4078df3244a51922e5c0691c0e054c7098e110276013c6fb806d002a02dc14987e11c160374704830d08be0f6c24183591c1e0ec42d590ef105a1254997828d80ae408a0f7c1531c26013c6fb829d2e024d9cb149359275237f40118df9204602440348e0700d6384406f80ff020237fc705827904ce08ec22f95e880d3054c709806903de172c6fc828d1bf65184b14428d9c22054c70990791bfe01a40808e0b0d720a322e5c1ef1c22054c70990791bfe01a40808e0b0d72031c9ac8dfb051b09ec117828d10621f2c43d428d83de38440a98e1320f237fc03481011c161ae41968481051a50941e343b9b0ba37ca0f7ce1102a6384c83c8dff00d2040470586b9065a04ec03680270bde18546fd827b045e07bc3e387cd220620cc10681c5038e37e402a82d380720a361ad83631c0a38241f38d9a83df054c70990791bfe384430a8dfb045e09ec03481011c161ae443d406982a6384c83c8dff0902384409d804f1bee01b400a80dd04ee0a7414c829f1bf637f4701822f039601a42f7820d22061f1c8d5911f1bf21ae48f9876680d3013c6fb81531c260a7c7018191053237f404890791bfe384414e8dfb045e01a413b832d03de382c35c911f0f8e1f0c881886322fe117423082d91c12383c6f98363102d054e708813b00da009c0a985ef0bf217dc6fd8e0726ce37f40f78e0b061a118c35682d31bf201540e693590072031c1a9835b06c60a347028e09079e367a169ce1102a617dc70385f91bf617bc16980c728c2086a169ce1102a617bc2fb8e0703de382c3568463061a17e46fd93671bfa0a1409d804f1bee005414683cf07fa100c7028e0d0b62126c6ce883108f21f2c8b98dff04760ab613382ac851b021497b8e2083df04046b941539c22054c1698e0b201249d470685cb1bf607bc6fc82291c5d07be1698e0b02a6381c2368e11201238141ea83550762203485781ef0b9637ec080806d002a45846ff828d1bfa4cdc86a428da2f20a341dc45cb8b96197c0f781531c0e11b470882d31c16402470283d506aa0ec4407810100d604ec0278df7002a4d9c6fe82850cfe4ea43b5832d0e2237fa33fd3671bfa3844a38946b1bfe37e411d82671629172e0a98e0708da38441698e0b201238141ea8355076243bc03586750276013c6fb806d004e0054310867f00aa073401c85cb0c3250fc3818df3213a5c4484f818f1bfe37f4701832d308519fe33a81530c4207bc703846d1c220b4c70590091c0a0f541aa83b121de0404035804f1bee01b400a8df92b0a1df433f97112db237fc251832d0d5e08ec49393a90f4309fc878477d9c220b4c70590092fc2) (ReplayFast.packedGroup 6 0x383c6fb9211212646f20adce13005205146fd804f1ace08b419683cf084638443e3823681ab384c037802b1c0e00a40a28dfb04f6013c6b3822d065a0354701815b2e1e4b741e78e1106563664294819f1c1d056e0a280150056381c03990e300520a8c70980d50542380c0378dfb04f6013c6b3822d065a009c2f7815b079e0ef419581650b2a1c0cbf993dd2091056e0a2802b1c0e00a470980d51c0601bc6fd827b009e359c116832d206213ec9878df30a3e14a47068e0f033e38441fb8d9881ab00ac703847300de013c6b38029028a37ec11683a080df00ac7038073005205146fd827b009e359c116832d002a116c037832b1c064c346fe80d51c16056c0da8e13201a381402180770e92384486385f921a9035606a8e0f005205146fd827b065a013c6b3822d00de0cac701802b1c0e01cc231845d1c26382404d922e836b00540158e0700e6056c70984691c12438c22d8029028a37ec13d832d009e359c116806f0656380c9868dfd0bde514486a9031218e1d2487b415b81aa383c01481451bf609ec196804f1ace08b4037832b1c0600ac70380732ff9035601481451bf609ec196804f1ace08b4037832b1c0600ac7038073002a118423784671c16384c704829f21c501be0158e0700e6013c6b38029028a37ec1168027002a05740af82d10a4a147c2948e0d1c1e118423784671c16384c7048e112ff60d8c87183f7053237f48bf90c70e92451c94c803b1c0a5884a22900c8057009c00a806f017600aa037c04f1ace00a419681451bf609ec116982b03de3842015c02b244a00ac037815b08ca11ac70480d51c1d056e01481451bf609ec0278d67045a0cb419340d581aa382c23a804f1ace0054871815b079e0f5cbfb84ae82b700a40a28dfb04f6013c6b3822d065a51fc7098e11053217ec6fe90d50f52431c4078749076600248a3402b81aa382c01481451bf609ec0278d67045a0cb46f9912b1c0200ac2f7815b1c2638440f7846b1c1e0d2c041415b805617bc0278d67005205146fd8df301aa382c13d822d065a0054a3f846d071e0f3c48293fd0a1637f4707847520364c34849402b805205146fd827b009e359c116832d00ca00ac709860108da197c8e6402b9be603547058029028a37ec13d804f1ace08b419682a3002a38442fd83e30cbe519c8a6913b1c12383c041802b1bfa4354863943480575d8439c86670056258c8e7958c81ab00a40a28dfb04f6013c6b3822d065a0f7422f982b01a905160ad81b5053a384c01481451c161acc151804f1ace3844362824707ea2d420adc1b5053a384c01481451c161acc23182951bfa024414d8e0304ee0334038832d009e359c0138015079e056c6fc81cd03965f9c7038e1103e2383c3b285ef077a085c0b28df3033661da0f8c04f1ace0194013819f09ae218c01d882905a5072e0278d671d7600a20a2c1b50052013c6b381451d760a74709987904ee0a7470982951bfa072c19681f12296084e408868283e309dc14e8e13009e359c196846d1c0e0fe47088e050e9a4a620e5c04f1ace0cb41e786550cae3824ab28e05008601ec3a887cb30f20aba0adc0410472099c8e0807a828b06d414a8dfd053a384c014832d009e359c70882470d5e05146fc87c502b6195432b87c71c1243fcab292991c09051601481b5053a384c708804f1ace091c038832d004e07340a296e91c0a4a640e58750828b0734014804f1ace091c0da82951bfa0a7470980db019a01c40138e090cae051494c8e0500c600e41ad83611c0e19cc1f18b4e836b00a40278d67036a381c75d81f0836b06d47058071002a11ccbfd80dc83e3013c6b39863036a382c0388e1100520cb40278d67002a04ec06e84771c265d340e5c7cb046d06d60388029065a0a8c0278d6700ca0054708813b048e1ae41fa80dd08b606d43da8e072026384c18a848308fa08847078e0905a21e2c04981cb1be60b941778e01276e380a0e5c50b03e25b5c002880f0ea602d20dac04f1ace38441fa80290d72091c24282a3036a381c30a83bb0d8a2d420dac5ef009e359c01490131c2611f434e8e0922c620343e597692fc9056e13c82ac805337fc0148e1082a7380c16c986a81a3010c1f48e7c816b0f74c144029809e359c00a813b005217bc0da80b51bf601c43b0935f1bf2034470385f71c2602dc14440d1851e013c6b3851d01a102d6014813b002a17e42fd8e131c0e01a614991d08053013c6b3802900e2230c6fd40298276013c6b38027002a01a40148235048209246fd8df91c0245cc84e81cd05ce433c22d82df016a4bfc70281531b8a381a0a9c47f0e5d00a60348e130276013c6b3801502a600a46fd8621039645e406e8dfd02b60a4404890d51c06440c863874900fe013c6b383ef07ee3814706947d27fe4d24707402982a601a4709813b009e359c00a917308b600a47038edd0426382c23884750f463824707830d213a37e405a834e861b013c6b3809307c61e2c05a873e8427013c6b383e30276009c186834f1bf242740e6870325fe38142848043101e1d4cc14402988b60a3c09d8027002a229423f83bf07860eec7058e0f042600ec81982150051084e0278d67051e04ec00a88a51c160fd4356830d30521d443a9887d1066194424d87070b4a159c70641538276013c6b38015042637ec3b0828f26be))) (q (q (ReplayFast.packedGroup 6 0x19443190f121a2500c3a49103000e13ec03f820d079e0eb42f783cb1c0d01ce00880191be600a406f804f1ace040c6fb818f30a500ae01480c9018e03043e44011803237cc01480df009e359c701819b002200ac6fd4011803237cc0278d67005200446ff81031bee01cc84e8df921a6054e0278d67213a577a008c073009e359c0088239045a054c6fc81cd1bf5004601480df009e359c00c8df31c06066c0088d791bf50046039804f1ace00440208df90293073401480c70431004600c8df31c06066c0278d6700ca00a406f801121a105160278d6700860522008c0731c0600646f98029018e024400180111bfa05146fc81cf02a605243a490c7036a254c6fd41b585b2082a0a9c029018e013c6b3822d043237ea0a4c02901be013c03b8d66828b01cc00c8df31c06013c6b38239028a37ec16c891a828b4b24039ce0300e6023c6fa8027002a05d206ac6b9055d01ce16880191be6066c01480df009e359c03290f121ba00646f98027002a432cc22406f839a4bfa015d00b1af100660398dfb009e359c80580731bf600ac863806f05a245fc6fe87df0e0a00a400c81031bee041c70580c7009e359cb2f973b038a14541058e0d0172455a039c04f1ace00a400c81031bee01bc1778e030c3a37f40eb82152cbd01be00c87df0052013c6b380731bf6075c380806e80e700a400c81031bee1f7c0398e070a52383c0c981071c16118428f8e0d0b62013c6b383f30056037c03280d502920ef45a48c3512be05120a4cb7518be197c0a2c20310c503560148019020637dc0838e0b0fbe01cc703851f1c1a16c42948e0f005613ec06f804f1ace01942f7930b1c12048c1028209166101ce0158805005200640838e0b0fbe13ec0278d6707ba117cc1583b480df00ac40280290032041c70587df09f6031c0278d6703ae42742f78df90eba443c29281c51c0e42e4990402b805200643ef804f1ace00ac6fd81d70e0201bc7068515211e443c0148019020e382c0818df70fbe01bc706851b1c1e16ac0158dfb0f26037c9d481c080df1f7c014804f1ace00640158dfb03ae1c043a481071c16037c06180c1004e0fcc29696991bf2381484e81cd05da4bfa015c749009e359c80580290032041c70587df01be013c6b3802b1c1a147c70383dd00fd00ae1f9807e80331f7c00c8e070a3e38340278d6726c21f7c00c8e070a52383c28f8e0d009e359c6ff806f1bf6108c3cb882d0056382c23085a521cd00ae3ef80191c0e14a4707851f1c1a00a406f81051bee064c2d381c0803337fc0378dfb04f6013c6b3822d0fbe13ec0398749100a431c015982b041a00641d9402b80e61d246ff806f1bf609ec3ef84fb009e359c1f08e0d3056146c0158e0e80e7009c00a815d009e359c6ff806f1bf608b43ef84fb0052037c16880731c1e146c70683e100fd01ce13d804f1ace08b4014846b00e6064c6fb932b303e02d481f800924d21ea2039c02901be0c9a037cdff0fbe00a406f80c1009e359c013801502ba1c1417282ed1c02090c0378749307101be0378e07009e359c6ff8015004e05741728e0104860bbc701827d0fbe13ec01480df00ca201470883e300e607cc706912f1c1e11ac3c5946880e70054013815d05ca1f7c38284fb0bde00acc30912f1c1d01be0278d67002a009c0ae82ed0fbe1c1401480c90a3e14949358e0d0c2e0f1c1e781f31c2100ae23588050052037c0278d6700ca0ed41db83dd00264cac28288628053009c00a802b1c0e054c014847f1c1e06746f9815f02a600ac703802908fe383c0ce81cb1be500a60158e07009e359c01481451bf608b40a981b51be6066c701801500e64c346fe806f01aa1d24863917f0292272a0dac06f0fbd035603780d51c1600ac703804f1ace00a40a28dfb045a0cb40ad807f1c0a0f3c1ad83c480df06d4701815300de00ac7038073009e359c01481451bf608b400a81cb1be606540ce8df51c1e025c91782f483970354705806f0056381c0a28dfb0052013c6b3851f0a52383470783f30b4a108c41690e6836b054c0158e070336067c1dc415381aa382c037802b1c0e01cc01481451bf609ec0278d67045a0cb40138015039637f40da8e0500860fa40ad915b0e92024c00890c71c12082c23c82d1261a054a0dac1cb1bfa026406a8e0b00de00ac7038073005205146fd827b009e359c116832d00ca00541ad81b521e2024c7048479261a037470182991c2607bc2f783c10d4e0f3c81841ef828a37ecc28865e836b072c6fe809901aa382c0158e0700e600a400a81b503de0f1c98680dd078a380c14c83c083df013c6b3806500520cb40a28dfb04f600ac70384791c1208b423f8e0f269a1f0c06a8e0b0902477470941cb81aa382c037802b1c0e00a40a28dfb04f6013c6b3822d065a019404893fd21e217bc87f815b1c0a0d6c0da93c3214a384a0dac04f1ace00a40a28dfb079e108a0adc04307d260a206ac06f0056381c0398029028a37ec13d804f1ace08b41968065002a11cc06a8e110276037414c8dfd0122056c87893fd21fe17bc94c900d1c09056e06a802b1c0e01cc23980151c2204ec06e829f1c06067c0cb8e0f0d3e37d206ace1102b603547048e130056381c239806f005205146fd827b009e359c116832d00ca005482281b5256a1f0c11b41b59c06066c0cf81911be6) (ReplayFast.packedGroup 6 0x5962296d5d719760dc4678451d88be4a4228ac18f0379143628d971a8a0b1b7c16282c32b1d135e15d960488475a14bb9898087930e342f643c38c4e25421e0c6ed0a1a18121dfc17502f606b42bf43b9a4d60f121d9c033006e524496183a287432fc45f3837517d10e3e4da8a4f026227fa1b0c131280d0d3e3459472868b11ac2d384ff075e5f042a843318482175c03e93df06f90cb6238842c8657119c2d3858e864f47fc85a91ec863b043c3b7431588ce4c7a187c65d26fa0c72186c1192cd50bd607b82f180b202aa177d26b07910ba63459282846308c4312862f169508ce4bb823312dd08c65a6863b16f9006600c945d046218fc3198d5a846351741748d60844b25dc4b78231044a36b2174c5d528ba57d2121c1eb04860b3a173c42b24710b6602480e303024c640b742d3ab7e176a157c1b321250836399820d0e250ab61568f871eaa089c6f842ad926e36ec1208f2c85430dd444442958d161ca2144c68f0d1909763449524841b1bac106947318b10926127831c848748f42ee423d8f5638b211bcfab1f1e0c6477d4217877a4f82106c20d0d221b2a106c6e71a7101c604d8071053a5422105d799149d081604d847b267900a60148e571c82099c72841f380ce01ac73641f183425dea0f7c1d514f2295429e8a6283af06b4ada41d583aa576c52541d58a96291a0e5d2c72e5e19aa037c07100dd06e615d81ed2f22094ca3d8183059906d609893eb09cd054e1c892e309e905263b88134828b3e0c16c8eda81a7115c061c0fb015102fe36f86d705f1020e230819f10c5020614f934080e7046484a404f81de1e82015c05324b100a60148f8d04d63cfa014c26d04d23cd2013c0f124a90066999933528a633b200ac05d1ca9004607496a8801f11349554007801e0b4400a8dfb003237cc0038029002242746fc89952fd1004600782d1002a37ec008804f1ace020c00380bd0052037c6ff810904fe09e40158e131bfa381c7088ffb103a17bc3098e091b8a4f5cc01400f802200646f9804f1ace001c01480df004e003c6ff827d0056380c7038e1107c65d2c9a293690e91003e00a8dfb000e00646f98029018603040278d67004e075c0078e0300e637f44ca82851bf2384c84e81cd0c260ba40a44073801e380c00a8dfb002200646f9804f1ace00a406f802703aa4d146fa918b007601040fa8df8801f00a40838e0b002a37ec00880191be6013c6b38007017a02e406f828b23b6384c03b8749001e35a200ac007004e0a1c701825d003237cc00a8e01000e00a4061917d1c1600440278d6701be485c81b874f010201fa00ac007050e380c13d950e802300a406480c701822dbc00380290182013c6b380150022380c13e878d1bfe382c0a9830f30763802008c04f1ace01cc170801122363802041c0070052013c6b381031bfe09ec13e8dfb1c06020c0398239002237e2041c0070052040c6ff827d1c0609e46fe827f1c2609ec6fd80bd017200646f9804f1ace00ac70380830e9261c4c32408380524cac0278d67020637fc0158e0707ba037c03f402b800e09f470182791bfa09fc709827b1bf602f405c802901be0324060804f1ace009c30a8fff05d20bc4ad484fb307261943a44007803237cc01480df009e359c00380bb010600ac99581cb1bf6429c1958c86810707bc6ff804f1ace08b40da8dfa8057001c02781ef005204240418e091bee06e470380191be6031c6b3802b1bf605143a48777218e07c425580d3017e384a0f8d03125ba13ec2f790ed1145020e00c8df3009e11a42338082828b37dc0158dfb003237cc0278d6703de00a40848dff000e06e470380df00ee051487b80051c0a4034a2185ef09f65d1c81b88a2805700ac01480c7302a013c6b381ef1bfe00a406f97290c1e1d443e581ef1bfe00ac00381b91c0e00a406f8fff1c2608dc70841b583de37fc003804f1ace06d4a4641ef800e02ec00c8df30052037c06480c70182013c6b381071c16072c6fd90a71c020d0c70187c91af100ae00380bb003237cc01480df0192031c060804f1ace0b4401583311bf500ae014804f1ace00ac6fc81cb1c164cac0838df71bfe08e4800857c839706e4703804f1ace11842318e0f1c2618543b2402b8052031c0dc8e071c2206d40e6804f1ace086c0158dff0c2a384c23186af27fe382c70683f713ae12ac4e241b9803237cc014804f08be11b42358e0b2656020e70980831c1d06d60e68029018e013c6b3821b00563aec6ff402b8052031c00a81072346382c709845f0c2a381a008c029018e073410d8703018603040278d67004e0b841748e0125fe090c70281b91bfd001e01480c30182013c6b380270022001c6fd802b00e60b8417482f11c02090c11e8dff1bf207340a4c06f03723812039c04f1ace427caef402b805600646f981951bea00440139344805700440038dfb005600646f9802901be013c6b3806521a2001402090d71bf20b440a4402b804e023c12e40078056004400c8df30052037c0398dff000e1d243a7875103961e643e58df7055e063c8d44007805600a406f804f1ace01dc0da8003000d072e3bb80191be6009c1a28e01242e09720dac029003237cc0c78df72656067470780df009e359cb4c807f1c0a607c1f98e0728fa3832003c0731bfe00ac00c8df30052037c064804f1ace)) (q (ReplayFast.packedGroup 6 0x1a8c12f4e27a0163f94802902f00320e7480d8ffb202631cc5d6816b013e3bfc7808e270872518c7815013897a0dd47e48eff02d6404c18b502f8df64fba80dc39d00323fecbd584bd06ea3f2477f9015062d1a1ea9e8686862f32046768ce5062e1b9cbdb50158e622b8a809c7311905402e6568731195540166678fff8e6233427f0cfe11fae15b477f4ffb99c21cc466f43a197ee2fa45f983a117e219fc5f54fe5852e097c0ee81db2a653f3e1cd93a509ed3f1665e95f119c117462e886e29f5733944498ca88ba324142e84f9daf4232f2778c5cf2ddd08c61188b5092bf1bf42cb82bf132a257c34d8ef09f1f165c2994f8d8d364e3a1c2c38509e13e1e08b815e9eb7587c0af4f5986aa0de27a4c2bb0785080e1608203064a0b6a79ac09f04e923fe31588fe9e4f0ccc1804f1b928606144b44f1988be0eba787c56b02dd3c267af82351f493c1e05880789df7064c0de4ee18b921a6ca684edd847236da2ecc5b90c4a176275dc86510de1f8c3e087d9037135763998cd8921b13044864b85970a3aec6ae864319cd3aee31b862b19c12e165a98b810c522e1226ac4d51bd650a47f34b358dce1bac59a4e898e623a063998b789cff1b7c36d86e10c3e569476e4e7d852e24aa26ad45b09aa378273dc2c105762f62286c50d2dfe5262738c397281d39b636b92c49caf45c416e4e518b8e07342f34e4386765dca211c4232d0a4a0a720c43b0fe500467e28fb708d63edc7898fbf1daa00446e74e379a96094c6494e29aa3e5f0a6accd591ce1385604b94aa9ab338a40c2817f1c292dfe6ac95f328ae337c3258b7e9ab33564676974f17113566a2a94570c7a2d4a68ccd59298e346271ac09f000d2616967864f9c660e8a009c9850026193a717c57708f658ea6fac5ab1be938963998d4c9c43380cbf68e1988c609fc35986849c271c1429a8e1f0dc21342708c45d0876125488980a49c1f1b2c38944d189a259e2706c29d0431382e26f834486fb137c026837c9c1301140c291de9c0f15042a58b669c0b01140c193229c07118c359849a9c033c6478a86011e1d37fe98e96190bd537f61fd92dc9afb35f40a64dfb88fa5ac26fcc0f307ce5f426e0c0991b8137de047918c9beb11740788123239537ce89487129b7b189c9c94dbbb05a0c021d2c057074936860d2977a9b3b2c443998b189b3326e40988a029b1b17247e74d79a0721ed26bbc09104f243c26b9d575147935a60f683c288ab1154a1c84509acf04c425d83751eb5356eaa594809a7307ac31e84d69a6311f49df4cf1aeee1b749654c878c5625ea60bc62b0411061e0b581872d1a169ca4a87ce96fb4e2c8404b6f835a05e25b4d6632219249e37e835b124e0f1a3c7c5bd2b71061e0b5968d0f1e061a597c16b097a2c56838831e962714dcb1d853484af060c12b4aa781c24e12527ca49026227e24d3c9a713dd291e9f59080943329544dd8131140925de49a906702e9198e93a84588ba71c142678597057e3bac395897706720cec4ca857f08fa4a241b593a10cc605d496a80332652182c2e997dd0d51269e4d381311431265626785971dd61bf49448532850f0a1c1418f5693134e2c1664977899e165c77586fd0e5653944b7c1ab1269258e778895f8a364a249734951899e165c15f8eeb0dfa4aec94485391de21a6ca7549378d160afa495c6db0dc25a82493c59f2659249639987311a5d2176090885c92371b7c36d86e126ba416c79b861a8f8b06343e24683820a1a0a48bc18d2ce11da60788768920303c471244d587b62402214c42909a923a60729730918702447a448bf81d65d2a45cc4632dc507ee0fd9092901b035c4064257832e095a3fbc22d0fed22de23288e88fbf0ffc3ef432f88720cba3d5c3f50f55054608381508c2b117c5b443298c2a0ca245ac0e12e45228601e9756913f13fcb6e489182fe5b4a447c40b1255222637e979e90ff3e74698406d80da5a5243dc10d238521e61629634903b065c89641fb83f65782406c3352b391fde151934a848b0914b0747f1860e58023f7c307182d1f8631f94de814f029ca58436586b60d9427b47df88e645aa3eed4092c8d1f3607b92aa8f930fe48fc41d78af6075a3e3c05f21091f160718dbc8f8704e409e806125bd1ed60ca973e8f6309a4ba047ab80820904c1447a98532199c95e47a587fe47e23d1c3d51cf51e860cf8f1a8d27128c34983bb28b10bbe36b86df05dd0a6e14d821e8cff16e431385410cfd1e761ad90cc8f1b165ca2f94eb25751e2e84886d921191a7631b869c8efb1bbcbb5476f84364d7cb3447658b0e0eb41e0476185665e523a6c59b24b91cfe37a94bb27c238cc14e89528cff19fc82b47118f7e09d2353c41523ce104a34fc1670b051a7637883ad2d811a362e092ca8d1316e4adc468388ee020233fcee11071139e31b82071efd0ede09884e6830f04c40c342098bb648f41b4415188ee46d203bc0e1007a01dc3a48777100a0234032819d08d6508c28590d1002e054410483b68ccb088c864462f8d364a5a2e6c5c90b9a098230ec38d0bc90da615d82cc85fb0bec17e829b06d1184e7ab83191ec5183e847962884934a0c336832304911836160889e8bbb117c24b45cb80920de4b8a80a28b5307b443390890fba176a2cac0bf0c3508ce29e94ee844b08cc112457d8a36) (ReplayFast.packedGroup 6 0x21ce482856f06d2253c63d8c7716765a3c25e8c7d17c223fc7bd8c208e8f16e416086ef040e18ac835959f10e51a1e91e8e7486d318bc48280190ade0da429f88890e8e152c4b386868e8f241429f888912c21a1e21184a905661b1a1b4cbb51fca0da47f287470ce61ccc5d8868717dd21463998c3486d333845db8bf71f3a07b41b4474797e24fe4523830b16951ac666a977918691a1e0f68131210220e441e886b0fb20b3416786d12a4d19ce3998ada8c4751ec96689928adf15bc51d436996fa0da22b7c73514650a86127866c83fb1cd463c4141a062188a00cca2b0282006435881fd196231cc65a8cb91ef624143798b4512b630bc15084b9098232bc4448423018e1d742b78cb723761a449cc85170c4115be3158539af0e2fa2150c905083a256c339868683fb050400c86b1146a3dec29c81fd199a30cc1608b4720ee0c0c1508bec83fb0dd40fe856f1ef630da2b7c90512ca12f42b7968f19c519ce2de86728d631bcc34582952a460dae1d3829703ba0dacb964687ad1e32da339c2c10dde223493088852b2115be2dc82c10dde54bc9ca453998ee07f463f43a7a4723bc4b614141828232b43998ca4862f1a4437d85c92eca14dc311414180320e747f285ff0a721bec3489399212651cc19a83a72b2e2ed431793990b0e12f40a08ceb083a15bc4288887062d050625e837521260cd49cc85870d2251cc0a0864104c62d3c20e85bb0ade3e4c4278253173217d616086eb1119050637d81410ce50e9e2e497652ee214dc1d3842c8a7314e45da45718e66331a29cc5ff0ae218bc25e853919d6339c2dd86870d6219d42fa947318762edc16094ad27211ac62dd841d236257dc2c388851dea30ec16086ef11191a1e2dd84bd06ea49440a088650dca1bfc3a082c1187514e62ec84bd0ce6569c0a085410dfe1bf429c8cc08ce71ccc66b45718ae218be65e8733196515c61a78375097a15c46738c3b0b720b043778b85216115c61a785710bb319043138b4c8ae312f429c873319a914e61ba85b90dce42c439982c118690e9e01b953a863718d45a54317a7222eda118c9050d161afcb6293792a6219ac91886d70529049e48286ff277648c43934019803232ac39a8ca480331a1c56e8019024e19cc0fec41d06ea12f4425853b286620e441a888720de57dcacf856e824f049c674873519ad006680597ab024e0e7400c86fb1ff607f46678ce916fe050620e8375028107f67ff81271ff607f431c979c83fb0dd40fe841d24a20e9c3588ea483fb1cc467541418e8e56241d34019803205047fd837503fa333c6748ced19ca12f4a638dbc83fb3ffc66184bd06ea17640fe8eff062e05f476b414198fe31ec63b8c8118fa10741ba8677074d049e0a0862f1126049c6518ca1194e32a425e8ad4824f08c40a0862f11260c6c3438add06ea050431788930de605f40b384bd109614eca19883520de15c42c3952329321a84b2a8035024e0f1c29c856295bb337c39a8cd2846305043178893046231c2449c6f32eea172494381ad112518be0a0862f0d36172437d87270e5206cc9438893a6061b8a317d00b2f56050400c817d02ce0e747fd83751dae18bc1ba8ccf19ca0c5c949462f82fa0dd476b8cc306ea059c2ec8fff062f21b441d886520de12f4a19857109ca14040ce96df0f0221849a384ad1fb905060a0836b0c5e050418b84b91126329c6548ad596863dec61688ff17cd224e0a083170972224c65a8cb7168a3dec61788ff17d1224e0a08317097228d41ba889319ca212c29d84e1107221ac949862b16a1224e1ba8231109614ec270907710720c0c43585d9169a34e45f945cf806656c2118cc7b046231ca18bc3172efe14dc3174317a0160c5cbd5436b8db258ec7179244862f050400c8fe509720e747fd83751dfe07f60fe8ced19ca0c5c37385b91f9242c419982c118710c6e65d8cb5196e2d1483b83031ef630bc5f482c1291d08c61ba8c77190231f4aea85d883fb1cd43988cda8283173c29b831b2afe10b41b581fd028231c46558ca1194e32a431285b917562f9c56a820983da04c410441fd8de61b8c34d94e12efa41ea0a0d57f085a009401b8141196231cc5d68cb515ae02bc5f481fd013e05ac7644141882e05046648ccf199657bc2ec886d104a224c6634141882e05041ba8add19ca212c29d9433107221ac949862b04612b761ba884b0a7650cc41c886b104617647d58cd4828355fc2168025006a2ecc56e93f9028202bc71a431ba016173c29b977f06352ed6663873319a117fe670852d8e66334a18dc5cf0a6e4014bd58bb500320e7425e85ff190233b46728cdf0a5a1b9c2dc8eff1f2a0c6c85845ff80320e747fd83751dfe17fc7f24cc38e62339a5dac6670cd25eac00c84bd176a33b46728cdf0a5a19fc2dc86e7198642c415b94e4976b00641ce8ffb06ea3bfc7e98fe320023de43008c7d0bff05ac80a45cf9c4e173c51585ff0d0f333c39a8cc68bff48b451a85ff0ce732ec39a8cb28bff0dd42ff8bb519ca212c29d9433107221ac73a8b508bff212c29d9433107221ac2ec873519a9173e713900b245a0e7480280191ff65eac32a84bd06ea3e547f08eff1fae10647f2831906363f2439286731fc616dc2e78285216259047e985ff0d0e5c927f2cc831e031ccc63c4e279fca389c379907b26ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7d2661c5ed0bca1b7c36b8cc18b8e0c04b14935f0d81253e2f68387129d32fead185e6996f1b1c65ac4a90942037243cc8792a1a3422658c63f29512d7e2a58b5f1a392d8631386412bba152c5b04b5f8c6a2d7a2ecc5d916e52bfe57f87e18fc232c431a8dc299631ccc6a44cafa89211ec65547e18e6657722ecc6351a910c6e3f085d90fc20c6a656c4af22d6041c1a84cab899232a6b8e81190b05329e94497de994b1ccc7144b21961e2c8257fd77915fd2d2e26486e286d30da45a543938726105402984f89947128c25580dc96b32d642a28b5c9903104ca74902298ff10ac35f4c7d86b6556a63dcf3309e531e63e384f690d313244344c3988e60ee2617c7331aa52ed677a848328e52e8e241829301b92bfe42886410c723a02571c73315fd262653b854514c1259e0ac8ba292bf30e488648798a8229322cac70305220a4c2ca4869aa8a4792428c7311c490c3e191830e8f7b21e491946d5897604c44c484e28283420c902401982823dec00c41b99ab6563200cc14120ee00642b7814103721bcc36a89110e9a0c841d0833d20f6260425486c68dab00640a0856f0372271436a81f712221bcc3a683210742132442587bd0d22424c83a978312751ef626496e112ee083c2c19253290106e60a080191d1e050483b80190ade05040dc89c503ee0d2419e907b2b965c040628089041d1b562b7801d02811ac614a8335066e1a2c174833f169919ce9ae82648a5b0c04ba182fa86d71a2c1b5829486431674a4c81ab289106e68dd93991e3a07ea0a0c52d19c2259c2b780191906336c5db8ae317ee2ed40a0832119d616ec75d81b90bb50c865718c8312ce1a2c1a781dd187633440b582e9084633142c484c10ce60c8c58a42e9856641f20a0cc8305762b8c5db8cad013e0c84675868b05d23344264895f0282339c2dc95470f7a2084a3d8275049e0a8c91c86c3082e5412174c34f1876320c2b582e886430aec04f85bb04a609cc35887b9064222040b3816b0cc2334420b938885d30c5c1748ce7198a16e43778589098241aa358c5bb0fce1fa443487bf110e177ca3d843d0cc119ce8498ce70b720b0437884c120d61b542c391a519d514b6296856f10a20b441a786730e6631e45d886b117de335c2dc862703da3aec2ed485190a214b42b780191e021ccc617469f882e1a7a617cbb1198e39ec61a8bef18fa07b4264830702ce571c63d8eeb0b0622140a08417185e335a428c52d0ade3c0442882d1069e51cc33a867302d61ccc5d886b117de335c2dc82bb26fd2146780852d0ade19cc0b588510e6631f61608bb117de0c1c0f68c7b272e430a63dcbb119aa35a45f743a78e6628ca174c68b0dfa131c17487272e5a0e9a0a0c68b0df617240a0976498eb07b418383c28dab16ec12986d498e70ae41e1431b8636337236ad4a50da931c637e85970e5530e60b59592986f5d4c3944c3390ca2204ae24c2f84a6264a104c597041130b60d1816298433084616843b08723962616cfad087e396a610ce5d1f7610f47d74c178666244456b4bf1831e010c8914be98e5655e43944bb5976a2fda5f0d7db07712ed60f68bb69353081c7514187830e26a2211c88908452ece3998bee975b03e40564905920a37025d5c9051c292e8e4828e1289a3241426847c7920a1f1a341c9050d0514164828504840b241410243b3920a0eca144c9050511108e4828422973324148714015920a00525bfc90525fd2df648296e8816f241405b4081920a02025a6c90523412d2e4829576968f241495f4b45920a38c25a1c9052ebd2cee482978a95bb2414b9e4ad9920a5bda56bc9052d092b56482968a948f24148704981920a260251ac9052d0d25964828e5492c72414933495b920a58824a7c905258522764828e22912724147774873920a45e241cc905267d19fe482930c8c5f24149a145ff920a4aca29cc905245d10ae48292308743241483240dd920a037201cc90500710da64828ffc85cf19d41919282837307ec5c24187826227c200cc0190ade061c1d095ce830f18bc00c856f074200642b7836903ba061c2ff82e7198a336c6758ae317ee04c49758839106a20f43df87e30fb206e45db42e78e6632fc66b8bef09761ba42dd82bb2f5e227414bc83b09250776345842b05ce241c0ee86d7052e0a521b4c62f0ade00641b483a18b2e4e64104436990e615bc0c3853f0bfe14e4168833321260e8415d83690e66574c65f867f0d6121ce1ce856f00321a2c49b853f0ac217fc3a388930e6632b47e28bb710e62b8a449cca52ba62b6c5d88873813e398a3a3d463015a03e436145398e8e33146758539187612ec2dd883b05821bc444e47478e66574c65f8cd7186a55a425d85bb05824e5229cccad198a08cc66d4369995a33146738ae30dda16e46b342098dfa258c4ca41fd8b7208220c3c9050032253c63d8c73030e2cecb478c79159e2e8c5f08c7d026239d4436886f10761f64975953918ea174c610418783fa320200cc905003215bc1b48f7b12225a3c4398187196232d45a28ad7185e32dc3158747098232bc444842309520acc361868b0a7232e20c3c8730ade0da47bd8187146921ce4398c72830f2414488968f030e2b645f68b47199607ac09885b9182d061e50489c5097a224c3a38bf319aa0c140988187148d224e55788ff15bd) (q (ReplayFast.packedGroup 6 0x3ee47b985fb1f8d35966b287351aad339e6748caa9977531c6738cba9e032d1c4ad92da9dff50341cb8f8b29ba016c05480c901f610d425b4ef18852256a627d2d9189e4b5a611d10918453bbe2de96aa9dcf133c37e8f8e89cb1b3c2724e7d8db63cdc73e87289dbf0e5c96b4ed7899254fca2449ad936215144d64ec980be07e2752c1eb2a5539ce16486cd0e25396e1168e5a9b3336645294e058e6630425c2c5bd0cfa5aca2cac0e11ce50a3e147859486370c6c5c24e0381ce3812079c0f31c05249e49395f88f6303843d843b3805e0eca657c0f1195d06fe07881be8a3b03a428e4ea3835605e268fc5c51a3d2176175885c8ccb132caf2427b84f61992741c06521a1367e22e8d9e9d030194980433180820cc2739c049249521ee01f887a8edf0a3c3b743b380460eca195c193065538960779848804f064c0134caf88be48a20dfc193037d2b768ea8adc99573ec47db83d11f7d322664485411435050e655842f01b2050c6574ce78e0e339a627c38b0acd1aee2a786ba8b3f4a0c2cf8ad6988357b4538464b85825e3a31aca110612275a316c62d189e3112316c54b0a8a31022f9c7310be618d43258e252d4a17cc731870b0c591c36631854b189118b62f9862d1c4a17cc0aa87070e661c346908ae318c604c415c938d06da3b2a313cd4d0c4e354a571c73115c5124e09884928c6b30bc31a8e809cc71ccc60a4e258be638943208e808c8f11d4b41462d8c5a191c31a8c2e9cbb0ae47134c518dd21bac6284c29857230a272dc27b1b51385e1c584588c371884a4d861b2e4e57fa633c6eb0dce319a627c541189d31e63138a5a8fc316f49bf45f38c9617cc63c87e09b4735ac2fd8aff9ce6385c6d18ede8c8b5dcc4c092828be71f8432587612fba02b409d84230e1a396c32587e12fba19140aa97890c6a1c1c2b281ef02aa04f41898ce11d66397c7b689e12222269c0c185f90be62bfc160937e9cb71c3409d864b0ec2108c3228733192a2bec6098d159a2a0a5c69547e18c8a1f82629c6e718a52d86a75956508212d7e252922b0716467c22c970f2aad17665b0870716be57742ec4e59a94226fa710c0f31c411e8623787a09cab017c01c4b2d8e662b221ddc3bb0b452cae19a8ca30d89085e380821695ff2a1c58d8b2d15fe2caa629c6e90dd6314a718c7331aa1389e098938c9c471ccc6094e1599564b626ddc54f14ed356e7418ee71ba20f9c6ee4ce9ac62372c1f18fb299a703eca834cc184a6027c7264c81827a001a57fc09f0262001a322c13b03f50a5eb468131052e1f5a0aacaff0c8a055463cc369255e0e4463c4369872217b20aacaff0dfe320432281550c66170409d96750bca557410a8ce882ab055457f86450dfe4abcad18dbb15fe1914b3a8c81024e1a5c09d81fb0dfe0ccc77a8cc10362168a0aacaff0c8a32041b4863319a61c1c2f386df0b8e049cb148d5b02aa045c34b856725b2384e2d18ef49b772d2c2f18c789ad31ba43738c0896532ca492b87269a3f0e1c2f24cc3ad6a483c350842c8c8b0ccc3224b51a55e426c0fa84d903a519165a88c810c8a330c09d92af213607d44ad81cd19b71bfc6dd8ef49987330c3198c81004a018c02a91d719021c1c2b24b5195fe19146408b510dfe3bd495781f52b4608546dd4b5195fe1704b29464586662bfc6618cdb0c661c1c64085ed072a25041e486ff176a30dc06390230c8a2d4266dce3315fd33162e093e106b65572661caff1ad2336c0318cc3027614140938697198a381a66dcaff024e1a5c09d81fb0bca1b7c2e38c8b1c0e330a093c13b0d7e049c3604cc39ad22bfc6408d1d027607ec37f83331dea330c1af81d31916347c84d8cda9a3f1b7c68f4cc38276330c031838712b6331468fd2af1b75330e66181b11a3d35a657f85e71ad22bfcac3813b03f61b7c2e38c8b1c0f347437f876106663bd406e8dc183620c026b4caff190204ec0fd85e70b8e322c36f85ed1a3a1bfc5da83331dea0c046dd81551a7241526b3c6ff186e381c3944ce383a6148c1804c8195fe192c6e0838d02760e541c1895b19c635a46b386ff06663bd47098c370a52146c06386451901384e37f8333250630dc703c29d060137066b48d670c962bfc91d86ff06663bd49418c37018e0a742f68dbd060214a428d9165082136f636f85e49ad3192c09d8e43111234743b080dc9acf192c37f8aff027617041de961d27c2085444e8eca9ab71bfc7934d39996a33261d086c68c97192c6644d1f827632d436390f308b1347619c8699277533a61c48ce89a330e5c2f2464b8e6204ec0fd873319b2192c5bc4d098b2e4a2a676d79714a5338e67189408c5b3a04316873316e933966a9854b1a3d2e0e06b80c505692d462b286a68c8b031c06d84b28c6718cc383904716a218d467246338c9619143198b8296b3381c5ac43698b821c0c09d958507360e24aaf836899d317041cd836899cf153c68c4c79acea04ec2f286dd0dae31e2671c7050b8648ec37183952c5a449cbb6847d0cd933863998a909917086cb14954c991332242a28c8a99bf2ca435f4cdd8e0a59f266dc5e52442179a660c13b19821794031895b198a0c02660c6df1981334e09d85ed0bce0e6c5a34cbf8dbe32fa667c6592cb617b2664ccc90c6a192c51b4cc9938a18cc4e94cc7872e4b8cbbb4cc59ca2) (ReplayFast.packedGroup 6 0x19d41e083432bcd04be7dd873313ca04bc7f197cb1c660eac384873303ca110466a8c351282081ca9c82b919ae1f543e885bd0f5a21dc3f782dd0c06235c125824d170a18140cd867b09fa0a9c404444187565f2c0f2812f1fc6336471987330a8e110461e8cfb19e654e415c820708861f543e887ef19fa21dc19186190f1d1106097854707565f2c0f28fe319b238cc399853b088230c456484c7013e222437e84432dc23184aa7878d18b2107471e8f2521f2369a220c1e50a7638cca9c87d50f5a1efc41187652e262bc4221824d15fa1e341f683f308822bd23b2ce33013e09cc222824d040e34ac2218d5104a63252222c3ed07e6111a1d5c12f0a76336471997cb1fc62fcc5f38ffb171a131c3998bd915722fbc44486fd040e027cb7083ab104221d42218a012a9e1e343c78c0d0cea10743a38e4688870b5c34592c7126e593a1d5c09f0a760eac500878d181a1074222412f9c665f2c7f1844317661ccc5528b9b125a2ec45e786070572081c38988ab115e22a484488770fb620fc09694af2a561fbc09781e10646006c33a92830e5a1d945e24bb38e662e52221ce332f963f8c22181e50e66181c6f9871311564224a9c8c248c0f1b9c3758c5e88872ecc66c8e332f963f8c3998bd915722ff460986eb013e081c38988ab115e207c43b83ab14021e3c2de86750c0a1b0c1d68485180e110c15f841d18190eae16b86c706da3ffa00dc20711521f6c45788770c0e1a741d5801a99b35f2c7f187330e622b8c36597d919b233fc60a8bd3013e54e415c81e50faa1f6484587bf104622c469782730e2625441278d3d202611167fe8444a027105c20e920f1f552e365c6854f1729402e3998b22a00b0c2c4f65001aa96050a165cf2f059652fc6244d5d9b7635727ffc485088d2fd660a854f17e93ff61f2844297cf2ff42a78be697e72fcc2a78c129ff73fec2a795809ff7301c2a38bee99771cc465d4fe599160c027f1c9410be51f760ce87dc962b05ac58a491dad6a4b1c12f80db277d246639988f8819b032c06640cf9a66350c6af88ed1a01033604c80c1019a033c9cd8918827f04fc48e4c658b921a6cb034919a04604ec04a891888ab1bfc63284550601198e85486629fb3499436390e50d4d2466014820f12313f5e37f80d7067630da4f1c9e313d50eee34883ba9fa31a6cb5a4fc9a3aa1a82331d0f90cc53f1e6698e789b57393c6d58d9c9f8b0314ab948dd8dfe23741804fbf94de1074522453382ee05f42994fbd9a02350c20e8d5e973b45d45ce4c33986638b27c6c73315492f06aa987128d431a8c35080dc9777016c97748998df61a6c7c687292ee222625dcc73119d90b9e3be82e70d11186633a92828c1b2efc5dd8bc1177218321ddc6fb271e53b4394861903660eea77fc73317a52bbe37782070c564ba473a4ae9866a5a42573caef15ce13045744c6d98da287a76fc731193131163998c4496bb1ccc5ae4d359a9e1cd46b04aef897a12ec5774c6d8a8a286a62bcd3518ae1bb46364d358dde1bc469a4d2d9dbe3bfa68bcd2d1a2d3eee3998a0f939e0c245074e318be61c4c455886703ce39d47168e309f73128c25583cd22de10424f1c9e50a8a278a7dbcf831ea6599c11190e51f492dee10e971103b25b0a5accb5916f62dac29e8b629eeb041c25744e7875a139a7afd23b0be53cf61c8923a9e6720348294f1b899e5392772cd2725d634fa70bc023015125d64ba8d5e8ce319c433586a320a514c637f82fb305a1caa01bc23106d600dc36b96c288a3491c22841ffa00607fc394445589a6148c228d0ad0e550e8e0bc81ab0a61030ea6e8059018602a422880c929a502d602080b485030a0c1408f74865b0b048364031803e00c404d80c12cfe115425283a2806f1a2cb6286bf2cbe00dc1964209932a1564104436b8d160dac393460d8b721832635c6e70dd61cc4635498b894a385a4bcd33b1dca1afa4bacc9d04a62f5a22bd4e308ad255e499825312ad23364668975131614f44bc4f178e6a34fa76ec4a901ee114a58bc731162d3a36520873314893a2e3998bd091bb44bc3954227844e23726f2cf33170d375e2b68de49b6b375c6da83f707d60fc46ea4dcfa6a23f44a008dce84af3e947828f9b1f9a3b0412b8e669cf33c6c4894e1d840e26d26f3cce1153135ae6b588dd07ae38740038de7030239e209bc10d026e591a6f3ce8b07ae3a326ebcdb51bae0fb41f28dea9baf376c1f98fdc96632cc43998b389b975f2c4ec4db59b6a372c1f383e91bd9372e6f383ef1fe12bfe2e385ea828b3f340a28f16844f35641138afe891f372c76e4489891e29dc2448a409ae7375c6d945438a8635ca794cf9d06a118d63988634891f121c2478a428a8755d42a145f99e5217e42fd8fb89e533d9c2fb8f729dbb3ed47de8dcc9baf3d9c1ee8f6a9b6b3f7c7ec83f51bad36ae76e8db51b5608b479e4edd9ebe3b747944fb3874e28f27d8c3d71efd3ebe3998b109f5b3c7c722826b1ead2d3619a8b4c8027066c0094fab8e621ccc6aa4f9d818e035c0e14f9597121cd45bd4f93afaa2a027c7c03f007a001a6adc0e9038113566ad84d49b9f3f449fb454394f2150c5314dcb9b9e372c1ec8dc89b9f0f849514ce999d2373c7df83dd1f6d3e2e978933b2a453cdeb7f971b0e553cce5ab841d16e13c9e14986a89e3b))) (q (ReplayFast.packedGroup 6 0x14665cd978717a113f615c82bb164d13861898350897f0b042dc848a878307b463942d780260b5c1e0801310a10f061a78dc31c0a1ccc5e68e2919f22be464984bf2c6d0b5e0098dc310a2004c16b8733179a38a467c8af9078212fe71b84be85af004c34587470e662f347148cf915f2027c2228c5d16f60b5c6a444bf813e46ca245c54109764832222d37903f5110e53a854514bd0f067148c112a5631721dbd23d11a50bf613f95fc83b30404b12413f83b219b2097d7db275d03360ac82fc817f039c708401380260ccc09f83691c6604bc09f80130e0e07bc5dc87610bda108c05f839506920332097ce33027e25040098fe328e62ed409787071e4e1aa47ce83510606089e398873315c6348413a8c14825f2ed477a86ff0bce1d8409796691a3a1b7c64582610602089c28d82ff83624e7205fc5e72cd2322c05f42dba0b624ac130803305fd04fe7198013027e14ec3838d07075655d214cc39b07123c020a1ce1525b24b7c1ae8142827f38cc09f4263ac2e37fa09fc13f00260ccc2f3876f069202fa113c13d1f363d4c7338ec104d627820dcd00125ad04fe71982db1282004c383813f06661bfc77a8bb506a206e40d38f9d186e110c2d183ab0a364b4c17b82c3043504fe4a080131fc604fc19986ff28e630dc063829d053202b40448029041e2c5a09fc01305b6250438383c104c6347419986ff1dea0d2c22183a3027e159c7e280ad0112393c6d583b72e86086c2768afe827f004c2ea84c707565d0c28d83010dbe0b142f48fcf0272363cb2d838912b604fc113937084c7098c80196568757131c9678c7b0755110e2648e1525765c742b3851b0a3200cc1628fe4878352dcaa743b7918226821d5d54b19ba04e2184d615305a0bda16dc13d0e0e15a44a08fe30bda0ecc7d28ec11b1e099471f89e08597203413142bf972a192c5f1424d8e6235720f0c7311dfd006e3b084228027004c72c801b200a004a00dc013060e0c244df40138036004c622801300360b2c7199669043a3f8c5ae81e115da2a8410381e51e55078600d8013057e07841268ca10a9e33ba0f0c2bf059614ec0f08e3300363f8c2f387610bda04bcac386df0dae305c1ca89110e521cac322905f1302582401481ad034e079435e8fd91ab1093600d8e3300260afc1658fe30e0e582ca9c81e50faa1ccc3d6882319665934222824c85af081c71c42cb8036004ca7d42bf857e38cc00d8013188e3f8c38988ab21120b2ca9c8b5c85971ccc5de42bf92823f8c0f08e330036004c6238713115e21dcb34821d163a300c50082070f1e19d45fc8ab3171e1d1c04f8e48825f1d8495585ec802704bc2a5801b002607843838c4b0ec20f04316427582620afa097c12f002638cc7f1827506da17b215fcf4329821c4a13ac27511561c4c36686e71c4e2b2a13ad089106e0edc2708a872bd62a72097d7cd0027006c00986eb03c238ccb34821d1fc60b2c38988ab106e04bc16b836d20ae50cc3998c07126e3032097cfe30dd6006c0f08e332cd2087400982cb0e2622bc43b88ab106e280413a82bf15722af45588a85155e16f4adc958306de416409742bf84ea006c0f08e332cd2087400982cb201628047118fe30dd61c4c45487db115e21dc4558837103e081c2de95b90c0a19d403582bf06da17ac36b872906461df43998be2857f19d482b84e10da60b6c1919283057e2e4213ac01314023f8c375801b03c238ccb34821d05961c4c4578877115620dc2f387610bda1b5c1b690572b0e305c48887290c8a19d413a42cb9c663f8c383854b180a2ae45fe8b2318261d842f682072556392404f8b94857f415c2708bfb17d624e436984bf088e0b7416d96f10916066c86e91d284eb30243c78b1e802725043758fe300261c4c45590892dfa33847f184410dd61c4c45590892dfa3e32009c2b90dd60784719801b1fc61c1c2a6854b0a8209d4a64853f15b633545a489612dfa081c2de84230faa1f3c06f88770fb62e143c786050fde0b7433d801284eb38cc2f387612b0e16dc36b8c1712221ca4322867516ce2f143018d2a83c3006c7f1873103c231245ee8acd02621b2c38687131156422441b82ca83c3006c38381e11a4107a62de88d683c31cc44a08ae31cc65bf439987d516f233fc6aa87bf17a6027c0f2939f04e504be33a8ab5057e2ada00dc3691f7604bc1518fe30036078439981e91c660acc1d5844304ea2ec4497854708462f12221c73318620f064a5842284eb0794a9c87d50f5a1efcb1c8275040e5c4c04f8cfa87571ccc7fd893d084507a639887332fb22b8c0f48bd319fe54e40f2809f04e31c443ea41e98e622fd20f0c01b025e3a2415987331692247c211854716cd006e221801b025b1ccc5cd401b888609c41d5812f1fc61bac15c8713115622bc454908910ee1f6c41f87330e6254ac552892f125a2ec45e981e903c204b471982b3179e108c103801b178a1fbc33a83ad0646579c1e0444384e20eac09782a31fc607942208733187a2b24719809f0c0e2f0413a44418dd6598ca9c42719f5e3f8c7448e33166a1c4c45587bb025e0a8c3998a9116aa027c138824f08822ddc1298b3c88831a2cb5a43ab9766402c0978733175a3f8c49e8bd915722fbc5fe86eb013e1c4cabe88af115238cc1598877107e108ca388c13180e081c34e83ad1c8a) (q (ReplayFast.packedGroup 6 0x2d241858bee85f70b6c2fa8a3c85b70b6c17d869f93f6111618589ce85f71ccc16dc6c30ba61a7c2fa8a81079e1b0c37f874d03f60f2c68e85f506060ccc17d834f13d6150c2b38a6314fa28a416d844514fd1b563818ecb1c66331403196f48d8717d4502869f0d4a07ec2fa9473069e27ac53789bb14fa19d451488e114fd1a962fa8a80888b0eb4222469f8e6217d4bea466d8dd21b9c695463f80c600e2135c26b1f110bbe17795f90bc90e662f285e700c613421c3c3870732256a196c1cd065918b629e86d48a8304c45b141e7978604c4555407180e217d42a08b250c5a079c31597791835079e2a0862d00e217d45928b9703ce0d3c5008c1d28ea30ca2a0c5f50c5a01c42a089d90c565de453e45418c5a17d403889eb069e1504514462d8bea01c47c9460d96422c3c0f38b928beb1be4a8c445788ae12b22e6c7351361029e05389bd03d6276a298d54b06c90b0e01982c30a61150653f81fd137514660b58c0e89af3d6c830815e897f552c332448b976a384a17dc59d1de90b1636e86e10f7907f60f6874680e3246403840a783da56f2038c07102aa5f3c3998a7313ca26c452581fd143d01c603897cf28e619d43998a7313ca26c45328a1f0b721cc40b582bb14ee4dfc1a78a7480e31c1c2ea830309921bfca3983331dea16742e9886905a6313c7c38ca905f60bdc1628ef100e21f0c0538566888b094c7cb444193a60c2c4ff43c18b9a416c68d432dac524d7c36142d78b365a2215fcc170e51093e2cd86a5271d09260fb82d6825b3eec09642019c921804732412d8ede04b42f9863f0baa006410081e18d165492096c1e1025a146448881e1049216ec3b797cd049e5ed43998b9515722f8c73d82bf181a0cb40b587e726fe17d433a84c105d2108c60342bf849e1ccc26482bf11561c4c29d92e1132a3fea15fc7e511060afc34f8992849f1ccc2208b9484930784124812d849e04b4bc38fae849f56ec39996108493078448885bb0ede1754be686eb2f6a1ccc5ca8bff17c6094c73d848b180e108c17486751c5230ca0f0c24f088a3eac3b781e103da1cc439997d90e2232643a0952b07821f3c2e4869b0fc6241c1248898888b5ed4127c445122212fc2a0876f0a961a2c36c86d70dca19ac336824f09ae1afc22484f109ee14ec095873316d22e9a26bd60305465b1225fc76f088a28040ee854b0d161b6436b86e50dfa19b4127880d04be008c01994d91ff61c4c45587e50e660cb655c8bd917c60cb46064445888a12fc3838fab0e621ccc5718d2104ea0f0468588f52e22319225fd7b5088b244426b84bf088a150674581ed0e6607ec2a0444592221dbc2ea862d0dd61c24387868b05d2108c222960904ea1c4c5d2860d11551c3e15c86eb122216a40f6873311560f0c389868b05d2108c0fd8d1519111c260ee876e8c5b24443b7868b05d2108c3168275188912fe488876f14025f34375868b05d2108c222873317fe2f8c60384bf1825135e26b8b2d05721c2455481ed0e1d1c2626b8b2d05721bac3b7873315d62a94569870903da0974a948df28efb1fe48e5476f8baa1b423b2c79103111d1e75d8e2c8e830aec614470f92f61ccc57e46d183ee0b4a26bc73315710b4e169801305ae135c1858e0489af004c6e182d385ae135c18582d32f69135e74482d385a65de436842d385ae004c26b86d105a61ccc185870f15222c4459e8ebb16ee0d3c74442d3a8e619d426b87331c521c3c5918c13172a2ff455c88650dce16e404f887121320b4a387ce2925da2dd41858c128c7300dc2f946278e6629c21e0c70f0e625f645e983c11aa50806399863902aa17cc3138c1517a6318c37d91750d3607b4375830705725454100872929f21f3a388c73119321b2c31a8df28e132b2457d8c7515491b4ebda830b1d111b467dd82d68d1318ac34446cf9f563592358c1db1cf9132e1828ea4870b132c1c2469d9cda423230dd6070c35186614587a08c0f03c48a945eb86ae367a2a6c33319b5152e9bc86b086630fbc19842d9831a0b622a3c4c7217d0b5e00984d705ad146637597cc89af1c1c0aa85f3006e358c5ce869b0b925c44336403784625b1434582b105661afc5cc8337234a167401b43178a9a09d216bc2d7062e51cc26b97b51d1207ac398873317a6326415d95bb07863eac34d8d5289af0d3cbbc84d720163ebc0f68733167a0aec2a544d7869e5de477a858728e619d426b81eb0e6614642a586d10da60aec6428c970a8e46c4647454bab760f0c6a845478ba65de41a78c8d0dd231b47184519974e3d245e744d794022ecc0f38c330e6611061298be2862f0b5c18b97b51d121c1c0f5851906461cc43998ae32fb233fc64c8bd30882135c861853b06da0dd40b58d2125be34f228cc1eb0e621cccbec978705723eac1e1902f1aa50c5e16b8547062e13f47d781ed2b761ccc1e18b77088a2dd218bc1eb0e6658444bd83c305921f543ec886b0f7e22c42ed85e10b6e1b24367836d0e2614ec28c854b27320c5c2cb92df088a345a18bd3990b0e424c19183171a76325c6308b1515f9152e2a08cfb15f65b0c04f824f28f5146628c8445179d151e80582d71766079c3998be317fa2ae45ec8e7b013e1bac2a38c13088a280412995c08a8f16e473a820715de21943ed88710e820b741738507180d15066308c731aa1) (ReplayFast.packedGroup 6 0x3ec72280df0556129e40d8ea085570aac3a5875703f23dcc0808db301f639140828f0b020e3d7406f8685094e2a8421b8aa5153904660c08ef3023250ba552c74b0eae43fc6d9806508222d8480386671eae35dc3d886eb030215ec7794a9d820e040454e4aa19b4a4fb41348f1f11d31ea47ab44a78202041c54e83630ea21f2c0fc8f73020203ec72281071eba129c4a28dfb11d23d5a342c74b0eae04046d980fb1c8a041c7ae8f690d0a3d9c55083f9128a3d9421e929527c64fb413485d51e3e3b247ab468585563db43a4880503f23dcc0808db300ca03ec722808d020a3c2c0838f5d08ca5b5c71284ff0d092a860808db3020e3d743fb89c48557037c08380fb1c8a0414785810103f23dcc40c8a8f1d420aac1ff8a9d928a2712547c74f0f32206e0c281ba9033064c0c886859ede16563928f6285573d9c3a787990e921ddc0fc8f73020236cc03281051e1603ec72281071eba037c06282ab08ca1bac7b4859509f6146c76787b5029a19a6779810b290d16560eb920b1de50aae3a4880521fe023471288751ec63d5c15584fb0e4a3dbc23585339f0e3b3a155c3af244e5b5c1a98f651ed211246fd41f9820236cc07d8e45007a037c29981f9133a01e40fc8f6708da0aac7b781071eba09fc0808db300ca03ec722808d020a3c2c06f8749151e218c0c68ef283f307e47b682ab1ede14cc7b281071eba09fc0808db300ca03ec722803d020a3c2c06480c50a2e0ffc97983c52ba240c42f783530ad63da4234843d0f3e107c779881910362a3c42f875f154e1a141549294855714cc7b281071eba04046d9806501f639140828f0b08de064c9dc90ff25323dc20fcc5331eca041c7ae827f020236cc03280fb1c8a00f404681051e16037c1f68e850e9207e47b7846f0326218a0fcc0df020e040407d8e45020a3c2c2998f651b6600f41f68e8505561d2c3ab8f5d018e2a3c77981810b2a1ec418e8f691eae3a8495e805f0cd217940fc4a8f8e92041c7ae827f020236cc03280fb1c8a02340828f0b01be2a3c71288631ec6063c548d7eb1d9d2a3e23684691ece3da49d697f5094e45d496e4899ac2e1f1a155c7510f963d7413f82aa8a67041c7ae827f020236cc03280fb1c8a00f404681051e16037c2998f6708da2a3c7b683e11d0a1d243a88e2510c61f2c7b18193031a063c7b78ef31d9e2264155cf1f04da36fc1554899823e030492396590e0a0bac44c8b7e951f14cc7b3846d020e3d7413f81011b6603ec722803d011a037c54787f71d052a3e0828f0b032606340c78f6f0afb3bcc2be8ece9517146c7674a898fee3d7231fd4151d4114ce0838f5d04fe04046d980fb1c8a00f404681051e16037c06480c107f20d6cb93903b09f614cca3e851f0a263dbc767846f03263a0ca168dbf0216074c31f4533ae4e0fe4064835b207640340838f5d04fe19d40808db301f6391401e808d020a3c2c29992071d9e2a242348f692dda5592544c18f09f60d6c06f80c11d0650b46df810b112a18fa299c1011b6604147858f6d09f6041c7ae827f00ca03ec722808d01be03147b785a708de064c8f795cd030215ac2998ef2950f3944706450f8f2603ac287426f84de4422542c071025a5522541cfc90d5109c6154953903ca09c2539c4230d160ba2272c83b09c928b64d9812d1431061e0c38a2c941306cc1a18b2a93cb15ecb7745ad81c616b24d2c6dd0dbe04a216dc4c105b52686011924e932b024491b49938d5a125a0f3c1e7172d25feafd896692f7159c962856492cf2e045ed8bd69207240c0388a0892c70ae41038e572a711bd62e086f52aba254c06d829d078a52ea429c25310a644324b0c5d50031255e0f28e2a92970f7449ecf8f00f105760af896302b924e699c86c0925f091c1168f7e925b1b8c0e9812516f924ae074807e923f247c8d2868b08f648ec35f86c1277e167456e491fa99e10bcac6847d0e59103e48f85e50b8a170ca79840e923f48eca7542df853a5d0cb2482df1cfd2466035809308ca43c213dc117233a1f1a111c0ff06a1071e0e3827b04465eca483cbbf2a823002470c1550259235e66f840e91a736d49318dce91832f841e248af93d6094c51446058c5616e430248998a4614ac0e948958a4e14840e94883887e405c284487581ca35da41fc45d087244da2eec3d10bb911ae3bb88050a1611ac4bf94229043010c03c97a301d23c322e7c5cf03a5207e0b0816300423ba2406c1a5034e52623f7c5a714b11f9635e8b428f8736d4afc88948f7b26f44e189c1138e273476889d48f773f14b1547ad9c3a26923d0c5631b9d1e3e06392348f1b0a6cb80907a8e8f2a545448a8f15062a2c7688a868e2301940358dc88e1f4bc499d872686131bfc19983091de91c261cb85ec8e07503400946f9af3627aa162c6d905891bae7b3846b1edd1b0e4ab899a80e301c47bd88c712160c2c46840d381a612b2352cb03193a350c7de897502d63bda2fac55f210d0ef689f962920f5033636e85c50e0a256c066803885b716248d84215842e08541de94ff29d2259c44e42c38bea27aa038c2c30d3e01c2161c73300e30b0c038801b05b517d6522813d143202b471a89ba85f74abc8a142c38bea29e439a86a480e30b6c2fa8071060629ec37f947306663bd416183092c523b2c71992af11390b6e16d82fb0e66)))) (q (q (ReplayFast.packedGroup 6 0x3240828f6b0b563c2c2ff8e4501fa36cc0818f5d05561fcc2168758801b04147b585ab1e16040c7ae80c5018e03242ff8e4501fa36cc23082ab06b210ec0068e410eb21d5487787f92dae162420f400d820a3dac21d82ab01be031c13682691e3e3d5c95e8655084220543fc90ff10522284154849680033dbc0008f670172391418a8f0b01fa040c0ad800d1ed1056e07e8db3007a040c7ae815b020a3dac23082ab01be057424a93cb105636fc3ab87f304d223a20aec1031eba03f46d9808d00d604147b584610556037c06480c5018210dc21f873927423d947ab835d277e09e4217865504b21ecc87587b721fe1d8c9d880b503323b3c0318ef3023e057212cc26904f201ac12c92fb038a3c7c5be842d10ea06640ce8ef3023e3b3a216d0ff0ed50c56046806b020a3dac23082ab01be064c18a860721e2194c6d980ff017e3d7218ac15b020a3dac23082ab085a36cc07f8f5d04f23d5c03d882d105643bc40987570f563da41ac843b2dae0c5420f850b10b73bcc2b5885982fa3b3a3d5c1051ed6031c333873927da4af478f4739886e10fc6fd835d1ec910b60c981051ed6118415580df0192194c4168859092a10dc21d843f1ed23d9443093be82b704147b584610556037c7b9815b1eba03fc6d9842d1ed210ec24a85918ca620b2216cf7302b63d7407f8db302063c2c03582ab020a3dac2168591224a18fc416459182b63d740818f0b032603fc6d981051ed6118415580df019219e44418f650ca620b442c84950b2210dc2b593be8ca70aac31fd0ff116910b67858f73011a04147b582ab0c0e09163568f7082b7023403581051ed6118415580df04fe03cc4148863010637dc0ce8f6315223bca05cc0011ece01ac7b782ab020a3dac07c80f71eba3c2c05c8f690126056c7b9827f0d66181a0adcf6906b203dc78580f91eba03d46d9806b020a3dac7b784610556037c33a815b1eca363c21b84951bea20ac13e88131ec659ecb9b8ef282b71184021883f08724f2c416882b1bea091411c87ff102609e41bd8c33065d02fe35c8f70816b36cc6df80b51e3d02e607b8f0b032603e47ae806b020a3dac23082ab01be02e43a4875321fe20144198d77017e12540798f5706a610dc6fd8f72817303e47ae81051ed6118415580b9103d02fe15581051ed603e47ae80f31ee6118406f8495086e4e8424d86ab01ee3c2c0c980f51b66032406283af113613ec28585ef1d9e1ce47ab88c310b616442b5963b085a1b8c01a86ff02c902e607b8f0b01ea36cc0828f6b0556037c05f80f91eba032413e827f04f23d8c7b98f570cce02e42178721275d02e607c8f5d04f23d5c13f8f7301ea36cc082815b1ed500060828f6b1ede1184000863f1ed20d8c05c8e4501ea03e46d98f5d04fe09e403d8f731eae20b46fd90ff02b711343d48f651b7e056a05ccf6f020a3dac23082ab01721d643af90ff106601ec7ae80ff0ca502e67b780010c7e3da41b180c1017236cc07f80fd1eba3c2c13f82791ee63d5c6fd8667086e41249f694151e3e3a84bb381cf1ca902e631f8f69017204147b584610556037c3d587490ea6215c4198495086e14dc430c56b0b211eae15588b48c7f04147b584610556163c416882b21fe204c3ab863f1eba03e407f8e450ca722d46d9463f855604147b5827d04fe09e47b18f731eae194c722843b27da3c7c0e788611eca018c3b58db301fa1eac31f8f0a90c351042b5856d1d463bca3d5c0c901820d6c1fe8039078e40ec30596168ed71fdc45046539eae04147b580f51b663dc43d594831e3d163e15581051ed6037c24a843b1c8a03e440f8f5c800304147b58f6f08c20aac0008e4501ea03e407b8f5d103e36cc78581051ed60aac06f80bf80ca20b441490ff004e000c03c407b8556041440f8f6a800304147b58f6f08c20aac06f80c9011a00047678067033a218c3b5882910c2125421b843f08763d947b485370ad6163c27d8501255a3db2000c1051ed63dbc23082ab01be032406380c100023c2c07e86531b663d7401e80bf00f61d4c419881fb0423dc205fca891b6500366d9803d1eba04147b584610556031c21d80bf279609a46df90531ead000604681051ed63dbc23082ab018e23cc27d891b0ff2009c0328001001a36cc07f8f5d103e3da421d80bf084209b413486551e3e4af47ab481f80ca36cc818970f0806207c7b8871d02aa261a48dc2ab020a3dac06f87491052125421f843b1eca3da481883fd2e4636ca479cf6f032602340828f6b08c20aac06f88f310c65734414856b092a10dc21d891a855704147b582ab1eda0fc61f88f7091333a84289c1191ed10aae1e781051ed603241558f7107ea0f9c6d98f6501fe03d407e835b255a51f47ae8e451e160f1c27d851f0a263dbc35c85ab03263b3c0338a8f04fe3dcc44c926e951f04147b58461011a037c3a195cd086e10ec2b5891b8a6e3da244cc2791eae1a6c48d464f830a48fcb4d42ab879e04147b58d731ece0f440fcd65b1ec9041608380fb02023d747228db3020a1fdc553410583f23dcc0808db3020a3c2c07d8e4501be030415583cf10321a147b68a8f1d422a9454e84ef201a0d6cb9380610c22182c327851311312a966d98f6715430f8c7b84a9d9eca206e1f78f708d0b0fdc7b842ab83f23dcc0828f0b10321d3c3cc81051e16) (q (ReplayFast.packedGroup 6 0x3db2001c2ab020a3dac06f80f501f203dc6d98f5d1e1606440068f6d0012000c109400d8a2e05747b340098b6244047424001820a3dac00080b91c8a01ec7b280730012118c22f845d1ee63d9c7b485210a4e11349d14009817239140068f6d001236cc07b8f0b020a3dac2d880f91eba010405f8d90808301cc27d807b1eca02e472280f71e1600246d98001020a3dac0608005007e01047508f1f02123d9c28e8ecf0a56148c13d410980e613ec05c8e4501ee3c2c07c80091b66000415580df0a523b3c4a2818f1af901ce03d8f65001a3db40048db30172391407b8f0b020a3dac2d880f91eba019400082ab01be031406081091ece117c0ad8f7304fe1acc07987691b2220a47678003007e0104712886302c63a8478f8f63031a045c1798ef3233a1f1c2bc807282b704147b581091ece117c05c8e45001a3db40048db301ee3c2c07c8f5d00020aac0ad8e8500061654109c06503223894287415b820a3dac05c8e45001a3db407b8f0b0b62000406f874f0f321c9411f8f62821301ec7b280091b6602e472281051ed603e47ae800105560d6c92b85ef1ee2251435c88bf0ea221f4084407b801a3db40048db30172391407b8f0b020a3dac2d880f91eba0aac410874f0ea61e64419807b0176356a05cc2130182032400080c702b63c2c41c8f5d001236cc0068f6d055604147b588b51b4a1d4c136826910663c7c7ab9181257a3dcc33380b904b711747b442138182032400080c702b63c2c41c8f5d001236cc15581051ed610dc21d843f1ed23d94b83865504b63dcc231827f0d6622d4109874884b710dc00081051ed610ec7b4843f1eca0d744f28ef32e0e195406080c9018e056c78588391eba00246d982ab0e723d5c13c8269062a096c21687b2862b0c641a08f6282b700246d9803d001a3db400082ab020a3dac2d88e850e961d3c3a987570f3220cc3e28ef302b63d9424e843708760c5224ec2ab020a3dac06f80c5282a028c24a8ea108ba144a0adc0091b6600347b6803d05563a143a988330e961d5c0828f6b0b620004062843f240620fca0a8898823304647504009801a3db400082ab020a3dac06f80c501ea03f47228f0b0b6200247b2843f02b606140c08ea11de604640398f690ad611743be944082b703d472281051ed600247b2843f001a3db407e8f0b0b6203fc7ae82ab01be480c3af8833017e1272004c0091ece03fc7ae8001055604147b580c906b60ff4b2083c50a423dc493786b90c99002607a8e4501fa3c2c0068f6d000204147b580df0182056c7b28057001210dc21d8f6906ba38bcb83973513ca15ac7798181031a14cc0b7810b022a1744767852b305914ce2d88783218100260828f6b08be03f478580f51c8a00347b6800105560314657882d105643bc4098757282a3a8416c8009075e13ec281853285b303d472280fd1e16505475080df018a028c16c81810ad60be60398ef282b703f478580f51c8a0aac0828f6b087e0124657882d21de1ffcb6d8f592d963b3c26d901f1d41003600081051ed6037c0068f6700d6117c0ad8e4505f203fc7ae85911eca10fc3038f631ee21ae42ee882d21de1424328c7250bf119363628a3a8c0f03f478580ff1eba023415581051ed6037c13e8191017e45722c8d0a905f3056c72281051ed600347b3845f0002032406380c11b66096478588391eba0be405c457789f6185205acf5d1e3e02d488e93ec85f303040648001018e00347b3815b04b23c2c41c8f5d1b663914155842d0002056c0828f6b01820324063800d1ece096478588391eba20b417c848d0d8e251483b873317110be60828f6b001a3d9c22f82ab103d09667228db3020a3dac22f82ab01be194c3cb882d04b23d9417c84950f8a10dc21d83b99de60c56b9c8f6885f304142da8f6a85b3037c0629415014622dc44c425988be10fc89e415b855603d407c8db31eba056c45f8f7082b704147b58001001a03d407b8f0b01f23d743a4875110221f2c0ad8f71128a447c7b187251ee617e470c415d89f6146c28e8ece82b703e47ae810501a302fc7b5400d80020aac0828f6b28fa145c7b28f71001a391407a80f91b6625147ae92990d721d44068887d1ed25c3c2f781098c9a2384328400d819200047b8947d1eca145c15581051ed6037c21f800d1eba040c07f8f0b1b6616440a38f7302121c7cad4414788c6264a084cf65020a3dac21f809d1ee20004062926f0c2204242298fc520ee1a6c392856b0af217cc17c8ef319ea5c8461f82d9028e3b3a084c5771f890036000947d1eca04147b5843f013a03247b8851705560a8c35c800d080636cc0848945017240a406884631ed23dccb87857724dd003697883b9147618443624001820a3dac06480c5018e3dbc23080010b563c2c07e85ff020636cc7228f5d001a02e615581051ed6037c7b8876b0d724c52006c001001a3d9c06280c7019204147b58f6f0b563c2c2ff8e450b4a3db421b843b087e3da47b294eb255a36346fe400d818a031c06481051ed63dbc2d58f0b0bfe391407e8db3007a040c7ae82ab001a3da405c848d02ba3dcc13f815b0fee36a20adc09f128a1b1454b40b9801a3da406280c7019204147b585ab1e1617fc72280fd1b66040c7ae8461017209b41348f1f1eae1ea495e8f730caa09fc359914f23d620c205cc0c5018e) (ReplayFast.packedGroup 6 0xa1c89a4103a9321cac37e856481eb068c00081c2817f0a4c23e9196817b0fd47b840b999da407454040a581ce3604051407b830607c47794073a90a3b3a02cc46308c23dcc51a8f6e80a700048114049887e172a004c001248242a47b28ef31d4244bc7b780050816100c7b58f670012057c0b081af29e100260bf84fb0c2a202c3cc81be800b00040444003a5123bca000c0051c8a03d46d980f91eba000c7b780491e1604147b580df001200047ab4009832616ac23085931185000600080c700b100160018f6f00923c2c0828f6b0b56118415580df00a612544178799037e001475080491e160024062818105f1014e0828f6b087e014c7b24005820a3dac0018f6f00923c2c2d584610556037c0228185000a3d9402995e30145014e00481051ed6032421b843b277e3da2024c0010192031406385ff020639147ae8053009101660ed825e809301243ac80c5018e03242ff8e4501fa36cc01e8009020a3dac06f927b1c8202947b28f69086e4efa024c0c5018e03242ff8e4501fa194c6d9400d84be3d5a004c00300021b842c08001018a24d2002c43f2bc6480a001c0010556000c0248f0b008e00147b2800d1b66010c89180731c8a012478580091de605fc7508059209a0002004c0051eca0aac0828049001a36cc41087490ff200047b580c5024a4254a43800880e700147b282ab020a01240068db310421d243fc8f0b00023dac0628181017a3bcc7b48125212a00562b59440801b01247858001018a03d47228015000a3d940828f6b01ea391421f80ff1eba0aac901875f106622e47b9872501fe01241a8400580923c2c0068db300ae03d472280051eda01cc204947d01fe000436f86db05560d447b8861f0ca22b7a039c181030a3bcc75084ef292d00160068db301ea391400080491e1603140028015830224d47794005801a36cc07a8e450002000c0248f0b008e04147b591ff0f3620cc002801506b60d747b38f69087632ba002c1051ed6012478580010006011c2d8800d1b6603d472280ff1eba001490c406d88760d747b440478322063c7b1885d1d9d005607a8e4500021b6c37080c1008e011478f8ea1023601b2006c0491e16000436d81051ed6031403a80731d9e063c03d8f6d0b621c6c006874f0ea61e64419948b01723da405e8e4501f20054226894503a20b4c4ec40bd830a046205cc1051ed611742c7401580020aac06480152782046c092856b1d4202d648b8ef280f7012478580731d9e063c03a8065000204147b580df28fa3d9c22f825901f23d7405a90ff1aee3d5c0ed807b0126023c7b48ef3024a005203dc07500923c2ca3e8f6704b203e47ae806500e63b3c0c781051ed6117c05a90ff00f63d8c02787251ee502d603a800c80f701d40248f0b28fa3d9c12c80f91eba04147b5845f00ca38943a4800c80e7000c0008121305901260248f650182032406388391eba03142ff8e4501fa36cc00086db0dc20aac0828f6b116a1d243d78073086e10ec7b4835d13ca56347798655000a22b40c18ea10236018401c87c703b63c7c97d8f5680a709b40294073855622d43a587570002031c6d293ed00a709a478f8f5703a2097a024c0c10192031c41c8f5d018a17fc72280fd1b66000436d86e1055604147b580df087e0124779924d1b4a060c1368ea11e3e046c02f87c723ca0d4c2ea93e48093031406380c90bfe39140828f6b087e030441c8f5d01fa36cc00180050fe61d543fc8fc503ae00262b58052800b000436d86e1018e01ea001c001020a3dac27d80031eca00246d997a30e921d4c40287770ff220cc30a8f670a2e14a47b68ecf000a1ed47b18ef32f4a049475080491e160c342b5857b00a751047b440498b6220fca438f688013000c7b284fb055604147b580df01ea03f40048e451e163d9c28b85291eda3b3c2d8818f0c9e3a8402980490eb2437442287b50aa23bcc26d9496809304147b592030302511c779400980063d9407a8e45009204147b5843f09f6185440388130eae0b62001c4fb020a3dac00180bd08be11747b38f690a523b3c004807301fe03f41a840739ee2000436d86e1055604147b580c9018a031c0608db300e63c2c2ff88391c8a3d744a2803d0d7236a403dc2692e763d5a039cdb3001a1d243bb88a30f6a19a2006cdb3055622d44958e4501f22512004c1051ed6000c22f8f670a523b3ca3e8f6d01be00346d98073000a3c2c86e85b10f2e4fc2001c4fb000204147b5800300123db428b851b1ece3b3c8548db327b240dc03d400980060024006c53b00021b6c37082ab020a3dac07f80fd1eba3c2c2d8800d0a6a0d6c1fe96410bde1c947108f72801b000436d86e105d60484294852e8013000c0008db3001200347674009820a3dac0398f0b0b62037c0c79183000b01cc785818f09f60aac0828f6b01be228c002800880e713ec00082ab0192031406385ff1c8a22d43a4877700e63b3c03dc7b512de3bca039c001001b0bac0909246800713ec00086df0db61b8415581051ed6032406380c11ec6000c722800d1e1603f441c8db31eba09f4039819703363bcc76785291ece22d43a488051e325b5c1a98f6913ca24b421b80b480e736cc01e8f5d011a0aac06f87f722b500367b181b7001a088c6d94041a1523db2006c1910006391415581051ed6037c01e800d0012))) (q (ReplayFast.packedGroup 6 0x45cc847100563a843c391b7070a3d7443982910c250e160c6838487bf0e147ae43cd86ba015c203941e877300ac750818d23fe3dac1c580e92da20c747b78f652daa401c7b3856b07c2245a1c5c18d00563a840878ecf071636cc074887b063a1e1c7b2816f072715ac803438b80563b3c750810f20123d948f6876d0eee5d6c3da8f6709f660fa1c2c0ef03750e06086850b280a508a1bbc89f2b2a47b21a6c4fb0a16596476743418ada4ef218cc6c72032179a034c13b0002126cc1086ad1eba01a47b9431580563a840d881a7035a3b3c7858ef302fe1452147c40301110576147815502b90c36bd19151107d0be6b8791752fe9072e20a81ca85ef0fac7b8404380863a1217ac47b2dde4f0421b8e4501ce1252122c2451ee504760458db280ff0f3c1fe8db31ee203b412d882d21fe01fc08e961285e340246d9425b886e113412d8494847f038445a823f0e9e3dbc3cc8efa85d73d5c3d88f5c85b33dac6d983f31ae6147c7b64259831e145428182590f250aae8048f6484f722d4070924882b736cc03e88b502b5097e8e28e4484b320143bb83af002e053211fc0f1007a22d43a5874f0eae1e6405193250f8a10dc1dc4223832620bc3cc8d5a84274a6c3da401588fe075c0d68f69002a168a027c001009e09f47b985391ec507c66d990ff116a01fc0adce45128a04768798224805700ac09e411ba1fe018689c8f70805704747b5802b1eda046c030815b1465076e27d8501078a11fc7b7415b823a3dac0158f6d0002056a0e5d7a30ea620cc3a788470aa220fc27d81ca80c300041f283f31eca36cc0308084824316c42d28f0b1ede11fc814411b80563db408e8f6b0002046c0908391203a056c538876f14f1056e2d885a51e16049e8088f6e82433db47b58f65082a4b7c20685371ed210e452085b10b4a3c2c7b781a72ef5046e015811d07160e4c08d402b823a3dac26d800109de13ac7b281270ab2048421b802b22de36ca015c02b01da010cbd1874b0ea61ff44198f5906f20dfc7b3835306ae3da47b8809b2e1e051c2eb8f731e3e49c430887c6824f04747b58127086e056a0e5d0311ed1049e08e8f6b09de3d9401584db00025a4c6d980432f461d2c3fe896106fd00ae00083d107d23d9c0158db28243049c2778f65023a3dac0008559024228fa093c11d1ed613ec093855f1d1a056e2778f650002048209cc7990b6a06f2093c4ef1eca04747b584db0002049c7b3802b206236cc7b483e900865e8c21c83570271049e2778f65023a3dac1e88126827323243a54127800228ac090c43f05e2391208ec001023a04847b281271ed20d5c09c91f9095a12bcb15847702b62224a91856682b73dbc7b384db1eda0f4c27f8345145e151c78541398242049c7b4947702b64b7c7b68f65023a04e480e81cb03b6391421e8a410a8a29120edc11d00020bc20e5d56f14ad04e67b6901d00023dc491d823122ea12cc09c847508e63dbc27f8f6682b704847b281271ed20d5c08e84db111e157c6d98f7106623c7c0e5923b02b5072e7b485f3148a10f46698e4482b73dc411891751ac5049e08e800108e212ccaa5803729e5048608e800109de13b43e48f6d1ece056c1e7840707220e047b88121200e559423884b3203a049c0b080d703963dbca248bab03523c2c80787ee8397062c6d989e51de6069c0d885991e163b3c074811514b6298c3208d7c82c31aac32a813b1ece000406e828904ee3dcc2fc846d2f7d049e09d800109f6140c27f8ecf1ede06c49118289024d04860ad84071b660f3c08e80010f923d9c2778f6d09b63da409081611ede11d411884b282c30d6427f834503e23c2c17a8e448243047400087c91ece3da41ac815b1ee2101c6d983cf09de3db426d85f3024212cc23a84771ede3dcc27f814f2f82154a090cf710be6407409086bd02bb25144ec415b823a00043e484ef00c256843c784af173211dc0e581219ee2407431085f90be629f208ec001023a3db41c2815d1ece11cc090838b00c213b42248397201a40ec25a9765237647940428db31ee208940ad412188e60e147b284f125be1b6436e86e1098e30e4c2083cd1b663dc430d813b0db2131c37086dd02c204847854161800240ac040872a82bb04741c28f6d086e136c0b08f0b03b63d9427892df07a60d54263834502ba3dbc24f85a3031606cc0d681b105ee3bcc76781150a0605343bc87810ffa21241bb812d0aa507c61f081be83b70e5c1c5811d1eda00640c0c3df1ee1058608e816107160e5c0c041c387c2140c0dfd7b9116906067b690091b660f8400c41619eda3d9427892df098e40ac186969d1ede3bcc76785011af2227a08ec43709b6000444784ef1b663d94021811d02c23d9c4ce8f5910061d4c03c80eb069a3d720b0c4eb09de0ffc23994bd03863e7480881a1289212fc850903b24c65374b9d8ee2823b3d944478db31e16206c08e415da4023d9c1e98a2f0a0613fc7678f6f036257420adc3f70be62d4a09cca5d18f2298a090c49f079e10dc26d80431d0a1d2c3fe8f5906f23d9c1ab95a91ed2186ca73866711e90476074811d008601e43a4874b0eee1ff47ac83791ece0d4c00b8473078a13ec28f88a31d9d047602183cf07fe01e47b3874b0ffa3d6208dc13d027204742784119a04e3b3a084d0f91b65014e0288052820b) (q (ReplayFast.packedGroup 6 0x39c04e804109e23d9c4a587531066117c1ae809b05ea075c28e423f9e1610dc02084f11ece0d7404d8001091a143c7b787331ee256340d386a11dc241dc2fc8a7c83c73dac02485b5047d04ce854804982923dac04e8f65249a36cc02483cf07a20f947b38f6d0a2640c4229848880933dac7b292030eb21dc4877924d1b6600ac7508045055e3db402484db09ba0fc409981e31ece100c289856283c7480c3ac87ff21de1d5421f808d00d614541aa86150a120dec39b86ed03c6189415e90f487e300ac750810d021e3b3c77993d32cb215dc7b34049a4061d643b880e7008a012400b8134855f480c3ac877101ce137c8f68017009105267b580e700563a8402282af1eda0fc47b283e509be480c0248759002e05221f8c2af1eda1aac7b5802b1d4201142798f69087611741f880a489e713cc1ad82af1eda1aac7b5802b1d42011408e852b1ede169423080a51b2210dc6d9853700ae0ff4a0e452b89e604741578f6d1ed600042978f0b0b6208fc295452f89e604741ad80010a4e14aec068db28a4f026c0158ea1008a22d413d84370a6e279428ec56b02da3bca279c2af1eda1aac7b580e700563a84022809d1ece0f6422f80a5086e10ec7b4809b06ba0ebc785851d13ca38bcb9a8ef309e615ac2938db302da252a293c35d1b42247c1d2451d9ed63d9c22f8f6d0d5600047b785a51b220a346d943af88be00ac750804507b2029421d8f69086e039c2d88901105e1e640de87c503263bcc4f28f6e855f1aac7b5802b1d4201141d782af0a263d9c28a90a91ec9145622f85148a27039c0158ea1008a100c28b851f1ede3b3c128810d0ef21d5c8599203014604d47b2843709b6015c8fa42af875e1aac7b580e700563a84022809d0a263d9c20190311ed210ec22e80a30eaa1d7c3fc883309320abc810947d1e1616ac7b742af880640c47b48f6b1eca114ca20856b055e3dbc2c48a3e855f4bcc23f82af0b45144e3558f6b00563a84022845f0a263d9428ac43f07a20292289c3af0002102404543af8d563dac0158ea1008a36cc9268f65075e22d413d87490ea610dc21d878310663da404d804109e23d9c2878f6f03ae5cd4779856b112205b4785450fa24a11ac785830986123b3a278c3fb20610ebe7b580bd1b6509460158ea109f6147cbe48ece810736cc78f8f5d1b7e2aea007c001001d01061ae84fb013600040468041079e0fec20484051ece36cc3888f6b1ee203b445a845f03e21d244168805075e0ed400b85f904a211f4767851b1ede13b47858083232d010627d802b1d42010408e97850a3e3dbc767819d2c8e40dc3a788b5215236ca020c0411ed611c4275c449042245ac78540418082084c6d9404181ce01047b3845f00563a84022835d09f64f6403c87730f121d243a58753100a1d5c41983af002e0944767851b1ede13b478584eb1de606640c19413277a028c26d856b086e5554a48839d1a622472276c02b1d4206142d5823e89d713ec1ae8f670082039c0158ea1008a01e43a9883308be1d2440283af002e094476781a90a363dbc035808d01360004275847d01ba020e040827701063d8a275cf6708be13ec0158ea1008a039c03c8749100a0ed4248c5f91ee109469ec903708be026c0158ea1000214743da97a528463c2c7798f631ede08144f28539052210dc7b991891eb9084e000808a808312147b383d9008235ca08ec3cf0002084c128811c84270f3c0008f6f0922022c1094491879e0d7423c9031000213ac29b856b092212bc7b5449189f600ac7508001090a11842768ecf0fba124424382eb25563912276c3cf0056147c16c92cf00ae0e7a275c3cf206213ec23c8001086e11242268f6b1c8a039c23082eb1d9e022c16c42eb811a00ac7508001021a067486d964704ee1de45d58757282a3c2a109cdb304a20f3c81884fb00563a8401f8ef305d610dc224844d1ed60b6472280e71d9e060c10980a285d740c4973853684a30f3c00097851eda0fcc7b584492c5505b60158ea10306043c3a4874b0f061d5c175816e801b00ac7508ef3030636cc070803f00ca043c04780011eca493418e8f6b1eda11c43d284b31ece26741aa88ad116a3dc43a4874b100a1e0c39b8757029e07141758f7302de05b49d086bd0ad60944b1e890f00190bae0158ea1030600040cc81971ede3d8c23d88930c5e0baa184c3091859127e0158ea1030a038c767818f093e10dc8e39414893f3b3c24f877108c600ac750810d030a40247b291ed1eda102c24ec00123f2127224fc46300563a840008759282a10dc21e8f65080e1f2424ed62b2d59118e0c7802b1d420614000969b0ef243743ab8797282a10dc21e8f65080e58ac2d68f6e87bf00ac750844b085a39143ac875b0eae023407190dd0f32118c77983df27a660fc76784fb2d35118e071802b1d4206140c681ba87bf00ac75083df035a15ecae884fb0a365a6c76743df9ece01ac0158ea100023dbc3758193069a1d8cb2382771d9e06a45cc421188e2000410884631b6508467b3802b1d4212743a4874f100a1e64108818528c63912108c471000208447b284b31ee21e8c7b986bd10320f7a108c4710002084224ec0e900563a8401f8f67154201e2231c40b095d0ee60158ea102fe043c7b683b923da36cc1e68f64885b00ac750843708961056a0a8e44870b) (ReplayFast.packedGroup 6 0x3a840428f0b030a03940248f6f08e20474779857b200e3d9426f96cf1d9e0434467843703ae1bf4589411d810a3c2c0728f6f00563a840c280491eda043c0c6838b036204743b891ed07723d943ca90070f0a3c3a08ec797070902167b6809b00563a840428db301c204747b383e1116a04cc7798183063a05b402483931ec904ce20b808502663dbc2bd811d034e11ec0bb96cf2069047620b808502663dbc0008db31eda047477997f5034e026c0eb86a10b3d04761b180e100563a840c1831d0a4e04747b24085810a04dc002c401000904de04281191eca11e47b6802b1d423dac024843f03063bcc8138ecf026e053e7b781498af62dba09bc0e708c21404175411980026032042c02b010a3d941e68148810b3d9c7b68119010a3b3c1e981371ee102167b6802b1d4200040d180850042015c0af8f6525a2248a08ccf6d00560f3c0a483cd1eca3dc408c81379ece0d540158ea109be01ac022808d00020434281814f1ede069c0b093d128ca02ec2fc9647026e47f448287790f020af47ab87fd109207241be83c30aa5058626f97a91015053eb6f9039113d05267b38f6d00563a847b5804903063bcc8138ecf029e3dbc2d28148829f15ec23d92872069052622f819d0701039620b813300563a840228f6d0002038c0c981850b4e486c02481bd086e0f343cb8f6521de227c7b3840101c904ce6d980e10105039623c84ae817b12c481d8d6e8173161c23c800107fe40c412887790eae02e405e8f0b017f10b425740bd87fe11e452387df089652f472280e505623d7205cc36308f20ffc81d92dd206200049a787a5085a3c2c6b794bc816b0ffc20080839eda3da40158ea11b6600fc0418f6b07e6169423080791b221d2440280b9016a3d9426f889f03963d9a05ccf6908fa091205acf6d01063dac2d28db307e611840158ea1007e01e43a98833092a10dc9df856b1b663db47b583f300563a8401f80790e921ddcb6f8ecf01161d4c41988570b4a118405a8f6709fe163205ac0691ee1022e0158ea1034606a405a8f0a8107161c7b6802b1d4236cc01f800108e2020c25784b3079e01e43a4874f100a1ddc40888472dbe3b3c04595650f923d9c3758f7109fe05841da818b035e17e44048f630cce0a1a045c471000212bc1e784b31eda00ac7508f65081e137c44f8f6729d614dc96c808b1e16169c525408b9ee21954355809b0002465c13b868f1ee611bc34085ef2e1e13ec2ec8552810700ac750803f086e112c2248e451eca0fb403c827b0e92060c3bb8ef32dbe4a24767406daf7201e200bc04905e201240158ea1008a09ec45a88ad086e1d243a58805216601b47ae806300563a84041808b1ee602e43ce8f67029e0d4c00b94191b6102e67b985e32d6a55947b480b91ece0fe41ad84731f52403205cc359029d022e23b86bd26ad020e99c8f5c80db018c15740499ed6052403680491eba3dc44a286b9152d0126036802b1d42022c0868ecf0092052405c806d1b660124041806300563a84045810f1de6025c0868ecf0016042c7b580e7008a000413d88b5086e10ec87f8f6906ba25944f281cf1ede3d5c23084ed1e1602fc1a38f731ec6067c4ca406d82923dac0008f7100da1ab435c80a59ee63d7414982b480db3dac02480010106018c0158ea1010a0ff47b3845f08123db48128f0b079e01141d7806d0149020e0a4809d00023c7c0418fad04da58347ae40839ed6039c0158ea1008a02843ac90ef1ee2012404180570116043c7798097002e00040429025079e10241fe8f0b1eda3d9c2d8921908be0ec40c881930bf23d8c29c8f6e8107052404181e31b6600ac750808b021a3b3c0248149115a02e61e78d7305b20d6cab883c4811701240a48f6b00563a8402280bd1eda022c1ae8133017236cc13d88b5115a10dc3a590b3026a136c11f81e300c6104c1cf423f80563a840228f6b009202f47b6808b026602e46d988b50e9642cc09a84db115a09ec21b814929d6078c03191950bc608fc7ae82af84d2449c7ab423f80025a020f1c09d0002020cb068fac81730124000980d1ed6012405e8f6d011604cc0158ea1008a3d9c0f18437017204d43b687750f06212411f8f6f09fe16942a8423f86ba00ac75089e52e6a3bcc2b58891277a3c2c0cb8da11ec502e60f184371ed63d9c0248057017a3db4045835d0136000426d83a51ee202e427f85031ede3b3c23d958d0362170c06e96611eba1ae41d790251e1502e67b58149017a022c024835d03c610dc26d80b91ee20e9411f86ad0d723dcc7ae847d085e463c4a0423f9ed63d9c22f8049017a3db4045813301ce126c41688450e16155205cc4db1eda123405c41e39ed63d9c22f8049017a3db4045813301ce00ac75080450002028c05287590ebe43bc3b88833026a125465785a50a7a3c2c7b783b5040a3dc435c85f905263d72099c3d9023a3d9a045c0bd1eda01247b580e700563a8402280011ed210ec05187590ee204d40998db303c60f3c04541e3809200ac75080451ed63db47b4843b026636cc07380a30ebe20cc22e8001092a14f48ef980d1ecd04ce1f9827a817b3dac0158ea1008a04cc6d981e31ed210ec05e827a83c704cc6d980491ed6039c0158ea1008a027402084f11ece35cc4a5827b0e921d4c3bb883303c63c2c11f82af1ede508c18442af8056))))) (q (q (q (ReplayFast.packedGroup 6 0x17e43a4881910c609dc06e81ad03623bcc767817f17e1014600a8f65001a3da47b5843901e20f3c7b38f7100a23bcc0d680590bba20b441590ef10261424a2085f90ad6566a02cc13b00021ae43568f5d17463dca028cf6b01e200ac750805102fe06340788139105d01460068f69087200042ee8df9028e1aac0524015801a3da4049802b1d4251f428b8f65009a0d5c0078f6b01e2117421c8051079e100c6d98f712f464f943a487530bae1e0c3fc88331e3e108400a8d9b1bf21954779863d1eba55ac087818d236e3a0c74082551ead014697993750083145c2b3400f8a2e11fc1ff83c525e60d949ba8560801b00ac7508051001a3c2c0208e45030a012400783ff00b25e147b7400f808239140068f0b00563a840c28049001e3d940268051042210dc1ef8db3133a09ea02cc00d1e160104722802b1d420614024847100a200041ff80ad04a21de43ab80be808301042258f6b001e3d9402c80a90e925e8c08440598082112c7b5800d1e1601ec7b785ab08c201cc7b380f1086e014402c9031092a100c1118db280f701cc7b3800d1e1601440158ea12f0a145c03d83cf08065c3c7798db3122e15ac8ba904880f7145c17c4073801a3c2c020844b1ed610dc0158ea1001e3d940428ef3011e06340bf80b900e601ec04d800104ee03740d98f6305160a1c7b986671c2e098205cc3d108be01ac078915d0e6a47ba042c14900e701042258f6b001e3d941e8845f001a3c2c078843700563a847b78073032616ac0de849502fe20b477990ef069a185203dc04108963dac0078f6507a2117c0068f0b01e210dc0158ea108f6109c7b78073032616ac0de849502fe20a4779846b10b101060208f6b001a3c2c0078f6500a200ac750807b010a13ec28b851b1ece3b3c22f83d1244e02c681c969a810b01ec0208f6b001a3c2c028802b1d4201640428f670a6e40c49d6856b08063bcc48b8db2810b02149478db2810b01047b5845f001e3d941aa806b00b201ec2c3800d1e1603c40158ea1009a105cbd18dc50e9220143c186150dda075c779808f021e06340bf88b302de46dc39b8ff709820aec2df906880f7003478580411ed603c47b781930b560704039c00f1eca01443cb879321fe02a4bd18db300e63d9c201903080e71e4c0548059001e3d943cb90ff2f4636cc8778f6f001a3c2c028802b0c2a0d34235800980123b3a02cc00f1eca0f3c1e890311ecd01060068f0b00a211c410883631aea0ffc05e92dc801b00ac750800f1eca01340288001001a391402c847108961f7c8b584b31ece0f3c205806b1b663dc402080d704ee01ec7b9949b0bf21e8c236865f1b8a02c4039407b889611c404d82892a0210ba039cdb321de203c878875301d601f47ae8bbb12e10106028805908e20034722844b22d60f3c3ef8f67001e3d9404d802b1d4200041028a47232e3dbc3758ef31d9e142c0878041284501660078f65013600047b580b900f636cc03280ed2f461d243c18073010a3d9c23c83632e1e3dc405d8ecf00b203741028bab031606947b78ef326c63d8c2308df705160a1c1928f730cce05c42b5843480b3000404d8f6b017201ec0428f6708f25c3c7b880bb1d9e003c7b28db32f461d443e590ff01da019413b80591eba251406a405981ae000402c829110e63d8c2198f568217035c7b58db301da0194000810b1ec6066c08e805910e6610c7ab411d9ee23dac7ae89450d721a544eb410b9ee23dac14f862f1ee61b144a286ad13ad02ee0d18163232e4dd40ae4085801e3d9403d8db32f461d4c4198749100a43fc07680650172003472280010a1202ec7679485010a068c0b180211de6023c0858199032e3dbc7b183390409042e22f800f1eca026c00090f104ee037423e8f730cf209fc2ee8f5d01cf10dc97740bb88be02e4039800f1eca01ec6d997a30e921ddc87f80ed00ca0004a118f6f03ae08147798277011e0654878407380563a84085810d00e502e60078f6501521d24bd1807b1b6502a627d800f1eca014440287770c2a3d9c28b82511edd01ee006805380a63912006c05100563a84006927500f60122006c00d013a003c7b280511b66038405485171ede094481b874f00c102a66d984fb001e3d94028802b1d423d9c4ce893d0e9220143bb922701761bacb238a8a801b003c028802b1d4202a47798183009249d400683cf20622672006c02b00a2003c75080a91de6060c02492751b663d94026809b04f610dc00640a9801e3d940158ea1010a3b3c08687a71ede02a40568f670dd6508c2858781101e489c05ac3d51ee102b60288417206202e405a40a980a2021476787a71ede06740158ea1021a019c046800f1eca01340008f6b01ce02a42308f6708f240c45d583cf080609dc851815a81530f4422f8083a846142c020c781101e489a007c05100563a840078e45008213c47b380831ed60124073818503063c2c77990211b6635cc49e8749010a3b3c23587a71edd021608f9484810701440078e45008213c4238840509d501460158ea1010a3914056844d1eca112c7b584f9086e020c779810f000202a40158ea11eda137c02683e500a2016c6d98f1f2f461d2c3fe90b306fe51b4072c1ed161902b60428e45000202b2041c14f01ca3dac0428e45082e43e46d980ed010503960428e450896518a042cf6d0056) (q (ReplayFast.packedGroup 6 0x11c7b980171ec600547b68f6f001a3da40158ea1000202e400580b504fa0a1c7ae8905231e06b478f8ef3021e05fc03390091ee23d942eb835723da0df4401877480cf00ac7508f6f008e3dcc00080171ec602e400580b5050e24140d68ef302fe043c0d88ecf032200547b68f6b009216c41938e4504b23d940558f66801700547b68f6f001a3da40158ea100ce002c0358ecf1ece02ec7b580491c8a02ac7b284df0872028205dc06b1ece019c76785291eda00ac75096d5080248047b293c909be256205ccf6f090600547b6802b1d4203c407180ef1ed639147ae86bd1ee243cc8048f1f0bda4e9c7b293570bae4b9426f8a4c816b005c7b18191001a3da4049800110c61e4c02887451c8901460c8802b094d011e00b8f63032200347b4809300563a8414580471eca0144722804501c6012405a82f10163019405840b580563a840288e45030a038c0238f65002e3d8c1458191002a3db47b7800d1ed2024c1e780b51b6601941f090f11ece21ec9038ece816b0f3c02381f880a3011c7b280151eda014405a804f1b6502d600083f307c23dac7b3844f0f91014600b8f63051606440068f69012600ac75080511b66019401f80e90163428c7424051808e3d9400b8f63051600547b68f6f000202ac7b3806b00a23dac23a844f241101460068f690126000407885b100a25d52056c25b255502ae1fe93a6808f005c7b1828b032200547b6800d1ed2024c0158ea109be010c6d9804700ce002c76780851c8a013c0508437251d02860068f6906ae00ac750804d06f21fec40087f90ee6107c09a856b02fe05f47794085887a233a023c00d1ed2024c00a8f6d002e3d8c0c8828b008636cc0158ea1008e013c72280e3087a01cebd88762808f00347b48093002a3db400b8f6303220a2c0218db300563a8426f836d008e03c407180ef1ed639147ae8f7100e61fec40287a31ece100480c8f1f0bda13e44904073801a3da41ab802b1d42137c026837d06f2175c21b8bbb1e3d011e0068f690126064414580431b660d5c0158ea109be013487887ff06f210dc21e928f1c89010e03283ed01d2428c0214017802a3db47b7800d1ed200ac75080010366011c23a867f1eae005c7b2804d09be0d5c0398db300ca0fb407480430e921d2c87f87f90ffa0de421e8e45012a14e47b98995291206340c7885a80e700ac75080151eda005c7b284df1ede00347b4800100e63dcc81685391c8a025c21e88cf021e3bca039c02b1d42005c7b2804d1ede06cc000804708ea19fc7ab8015036e00347b4828500e610ac04b80951de6386c72288bb087a1e7a039cf5d1eae0a140068f690cae19d40158ea11eda3d9426f8f7107d61abc0398f67080213e43378cb880e71e8c2fb9704802f011c17880151eda1a14074802b1d4200fc7b781b30002011c23a867f1d0a1d2c3ab91c51c8a06140508fad002e3dc2023c0151eda00347b4802b1d4200047b5804901e216c472280471b6600fc18683f31d0a3d943a9805180ba20cc12d80aa808f00547b68f6b00023dbc0248e45012a14e47b9804f01e216c40238f67001a3da41ac8f710d5a4be4877882d1201011e00080950a723dcc0d9800d1ed211fc02380dd0cfe09dc1488f571eba03cc35988310bd6217c7b2868106b60ff490f404f879e4e9a023c00d000240b40d9867f133100560238f6f002a3d9c02780b51ec9013e7b78047002a3d9c8548aa11b65011e7b7805100563a840008085015a36cc01f80e900f21d2c3ab804708ea12bc21b844f0829011e0158ea11ede02b46d9803f01d201e43a988330e921e0c3bb90ff010a00347b480151ece119403580931ed60124722805d008e3b3c086818f0296218c02781ad03663bcc7b18325236d011e7b780850092391402e80951ed601440398a2f002a3d9c0068f6908ca0d640158ea1015a36cc01f80e900f21d2440283b10dda1d4c41990ff00d614ec04980010362013c0c6804703223bcc7b1811f25ea14e41798f73233a17f401c81c50e6e044408988410989013e04a800d1ed211941ac8805076201ac049800110c609dc02780dd1eba120c7b9867901ce125a056c08500a2084a024c02b1d420614024408580a2021407180e91c8a02969d38db2810b029423a800d1ed200547b3846506b201447b280850f2a00ac750806b01260004058876304ee02b404a80dd035a43f477940ad800201cc052847500563a847b2804d001a3da400a8f6708ca0d6402880850e9601e46d9806b012602c43b1827705fe127c72240a5801a3da400a8f6708ca0d640288f65010a20ac05283b100d6024c7b580f10872366c0568763016306340c7857c815b1aac2f7802b1d4201340068f6904ee19e47b984830d52195400c85d5278902a69d38e44814b01440068f69002a3d9c1ac8807010b1ff40158ea1009a00347b48001010a3dac23a84af086e01ea042c7fd087201ee4b0837a80e700547b3800d1ed200ac03d8ea080a300547b3800d1ed200ac75083cf00e6014403dc4fb0a365b5c0588ece80e70f3c0068f69002a3d9c1ac846500d600ac7508001080a10247b58db31ee203c401f8079027607c43a48797100a0ec42fc85391ec60644c218f57120a16d418a4051879e00347b480151ece1194035809300563a840008f6500a211d42058db31ee203a46e291390276) (ReplayFast.packedGroup 6 0x391400a800900ca0292004c00b00063dac2d580f1001a3da40c980930012009c8d340098006012472280171eca017400a80950016161c015800104ee00d47678043001201447b9827f008e3d72004c015000601247228f6700124e9c6b94009801a3da41ac90ff21de000c7b580f100563a8478c800927ce36ca028c35b23c21204aad87010c16037428f85250dc63a7c0ab898503a20b1a021c00300163dac2d580f103260b5201ac00300163dac2d580f1032600d47ae80471ee6460c0158ea1021a005c7b280150086002a023c28b067e3d8a01ac02b1d42043400b8f65002a002c0018f6b0b5603c40068f6908ce064c04982fd1ee600d424c882d21ba010eb4d942309f631f47b340358006034200bc01500060124722800b1ed616ac0068f69061a029200ac00b00063dac2d580f1001a3da4233802b1d420f3c00a8f67002e3d94026835708720c3424a8db3105a100c3ff96c91ed9005e00a8f6700060124722800b1ed616ac000807f255500561e78003009239140058f6b0b5603c40068f6900020d6401a8f65002e3db427f8f1921de005201ac00d1ed20d6400580031ed616ac078846708720c3424a8db3105a00248778f18802f0f3c00180491c8a002c7b585ab01e2000420481f1002b20b405640038016064c0068f6900563a8400a8f65009a000c00b8035079e102c1ff8db31ece03a403c90ff123100d600180151eca00347b4800b08ce064c04980351c8a010c0238db300ca046c8784047806a02a2021c0e9014900d600180151eca00347b4800b08ce064c049802b1d42038c0c2843d117a01ca00bc003001a3da400a8f650016119c0c9809300563a847b680431b66005c77980350ad601440be804680a300347b48093002a3d9400584670326000c0218db300563a8426f8357079e10041a28f66806b00347b48093002a3d9400584670326000c7b680431b6600ac75084df0b4e01444218053079e00d42a840539eda00ac750800d1ed2002c00a8f65002e3bcc04984670326000c0218db32512011a028c00d1ed2024c00a8f650016119c0c98003008636cc1ab8001100a1fe442b889f083e0cac7b38437006a47e200bc10f02fe15b48f694111121000e0058001000613ec00b8db3006a00247498f668013002c01584ff069a142c0048f6c806b10042058f6709fe3db200bc0b304ee00ac75080151eca01340068f690016119c00b8053079e01e43a480611ece37142358ecf00a200d47b88f5d027602dc2fc4061879e00ac750800107fe11cc7b68f712dbe04ec767803501b9014e00a8f651036005403a8061000613ec0158f65001600040298f6708e6480425786650ac5014e0158ea1009a02cc03c874904ee00347b4846700020ea46e2846b0bde3b3c0288f5d006a124423b86bd1506006201ac00d1ed206a4b73808a800702cc0158ea1002a3d94026800d1ed200d476780031b66014c03080671ece267403640678a3e206c51740619b663d940058f6d0b4e0fb4519405380563a8400a8f65009a00347b4800b08ce0f3c03c87490e9e201442392271ece0ffc7b685a7260d000e0068f69002a3d941ab800b00563a8400183cf0802102c7b38e0b1ed9000e01a8ecf00563a84029810f0005014e01a8ecf00a23d740298f57050a05447b94053806a3b3c0288f5d04ee00547b2800b001a3da40158ea1013205447b9828b1ec606bc4528f6700a60ddc7b6944b1c8a10f47b89415254e1e8a029c02b1d4206140294051800209f413c827f1ec63d5c7b98099237100d60068f69002a3d940158ea100165a6c00b8db308c639149d3802b1d4204340068f6908ce0f3c20080831ecd005e81b874f016600540308f64802b002c0158ea1002a005c1e780511d9e043401a969b0ef242cc03380b3222a3db48048db3007e04d426d949f0ad1019e00580511d9e00d40158ea1021a005c1e7800d1ed2119c0c9809321b650b40748f5d11fa36ca01ac4fb0a1600d2028c017201236cc7b8804f87ee0f8c7b68f670a3e5c9a01ad7271ecd005e00a80351de6025c00b81a905e200347b4800b08ce064c0158ea10002019401f80e900f21d243a788050ff2048c3cc8277037a037423b84731ee63d9c1ac96d72e4a162433e8424802f002c0158ea11d9e40246d9803f01d201e43a4877708d6005a01ac00b001a3da40158ea10ada245c1784017ad363d9c27d9726802b00ac750818504bd002e0068f6900563a847b780151eda002c232845d1ece3dac00b80351b6600fc74287490eee013c7b283f9240e0d6c76781db2d35013e7b78015001a3da4005845d1ed611a47b980171eda00ac75080351b6600fc742874b0ffa1d243d7800109be0d5c1bc8437087a106c20c8e45122e025477981ad120a02dc7ab8f5d25f6541c78f40359ede00540068f69001611947b3845d1ed6005c7b6802b1d4210048048f6509be011c0d885292422480438e803527923dc465e815502c9011e0158ea11eda137c0068f691d9e04349d380851c89005e7b686851b66402417b8f64801700547b6800b0d0a36cc00b8049009e391200bc0151eda002c3428db3055600547b682f70017011c7b980171ec6064400a8f6d1ede00347b4809300563a84000800b1b6600fc0748e8501621d3c1438799120a014418a81ad1c8a16c47798f6b02fe0c748e28f648017))) (q (ReplayFast.packedGroup 6 0x1687c800d002a0f240098941235a085c002828d0bd9001653e80c70192040407f86a9045600145ab83fd29d63082006c0150bda0e540064015802a0154006c7612045002e007800d0016080421d8d050cee340a00ad121042e015481180c70192040400a923b0d521bf439381f5112a58bc2064015a55e015481180c1168e040406480c72242085c8d683fd071a0e441c1889d081207440e796191e36330c35494730626005c0028fbb0029005e53e8441071e082c759401595020054be9800c802b18c44ec400f9b462c243188a98801738040068feb1d863824734400580160012006cf811fea18047f3400badca3c72004c9a7059d000e06581ad134a00e2000c0031e16003c21b80011eca002400583f91ed600347b4843b0f9a3912007c0051b66002c1e7802b1d4200fc00480011eca0fe47b580ed00f21d4c419800d1ed211747b8800f1eda000c7858495092e16947b781a700b1000600583cf00563a840028db3007e00043a5815a800300ac750800f1eda137c0028db3001a3da41ab800b007e0f3c7b883311e3e00043fe8379086e10f4a838e44801f002c1e7802b1d4200146d9803f0012000c785800d1ed2024c00083ff07f63dac7b88f6501da5e8c186843902760d5c9f287490ea6175c3fc88331e3e0cbca208d9b1bf2051c32a856b0c7a3d747b9956b209612040408f6f1ec6162c082400b801e002c7b28005103636ca007c02b1d4200146d9803f02b600347b4800f00163d941ab802b1d4200146d9803f0e961ff403d400f801e3dac00480011afd003e0068f6900163d941ab80051b6603b41f4843912c24f92005c00906b6002c27d83c508fe3dbcb938f6b2ab657e40028db300063c2c0068f69001e596461682c51de616142b68f7107ea28c2007c00908fe3dbc0028db309f65c9c7b580ed1ee6116c0158ea1007e00347b480931d9e06740078f5d04fe2514741400f9ee6002423f8f6f000a36cc07685ef00ca000c785800d1ed2024c1a38f630c321aacab8400b800a36cc00480031e1600347b4802b1d4200047b8800b1ed611ccb93900d002e3b3c8fd8e4501c200541fb8f6d001e1f7c7b7843708ce067412882eb0ef23bcc3c28340802b00ac750810d1ee204ec0028db3001a000445a87490eee05343da97a5033a3bcc7b18f6f0a7210ac00a8945252e2d3a00bc009201a11cc7b8813b06b600ac75080051b6600fc0018f0b001a3da404980010346481c02791971ede09dc23380171ec6067c01380b71eba25140758e82804f002481d872e802f00242398f71027600140018f0b001a00048dc88930c5e3ea44cc89450b922d3a005cf7100563a840028db3007e00240018f0b001a3da422e80ed07ea01e451787531066002c76781a3240e147c0348f6f0b4a3db2005c0051b663dc41fa802b1d4200fc07680790e921ddc87f8485027600241ad80031e160004b2387b5033a3bcc7b7847f2c82042c5d54005801204640058f6d000a3dac004800d1ed200ac7508f65009a0d5c1f2843909be0de478887fb100215ac3fc8847065e19547b885f30aae154c27d812080170024000828e800b0014004c0031e1603d47b380031e16000476780090a16049a004c00b00123b3c0068f691ece005cb6b80270ef2204c45b856b006a3dbc2b68ef300063c2c0d083cf2582425201acf67001a3da47678009004e1de440988b70ad61dfc3fa80031e1600040d38035120a3d5c3928f6300862dbc7794043850606548a440359ece00347b4835908ca3b3c0048017004e1de440984210caa5b5c1e7800b00563a84086806b012600044cc87671e3e012c39d81c504c9009e0068f691ece3b3c00480172dae0f3c1ac8465001600ac750810d00d6024c00094230f6a5e947b78ef31ec61d9c78f804b002a108440a873d038a072482e8f56802b000404b8539001a195400a401780563a84086800d1ed20d642328001100e202c40990370842508c3da97a50caa3dbc7798f63012e14e400ac999250e1c8c339400b9d9e3d9c0068f6900563a846d9803f00162a9400a96d68017005c6d980091d9e3d9c27d850b1ede2a840018f0b034e00ac750803f001a3da47b3835908ca002c7b580ed00f21d243a988050ff220ccb9288b70842009c24b400b9ece000c785800d1ed240ac005856b089e22dc722863f1029005e0158ea11b6600fc0048ecf021a00347b48f6706b211940018f0b1eca267404180171ede13ec01a8f6b205615ac45b881521de43fc3ff972500fa0dec3158f70806b000c78581a7001a3da423297a301da1d243a98dc50ff220cc19794411b36009e33b856b2b363dca005c0031e16069c7b3800d1ed2000423a902b096615ac7b888b7027620544c090ef0bf25c92004c02b1d423b3c086800d1ed23d9c2328001086e00247b5800b1eca10f4722928f133a020c7b78475096641dc6698f1f0bda3dc411282310bae17cc5c04017809a489c00ac80b101e40dc3a98f072c8d002e76780091ed610dc7b380010016391400a8db3080e58ac7b7819d00063c2c00a8db320423db4281802b1d4200347b496470f02203c0c096d6802b00347b4801503863db200ac00d1ed2101424e8aa1037d002e00491c51ed5002621b800d1ed2000c785843b087239143e68f648007000400180491c8a005c7b28009086e4aaa004c0030092) (q (ReplayFast.packedGroup 6 0x2fe6e589cf017a156c4e58735006902f64258dca817300a48844035806a275a025c4bb20ae16f441d95d8806b13ec01a804b0172274a025cf7b0d26012a05cc0350bde1d8405c88c701771bcc0458b3a817300d4053801d2dd63dec05c8911167502e67bd9789006a1d8405384fb2b0e143434c8911299a2b5c3de403589f6158c7bd84fb006a274c05d80b9005502ee38482fb1ce102e67bd89c1057259d400e88c713aa271c59d85bd0cea196c4e68ed702ce26f49bf89c2816f3a245c440b5a6f229ca059cc5318ad02c6bda8c1e81531b8422a4065826212f40b5895f2706442a01ac0a91d9601941c4803480d301a44a040ad862e292a055cd891b1608ec1178d8512a6361a054ce331a3e1bd2053d1ad00b301641e440a58e6a287a050cd831e42597204ecedf1ef6326a042c3710c8607ac9fd84ca80cb1bd47194059871a530c2528042809b032c24589108093157c0268059009229fc032825d16bd019602c804d0abe012401b8a7e8093157c02680490df229ec4f5802b137615645318a790b760214032836d0bbe3aec51440858abe013402486f914f627ac02c898b233e027420b88af1115019632a802b137601ac03292d70256552c0288ed70fae059c3b24065948a1954537807d09820b6c7fc8675109e5724a398a128093157c02680590ab24b141b496a507223cf4b3a8b5f0b8e545c021949d29e606e40244059809a157c7c94051859e0b3403882b91425013e9658012809b1ccc3988a77009a3cf4538834f025901362ac8a590dd223e43988a770abe016429d85f314ea1c4c455884d009a29c496283692d4a0e4436b80430ec212942518ad7168a29043948587011623b4532404d8abe01642ac8a590dd214ec2f987131156219c53a8e2d2a2600aa024ca7f00d601f44578e4c8057013c02489fd010a00ac502404993f6524c4688049140607ec4ff801d009a1a744f880510c6e26fa028c049140600740268e8f2cea234459d8675140207ec4ff85bd13e627ec4fb82db13f23b5cb2c96eb25761c94190869d13e20eb4243897910961a647f387e52d8e2b540328e512c5101364fa8a0113f6234402689f3005627f40fd8b3b13fe19d42de805113f2560c16d89f1235a27da028c6f30e2e234459d81fb009a268c09e8f7b137e1e3404587610566158c66786c7127601443418fc681171a5c4c0859d16890216050812d069e5ed2015c5d5137e00ac4ff862b011500ae05289f1137e17544689375009e27cc042863d0056280a027c9fb0e6a013a052c5d5137e190c045c049011502862f985d50e62022e501804d13e60216014808b13fa10dc4f88371010a0e740fb8f4c810b02144df408b811627f405089f506ea178443691ad107627ec11989f68143022c37989ef137e27f4050855f237e27b438d89ff05820c0c377820725da43d443287db10e20b9c16e86050a0e27da042c08b0de602144ed89fd26ee21b441289fb13fa0dc44ed8487088e268a050c43700e20ccc5da83110bea32b44f889fb03ee00a42438f44811710dc50280530491021684689f0810701ec5a8407580e22e1c03a8a00810313241af407f830e244a03ecfbf14fd01eeb2985e680f301c47dd4075860a31ba039cc8319d62edc5fb8b5300db16f4b32406b948a5c7c4dd406992725ad2033ca7d16d60eb45a940659f463dfc76c8f151f96502c6f04061839e527202ecb8b16362c2c0f68b328053029c014405980e2283c53c405594323202029c0711f7628143f88a1280a3165ca4c404795d2011a027ca03009b0144027804d11a2014c0fd89ff13da26fc18982070002087c14d8f2880a7013c46881fb239e1b1c42584a909421b1c4f889ff13da23444df978924ea081c31b84231ec236e44fb83cb075a24ba027c04f00a33decbe78a04809f27b446881fb13fe01344df9789040e0d24000404d80e227b4181804f26ea01344ff89fd014e07dc4df862b040e00e2027c0711f762812026c719203a1b5c37b861d1a32158a025c5c10bca4ab439f40498e6a27ea023c5c11fa2414c2f340438d8e463c2f295ab06ce235a01fc6dd0bc613da013d571004d00e6bc48f2a806b3b2c719873f00c647d2015c691212628249cc402993ce27f40f289d0804f0ad456b925a8037087c37d875c802b329437c400f803e00bc0fa800b801e002c2f385c70bda0e0c71983c90026250400291ad111210bc645820f002a390c1d08017813204ec4cd896d26de25f420e86c31f31005600587611222108a007c00b235a0f2400989290035002e8d683c900263e54719800a801b083c307800c801700140078675002a002c9414015801e1bf433a8005041e1ca4199829a801f25040028015041e0034b808705001d00564a080052ae23c9c156947328e1003600680151be208e47aa4015848e08ec6d7400fae020a741999752801b3e9c6e382411e81002e14894730686087c1124005a35a00541e48013001a001409d809501324dec0148932800b00140058409080e003400a8941235a0a3406380c9062608543549472801700542f64005802a17b42048391072a0ff4203800500e2003400a83c9002625048d684fb079e179c7198017168e531470f8a7d022e047cb83877b21f20a3406380c91432003c354800b1d79001600a85ed000a00541ca80178bce38cc72880cd0439) (ReplayFast.packedGroup 6 0x3984043865924a650dc01180251e8e3ad427d83c7283617bc3ac81c721ba0004b4d82191daa0bb42928616826b0224080965b19560342099ca0103d6357a053c02b2c22029a093c59b0b3a0e82091c541164904863a080b081f31cc461740f1ad760b3a049d4b3002501f65b8807118b60c14607406b95322c645228de500ea33045a04055860641dc029405181e229ec02a809314fe00ac37c807d00d6029496c92df02560db4998805080d701f4684841700d501f604980f900fa01ae09080f900d50486078809313d629fc53d802b115e188a078c09314fe22bc015805501f227ac090809300d602840f280f1037201f2090ca79137603e4035802b13d6291402a836d072203442438447104e1f04091812104e5048e04988af14fd03e653c97bb00aa27ac0498a7f0056242c00489bb01f229ec37c8ebb1c5a07ec53e8b5f024d03e625f81fb198e02941048423111210d425484b680ab00ac50c89eb00aa20f43ec812100a1015653c87351502015409e8a190246105c52a890b25d6298c21184a91a1229bcb36908106da16cc2d78edd1d2101564f58a45027a28644dd81230126027c1618055018e03e46c794632a2e02bc01182611d4e10e474d8eaf04ce3aa2093c62901a1048e0498a7f115e27ac01581210056024c53f8a7912161cd454081fb14fa16f433088850fa6286402840f1812629fc53c890b04e61ee444086610e6a16f40788a80824307944ec40939f26242c04980f183f629f2049c5ef0d160d3c509802b01420c4c0789367027e0872048c62b29e9023e29d81ef1a0e3b9c775800b24fd0236046873311ed023604688f71212212c04788ef012600ac472855b11d6024488c40938056024c0478575012321543f68f3b11b10236047808d0242251c4aa8f3b0fd21fac3df88230f2224544cb818912e604ac96b893106da024c046809128f6263ca85839712d5048601588cb02423dec46a412191b23cec3f387d32a72231208fc733023b26c439985d51c5200ac398812d00e2047408f9479143e3d246a9411f8e6204b408e87330056055408f8d54823b04b4399802b0baa38a403881550b5222ac08d81f705a60d3c08e8983023f07f450f411d825a3bd41a780430b4234745da8d388237055403887131ce61b249c041198a760eac2a140c3818600aa08bc48f01a1045628c8be4822704b442840b1859202c2054cce701a1029e164802a81370e1c2f184d080ff01fc4e240738b2e329cb57401f803e002c00b8073014e026c08380a9020207ec37f86c10cea179c36e800d014102a6031909b255e0a641cf409b8d8e005c4448e43074101ce00b8e4311120e8400b8d1d03f6026c03986c68137086c9ac8afe80e7002c00b8073014e041c08086ff1b7a0ccca7883010a46146c0ac85e50bda373c2e287c7138a4b4403f4073802e07ec444800b124e0f1c2e285e4808b01cc53e401f802e34747218cb51112332200bd7791ef60ccc00b95b3027600b40178d1d0016086c9c385e70dbe23746838044802f475404d801f005e3dec0fa8013002d003e2e083ba8017003c002c333000a1d8432240058152170c2e285c10dbe002ca398ef51ace205c28d8005082102a62f2800b80160e541c1895b0e0a178c1cc86e3039a0ccc0544111825a5ef2087cfe91efa08d46ef410b84525c22084c98120f504161db95ac81eb019450f40f38c5651ba078c207060a0002076c2a91e6903a629883c4808703a40ea853b2aea310406683910e62262496281531d9617147dc804281d3110c38385f3135a55ec4f181fd18d9030e8868a1e817712fc0614099841e028204bc06323c9025615c9502808b01c47e184fb05a2025c04c80951e0a3e6c73380451db60b8c7e680bb1d82060c40e40bb80e23f0c27d80451db602647cd82e505c60a0404b9623012a399c168915f1f063d4c7db915925f9011604a8e6701323e6c04b8f05005a01c47e182d127661de487580451d8202ec1708fcd2c460a0c97e91431ea502ee04b8f0527661dfc85780991f3600bc7c1917f112e3eda022c2d1012e3c149d9877f215e1de43ab811501363fbc04a8e6701323e6c0388fc30306011470191311fe2588c1708f83282e4eac1ac83570bde3fa48068fde814f22247218d1d01b902960248566801302840048a2301d203ca004c0a5144218ac01580ed03d64bb443787d90996281c0388008814b236c0778a29014a289c0fd8b3b003a3dec511867501422894503802b0b7a03c48d680a70ec2286c50b80bb0cb62872078cf7b140e288c06886370c062772076c0ed144203c4079c0a5144d03c60778a290d3a034446d8e8f143607ec7bd8a231f165e2405084e7140d03b60768a2901df1ccc50f40ed80561bcc05081eb143e1cd4513908d01a203a451195af10de1f642658f7b140d03a646d81fa81cf16e426581eb0c564e02070c13101ab07ac167824309ca1f5a068c56f074e28f4068801d147103462b780d10cea3ecc46f8b3a81a3277c7d988df03f628dc2de9077060602840159665142903366788012817f1cd452540bd9b7e02864de89c3005600d44e881ed2f96276437982bb139e1cd44eb951b0fce2214050801d13a900d64e787351b96275c05f80bd006a272c8d6949f0606271429d89c9118e3dec211802b13820acc15c86c70952271c1b78e27133d)))) (q (q (ReplayFast.packedGroup 6 0x179436b803f21362ca49578b4700b61b7402f800d0b6e077c0168045003e015c36383490151005e02680b900d217b403080170bca1b5c006954f270e4abc5a3805b00761b7402f85b72136077c0168045007e007c46b84ab19462d1460b818b034e06c43948675251a00d40198ad1158e2b945518ed115e500d673c803480671d1c48989691286038c0dd91230f2e1e5405590dd0eae043445380a3216e196c0198b04809b00fc2f6909b0bca1b5c5949387255e2d1c02d86dd00be00342db81df005a011400f8003009a04d402b84ab01160afa02bcf7522d628bc4e286c11cf219d45618adf00662aba026c0690bca1b5c006954f0bda4e1c36e86c7024e1cac2c281ab074100ce0658207005f1bb415c952b0faa1f3c43b87db0c1100b601785e50dae00b2017c0572012413c363402d8bda179436e9750803f3dec01786ff008a32fc00f833b1b8253c200fc0330dfe003468e802d01ba011400f86d50e1e000c03482b309161b1c65b8ccf027a55441af807f1b9e4154b8e4033808a007c37f800300d207fc019804d0a0a561c7034033803e01c403485f30086046404988ab2112016400981df0065013609d88cd0d863e6a022ce51007e322a017c003003e1592016c03f003e00bc01693871916179c36f854c807f35c40fd403381ae1b341648d68801b1a5c040400380d200fc1cb83910712000c36c86d70bce00cc0068ed7028e4abc1df40338bce40640ec8318801b000c36b85e70df61bfc05c943d007e0e5c034955500c2077c37e83910de61b941cd80af03ea4abc019806b001a1afc33a804512f61f0a006c17b2b4205944d0800c806717cc03c400d8f76249c02985670626150c0008fc11da6373477c8fb51cbe1eb403b4003807e0e5c1cd839100d201bc001801f11123a3cab381ff12a224440fd842305661b043638675020202bcaac800d002637945ab8b41170e2c646608a98800701a401f806f072e0e2402681fb00063b5c3a6814725120efc0b983a1028a050c95d8033024a1b0436385e30d321c942968221127600d2001c03f073601a4037804d03f602e40018337022e0acc363810106660cf410f95590179045e06e89810103191c35f4003807e0e44034804d03f6249c1cb806f07120e6c394872b0d2e3f143dd85a32c4a06c447e955900aa179c2e3800309de0d2408b404d9f220132037c391072e1b743709563098e020426684e90bce0134037854d00a6150c1898fc30be601420a3d4f7067e247a0a2c39707123b5c5a5874d024a559c1df405f80be55620a0cf791f6236e209fc637136900fe2f685e5007e171c44b4079808601e2035c0cb00d501e603c80d7805637cc07740b981ae036c19a86992b31002601580b90011047684d92af09b1024e36a802b0b820464455908900e2024c0ef910901dd046e3998a4a82331ccc398815500e2046470789891b7628ec5e9800b023e353208cc73302aa01c41a797790232010c33687128233007cbbc80ef0e663bd401582bb0b2e047437f81550e0e01c4124951f05921f5c41d813f245604646f9811b0dce352209fc02b0e0e292c25e94a700ca39dc271409783a6025c95484f4811b02343a14139811a1d8a084c02b0282287a076c1e52969032e015830b2a3a0c140388a1281830794076403d801e0f3c00e86f30baa212c0fb860d027e04e401e80cb018a03644068337168a06c497980c106a21b1c18892752f123b3479f40c1879e1f947a78f5111e20f746d6403d803a3dec01e8109028a56da01ec01d0182031c1599077196e00f20a2c33d20ed042660b8911021104fe00e9093067a4dd201ec33d007a572a09cc6430c522db209bc0c5084504d61e787a0807b003c7478a4906e618342ea81f7079e0e747a686431399007609b8a6c801f04dc5368137007a005c007801d1a8600746078b7103d601f49bc81fb14fa0d3c5e586870271005e09b803d001e006400b897d1a8607ec53e8c0f16e201f40f5809110de1f648848c90810702445b84017a0ee1bcc8d6908d06063dec48881fb14d600ac04181351a1e3444621801716b504d625d8a6914ce283447f89cc810731346918b651a4a005e15c81eb190d003e09f800f1222005c026400f8ec2108c007869d00a1003e0a2800f010616dc2e3814720ee1c5c1de8349027a1b1c2058135122602820a3cc0f14fa2bdc6938c911a26343437681312d5620d477240838106179a0a2c6d70dfe1bcc2f392c5181e34fc57b8c5b1a4e077c68982b90c5904fe4ae8cd117da240c0fd8b3b1996271433a868b199a2ebc0368c76807b15c49b9814702921d84bee803705a6077c007813f0846010c01e832d255e24fc02a854d028900f60a381492fba00dc3b0842300860b4c0ef813f007a51cc02a8145841a029e39988ab2112029a01ec14702925f7401b87610846010cac38c1705a60184a8381df001e04fc34c89810d7a00f45a28be903620d441819359041a22ac84481450bca1b7c180814b8e66029a0a2c405080e051201ec6bd0dae1bfc2f296fb080a101c7c18f9b1f4a399c6f68269007a396a0a4c733023904fe09f8638828f1ccc69e40698d1601a208ecd37023a2f2209fc1e10be504e6a958c22826f1cd45324135949e26ba07ec26904da3cc2012cf09045a091c7c14023826a022407e8f1301fe3e7c06480c7274e) (q (ReplayFast.packedGroup 6 0x4c33884d316fa1792009c0090b86004495886e2800b00240068031008600240098f332136330c2f981df000a011431a8061079e003c0258053097a046a025cae912a6085a021c0310012004c799909b1986077c0088003000a010c31a804a80874abc9c3853b0086131c0e9805f15b213d2002c0310012004c799909b19864e1c0ef80710096010c002824c807f4abc01f40619976012a029c01303be1c1cbda86cf2fb207a407c403f8b9e0474b0d40358e0e0182008c0090df600d40348941255e1bf437f803f02ca00c479996b51f921b5c84d8cc300761c8402a871f0ce25c3c383805300ce0c4c008406781fe1382008c351020e0042029c0090df600d40348941255e1bf437f803f02ca00c479996b51f92426c661872100aa1a8ca3591d50db21c1c8bb977b069603dc56a80532ca2159201fc0090df600d403480311282426c7998cc32d6a1c8402a92af0dfe51ac37e86d90e0e2e0c01f81a30696464402985650ace550ca6c4053aeee2ee443f403f806a0024018806912823cccb5a8b830e421bfc38384e08077187431940358df61bf43728009006200d400187330056287c34f8a4b008617cc389827511522b9c57d8eef15f900d637f863500621bf437d86ff008617cc372871311521c1c39987312f6a1b3cbec80f9124a3b1c69e4009801200d41a78052806b04b43134009950a002401880670be600fc1e7800f025a319c035803505a648ac652803a806b077c01d86fd0ab200d2035c12d150a1c1c0888a2d0e2622ac8448837184e01aa01dc5f3008600ea035d0811801019e033803f0d225494368406780d6424c029c7330e62214408f8bd280830adc39880b0807f0104096803f0032536c399812d18ce00ac6588bcd18ba0c1c38988ab211254e45b9404180e2002608c88ab21120022011c02319d100fe01f812d122207ec428403f8df60064018870706663bd4a39977928f2019c1d1803f06525e4c35886bb0082014a01fc0310032019c77a94792ef251cc1998ae900321aecb53815500e21bec38383a30782014c03782df046e00fa029c15500a501be288856680cf3bd4a3c977906662ed40aa8ae9006205f482081b10782168c28d86bb00a7588c01fc733013900d62638096806300d4033859d007e00c47c8812700a61c7c34c8869196e0b4a029c03f00ce00c47c881270d8100c601882d303be00fc31c80670b2e00d4029868b0d22010c399802b143e19b45428df280a700d401882d303be00fc31c80670b2e51cc0968c5110f200ee399803b005500c60338597006a00c4a39812d0e6600ac62e8a1f14962be46948307052d00c601f8067006a16740ee80310b2e10a421b86ab0e3e260439286912006037c254925700861c1c09e856500a6135c7558e6f1d6e3afc0f98eb90506066c22f87330119016639482e915ad00fe01a8113006a2a1412480670b2e1c1c08c88ab2112016401f8c4e80b3016408c403f825600fa035c3330225019e77a812d006a019c3998851005631740ee868b234a0c1c16987270646077c36b82a10211019e01a80670da100ee62e803b143d019e033806f00d619d4396872705d21b6416b8c1680df3bd409680350be6512477580430e6600ac57c8c5d14960c1c13a406b80ce4e6477a812d006a059c3998d49179a352c50f8e7b0fc1019e77a812d006a2142030c1212f690166455805915c50116021804480b320dc38389251a42124cbda4057afb21ccc39897b515c60c1c0568a3a809717cc36580d6806b00d402980350e0e023c02581df0e6600ac5258445059e501c7a187d906da22c47af871280a71ccc026c02b294e292a025c0350e0e3f8c009808f027a17b41c6856912820ecc760911104ca27847cd825301dd00d63838035002603343468209014900d6aa280352e8a4b6201ac707009600d496b404baa8a5d12022c635014e383a01fc733018500d61c8839712a2159a019c6c10e5231fc393402d97be081c59240258a9e15246894017819641fa006c00d0006005c01286f320ee1c5cae7840527d100960128003002e1592012c02f2b0e0154006801700b201a401f91e7003e02cc1b6802d008a000c353802516b200cc2f9801303be035a019ca7d16d62ce45b18b8700962c92012c055006617cc53e81ef021e17dc2fd8f851b6e1af4012403383de00d2017c0030066005c0168045007e007c03482ef145e271429f85610196043c017803586263f0a017c0cb0be629f45fb8bb7187617ec2f885f703ca00ba019c017007e007c0018069079e0bbcae7853f0ac20f3c02983131f863ed42f980670be618dc53e4017801a00b465f8045003e000c37e89110846031c0628761056632dc9328063013100360168045007e007c00180690bda17940309387255e426c36e86d7168e003402f805b002e04dc01a8033079e234c1e384d5095255448b5817500e635ac47d9077067a11443a387ad027e050201dc3071be500ce2f693870bca1b5c01a80c7255e2d1c02d86dd00be00340168045007e01a41d087610d821b1c65b89c50cea45ac0658e7915be2b845678aaf00da2a7a00bc5ed270e17949578b4700b61b5c84d8069002e11642548033006b003406e89810d820a443944033801a11642548b450b3a537200bc03f0bda426c2f286d7165200b40018135002e271406585ed270e) (ReplayFast.packedGroup 6 0x4403f802d004a000c18d807b03ee00e2002c01100fe01042de8013001e0094001831b000a02049c08090801f004403f85bd0026002c00a806b00a22cc427e8d9d0086094c6f3808b006e003c02a803b0e51003e2c383230e4a2cbc02c874d001d00de393872b0cea0c3a00ac00b002201fc065801500c2019c02982070dde020c01b956d012900de034800b010601ccb5e8065009e008e2cb800e80331c9c39482e903660d0c5a640158196004403f801303ca005403b805700da09bc33a82a30e4e41cc02c4015802201fc073800d0009004e746800d002a0014008807f0b7200643ea886b110e4bb42ef862b06360db41ba80510086012496f8037001e36749c8801280330014008807f0b72008c020808f005a01140378071019618ac37782c10bb643d443280190fb621c403a82dd0a0e1812047c0050126032c265808e8047004403f8023012218ac04940918122024e0288055221102460659787011f442402b4023802201fc2dc802d008a01bc03880cb0c561bbc16080f30bb6008c87a80eb10ca1f6c3f188710096080c16e86890c0a192c283867b11c502367988e3b04d23ce2008d093067e3a1a002c005002100b6002802c811700140914085800a0452041c00503cd0206002897e80ff001453e407d800a590a03dc00517b501e6002894880ef00144a64075800a302a039c005155501c60028be480df00145ef406b800a24a2034c0051785019e0028bd480c300145d44057800a30aa029c005174101460028b40809f00145e3404b800a2e5a023c005157d01160028b24808700145b140418d9e0034009c005170e04cc03a801114022c1c4cd80130d9e327c88487d50f9e21ac3f1809114fa5de437d939921261a446378323063e059c0b5800f0992093c2c18059025e563201fc4c9001d00ce3459379006500f696b800e806b15fc007401786de0342008cd3500220d3c6348bd7183226445c0896703ee005c69980198dfa24dc05a836a802f0ae406595610f9e1f6c34584fb0de207ec53e8b7b040e005c4b18f2d06460a5436b866b2e1e3c8c28385fd2a5900465eb8c191abe00446998c9d12ea0aec5818b810196558401a87cf14fa1f8c00c9092806b1bb42de8c1905762f5c4c68b8112ce55844ab806d01da1f543e782a5054e19ec0b4816b0f7e221cb55813904e619842618813013e107a008cc9d1606195401a800f02d600f42c38010807b306415d86fd0e4e4e6433a8a7d0b7a010201ac9910846031444486fd099e165c2e9939912ee4db4097934e802330646a787351ac2357c4c88c9d057600d4581816b007a29f4008803f1a66108c174867500834dfc5eb403f898200fc831403d98320aec4c890930df61a441918059121a222469940359a9e1cd46b0856b006a29f49cc86fb2b2e0b2c01e40359832327415d856b002200d469980cf098200fe3769068806b00442b58fbd1832327415d8d4f0e6a358405c8d5f0dfa222421880350cea51cc63486ef24c212e4b50803d87461a9201acd010ae605ac581402f9b2615b46e940258f1600c200fc0e5120d007623980e8801f00740028f171a8e003c6488025003e350a012c02514fa2f2c607800f00e207b488487d510d6020a012cf171a8e5de4007c00f003a3c5c398800f803a00940078d47025a3502007c005004a00d400e8d43003a2f2c62d81ed00fa2dc4a9580e70faa29f443586fb001e190c0428e6b19ee152c6a24025806a00740028d47004a0074bee802e807719d44294025803a34fc62d82b915ee33dc0018d13001e0dbc012807d1c4d00d6ac5801d807a299c006801c806300140284023819608f4125401986465972009c05514a2175400980190046212c29d8373140200c43218f7b152a397459b4031909614ec1b98a0100622a544db80d4806328040da80e1167d008e2ea801906e600146ab8b072946280403a8b8702660d82009c00500a22944500884b2a3a14ec2ae91111ef6004c0118afd2d7a2bca011d6fd0fae20ec27184bb14bd004e6308b3718aa07ac078400b800a002a008c5b90b7a357a005c6f300a1002639a8e28800b002401880050026008c008801f001601c401d85f31d5a00fa008c009001a00c40048005002600ec0088034807734b417d803a80230014011803100220f3c915800f00aa1c1c3998ae31a4203d4bda403f8e0e089a01ac5f300ad008e00480350bce00242e080230012004436f86dd007e00c40028035074624444a78f370251008e00980090062008a01fc009000a00c40098035027a00ee0278703072e02ea01ac1df002617cc0048035001a011201ac013001200c40498023803e3f5c245401380121c1c0238069002601c408c947311561a8c4a0908903be4abc9ac802300821532011c01328e61a8c0048047000a25049ac8ef5066647542e180110bca01ec49f8ce30135004e0048941001201a40238c6b001201a4369801100261cac19180050012010c2e1804700d200ec0ef97b500d21c1c39880b7006a1d043ec87d11162383c67280170e19004e0028009002600c400880430b9e170c02380690076098c0e796b503a612e4338841703be0e8c2c385110a421c9402a803f001e0f3c2f28449089a008c1a48cbb04ad010e00485c31a32001201fd1c90295004e00280090b86346400485c3002200c401f80090b86))) (q (q (ReplayFast.packedGroup 5 0x1f5c1b6883b09c612e425d80151d9600c452e800b19f50056018884b00a20c4438a85ef0c625b844d4400f8cc60022005d1ad002d000e0858002801300c47bd800510960cf41a4834b001e158c05080151416278400880011b32040cbb9802b0046002c1388eed0011004600880251b3200344d9401580620d247bd8005027a028400a833d1096003c9418562801f00c48d68031001e001409e884b0e2a3dec39480a1002b244c54381f700523ac2007c00f000a00046cc802b026202fa007c00f000a0004004400f806200141818f7b001e00ac00289ab00620c0c79787d71076001409e884b0e2a3dec29d84e3097212ec54689130eba2ba4b70400f958a2ab45608ac92d7e2b1a004c5cd1b310016018800f000a212c2af80510e2a0c442748ae9003600541a48008801f00c4002884b09d2014438a801506225b842af965b001e026200ac0632ab1003e1a480508013596c04c40058062212c2af8049000a4e9c929808724ea02249e394370cb200f401080c52e6613dc36e85e9000200744eb80091ab200540078a92803b00a46ac80150022009458040159e9a3d440218f4e800b00c437980311096157c7bd87190692005400e802d000212b425a80fb000a34642f68e710dba017a002c1f70052028449d9711000a00da016c0db019211dc23886c1005a034c22b805b01310076024801c802b0124019801501b240c423f803524ee00ba01bc03f1b5900b6018821f0eba1b74a5c4005800a00b2019c8c1002b00cc00a803b1fb9005601b8013002a3772019c039006600640208dd0807300e46ed80431bc100ee7f3803b1bd500de6ea80a1046a09041238f771e9642747d0402f806e0114017804b0026011c6ca404b9faa15b477e402f806600640174045808a00cc00c8dd8808b37a40098fda806f01147f08037009500e601b80391fa5014683b8030807f3d3c01d8f4c806b00fc01a404f83ca570c060404b9e063fcc2b68fec80933a3c01840479bc615b46f440459bde375c6cb402d93d2003c4f340059ada00b4002404387a20342020c3db01a100ee1eb80d080730f74068403787d20342019c3f501a100b61f180d0804b190c068401987ce034200ac3d501a1004e1f780d080231924068400f8c760342005c56b02f1001604680051c96099c729400581fa09aa000c0011ef600c2001cd7b046a3a52000c00120ee0d2400681f7109600443c686c712760282000c0112f12000400580328003004c008807f008216f40028079005a01140378071009601f406586ef058200040238003001653f400c80370cea1c949bf865d010a2214638888d097601d2001c04b008a) (ReplayFast.packedGroup 4 0x4a001c00100620144004800301fe3b144258715004d000e018805100160c44181802b000a004c00380011b32000c975883d0fb2003cb7e8a10801f000400589b8800700c400191ad00162982003c0311096002493a800321f2001409e802b009a003c003800d239e547c0fb8e9b087e2902004c00900a1004e0008010801f002c53b40038016000c006800f002226e401880a10016014418883030056212c29d8e2706c20ae40f28b9e802300140058a52801f002c001800d000a294c0018017001600340078a42800700a4018800303ee001409e80a11096006c0088019002635ec93a8e9a803707dc002813d00163a740008d98800700c402881f7000a04f4188884b060600ac00a801d2152239c0018e9d141626cc08289e0800700c400d8051000a04f405083110022000c123910f1d2d0076002813d01423a640088f4c8037001409e80a11af600446d640158062014418883030056212c29d805d002a397454d400b800a002c05f40158056001400f400b8062002c00280510e6a013409e86ab10961c5401581f72a3e3a7409d86b50d6e3a6c74b8107004d002e005800f8062212c007805080170284018800500a21cd40268311060600ac0058c3d1592013c5cd400b806200140288735009a04f44258303005614ec15c8f2f271a)) (q (ReplayFast.packedGroup 1 0x144181884b0a76004471389b8800b00c4050800b00a20c44015800503ca2e7c001800d002900160188051062200145058003060600ac425853b280e) (ReplayFast.packedGroup 0 0x80310056001415c80030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43731 : (runProg 6 (evenMask 217) (s43731,get4 s43731 0) p43731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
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
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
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
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h94 h96 h112 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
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
  have u63 := (R u127 Z3211 127)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s43731 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,(R (R (R Z4795 u12 12) u76 76) u90 90),Z917,Z917⟩,⟨Z1851,(R Z5376 u90 90),Z1851,Z1851⟩,⟨Z2632,Z6891,Z2632,Z2632⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3801,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R (R Z4901 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R Z5529 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2848,Z7064,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4032 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1393,(R Z5044 u78 78),Z1393,Z1393⟩,⟨Z2196,Z5741,Z2196,Z2196⟩,⟨(R u121 Z3058 121),(R Z7386 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z654,(R Z4655 u112 112),Z654,Z654⟩,⟨Z1740,(R Z5181 u84 84),Z1740,Z1740⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6746 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3430,(R Z7625 u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3674,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,(R (R (R Z4820 u12 12) u76 76) u93 93),Z969,Z969⟩,⟨Z1894,(R Z5419 u93 93),Z1894,Z1894⟩,⟨(R Z2664 u116 116),Z6926,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z268,Z3837,Z268,Z268⟩,⟨Z1177,(R (R Z4927 u78 78) u86 86),Z1177,Z1177⟩,⟨Z2059,Z5653,Z2059,Z2059⟩,⟨(R u127 Z2865 127),Z7097,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4168 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5080 u84 84) u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2226,Z5786,Z2226,Z2226⟩,⟨(R u127 Z3255 127),Z7493,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z4734 u12 12) u76 76) u78 78) u86 86),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1761,(R Z5220 u86 86),Z1761,Z1761⟩,⟨(R u127 Z2446 127),Z6794,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3500,Z7707,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z986,(R (R (R Z4852 u12 12) u76 76) u112 112),Z986,Z986⟩,⟨(R (R Z1945 u46 46) u54 54),Z5464,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2681,(R Z6957 u116 116),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z3976 u12 12) u76 76) u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),(R (R Z4952 u78 78) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),Z5675,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7168 u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4295 u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z5113 u84 84) u93 93),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2245,Z5825,Z2245,Z2245⟩,⟨Z3323,Z7521,Z3323,Z3323⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R (R Z4753 u12 12) u76 76) u84 84),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1805,(R Z5272 u86 86),Z1805,Z1805⟩,⟨(R u121 Z2535 121),Z6833,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3534,Z7763,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3757,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1072 u86 86),(R (R Z4873 u12 12) u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u7 Z1986 7),(R Z5490 u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6999 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4008 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1372,(R Z4998 u78 78),Z1372,Z1372⟩,⟨(R (R Z2157 u46 46) u58 58),Z5696,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),Z7295,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4488 u112 112),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u65 Z1695 65),(R Z5152 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2289 u112 112),Z5860,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3382,(R Z7586 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z866,(R (R (R Z4774 u12 12) u76 76) u86 86),Z866,Z866⟩,⟨Z1827,(R (R Z5328 u90 90) u93 93),Z1827,Z1827⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6867 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3586,(R Z7815 u116 116),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z935,(R (R Z4801 u12 12) u76 76),Z935,Z935⟩,⟨Z1859,(R Z5385 u90 90),Z1859,Z1859⟩,⟨Z2639,Z6895,Z2639,Z2639⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3808,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R (R (R Z4907 u78 78) u84 84) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2042,(R Z5542 u93 93),Z2042,Z2042⟩,⟨Z2852,Z7072,Z2852,Z2852⟩⟩,⟨⟨Z386,(R (R Z4043 u12 12) u76 76),Z386,Z386⟩,⟨Z1403,(R Z5054 u78 78),Z1403,Z1403⟩,⟨Z2206,Z5755,Z2206,Z2206⟩,⟨(R u64 Z3077 64),Z7412,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4667 u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1746,(R Z5190 u84 84),Z1746,Z1746⟩,⟨Z2402,Z6753,Z2402,Z2402⟩,⟨Z3446,Z7636,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z974,(R (R (R Z4824 u12 12) u76 76) u93 93),Z974,Z974⟩,⟨Z1902,(R Z5428 u93 93),Z1902,Z1902⟩,⟨Z2669,Z6932,Z2669,Z2669⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3858,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1195,(R (R Z4933 u78 78) u86 86),Z1195,Z1195⟩,⟨Z2072,Z5658,Z2072,Z2072⟩,⟨Z2874,Z7113,Z2874,Z2874⟩⟩,⟨⟨Z436,(R Z4184 u84 84),Z436,Z436⟩,⟨(R (R Z1576 u32 32) u63 63),(R Z5090 u84 84),(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨Z2233,(R Z5796 u112 112),Z2233,Z2233⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7497,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4739 u12 12) u76 76) u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,(R (R Z5233 u86 86) u93 93),Z1765,Z1765⟩,⟨(R u64 Z2462 64),Z6801,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3506,Z7737,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3732,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z990,(R (R Z4860 u12 12) u76 76),Z990,Z990⟩,⟨Z1951,Z5470,Z1951,Z1951⟩,⟨Z2685,(R Z6969 u116 116),Z2685,Z2685⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z3982 u12 12) u76 76) u86 86),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z4959 u78 78) u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2115 121),Z5681,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2939 57),Z7203,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z512,(R Z4308 u90 90),Z512,Z512⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R Z5131 u84 84) u112 112),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2253,(R Z5838 u112 112),Z2253,Z2253⟩,⟨Z3351,(R Z7537 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1815,(R (R Z5285 u86 86) u112 112),Z1815,Z1815⟩,⟨(R u121 Z2544 121),Z6841,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3548,(R Z7774 u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3778,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R (R Z4878 u12 12) u76 76),Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z5497,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2764,(R Z7036 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4014 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1378,(R Z5013 u78 78),Z1378,Z1378⟩,⟨Z2164,Z5702,Z2164,Z2164⟩,⟨(R u57 Z3021 57),Z7301,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z602,(R Z4528 u112 112),Z602,Z602⟩,⟨(R u65 Z1703 65),(R Z5159 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6715,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3388,Z7591,Z3388,Z3388⟩⟩,⟨⟨Z878,(R (R (R Z4781 u12 12) u76 76) u86 86),Z878,Z878⟩,⟨Z1831,(R Z5353 u90 90),Z1831,Z1831⟩,⟨(R (R Z2610 u116 116) u122 122),Z6875,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3594,(R Z7828 u116 116),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3661,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z942,(R (R Z4810 u12 12) u76 76),Z942,Z942⟩,⟨(R Z1868 u116 116),(R (R Z5397 u90 90) u112 112),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2656,(R Z6899 u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3822,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z4914 u78 78) u84 84) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2048,(R Z5564 u93 93),Z2048,Z2048⟩,⟨(R u127 Z2856 127),Z7077,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4096 u78 78) u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u96 Z1427 96),(R (R (R Z5066 u84 84) u86 86) u112 112),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2216,Z5763,Z2216,Z2216⟩,⟨Z3091,(R Z7442 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u7 Z713 7),Z4688,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1752,(R (R Z5199 u86 86) u90 90),Z1752,Z1752⟩,⟨(R Z2425 u63 63),Z6770,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3456,Z7654,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3694,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z978,(R (R Z4841 u12 12) u76 76),Z978,Z978⟩,⟨Z1921,Z5445,Z1921,Z1921⟩,⟨Z2673,Z6938,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z304 7),Z3864,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u96 Z1217 96),(R (R Z4941 u78 78) u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2079,Z5664,Z2079,Z2079⟩,⟨(R u64 Z2886 64),(R Z7126 u116 116),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z459,(R Z4247 u86 86),Z459,Z459⟩,⟨(R u96 Z1584 96),(R (R Z5095 u84 84) u112 112),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2237,(R Z5800 u112 112),Z2237,Z2237⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7505,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z4744 u12 12) u76 76) u78 78) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,(R (R Z5251 u86 86) u112 112),Z1788,Z1788⟩,⟨Z2472,Z6807,Z2472,Z2472⟩,⟨Z3519,(R Z7746 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3738,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1028,(R (R Z4864 u12 12) u76 76),Z1028,Z1028⟩,⟨(R (R Z1971 u110 110) u118 118),Z5475,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2691,(R Z6980 u116 116),Z2691,Z2691⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z3988 u12 12) u76 76) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1341,(R (R Z4970 u78 78) u93 93),Z1341,Z1341⟩,⟨(R u121 Z2123 121),Z5685,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2946 57),Z7232,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4396 u93 93) u112 112),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5135 u84 84),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R Z2264 u12 12),(R Z5843 u112 112),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3357,(R Z7559 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,(R (R Z5294 u86 86) u112 112),Z1819,Z1819⟩,⟨(R u121 Z2551 121),Z6856,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3564,Z7799,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3784,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z4883 u12 12) u76 76) u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R Z5521 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7054,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4020 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1385,(R (R Z5022 u78 78) u112 112),Z1385,Z1385⟩,⟨(R (R Z2183 u110 110) u122 122),Z5714,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u57 Z3034 57),Z7309,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z625,(R Z4564 u112 112),Z625,Z625⟩,⟨Z1724,(R Z5170 u84 84),Z1724,Z1724⟩,⟨(R (R Z2318 u46 46) u61 61),Z6719,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3415,(R Z7595 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z887,(R (R (R Z4787 u12 12) u76 76) u90 90),Z887,Z887⟩,⟨Z1835,(R Z5357 u90 90),Z1835,Z1835⟩,⟨Z2616,(R Z6883 u116 116),Z2616,Z2616⟩,⟨Z3609,(R Z7844 u116 116),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3668,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z964 u84 84),(R (R (R Z4816 u12 12) u76 76) u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1873,(R Z5406 u90 90),Z1873,Z1873⟩,⟨(R Z2660 u116 116),Z6920,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3827,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z4919 u78 78) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2054,(R (R Z5569 u93 93) u112 112),Z2054,Z2054⟩,⟨(R u127 Z2860 127),Z7087,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4124 u84 84) u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,(R (R Z5071 u84 84) u86 86),Z1461,Z1461⟩,⟨Z2221,(R Z5771 u112 112),Z2221,Z2221⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7488 u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4704,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1757,(R Z5210 u86 86),Z1757,Z1757⟩,⟨Z2440,Z6780,Z2440,Z2440⟩,⟨Z3472,(R Z7676 u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3712,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z982,(R (R Z4845 u12 12) u76 76),Z982,Z982⟩,⟨Z1925,Z5451,Z1925,Z1925⟩,⟨Z2677,Z6946,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z314 7),Z3881,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z4945 u78 78) u90 90) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z5668,Z2083,Z2083⟩,⟨Z2897,Z7154,Z2897,Z2897⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4279 u90 90),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u127 Z1597 127),(R Z5100 u84 84),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2241,(R Z5818 u112 112),Z2241,Z2241⟩,⟨Z3318,Z7515,Z3318,Z3318⟩⟩,⟨⟨Z773,(R (R (R Z4748 u12 12) u76 76) u78 78),Z773,Z773⟩,⟨Z1794,(R Z5268 u86 86),Z1794,Z1794⟩,⟨(R u57 Z2509 57),(R Z6816 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3527,Z7753,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3753,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,(R (R (R Z4869 u12 12) u76 76) u112 112),Z1046,Z1046⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5481 u112 112),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2738,Z6993,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z3995 u12 12) u76 76) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1358,(R Z4994 u78 78),Z1358,Z1358⟩,⟨Z2131,(R Z5690 u112 112),Z2131,Z2131⟩,⟨(R u121 Z2956 121),(R Z7276 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z535,Z4473,Z535,Z535⟩,⟨(R u1 Z1672 1),(R Z5148 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2270,(R Z5850 u112 112),Z2270,Z2270⟩,⟨Z3375,Z7572,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1823,(R (R Z5320 u90 90) u112 112),Z1823,Z1823⟩,⟨(R (R Z2581 u54 54) u58 58),Z6860,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3570,Z7808,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3793,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1132 7),(R (R (R Z4887 u12 12) u76 76) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),(R (R Z5525 u93 93) u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2832,Z7060,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4024 u12 12) u76 76) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1389,(R (R Z5036 u78 78) u112 112),Z1389,Z1389⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5732 u112 112),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u121 Z3048 121),Z7358,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4616,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1734,(R (R Z5175 u84 84) u112 112),Z1734,Z1734⟩,⟨Z2334,Z6733,Z2334,Z2334⟩,⟨Z3424,(R Z7610 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R (R Z4791 u12 12) u76 76) u90 90),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1845,(R Z5363 u90 90),Z1845,Z1845⟩,⟨Z2620,Z6887,Z2620,Z2620⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z922,(R (R (R Z4796 u12 12) u76 76) u90 90),Z922,Z922⟩,⟨Z1853,(R Z5377 u90 90),Z1853,Z1853⟩,⟨Z2635,Z6892,Z2635,Z2635⟩⟩,⟨⟨(R Z189 u76 76),Z3803,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1143 7),(R (R (R Z4904 u78 78) u84 84) u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),(R Z5530 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2849 u63 63),Z7068,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4036 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1394,(R Z5045 u78 78),Z1394,Z1394⟩,⟨Z2198,Z5748,Z2198,Z2198⟩,⟨(R u121 Z3059 121),(R Z7390 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z657,(R Z4660 u112 112),Z657,Z657⟩,⟨Z1741,(R Z5184 u84 84),Z1741,Z1741⟩,⟨(R (R Z2346 u110 110) u125 125),Z6748,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3441,(R Z7628 u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3675,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z971,(R (R (R Z4821 u12 12) u76 76) u93 93),Z971,Z971⟩,⟨Z1895,(R Z5423 u93 93),Z1895,Z1895⟩,⟨Z2665,Z6927,Z2665,Z2665⟩⟩,⟨⟨Z269,Z3840,Z269,Z269⟩,⟨Z1182,(R (R Z4928 u78 78) u86 86),Z1182,Z1182⟩,⟨Z2062,Z5655,Z2062,Z2062⟩,⟨(R u127 Z2866 127),(R Z7105 u116 116),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4176 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,(R (R (R Z5081 u84 84) u90 90) u112 112),Z1553,Z1553⟩,⟨Z2228,Z5790,Z2228,Z2228⟩,⟨(R u127 Z3256 127),Z7494,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z4735 u12 12) u76 76) u78 78) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1762,(R (R Z5223 u86 86) u93 93),Z1762,Z1762⟩,⟨(R Z2449 u112 112),Z6795,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3501,(R Z7716 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3725,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z987,(R (R Z4856 u12 12) u76 76),Z987,Z987⟩,⟨(R (R Z1948 u46 46) u54 54),Z5465,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2682,Z6960,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z3978 u12 12) u76 76) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R Z4954 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2097 57),Z5677,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7172 u116 116),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4296 u90 90),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u96 Z1637 96),(R Z5127 u84 84),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2247,Z5826,Z2247,Z2247⟩,⟨Z3326,Z7523,Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨Z1808,(R Z5275 u86 86),Z1808,Z1808⟩,⟨(R u121 Z2538 121),Z6835,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3545,(R Z7764 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z4874 u12 12) u76 76),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u7 Z1987 7),(R Z5491 u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2757,Z7012,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4010 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1373,(R Z5000 u78 78),Z1373,Z1373⟩,⟨(R (R Z2159 u46 46) u58 58),Z5698,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7297,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z544 u76 76),Z4494,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u65 Z1698 65),(R Z5155 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2290 u76 76) u112 112),Z5866,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3384,Z7588,Z3384,Z3384⟩⟩,⟨⟨Z873,(R (R (R Z4775 u12 12) u76 76) u86 86),Z873,Z873⟩,⟨Z1828,(R (R (R Z5333 u90 90) u93 93) u112 112),Z1828,Z1828⟩,⟨Z2596,Z6869,Z2596,Z2596⟩,⟨Z3589,(R Z7817 u116 116),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z938,(R (R Z4803 u12 12) u76 76),Z938,Z938⟩,⟨Z1862,(R Z5388 u90 90),Z1862,Z1862⟩,⟨Z2651,Z6896,Z2651,Z2651⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3809,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R (R Z4910 u78 78) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2043,(R (R Z5544 u93 93) u112 112),Z2043,Z2043⟩,⟨(R u127 Z2853 127),Z7074,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z387,(R (R Z4044 u12 12) u76 76),Z387,Z387⟩,⟨Z1409,(R (R Z5058 u84 84) u86 86),Z1409,Z1409⟩,⟨Z2207,Z5758,Z2207,Z2207⟩,⟨(R u64 Z3088 64),Z7413,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z705,(R Z4668 u112 112),Z705,Z705⟩,⟨Z1749,(R (R Z5193 u86 86) u90 90),Z1749,Z1749⟩,⟨Z2405,(R Z6762 u116 116),Z2405,Z2405⟩,⟨Z3447,Z7639,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z975,(R (R Z4838 u12 12) u76 76),Z975,Z975⟩,⟨Z1905,(R Z5429 u93 93),Z1905,Z1905⟩,⟨Z2670,Z6933,Z2670,Z2670⟩⟩,⟨⟨(R Z295 u78 78),Z3859,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1203 u32 32),(R (R Z4935 u78 78) u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2075,Z5660,Z2075,Z2075⟩,⟨Z2878,Z7114,Z2878,Z2878⟩⟩,⟨⟨Z440,(R (R Z4192 u86 86) u90 90),Z440,Z440⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z5091 u84 84),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2234,(R Z5797 u112 112),Z2234,Z2234⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7499 u116 116),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4741 u12 12) u76 76) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1768,(R Z5247 u86 86),Z1768,Z1768⟩,⟨Z2463,Z6802,Z2463,Z2463⟩,⟨Z3509,(R Z7739 u116 116),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z992,(R (R (R Z4861 u12 12) u76 76) u112 112),Z992,Z992⟩,⟨Z1954,Z5471,Z1954,Z1954⟩,⟨Z2686,Z6975,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z3983 u12 12) u76 76) u86 86),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z4961 u78 78),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2117 121),Z5682,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2940 57),Z7207,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4344 u112 112),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5132 u84 84),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2254,(R Z5839 u112 112),Z2254,Z2254⟩,⟨Z3352,Z7541,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1816,(R Z5290 u86 86),Z1816,Z1816⟩,⟨(R u121 Z2547 121),Z6843,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3550,(R Z7780 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3780,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R (R Z4879 u12 12) u76 76),Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z5500,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7037,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4015 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1379,(R (R Z5014 u78 78) u112 112),Z1379,Z1379⟩,⟨Z2166,Z5703,Z2166,Z2166⟩,⟨(R u57 Z3022 57),Z7303,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z609,Z4547,Z609,Z609⟩,⟨(R u65 Z1704 65),(R Z5163 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2295,Z6716,Z2295,Z2295⟩,⟨Z3390,Z7592,Z3390,Z3390⟩⟩,⟨⟨Z879,(R (R (R Z4782 u12 12) u76 76) u86 86),Z879,Z879⟩,⟨Z1832,(R Z5354 u90 90),Z1832,Z1832⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6876 u116 116),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3595,(R Z7832 u116 116),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3663,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z943,(R (R Z4811 u12 12) u76 76),Z943,Z943⟩,⟨(R Z1869 u116 116),(R (R Z5398 u90 90) u112 112),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2657,Z6900,Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3823,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z4915 u78 78) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2051,(R (R Z5566 u93 93) u112 112),Z2051,Z2051⟩,⟨Z2857,Z7078,Z2857,Z2857⟩⟩,⟨⟨(R u1 Z396 1),(R Z4100 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5067 u84 84) u86 86),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2217,Z5766,Z2217,Z2217⟩,⟨(R Z3095 u58 58),(R Z7451 u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u7 Z714 7),Z4695,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1753,(R (R Z5200 u86 86) u90 90),Z1753,Z1753⟩,⟨(R Z2426 u63 63),Z6771,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3469,Z7661,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z979,(R (R (R Z4842 u12 12) u76 76) u112 112),Z979,Z979⟩,⟨Z1922,Z5446,Z1922,Z1922⟩,⟨Z2674,Z6939,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z305 7),Z3866,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u96 Z1228 96),(R (R Z4942 u78 78) u90 90),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2080 u112 112),(R Z5665 u112 112),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z2888,Z7133,Z2888,Z2888⟩⟩,⟨⟨(R Z461 u12 12),(R Z4248 u86 86),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u127 (R u96 Z1586 96) 127),(R Z5096 u84 84),(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨Z2238,Z5805,Z2238,Z2238⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7508,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4745 u12 12) u76 76) u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1789,(R Z5252 u86 86),Z1789,Z1789⟩,⟨(R u64 Z2473 64),Z6808,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3521,Z7749,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,(R (R Z4865 u12 12) u76 76),Z1032,Z1032⟩,⟨(R Z1973 u118 118),Z5476,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2692,Z6985,Z2692,Z2692⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z3990 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1346,(R (R (R Z4972 u78 78) u93 93) u112 112),Z1346,Z1346⟩,⟨(R u121 Z2125 121),(R Z5687 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2947 57),Z7253,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z519,(R Z4403 u93 93),Z519,Z519⟩,⟨Z1659,(R Z5136 u84 84),Z1659,Z1659⟩,⟨(R Z2266 u12 12),(R Z5844 u112 112),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3359,(R Z7562 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,(R (R Z5295 u86 86) u112 112),Z1820,Z1820⟩,⟨Z2556,Z6857,Z2556,Z2556⟩,⟨Z3566,(R Z7801 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3786,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z4884 u12 12) u76 76) u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R Z5522 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2771 u125 125),Z7055,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4021 u12 12) u76 76) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1386,(R Z5025 u78 78),Z1386,Z1386⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5718 u112 112),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7322,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z638,Z4583,Z638,Z638⟩,⟨Z1726,(R (R Z5172 u84 84) u112 112),Z1726,Z1726⟩,⟨(R (R Z2319 u46 46) u61 61),Z6720,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3417,Z7596,Z3417,Z3417⟩⟩,⟨⟨Z888,(R (R (R Z4788 u12 12) u76 76) u90 90),Z888,Z888⟩,⟨Z1836,(R Z5358 u90 90),Z1836,Z1836⟩,⟨Z2617,Z6884,Z2617,Z2617⟩,⟨Z3610,(R Z7846 u116 116),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),(R (R (R Z4817 u12 12) u76 76) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1874,(R Z5410 u90 90),Z1874,Z1874⟩,⟨(R Z2661 u116 116),Z6922,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3830,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z4921 u78 78) u86 86) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2055,(R (R Z5570 u93 93) u112 112),Z2055,Z2055⟩,⟨(R u127 Z2862 127),Z7090,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4131 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1464,(R (R Z5073 u84 84) u90 90),Z1464,Z1464⟩,⟨Z2222,(R Z5772 u112 112),Z2222,Z2222⟩,⟨(R (R Z3120 u122 122) u128 128),Z7489,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),Z4716,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,(R (R Z5215 u86 86) u112 112),Z1758,Z1758⟩,⟨(R u127 Z2441 127),Z6782,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3475,(R Z7683 u116 116),Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z35,Z3713,Z35,Z35⟩,⟨Z983,(R (R Z4846 u12 12) u76 76),Z983,Z983⟩,⟨Z1928,Z5452,Z1928,Z1928⟩,⟨Z2678,Z6952,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z315 7),(R Z3898 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1242 57),(R (R Z4946 u78 78) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),Z5669,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2901 u54 54),Z7158,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4284 u90 90),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u127 Z1598 127),(R (R Z5103 u84 84) u93 93),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2242,(R Z5819 u112 112),Z2242,Z2242⟩,⟨Z3319,Z7516,Z3319,Z3319⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R (R Z4749 u12 12) u76 76) u78 78),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1797,(R Z5269 u86 86),Z1797,Z1797⟩,⟨(R u57 Z2512 57),Z6817,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3528,Z7754,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3754,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1047,(R (R Z4870 u12 12) u76 76),Z1047,Z1047⟩,⟨Z1977,Z5486,Z1977,Z1977⟩,⟨(R (R Z2740 u54 54) u61 61),Z6995,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z3996 u12 12) u76 76) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1363,(R (R Z4995 u78 78) u112 112),Z1363,Z1363⟩,⟨Z2136,(R Z5691 u112 112),Z2136,Z2136⟩,⟨(R u121 Z2957 121),(R Z7288 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z538,Z4476,Z538,Z538⟩,⟨(R u65 Z1689 65),(R Z5149 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2271,Z5854,Z2271,Z2271⟩,⟨Z3376,(R Z7576 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z4768 u12 12) u76 76) u86 86) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1824,(R Z5321 u90 90),Z1824,Z1824⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6861 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3572,Z7809,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z164,Z3795,Z164,Z164⟩,⟨(R u7 Z1135 7),(R (R Z4892 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),(R Z5526 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2837,Z7061,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4026 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1390,(R (R Z5037 u78 78) u112 112),Z1390,Z1390⟩,⟨Z2189,(R Z5733 u112 112),Z2189,Z2189⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7360 u116 116),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4624 u112 112),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1735,(R (R Z5176 u84 84) u112 112),Z1735,Z1735⟩,⟨Z2336,Z6734,Z2336,Z2336⟩,⟨Z3425,Z7613,Z3425,Z3425⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z4792 u12 12) u76 76) u90 90) u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1846,(R Z5364 u90 90),Z1846,Z1846⟩,⟨Z2623,Z6888,Z2623,Z2623⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z924,(R (R (R Z4797 u12 12) u76 76) u90 90),Z924,Z924⟩,⟨Z1855,(R Z5380 u90 90),Z1855,Z1855⟩,⟨Z2637,Z6893,Z2637,Z2637⟩⟩,⟨⟨(R Z190 u84 84),Z3805,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1145 7),(R (R (R Z4905 u78 78) u84 84) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2030,(R (R Z5535 u93 93) u112 112),Z2030,Z2030⟩,⟨(R Z2850 u63 63),Z7069,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4038 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1396,(R Z5047 u78 78),Z1396,Z1396⟩,⟨Z2200,Z5750,Z2200,Z2200⟩,⟨(R u121 Z3060 121),(R Z7393 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z663,(R Z4664 u112 112),Z663,Z663⟩,⟨Z1743,(R Z5185 u84 84),Z1743,Z1743⟩,⟨(R Z2347 u125 125),Z6750,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3443,Z7629,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3677,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z972,(R (R (R Z4822 u12 12) u76 76) u93 93),Z972,Z972⟩,⟨Z1897,(R (R Z5424 u93 93) u112 112),Z1897,Z1897⟩,⟨Z2667,Z6928,Z2667,Z2667⟩⟩,⟨⟨Z270,Z3841,Z270,Z270⟩,⟨Z1183,(R (R (R Z4930 u78 78) u86 86) u112 112),Z1183,Z1183⟩,⟨Z2068,(R Z5656 u112 112),Z2068,Z2068⟩,⟨(R u127 Z2868 127),Z7108,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4177 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1564,(R (R Z5086 u84 84) u90 90),Z1564,Z1564⟩,⟨Z2230,Z5791,Z2230,Z2230⟩,⟨(R u127 Z3257 127),Z7495,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4736 u12 12) u76 76) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1763,(R (R Z5225 u86 86) u93 93),Z1763,Z1763⟩,⟨Z2459,Z6796,Z2459,Z2459⟩,⟨Z3503,(R Z7728 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3727,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z988,(R (R Z4857 u12 12) u76 76),Z988,Z988⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5466 u112 112),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2683,Z6961,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z3979 u12 12) u76 76) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R Z4956 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2099 57),Z5678,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7175,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z493,(R Z4300 u90 90),Z493,Z493⟩,⟨(R u96 Z1638 96),(R Z5128 u84 84),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2248,Z5833,Z2248,Z2248⟩,⟨Z3328,Z7526,Z3328,Z3328⟩⟩,⟨⟨Z811,(R (R (R Z4756 u12 12) u76 76) u84 84),Z811,Z811⟩,⟨Z1813,(R (R Z5278 u86 86) u112 112),Z1813,Z1813⟩,⟨(R u121 Z2541 121),(R Z6837 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3546,(R Z7766 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3775,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R (R Z4876 u12 12) u76 76) u112 112),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u7 Z1990 7),(R Z5492 u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2758,(R Z7020 u116 116),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4011 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1375,(R Z5003 u78 78),Z1375,Z1375⟩,⟨(R (R Z2161 u46 46) u58 58),Z5699,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3018,Z7299,Z3018,Z3018⟩⟩,⟨⟨Z545,Z4500,Z545,Z545⟩,⟨(R u65 Z1700 65),(R Z5157 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2291 u76 76) u112 112),Z5869,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3385,Z7589,Z3385,Z3385⟩⟩,⟨⟨Z875,(R (R (R (R Z4777 u12 12) u76 76) u86 86) u112 112),Z875,Z875⟩,⟨Z1829,(R (R Z5338 u90 90) u93 93),Z1829,Z1829⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z6872 u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3591,Z7823,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3649,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z940,(R (R Z4805 u12 12) u76 76),Z940,Z940⟩,⟨(R Z1865 u116 116),(R (R Z5390 u90 90) u112 112),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2652,Z6897,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3818,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z4912 u78 78) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2044,(R (R Z5552 u93 93) u112 112),Z2044,Z2044⟩,⟨Z2854,Z7075,Z2854,Z2854⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4052 u78 78) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1415 u12 12) u32 32),(R (R Z5063 u84 84) u86 86),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨Z2210,Z5759,Z2210,Z2210⟩,⟨(R u64 Z3089 64),Z7418,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4685,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1750,(R (R Z5196 u86 86) u90 90),Z1750,Z1750⟩,⟨(R Z2422 u63 63),Z6764,(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3451,(R Z7641 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z976,(R (R Z4839 u12 12) u76 76),Z976,Z976⟩,⟨Z1919,Z5443,Z1919,Z1919⟩,⟨Z2671,Z6934,Z2671,Z2671⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3861,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1205,(R (R Z4937 u78 78) u90 90),Z1205,Z1205⟩,⟨(R Z2077 u112 112),Z5661,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z2884,Z7120,Z2884,Z2884⟩⟩,⟨⟨Z446,(R (R Z4227 u86 86) u112 112),Z446,Z446⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z5092 u84 84),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2235,(R Z5798 u112 112),Z2235,Z2235⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7500,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4742 u12 12) u76 76) u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1773,(R Z5248 u86 86),Z1773,Z1773⟩,⟨(R u64 Z2464 64),(R Z6804 u116 116),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3512,Z7742,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z994,(R (R Z4862 u12 12) u76 76),Z994,Z994⟩,⟨Z1957,Z5473,Z1957,Z1957⟩,⟨Z2689,Z6976,Z2689,Z2689⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z3984 u12 12) u76 76) u86 86),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z4963 u78 78),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2119 121),Z5683,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2941 57),(R Z7213 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4364,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5133 u84 84),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2256,(R Z5840 u112 112),Z2256,Z2256⟩,⟨Z3353,(R Z7544 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1817,(R (R Z5292 u86 86) u112 112),Z1817,Z1817⟩,⟨(R u121 Z2548 121),Z6844,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3551,(R Z7792 u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3782,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,(R (R Z4880 u12 12) u76 76),Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z5501,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7046,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4016 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1381,(R Z5016 u78 78),Z1381,Z1381⟩,⟨Z2171,Z5705,Z2171,Z2171⟩,⟨(R u57 Z3032 57),(R Z7305 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z620,Z4548,Z620,Z620⟩,⟨Z1712,(R Z5167 u84 84),Z1712,Z1712⟩,⟨Z2310,Z6717,Z2310,Z2310⟩,⟨Z3412,Z7593,Z3412,Z3412⟩⟩,⟨⟨Z882,(R (R (R Z4784 u12 12) u76 76) u90 90),Z882,Z882⟩,⟨Z1833,(R Z5355 u90 90),Z1833,Z1833⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z6879 u116 116),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3596,(R Z7835 u116 116),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3665,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z958,(R (R (R Z4814 u12 12) u76 76) u93 93),Z958,Z958⟩,⟨(R Z1870 u116 116),(R (R Z5400 u90 90) u112 112),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2658,Z6918,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3824,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z4917 u78 78) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2052,(R (R Z5567 u93 93) u112 112),Z2052,Z2052⟩,⟨Z2858,Z7082,Z2858,Z2858⟩⟩,⟨⟨(R u1 Z398 1),(R Z4115 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1458,(R (R Z5068 u84 84) u86 86),Z1458,Z1458⟩,⟨Z2219,(R Z5769 u112 112),Z2219,Z2219⟩,⟨Z3107,(R Z7472 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z716 7),Z4699,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1754,(R (R (R Z5201 u86 86) u90 90) u112 112),Z1754,Z1754⟩,⟨(R Z2427 u63 63),Z6774,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3470,(R Z7665 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,(R (R Z4843 u12 12) u76 76),Z980,Z980⟩,⟨Z1923,(R Z5447 u112 112),Z1923,Z1923⟩,⟨Z2675,Z6940,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z306 7),Z3868,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z4943 u78 78) u90 90),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R Z2081 u112 112),Z5666,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u64 Z2895 64),(R Z7135 u116 116),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4260 u90 90) u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u127 (R u96 Z1588 96) 127),(R Z5097 u84 84),(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨Z2239,Z5809,Z2239,Z2239⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7510 u116 116),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z754,(R (R (R Z4746 u12 12) u76 76) u78 78),Z754,Z754⟩,⟨Z1790,(R Z5255 u86 86),Z1790,Z1790⟩,⟨(R u64 Z2474 64),Z6813,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3522,Z7750,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3741,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1034,(R (R Z4866 u12 12) u76 76),Z1034,Z1034⟩,⟨(R (R Z1974 u110 110) u118 118),Z5477,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2719,Z6988,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z3991 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1347,(R Z4991 u78 78),Z1347,Z1347⟩,⟨(R u121 Z2126 121),(R Z5688 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7255 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z531,(R Z4415 u93 93),Z531,Z531⟩,⟨(R u1 Z1663 1),(R (R Z5141 u84 84) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2267 u12 12),(R Z5847 u112 112),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3372,(R Z7566 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1821,(R (R Z5296 u86 86) u112 112),Z1821,Z1821⟩,⟨Z2560,Z6858,Z2560,Z2560⟩,⟨Z3568,Z7803,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z141,Z3787,Z141,Z141⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z4885 u12 12) u76 76) u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),(R Z5523 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2825,Z7056,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4022 u12 12) u76 76) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1387,(R (R Z5029 u78 78) u112 112),Z1387,Z1387⟩,⟨(R Z2186 u122 122),Z5723,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z3046 121),Z7333,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4584,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1729,(R (R Z5173 u84 84) u112 112),Z1729,Z1729⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6729 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3420,Z7601,Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z4789 u12 12) u76 76) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1837,(R Z5360 u90 90),Z1837,Z1837⟩,⟨Z2618,Z6885,Z2618,Z2618⟩,⟨Z3611,(R Z7848 u116 116),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),(R (R (R Z4818 u12 12) u76 76) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1879,(R Z5413 u90 90),Z1879,Z1879⟩,⟨(R Z2662 u116 116),Z6924,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z247,Z3833,Z247,Z247⟩,⟨(R u71 Z1174 71),(R (R Z4922 u78 78) u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2056,(R Z5575 u93 93),Z2056,Z2056⟩,⟨Z2863,(R Z7093 u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4136 u84 84) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5078 u84 84) u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2223,Z5774,Z2223,Z2223⟩,⟨(R (R Z3121 u116 116) u122 122),Z7490,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z723 7),Z4724,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1759,(R Z5216 u86 86),Z1759,Z1759⟩,⟨(R u127 Z2443 127),(R Z6791 u116 116),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3489,Z7693,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z984,(R (R Z4847 u12 12) u76 76),Z984,Z984⟩,⟨Z1931,(R Z5457 u112 112),Z1931,Z1931⟩,⟨Z2679,Z6953,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z3973 u12 12) u76 76) u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1244 57),(R (R Z4947 u78 78) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2089 57),Z5670,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2914,(R Z7161 u116 116),Z2914,Z2914⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z4288 u90 90) u112 112),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R (R Z5108 u84 84) u93 93) u112 112),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2243,(R Z5820 u112 112),Z2243,Z2243⟩,⟨Z3321,Z7518,Z3321,Z3321⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R (R Z4751 u12 12) u76 76) u84 84) u86 86),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1799,(R (R Z5270 u86 86) u112 112),Z1799,Z1799⟩,⟨(R u57 Z2518 57),Z6818,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3530,Z7759,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3755,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1049,(R (R Z4871 u12 12) u76 76),Z1049,Z1049⟩,⟨(R u7 Z1981 7),(R Z5488 u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6996,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4002 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1365,(R Z4996 u78 78),Z1365,Z1365⟩,⟨Z2145,Z5693,Z2145,Z2145⟩,⟨(R u121 Z2961 121),Z7293,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4484,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1692 65),(R (R Z5150 u84 84) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2276,Z5855,Z2276,Z2276⟩,⟨Z3378,Z7578,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z4770 u12 12) u76 76) u86 86) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1825,(R Z5324 u90 90),Z1825,Z1825⟩,⟨(R Z2584 u58 58),Z6864,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3574,(R Z7810 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3799,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u7 Z1137 7),(R (R Z4896 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),(R Z5527 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2838,Z7062,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4028 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1391,(R (R Z5038 u78 78) u112 112),Z1391,Z1391⟩,⟨Z2191,(R Z5734 u112 112),Z2191,Z2191⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7372,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R Z651 u93 93),Z4644,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1736,(R Z5178 u84 84),Z1736,Z1736⟩,⟨Z2339,Z6735,Z2339,Z2339⟩,⟨Z3427,Z7614,Z3427,Z3427⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R (R Z4793 u12 12) u76 76) u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1848,(R (R Z5366 u90 90) u112 112),Z1848,Z1848⟩,⟨Z2625,Z6889,Z2625,Z2625⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z926,(R (R (R Z4799 u12 12) u76 76) u93 93),Z926,Z926⟩,⟨Z1857,(R (R Z5383 u90 90) u112 112),Z1857,Z1857⟩,⟨Z2638,Z6894,Z2638,Z2638⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3806,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R (R Z4906 u78 78) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2041,(R Z5539 u93 93),Z2041,Z2041⟩,⟨(R Z2851 u63 63),Z7070,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4042 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1398,(R Z5052 u78 78),Z1398,Z1398⟩,⟨Z2204,(R Z5754 u112 112),Z2204,Z2204⟩,⟨Z3071,(R Z7409 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4665 u112 112),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1744,(R Z5188 u84 84),Z1744,Z1744⟩,⟨Z2401,Z6751,Z2401,Z2401⟩,⟨Z3445,(R Z7632 u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3679,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,(R (R (R Z4823 u12 12) u76 76) u93 93),Z973,Z973⟩,⟨Z1899,(R Z5425 u93 93),Z1899,Z1899⟩,⟨Z2668,(R Z6930 u116 116),Z2668,Z2668⟩⟩,⟨⟨Z286,Z3854,Z286,Z286⟩,⟨Z1194,(R (R Z4931 u78 78) u86 86),Z1194,Z1194⟩,⟨Z2069,Z5657,Z2069,Z2069⟩,⟨(R u127 Z2869 127),Z7110,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4179 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1574 u32 32),(R (R Z5088 u84 84) u93 93),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2232,Z5794,Z2232,Z2232⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7496,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R (R Z4737 u12 12) u76 76) u78 78) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1764,(R (R (R Z5228 u86 86) u93 93) u112 112),Z1764,Z1764⟩,⟨Z2461,Z6800,Z2461,Z2461⟩,⟨Z3505,(R Z7732 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3729,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,(R (R Z4859 u12 12) u76 76),Z989,Z989⟩,⟨(R (R Z1950 u46 46) u54 54),Z5468,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2684,Z6965,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z3980 u12 12) u76 76) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z4957 u78 78),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u121 Z2112 121),(R Z5680 u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z7186 u116 116),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z509,(R Z4307 u90 90),Z509,Z509⟩,⟨(R u96 Z1640 96),(R Z5130 u84 84),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2250,Z5835,Z2250,Z2250⟩,⟨Z3341,(R Z7529 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,(R Z5283 u86 86),Z1814,Z1814⟩,⟨(R u121 Z2542 121),Z6838,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3547,(R Z7768 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3776,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R (R Z4877 u12 12) u76 76),Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z5494,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2761,(R Z7032 u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4012 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1376,(R Z5012 u78 78),Z1376,Z1376⟩,⟨(R (R Z2162 u46 46) u58 58),Z5700,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3020 57),Z7300,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z599,Z4508,Z599,Z599⟩,⟨(R u65 Z1701 65),(R (R Z5158 u84 84) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6713,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3386,Z7590,Z3386,Z3386⟩⟩,⟨⟨Z877,(R (R (R Z4778 u12 12) u76 76) u86 86),Z877,Z877⟩,⟨Z1830,(R Z5352 u90 90),Z1830,Z1830⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6874,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3593,(R Z7825 u116 116),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z941,(R (R (R Z4806 u12 12) u76 76) u112 112),Z941,Z941⟩,⟨(R Z1867 u116 116),(R Z5395 u90 90),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2655,Z6898,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3821,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z4913 u78 78) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2047,(R (R Z5559 u93 93) u112 112),Z2047,Z2047⟩,⟨Z2855,Z7076,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4060 u78 78) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1419 u12 12) u32 32),(R (R Z5065 u84 84) u86 86),(R (R Z1419 u12 12) u32 32),(R (R Z1419 u12 12) u32 32)⟩,⟨Z2212,Z5762,Z2212,Z2212⟩,⟨(R u64 Z3090 64),(R Z7421 u116 116),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4687,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1751,(R (R Z5198 u86 86) u90 90),Z1751,Z1751⟩,⟨Z2423,Z6766,Z2423,Z2423⟩,⟨Z3454,(R Z7650 u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3692,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z977,(R (R Z4840 u12 12) u76 76),Z977,Z977⟩,⟨Z1920,Z5444,Z1920,Z1920⟩,⟨Z2672,Z6936,Z2672,Z2672⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3862,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1207 u32 32),(R (R Z4940 u78 78) u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2078 u112 112),Z5663,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z2885,Z7123,Z2885,Z2885⟩⟩,⟨⟨Z457,(R (R Z4228 u86 86) u112 112),Z457,Z457⟩,⟨(R Z1579 u63 63),(R Z5093 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2236,(R Z5799 u112 112),Z2236,Z2236⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7503,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4743 u12 12) u76 76) u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1787,(R Z5250 u86 86),Z1787,Z1787⟩,⟨(R u64 Z2471 64),Z6805,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3517,Z7743,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R (R Z4863 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1963,(R Z5474 u112 112),Z1963,Z1963⟩,⟨Z2690,Z6978,Z2690,Z2690⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z3986 u12 12) u76 76) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z4967 u78 78) u93 93),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2121 121),Z5684,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2945 57),Z7217,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4376 u93 93),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u96 Z1649 96),(R Z5134 u84 84),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2259,(R Z5841 u112 112),Z2259,Z2259⟩,⟨Z3355,(R Z7550 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z4761 u12 12) u76 76) u84 84) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R (R Z5293 u86 86) u112 112),Z1818,Z1818⟩,⟨(R u121 Z2550 121),(R Z6846 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3563,Z7798,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3783,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4881 u12 12) u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z5504,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7049,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4019 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1384,(R Z5021 u78 78),Z1384,Z1384⟩,⟨Z2177,(R Z5710 u112 112),Z2177,Z2177⟩,⟨(R u57 Z3033 57),Z7308,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z621,Z4556,Z621,Z621⟩,⟨Z1723,(R Z5168 u84 84),Z1723,Z1723⟩,⟨(R (R Z2316 u46 46) u61 61),Z6718,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3413,Z7594,Z3413,Z3413⟩⟩,⟨⟨Z885,(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),Z885,Z885⟩,⟨Z1834,(R (R Z5356 u90 90) u112 112),Z1834,Z1834⟩,⟨Z2613,(R Z6881 u116 116),Z2613,Z2613⟩,⟨Z3606,(R Z7838 u116 116),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3666,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z961,(R (R (R Z4815 u12 12) u76 76) u93 93),Z961,Z961⟩,⟨Z1871,(R (R Z5401 u90 90) u112 112),Z1871,Z1871⟩,⟨Z2659,Z6919,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3825,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z4918 u78 78) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2053,(R (R Z5568 u93 93) u112 112),Z2053,Z2053⟩,⟨(R u127 Z2859 127),Z7084,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4116 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1459,(R (R Z5070 u84 84) u86 86),Z1459,Z1459⟩,⟨Z2220,(R Z5770 u112 112),Z2220,Z2220⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7484 u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4703,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1755,(R (R Z5206 u86 86) u90 90),Z1755,Z1755⟩,⟨(R u127 Z2439 127),(R Z6777 u116 116),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3471,Z7669,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3708,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z981,(R (R Z4844 u12 12) u76 76),Z981,Z981⟩,⟨Z1924,Z5450,Z1924,Z1924⟩,⟨Z2676,Z6942,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z309 7),Z3875,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1235,(R (R Z4944 u78 78) u90 90),Z1235,Z1235⟩,⟨(R Z2082 u112 112),Z5667,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u64 Z2896 64),Z7141,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4272 u90 90),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u127 (R u96 Z1589 96) 127),(R Z5098 u84 84),(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨Z2240,(R Z5817 u112 112),Z2240,Z2240⟩,⟨Z3317,Z7512,Z3317,Z3317⟩⟩,⟨⟨Z758,(R (R (R Z4747 u12 12) u76 76) u78 78),Z758,Z758⟩,⟨Z1791,(R Z5256 u86 86),Z1791,Z1791⟩,⟨Z2507,Z6814,Z2507,Z2507⟩,⟨Z3524,(R Z7752 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3750,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,(R (R Z4868 u12 12) u76 76),Z1044,Z1044⟩,⟨(R (R Z1975 u110 110) u118 118),Z5479,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2735,(R Z6990 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z3992 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1349,(R Z4992 u78 78),Z1349,Z1349⟩,⟨(R u121 Z2128 121),(R Z5689 u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2955 121),(R Z7270 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z532,(R Z4416 u93 93),Z532,Z532⟩,⟨(R u1 Z1666 1),(R Z5146 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2268 u12 12),(R Z5848 u112 112),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3373,Z7568,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4765 u12 12) u76 76) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,(R Z5301 u86 86),Z1822,Z1822⟩,⟨Z2576,Z6859,Z2576,Z2576⟩,⟨Z3569,(R Z7806 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3789,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1129,(R (R (R Z4886 u12 12) u76 76) u112 112),Z1129,Z1129⟩,⟨(R u71 Z2013 71),(R Z5524 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2826,Z7058,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4023 u12 12) u76 76) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1388,(R Z5034 u78 78),Z1388,Z1388⟩,⟨(R (R Z2187 u110 110) u122 122),Z5730,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z3047 121),Z7337,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4596 u112 112),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1733,(R (R Z5174 u84 84) u112 112),Z1733,Z1733⟩,⟨Z2332,Z6732,Z2332,Z2332⟩,⟨Z3422,Z7607,Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z4790 u12 12) u76 76) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1838,(R Z5361 u90 90),Z1838,Z1838⟩,⟨Z2619,Z6886,Z2619,Z2619⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z968 u84 84),(R (R (R (R Z4819 u12 12) u76 76) u93 93) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1893,(R Z5415 u90 90),Z1893,Z1893⟩,⟨(R Z2663 u116 116),Z6925,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z267,Z3835,Z267,Z267⟩,⟨(R u71 Z1175 71),(R (R Z4925 u78 78) u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2057,(R Z5582 u93 93),Z2057,Z2057⟩,⟨Z2864,Z7096,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4164 u84 84) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5079 u84 84) u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2224,Z5780,Z2224,Z2224⟩,⟨(R u127 Z3254 127),Z7491,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z4733 u12 12) u76 76) u78 78) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1760,(R Z5219 u86 86),Z1760,Z1760⟩,⟨(R u127 Z2444 127),Z6793,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3498,(R Z7695 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z985,(R (R Z4850 u12 12) u76 76),Z985,Z985⟩,⟨Z1937,Z5462,Z1937,Z1937⟩,⟨Z2680,Z6955,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z3974 u12 12) u76 76) u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1245 57),(R (R Z4950 u78 78) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2093 57),(R Z5673 u112 112),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7163,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4292 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z5111 u84 84) u93 93),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2244,(R Z5821 u112 112),Z2244,Z2244⟩,⟨Z3322,(R Z7520 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R Z782 u32 32),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1803,(R Z5271 u86 86),Z1803,Z1803⟩,⟨(R u57 Z2522 57),Z6829,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3531,(R Z7761 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z4872 u12 12) u76 76),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u7 Z1984 7),(R Z5489 u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6997,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z334,(R (R Z4004 u12 12) u76 76),Z334,Z334⟩,⟨Z1369,(R Z4997 u78 78),Z1369,Z1369⟩,⟨Z2151,Z5695,Z2151,Z2151⟩,⟨(R u121 Z2962 121),Z7294,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4487 u112 112),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u65 Z1694 65),(R Z5151 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2282,Z5858,Z2282,Z2282⟩,⟨Z3380,Z7584,Z3380,Z3380⟩⟩,⟨⟨Z864,(R (R (R Z4772 u12 12) u76 76) u86 86),Z864,Z864⟩,⟨Z1826,(R Z5325 u90 90),Z1826,Z1826⟩,⟨(R (R Z2585 u54 54) u58 58),Z6865,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3585,(R Z7813 u116 116),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3800,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1139 7),(R (R Z4899 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),(R Z5528 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2846 u63 63),Z7063,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4030 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1392,(R (R Z5039 u78 78) u112 112),Z1392,Z1392⟩,⟨Z2194,(R Z5735 u112 112),Z2194,Z2194⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7375 u116 116),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z653,(R Z4652 u112 112),Z653,Z653⟩,⟨Z1738,(R Z5180 u84 84),Z1738,Z1738⟩,⟨(R (R Z2342 u110 110) u125 125),Z6737,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3428,(R Z7616 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z4794 u12 12) u76 76) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1849,(R (R Z5375 u90 90) u112 112),Z1849,Z1849⟩,⟨Z2630,Z6890,Z2630,Z2630⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43731 ok43731)
