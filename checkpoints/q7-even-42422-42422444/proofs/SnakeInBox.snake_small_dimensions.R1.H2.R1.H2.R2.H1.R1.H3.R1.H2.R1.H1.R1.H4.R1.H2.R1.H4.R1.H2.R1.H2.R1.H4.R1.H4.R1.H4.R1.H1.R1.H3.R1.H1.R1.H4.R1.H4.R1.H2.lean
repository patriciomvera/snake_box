import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s20058 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954873077803057210) (lf 90117) (lf 90117)) (node (lf 62126769446957) (lf 7231844335302459260950) (lf 62126769446957) (lf 62126769446957)) (lf 6913040483) (lf 3408249)) (node (node (lf 352267) (lf 8855473093253559795784) (lf 352267) (lf 352267)) (node (lf 12819292335) (lf 972874283515314224) (lf 12819292335) (lf 12819292335)) (lf 129207851638955) (lf 2953019416)) (node (node (lf 116558232961156) (lf 7674566185375712411656) (lf 116558232961156) (lf 116558232961156)) (lf 57729259987013) (lf 66527500640313) (lf 524316)) (node (node (lf 11476967587) (lf 6125039685380314759180) (lf 11476967587) (lf 11476967587)) (lf 7449731143) (lf 3440955) (lf 737344))) (node (node (node (lf 1335431) (lf 1035937872303685696) (lf 1335431) (lf 1335431)) (node (lf 12282388627) (lf 891795196571336726) (lf 12282388627) (lf 12282388627)) (lf 1603338648727339044) (lf 9328836632)) (node (node (lf 253963) (lf 9150639019429028773972) (lf 253963) (lf 253963)) (node (lf 14161600707) (lf 7969930296323065118788) (lf 14161600707) (lf 14161600707)) (lf 16175194343) (lf 16107044888)) (node (node (lf 31337759301653) (lf 7305766411889671651336) (lf 31337759301653) (lf 31337759301653)) (lf 57729796874249) (lf 3449251) (lf 136347495383068)) (node (node (lf 10847144907794593103878) (lf 7010555458514021908492) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 16174948497) (lf 3490121) (lf 125358553464916))) (node (node (node (lf 9463472261) (lf 131948912263232) (lf 9463472261) (lf 9463472261)) (node (lf 105015777091751) (lf 882790196339834906) (lf 105015777091751) (lf 105015777091751)) (lf 127008828350631) (lf 13422878792)) (node (node (lf 3288473609) (lf 5460866824533992112136) (lf 3288473609) (lf 3288473609)) (lf 117111747322053) (lf 7583965233) (lf 6040322072)) (node (node (lf 48932092846089) (lf 6051198665889813790732) (lf 48932092846089) (lf 48932092846089)) (lf 972888033719779464) (lf 3162391) (lf 1117009263874179100)) (node (node (lf 1053937981793255562) (lf 6272586620770541846548) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 118761551708356) (lf 3424599) (lf 136347495383084))) (node (node (node (lf 1368199) (lf 954873077937373256) (lf 1368199) (lf 1368199)) (node (lf 66524279136281) (lf 7010555471708161441828) (lf 66524279136281) (lf 66524279136281)) (lf 66527500755017) (lf 109960491499584)) (node (node (lf 1204243) (lf 6789068426640514777096) (lf 1204243) (lf 1204243)) (lf 1630279) (lf 8121147495) (lf 1080980466318344216)) (node (node (lf 2214846491) (lf 6493929530858903093260) (lf 2214846491) (lf 2214846491)) (lf 44535388872717) (lf 3260711) (lf 16107044908)) (node (node (lf 7449468971) (lf 7969714097152671875092) (lf 7449468971) (lf 7449468971)) (lf 66526426865689) (lf 3342697) (lf 1117019159478976556)))) (node (node (node (node (lf 155659) (lf 1080973869248479290) (lf 155659) (lf 155659)) (node (lf 11216124835161333678096) (lf 6272631657866327261206) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 15772459235) (lf 3416479)) (node (node (lf 1400971) (lf 9150666034429723279432) (lf 1400971) (lf 1400971)) (node (lf 35738356162593) (lf 891813888269008952) (lf 35738356162593) (lf 35738356162593)) (lf 129207784521898) (lf 136347495137304)) (node (node (lf 47832447000599) (lf 6493992579054663139336) (lf 47832447000599) (lf 47832447000599)) (lf 44535120453641) (lf 16712122552) (lf 737308)) (node (node (lf 12013854883) (lf 7231844329804901122060) (lf 12013854883) (lf 12013854883)) (lf 101553901283135817486237712) (lf 3211583) (lf 16107044928))) (node (node (node (lf 1597579) (lf 112155958018112) (lf 1597579) (lf 1597579)) (node (lf 1466533) (lf 6051252716781923729434) (lf 1466533) (lf 1466533)) (lf 15369781412) (lf 131950455947288)) (node (node (lf 647215) (lf 1117021358502264918) (lf 647215) (lf 647215)) (node (lf 1613893) (lf 7969930297422576746566) (lf 1613893) (lf 1613893)) (lf 16040943791) (lf 112155286667288)) (node (node (lf 48930482233367) (lf 7969876220142187741192) (lf 48930482233367) (lf 48930482233367)) (lf 119310502125765) (lf 3227913) (lf 6040322076)) (node (node (lf 127005875364007) (lf 7453313345080875483148) (lf 127005875364007) (lf 127005875364007)) (lf 6107603027) (lf 3178833) (lf 16643981398))) (node (node (node (lf 10000375941) (lf 1080990361923141696) (lf 10000375941) (lf 10000375941)) (node (lf 135802102669463) (lf 7305658338692754096160) (lf 135802102669463) (lf 135802102669463)) (lf 135805189808295) (lf 16107044875)) (node (node (lf 5436219409) (lf 6272523563778688778248) (lf 5436219409) (lf 5436219409)) (lf 117111478853765) (lf 132507124760752) (lf 131948912050200)) (node (node (lf 85232590957989897410068490) (lf 6789068428839538032652) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 50033081294923) (lf 3326231) (lf 1117018059967332380)) (node (node (lf 26941055131661) (lf 7305604288900155785236) (lf 26941055131661) (lf 26941055131661)) (lf 48934106488855) (lf 3473755) (lf 136347495432236))) (node (node (node (lf 9739988966106397196292) (lf 109957203279944) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 34638576115739) (lf 7453250308979743342630) (lf 34638576115739) (lf 34638576115739)) (lf 66528037642313) (lf 918844284475113544)) (node (node (lf 10134659219) (lf 666607518621007880) (lf 10134659219) (lf 10134659219)) (lf 98531217821732469624815622) (lf 7986798647) (lf 136347495612440)) (node (node (lf 4228112411) (lf 675616916899020812) (lf 4228112411) (lf 4228112411)) (lf 112713566560397) (lf 3195179) (lf 128655075131446)) (node (node (lf 11879702699) (lf 7674728321559367811092) (lf 11879702699) (lf 11879702699)) (lf 16711885001) (lf 3162479) (lf 1116992771199598646)))) (node (node (node (node (lf 548883) (lf 1117018059967332410) (lf 548883) (lf 548883)) (node (lf 131953275027600) (lf 765694407004733462) (lf 131953275027600) (lf 131953275027600)) (lf 15504007363) (lf 9328361496)) (node (node (lf 81000833945388945089052676) (lf 9150611993433217990732) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1597507) (lf 972881980096708670) (lf 1597507) (lf 1597507)) (lf 13503521126143666995246) (lf 524312)) (node (node (lf 84023517546404981246148614) (lf 6494019600652427411464) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 48933703852101) (lf 16510730430) (lf 16107044892)) (node (node (lf 8338730055520019054755) (lf 7010501415318493364236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14027432137) (lf 3350935) (lf 13422510152))) (node (node (node (lf 7158066364012550996100) (lf 116554273030208) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416491669) (lf 7010483408616565243930) (lf 12416491669) (lf 12416491669)) (lf 1892455) (lf 109960491499548)) (node (node (lf 1433745) (lf 1117024657037197402) (lf 1433745) (lf 1433745)) (lf 55531042086981) (lf 7584211049) (lf 900819985864507416)) (node (node (lf 18143619751945) (lf 891787499989942280) (lf 18143619751945) (lf 18143619751945)) (lf 119310502125705) (lf 3195149) (lf 136347495432220)) (node (node (lf 1035927981531652230) (lf 5682272796012252938260) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 116562394103954) (lf 3342673) (lf 126459138850916))) (node (node (node (lf 13221798021) (lf 1117024657037197376) (lf 13221798021) (lf 13221798021)) (node (lf 135801968320663) (lf 828750299346173984) (lf 135801968320663) (lf 135801968320663)) (lf 1108012517094375590) (lf 109960491499564)) (node (node (lf 14026940557) (lf 7453115184498247565320) (lf 14026940557) (lf 14026940557)) (lf 125907840311429) (lf 1666396739890462770) (lf 109956934729752)) (node (node (lf 18143888236565) (lf 7453151215494289850380) (lf 18143888236565) (lf 18143888236565)) (lf 112163810721930) (lf 3440925) (lf 12214255660)) (node (node (lf 1351106279510458380) (lf 6125039689778361270292) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 48934106603593) (lf 3375461) (lf 109957203165228))) (node (node (node (lf 9740205143287027277830) (lf 1026930672914874440) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1414164371814629402) (lf 7969786166841337839658) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1925227) (lf 1053952273296474184)) (node (node (lf 12013756563) (lf 7305586267904576503816) (lf 12013756563) (lf 12013756563)) (lf 109964519030918) (lf 16712130743) (lf 1053967664244621336)) (node (node (lf 10625473221738958618640) (lf 6789095450437302304780) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 114362968260748) (lf 3178801) (lf 13422362682)) (node (node (lf 11745452199) (lf 7674755343157132083220) (lf 11745452199) (lf 11745452199)) (lf 190221619183642) (lf 3342703) (lf 9150485880549023481910)))) (node (node (node (node (lf 1204357) (lf 954873077803057216) (lf 1204357) (lf 1204357)) (node (lf 1499315) (lf 828744801788035094) (lf 1499315) (lf 1499315)) (lf 8634112179769926238370) (lf 109960491499544)) (node (node (lf 112159649513604) (lf 1117009263874195540) (lf 112159649513604) (lf 112159649513604)) (node (lf 13624713411) (lf 7674755369545411149892) (lf 13624713411) (lf 13624713411)) (lf 13503516619794991923246) (lf 737304)) (node (node (lf 10134634630) (lf 7305739390291907379208) (lf 10134634630) (lf 10134634630)) (lf 48933166948361) (lf 3187075) (lf 125351036813340)) (node (node (lf 15369281699) (lf 7305676342096147333132) (lf 15369281699) (lf 15369281699)) (lf 14027432081) (lf 3227975) (lf 131954818023496))) (node (node (node (lf 2483101701) (lf 126450683002944) (lf 2483101701) (lf 2483101701)) (node (lf 34638307680295) (lf 7969714100451206758426) (lf 34638307680295) (lf 34638307680295)) (lf 65428391780423) (lf 12214951990)) (node (node (lf 1187857) (lf 9150639028225121796196) (lf 1187857) (lf 1187857)) (lf 125907571876035) (lf 62129856716849) (lf 109955995140120)) (node (node (lf 48932092846101) (lf 972852293282758664) (lf 48932092846101) (lf 48932092846101)) (lf 119311039013001) (lf 3260687) (lf 1117002666804314140)) (node (node (lf 90068884478223274941366282) (lf 7969669061156398088212) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 119311307530437) (lf 3473749) (lf 136354877866086))) (node (node (node (lf 319495) (lf 8486421118188385828936) (lf 319495) (lf 319495)) (node (lf 9076653868811560468630) (lf 972865487422292000) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 66527500755045) (lf 9328656442)) (node (node (lf 11879587985) (lf 5534689829625983565832) (lf 11879587985) (lf 11879587985)) (lf 8412634141899923931268) (lf 1859795) (lf 1053954470104891416)) (node (node (lf 1279039888305635348) (lf 8781316788803793485836) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 1679437) (lf 3195173) (lf 14227767340)) (node (node (lf 4228259887) (lf 7010483405318030360596) (lf 4228259887) (lf 4228259887)) (lf 48934106505241) (lf 3506533) (lf 116554004594732))) (node (node (node (lf 109960357789828) (lf 8486529204579442917448) (lf 109960357789828) (lf 109960357789828)) (node (lf 96111964126363120197550110) (lf 909820590197129258) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1630361895557480490) (lf 136348770959450)) (node (node (lf 46731190542357) (lf 5903651732698609958920) (lf 46731190542357) (lf 46731190542357)) (lf 126457193447558) (lf 2039929) (lf 1117024657037197336)) (node (node (lf 2617548835) (lf 7674539165976971395084) (lf 2617548835) (lf 2617548835)) (lf 5436465223) (lf 3309873) (lf 13422362688)) (node (node (lf 16040452263) (lf 6789095455934860443670) (lf 16040452263) (lf 16040452263)) (lf 1712289) (lf 3506547) (lf 109955995140154))))) (node (node (node (node (node (lf 155653) (lf 109956934729786) (lf 155653) (lf 155653)) (node (lf 62125695672337) (lf 7305631311597431685142) (lf 62125695672337) (lf 62125695672337)) (lf 7181475939) (lf 3449251)) (node (node (lf 614411) (lf 9150620998433449492552) (lf 614411) (lf 614411)) (node (lf 12819284142) (lf 7969876246530466807864) (lf 12819284142) (lf 12819284142)) (lf 130857656139978) (lf 4295196696)) (node (node (lf 1237015) (lf 7969714090555602108424) (lf 1237015) (lf 1237015)) (lf 40136939708425) (lf 13872496543862660726840) (lf 13422362652)) (node (node (lf 12013838499) (lf 6272613637970259607564) (lf 12013838499) (lf 12013838499)) (lf 1712209) (lf 3473723) (lf 15301640256))) (node (node (node (lf 1597575) (lf 1053952271081603136) (lf 1597575) (lf 1597575)) (node (lf 1515699) (lf 7674755344256643710998) (lf 1515699) (lf 1515699)) (lf 1603338648727093284) (lf 9060433944)) (node (node (lf 647179) (lf 9150666041026793046100) (lf 647179) (lf 647179)) (node (lf 15235342531) (lf 936856481612562500) (lf 15235342531) (lf 15235342531)) (lf 16175194287) (lf 16643981336)) (node (node (lf 48929945346069) (lf 7305793433487435923464) (lf 48929945346069) (lf 48929945346069)) (lf 57730333745161) (lf 3383707) (lf 109955995140124)) (node (node (lf 10847144912193109417990) (lf 7453277316283856453644) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1080978823225868432) (lf 3195211) (lf 131955623329876))) (node (node (node (lf 10000343173) (lf 136347495645248) (lf 10000343173) (lf 10000343173)) (node (lf 105015777091735) (lf 909811794104107034) (lf 105015777091735) (lf 105015777091735)) (lf 135805726941383) (lf 15436144742)) (node (node (lf 5435957257) (lf 5682227753418909384712) (lf 5435957257) (lf 5435957257)) (lf 125907840344261) (lf 132507191877809) (lf 125351036977176)) (node (node (lf 1269787) (lf 6124985642184786214924) (lf 1269787) (lf 1269787)) (lf 972891882211819656) (lf 3227927) (lf 6040502300)) (node (node (lf 128654538793098) (lf 6789095454835348815892) (lf 128654538793098) (lf 128654538793098)) (lf 118761551708308) (lf 3359067) (lf 109955995140140))) (node (node (node (lf 1630343) (lf 954873078205808712) (lf 1630343) (lf 1630343)) (node (lf 66524816023577) (lf 7969786163542802956324) (lf 66524816023577) (lf 66524816023577)) (lf 66528037642341) (lf 112159514787904)) (node (node (lf 1543675923) (lf 7305577260705321746440) (lf 1543675923) (lf 1543675923)) (lf 56630687899719) (lf 8121147479) (lf 1117009263874179096)) (node (node (lf 2214846487) (lf 7231799293808627335180) (lf 2214846487) (lf 2214846487)) (lf 1495239061920104516) (lf 3309863) (lf 16643981356)) (node (node (lf 4228243495) (lf 720657311219318804) (lf 4228243495) (lf 4228243495)) (lf 66526426767385) (lf 3359083) (lf 1117021358502264876)))) (node (node (node (node (lf 286731) (lf 1117002666804314170) (lf 286731) (lf 286731)) (node (lf 11879694480) (lf 6493992586751244533782) (lf 11879694480) (lf 11879694480)) (lf 15369789635) (lf 3383707)) (node (node (lf 1663115) (lf 8855392030659290234956) (lf 1663115) (lf 1663115)) (node (lf 4362592289) (lf 936849884542795832) (lf 4362592289) (lf 4362592289)) (lf 1071985919098699946) (lf 360472)) (node (node (lf 47832447049751) (lf 738665112659066888) (lf 47832447049751) (lf 47832447049751)) (lf 57730333745223) (lf 136905708208312) (lf 15301640220)) (node (node (lf 15235080355) (lf 7305631306099873546252) (lf 15235080355) (lf 15235080355)) (lf 12396716465226540220432) (lf 3244351) (lf 16643981376))) (node (node (node (lf 1335443) (lf 1080976068271767616) (lf 1335443) (lf 1335443)) (node (lf 1466517) (lf 6125039693076896153626) (lf 1466517) (lf 1466517)) (lf 125909249589412) (lf 136348502523928)) (node (node (lf 81605370723245044590002182) (lf 1117024657037197398) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 46734412161093) (lf 936857581124190278) (lf 46734412161093) (lf 46734412161093)) (lf 16040911023) (lf 116553870049304)) (node (node (lf 31337759301641) (lf 882780300735184904) (lf 31337759301641) (lf 31337759301641)) (lf 110514274869385) (lf 3260681) (lf 126450682822684)) (node (node (lf 819750800901554310) (lf 7969822179145682452492) (lf 819750800901554310) (lf 819750800901554310)) (lf 6107619411) (lf 3211601) (lf 15301640282))) (node (node (node (lf 11074117765) (lf 1117019159478976576) (lf 11074117765) (lf 11074117765)) (node (lf 105015642841255) (lf 7305703374689027883040) (lf 105015642841255) (lf 105015642841255)) (lf 1108016365720846534) (lf 16107266160)) (node (node (lf 9731940489) (lf 6493884492663606050824) (lf 9731940489) (lf 9731940489)) (lf 125907571875973) (lf 132507124760752) (lf 136347495432216)) (node (node (lf 10403070090) (lf 7010429357724455305228) (lf 10403070090) (lf 10403070090)) (lf 58829979623499) (lf 3195163) (lf 1117019159478976540)) (node (node (lf 24741897609229) (lf 7674539170375017906196) (lf 24741897609229) (lf 24741897609229)) (lf 12618104419557713788998) (lf 3490139) (lf 918844280247222316))) (node (node (node (lf 79791760533807327459983364) (lf 1026930672914841672) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 34638576050203) (lf 882796793409601574) (lf 34638576050203) (lf 34638576050203)) (lf 13282160193960349040712) (lf 109960491614280)) (node (node (lf 10403111059) (lf 5903633718300100444168) (lf 10403111059) (lf 10403111059)) (lf 98531217821735768226848774) (lf 7986667575) (lf 128649974726680)) (node (node (lf 4228112407) (lf 6051225687487578062860) (lf 4228112407) (lf 4228112407)) (lf 114912724033677) (lf 3375405) (lf 131953610063926)) (node (node (lf 11879702695) (lf 7674737328758622568468) (lf 11879702695) (lf 11879702695)) (lf 136354006204616) (lf 3244399) (lf 7527172402059630149686)))) (node (node (node (node (lf 548899) (lf 1117021358502264890) (lf 548899) (lf 548899)) (node (lf 16107577488) (lf 7231952421693516349462) (lf 16107577488) (lf 16107577488)) (lf 15504007331) (lf 1105944)) (node (node (lf 79174300680324) (lf 9150639015030982262860) (lf 79174300680324) (lf 79174300680324)) (node (lf 4765294659) (lf 7674737355146901635140) (lf 4765294659) (lf 4765294659)) (lf 110620845065368920025317422) (lf 13422362648)) (node (node (lf 84023517546408279848181766) (lf 765686710423339016) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 57729796874309) (lf 991345) (lf 16643981340)) (node (node (lf 1351717) (lf 7969732107153134878732) (lf 1351717) (lf 1351717)) (lf 132505178579145) (lf 3547567) (lf 125357748158536))) (node (node (node (lf 1089541) (lf 1080980466318344256) (lf 1089541) (lf 1089541)) (node (lf 1351829) (lf 7231844337501482516506) (lf 1351829) (lf 1351829)) (lf 61029942616135) (lf 136348770959388)) (node (node (lf 1433739) (lf 8855473108646722584676) (lf 1433739) (lf 1433739)) (lf 97926681079912863791333380) (lf 62129856913489) (lf 4295442456)) (node (node (lf 31338296188949) (lf 7674755336560062316552) (lf 31338296188949) (lf 31338296188949)) (lf 119311039013061) (lf 3162383) (lf 109957203165212)) (node (node (lf 8486322024707295297670) (lf 5903633724897170210836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1531272257522516036) (lf 3375445) (lf 131956697071716))) (node (node (node (lf 1105927) (lf 7822338331533634011208) (lf 1105927) (lf 1105927)) (node (lf 9076653869361651925158) (lf 7674737335355692335136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1108016365720617126) (lf 136348770959404)) (node (node (lf 10805715081) (lf 7674476113383164837896) (lf 10805715081) (lf 10805715081)) (lf 125908377182341) (lf 2023651) (lf 109957203165208)) (node (node (lf 18143888236557) (lf 7674512144379207122956) (lf 18143888236557) (lf 18143888236557)) (lf 128656552321162) (lf 3178785) (lf 524332)) (node (node (lf 1433647) (lf 6272613642368306118676) (lf 1433647) (lf 1433647)) (lf 66526426882133) (lf 3391845) (lf 1026930672914726956))) (node (node (node (lf 79174032212100) (lf 1035937872303833160) (lf 79174032212100) (lf 79174032212100)) (node (lf 1414162721943142426) (lf 792726999885283370) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 61030076604459) (lf 1117002667811340360)) (node (node (lf 14161240211) (lf 7674521149379438624776) (lf 14161240211) (lf 14161240211)) (lf 1035937878814244998) (lf 2023655) (lf 1080989262411497496)) (node (node (lf 10625612834976808763408) (lf 7010456379322219577356) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 112713499443340) (lf 3211569) (lf 15301640250)) (node (node (lf 12819226795) (lf 936830093333495828) (lf 12819226795) (lf 12819226795)) (lf 1558295504352788506) (lf 3482023) (lf 9150503894947532996662)))) (node (node (node (node (lf 1335429) (lf 109956934729792) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 7453367393773962166294) (lf 1466531) (lf 1466531)) (lf 1876069) (lf 112159246352408)) (node (node (lf 253969) (lf 1117009263874228308) (lf 253969) (lf 253969)) (node (lf 14161584323) (lf 7969903274725300846660) (lf 14161584323) (lf 14161584323)) (lf 132507192090855) (lf 15301640216)) (node (node (lf 12215050374) (lf 7674674271766769500168) (lf 12215050374) (lf 12215050374)) (lf 57729259970569) (lf 3252619) (lf 126450682658844)) (node (node (lf 15369281669) (lf 7453250294686092181516) (lf 15369281669) (lf 15369281669)) (lf 16174948553) (lf 3260743) (lf 136352864600136))) (node (node (node (lf 4630585349) (lf 128649974693952) (lf 4630585349) (lf 4630585349)) (node (lf 34638307581975) (lf 6494019610548032061466) (lf 34638307581975) (lf 34638307581975)) (lf 61029808136231) (lf 1138746)) (node (node (lf 2214731789) (lf 9150666049822886068324) (lf 2214731789) (lf 2214731789)) (lf 117111747289283) (lf 7584161873) (lf 112155286831128)) (node (node (lf 31338296188937) (lf 5534689831825006821388) (lf 31338296188937) (lf 31338296188937)) (lf 972891882211819716) (lf 3293455) (lf 1117004865827602460)) (node (node (lf 90068884532267569981440010) (lf 675621314945531924) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 119311307530389) (lf 3490133) (lf 136355146301546))) (node (node (node (lf 581639) (lf 8633995070778330677320) (lf 581639) (lf 581639)) (node (lf 1515577) (lf 7010528450110397169700) (lf 1515577) (lf 1515577)) (lf 57731273498697) (lf 109960491499578)) (node (node (lf 14027071633) (lf 5682263782215928414216) (lf 14027071633) (lf 14027071633)) (lf 8412670170696942895236) (lf 1859763) (lf 1117004865827602456)) (node (node (lf 1279039888305635340) (lf 5682272791614206427148) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 44535388921925) (lf 3162407) (lf 704556)) (node (node (lf 7449485359) (lf 7231844334202947633172) (lf 7449485359) (lf 7449485359)) (lf 66526426882073) (lf 3539301) (lf 1117009263874179116))) (node (node (node (lf 109960827576454) (lf 8634103157169387765832) (lf 109960827576454) (lf 109960827576454)) (node (lf 11732417495893935505438) (lf 972870984980430890) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 131407411962059) (lf 1117021359777448042)) (node (node (lf 10182728842672787832836) (lf 6493974564656153624584) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1646665) (lf 8121147497) (lf 360476)) (node (node (lf 2885984291) (lf 7969687071156861091852) (lf 2885984291) (lf 2885984291)) (lf 7449747535) (lf 3326257) (lf 13690830912)) (node (node (lf 16040583343) (lf 7305604289999667413014) (lf 16040583343) (lf 16040583343)) (lf 14564335777) (lf 3539315) (lf 131948912050234))))) (node (node (node (node (node (lf 286725) (lf 1026930672914726970) (lf 286725) (lf 286725)) (node (lf 11215908654132681342992) (lf 7969714098252183502870) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 7181492323) (lf 3187075)) (node (node (lf 1155211) (lf 8855491107652069310536) (lf 1155211) (lf 1155211)) (node (lf 35738356228145) (lf 882806689014251576) (lf 35738356228145) (lf 35738356228145)) (lf 130857656139946) (lf 125351036682264)) (node (node (lf 30238650343447) (lf 720650714149552136) (lf 30238650343447) (lf 30238650343447)) (lf 48933703852103) (lf 136905775325369) (lf 13690830876)) (node (node (lf 15235063971) (lf 6789122472035066576908) (lf 15235063971) (lf 15235063971)) (lf 62127843418185) (lf 3506491) (lf 15435874368))) (node (node (node (lf 1204363) (lf 1080973869248479296) (lf 1204363) (lf 1204363)) (node (lf 12416606373) (lf 936831192845123606) (lf 12416606373) (lf 12416606373)) (lf 125909316706469) (lf 125353386082328)) (node (node (lf 385055) (lf 136347495645270) (lf 385055) (lf 385055)) (node (lf 14161633475) (lf 972885278631592004) (lf 14161633475) (lf 14161633475)) (lf 16040943847) (lf 4295327768)) (node (node (lf 18143619768329) (lf 7453367386077380771848) (lf 18143619768329) (lf 18143619768329)) (lf 99135754527527676485861384) (lf 3178761) (lf 112155286831132)) (node (node (lf 88859811120685952352403462) (lf 7969786150348663422988) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1728595) (lf 3457357) (lf 136353669906516))) (node (node (node (lf 11074084997) (lf 1080989262411497536) (lf 11074084997) (lf 11074084997)) (node (lf 101717107859607) (lf 936833391868379162) (lf 101717107859607) (lf 101717107859607)) (lf 135805726941351) (lf 15435874315)) (node (node (lf 3288604689) (lf 5903588682303826657288) (lf 3288604689) (lf 3288604689)) (lf 112713432342661) (lf 16175186128) (lf 126450682822680)) (node (node (lf 50031738724379) (lf 6272559594774731063308) (lf 50031738724379) (lf 50031738724379)) (lf 972891882211803272) (lf 3277079) (lf 136347495612444)) (node (node (lf 128654337392778) (lf 7010456383720266088468) (lf 128654337392778) (lf 128654337392778)) (lf 117112082825364) (lf 3391835) (lf 5771886636))) (node (node (node (lf 1122313) (lf 8855392028460266979400) (lf 1122313) (lf 1122313)) (node (lf 16711622839) (lf 792723701350400036) (lf 16711622839) (lf 16711622839)) (lf 62129454227529) (lf 9328869440)) (node (node (lf 1812111379) (lf 7674512142180183867400) (lf 1812111379) (lf 1812111379)) (lf 98530627489893313900199942) (lf 8121147447) (lf 125351037157400)) (node (node (lf 4228128799) (lf 7453160222693544607756) (lf 4228128799) (lf 4228128799)) (lf 1495237412451287052) (lf 3326247) (lf 12214337590)) (node (node (lf 7449468967) (lf 7969822183543728963604) (lf 7449468967) (lf 7449468967)) (lf 14564368585) (lf 3441003) (lf 1117024657037197356)))) (node (node (node (node (lf 548875) (lf 1117004865827602490) (lf 548875) (lf 548875)) (node (lf 16107577518) (lf 6494019608349008805910) (lf 16107577518) (lf 16107577518)) (lf 15369789603) (lf 9059893259)) (node (node (lf 1155085) (lf 9150539935839179931724) (lf 1155085) (lf 1155085)) (node (lf 35737953509409) (lf 972878681561825336) (lf 35737953509409) (lf 35737953509409)) (lf 1957999) (lf 12214255640)) (node (node (lf 84022336846697872777953286) (lf 7305658325498614562824) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 48933166964745) (lf 2023663) (lf 15435874332)) (node (node (lf 12013887651) (lf 7674566187574735667212) (lf 12013887651) (lf 12013887651)) (lf 12396716465226540187664) (lf 3277119) (lf 116561655005256))) (node (node (node (lf 1597587) (lf 1117004865827602496) (lf 1597587) (lf 1597587)) (node (lf 1515685) (lf 6272613645666841002010) (lf 1515685) (lf 1515685)) (lf 125909249589412) (lf 1138716)) (node (node (lf 1187979) (lf 1117018059967332442) (lf 1187979) (lf 1187979)) (node (lf 55530505183301) (lf 972886378143219782) (lf 55530505183301) (lf 55530505183301)) (lf 1080995317913796782) (lf 5771722776)) (node (node (lf 48929945346057) (lf 7674737322161552801800) (lf 48929945346057) (lf 48929945346057)) (lf 119311039013063) (lf 3293449) (lf 128649974513692)) (node (node (lf 1035923583015338118) (lf 7969876222341210996748) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14295916739) (lf 3244369) (lf 16107044954))) (node (node (node (lf 13221601413) (lf 1080992560946430016) (lf 13221601413) (lf 13221601413)) (node (lf 105015642742935) (lf 792721502327144480) (lf 105015642742935) (lf 105015642742935)) (lf 1108016365720846502) (lf 16644104312)) (node (node (lf 10805715085) (lf 7231754255613330292744) (lf 10805715085) (lf 10805715085)) (lf 125908377247941) (lf 16174940336) (lf 918844280247222296)) (node (node (lf 1269898) (lf 7231790286609372577804) (lf 1269898) (lf 1269898)) (lf 99740291179273090748661770) (lf 3277083) (lf 1117021358502264860)) (node (node (lf 26941055082509) (lf 7969687075554907602964) (lf 26941055082509) (lf 26941055082509)) (lf 12618104419557713788950) (lf 3318163) (lf 954873077803057196))) (node (node (node (lf 9740205138888510980100) (lf 1080973869248593992) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 32439015923739) (lf 972868785957175334) (lf 32439015923739) (lf 32439015923739)) (lf 13282196222757368004680) (lf 109960491647048)) (node (node (lf 12013723795) (lf 6493929528659879837704) (lf 12013723795) (lf 12013723795)) (lf 98531217821735768159698950) (lf 2040055) (lf 136347495645208)) (node (node (lf 1318945) (lf 6125012663782550487052) (lf 1318945) (lf 1318945)) (lf 114362968260804) (lf 3457325) (lf 136351656640566)) (node (node (lf 12819243183) (lf 7969885233938512265236) (lf 12819243183) (lf 12819243183)) (lf 50033349713947) (lf 3285391) (lf 8412616117599299239990)))) (node (node (node (node (lf 1106053) (lf 1117024657037197370) (lf 1106053) (lf 1106053)) (node (lf 1466419) (lf 7674674279463350894614) (lf 1466419) (lf 1466419)) (lf 15772442819) (lf 1138712)) (node (node (lf 918813498284261508) (lf 9150666036628746534988) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 5033746499) (lf 7969885260326791331908) (lf 5033746499) (lf 5033746499)) (lf 13503521126143666798638) (lf 14227767320)) (node (node (lf 84023517546408279781031942) (lf 7305703361494888349704) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 44535120437257) (lf 991297) (lf 116553870049308)) (node (node (lf 10773348923200854310916) (lf 738667311682322444) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 114912724066449) (lf 3195205) (lf 126457259802696))) (node (node (node (lf 872488965) (lf 1117009263874179136) (lf 872488965) (lf 872488965)) (node (lf 101167016476820) (lf 7305631313796454940698) (lf 101167016476820) (lf 101167016476820)) (lf 61029942616103) (lf 1138732)) (node (node (lf 1433735) (lf 9150621013826612281444) (lf 1433735) (lf 1433735)) (lf 97926681115941660810297348) (lf 62129856913457) (lf 112155286781976)) (node (node (lf 31337759285257) (lf 7969930263337716285448) (lf 31337759285257) (lf 31337759285257)) (lf 114912455598217) (lf 3211535) (lf 1026930672914726940)) (node (node (lf 1400875) (lf 6493929535256949604372) (lf 1400875) (lf 1400875)) (lf 1531272257522515988) (lf 3391829) (lf 136354743648356))) (node (node (node (lf 73735) (lf 918844281186779208) (lf 73735) (lf 73735)) (node (lf 9076653869361651925142) (lf 891800694129475616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 9076870067985174806694) (lf 1080963973643681803)) (node (node (lf 11879456905) (lf 7969624018563054534664) (lf 11879456905) (lf 11879456905)) (lf 8412670172896167502018) (lf 2023635) (lf 1117002666804314136)) (node (node (lf 15944730714125) (lf 7969660049559096819724) (lf 15944730714125) (lf 15944730714125)) (lf 1053954476615417994) (lf 3211553) (lf 13422362668)) (node (node (lf 3288719403) (lf 6493974571253223391252) (lf 3288719403) (lf 3288719403)) (lf 48934106603545) (lf 3424613) (lf 1117002666804314156))) (node (node (node (lf 900799099506311300) (lf 1080973869248626760) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1564735) (lf 7453340383171314171946) (lf 1564735) (lf 1564735)) (lf 1630363545429098570) (lf 1117002668079775816)) (node (node (lf 7748434236364146507923) (lf 7969669054559328321544) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1035937878814244998) (lf 2023607) (lf 1117018059967332376)) (node (node (lf 1319056) (lf 7231817308207136849932) (lf 1319056) (lf 1319056)) (lf 114362968211596) (lf 3244337) (lf 16107044922)) (node (node (lf 16040452267) (lf 972858890352525332) (lf 16040452267) (lf 16040452267)) (lf 1777873) (lf 3359091) (lf 9150539923744552026166)))) (node (node (node (node (lf 1597573) (lf 109957203165248) (lf 1597573) (lf 1597573)) (node (lf 1466515) (lf 7674728322658879438870) (lf 1466515) (lf 1466515)) (lf 57731139018789) (lf 116557292929048)) (node (node (lf 385041) (lf 9150611997831264501844) (lf 385041) (lf 385041)) (node (lf 15235326147) (lf 909834883848290372) (lf 15235326147) (lf 15235326147)) (lf 16175194347) (lf 15435874328)) (node (node (lf 18143619768341) (lf 7969822176946659196936) (lf 18143619768341) (lf 18143619768341)) (lf 57730333810761) (lf 3318163) (lf 136347495268380)) (node (node (lf 125355399856260) (lf 7969759128750899150860) (lf 125355399856260) (lf 125355399856260)) (lf 14027399313) (lf 3293511) (lf 116561923440716))) (node (node (node (lf 1409392645) (lf 131948912230464) (lf 1409392645) (lf 1409392645)) (node (lf 65425170161703) (lf 792718203792261146) (lf 65425170161703) (lf 65425170161703)) (lf 131407143526599) (lf 1105984)) (node (node (lf 3288473613) (lf 9150666050922397696102) (lf 3288473613) (lf 3288473613)) (lf 125907840311491) (lf 7584161841) (lf 116553870213144)) (node (node (lf 48930482233353) (lf 5682263784414951669772) (lf 48930482233353) (lf 48930482233353)) (lf 7969930299079227113608) (lf 3326223) (lf 116554004594716)) (node (node (lf 129204361715875) (lf 6051225691885624573972) (lf 129204361715875) (lf 129204361715875)) (lf 117112149942421) (lf 3359063) (lf 136355548954736))) (node (node (node (lf 1122439) (lf 8855355999663247949896) (lf 1122439) (lf 1122439)) (node (lf 35737953558553) (lf 7969759141945038684196) (lf 35737953558553) (lf 35737953558553)) (lf 66528037642343) (lf 128652189450298)) (node (node (lf 14027202705) (lf 5903624711100845686792) (lf 14027202705) (lf 14027202705)) (lf 8412670172895966150788) (lf 1728691) (lf 116554004594712)) (node (node (lf 1279038238836817932) (lf 6051207673089068548108) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 44535388921869) (lf 3211559) (lf 15301640236)) (node (node (lf 3154468903) (lf 7305631310497920057364) (lf 3154468903) (lf 3154468903)) (lf 66526426865737) (lf 3228009) (lf 136347495612460))) (node (node (node (lf 106507) (lf 8855464086054305038408) (lf 106507) (lf 106507)) (node (lf 11732417495893667069982) (lf 828759095439196208) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 131407411962027) (lf 1117024658043895920)) (node (node (lf 14295408787) (lf 6789122469836043321352) (lf 14295408787) (lf 14295408787)) (lf 44535120453701) (lf 8121032793) (lf 12214255644)) (node (node (lf 2886000675) (lf 693631315408535564) (lf 2886000675) (lf 2886000675)) (lf 5302214727) (lf 3359035) (lf 14227767360)) (node (node (lf 8781505959783715651750) (lf 6493974572352735019030) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14497218720) (lf 3252619) (lf 136347495432250))))) (node (node (node (node (node (lf 548869) (lf 1035937872303685690) (lf 548869) (lf 548869)) (node (lf 11216124826914795126800) (lf 720658410730946582) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15504023779) (lf 3219847)) (node (node (lf 1269899) (lf 9150639012831959007304) (lf 1269899) (lf 1269899)) (node (lf 35738356228129) (lf 7969885253729721565240) (lf 35738356228129) (lf 35738356228129)) (lf 130857655943338) (lf 131948911755288)) (node (node (lf 47830836387863) (lf 6272631650169745866760) (lf 47830836387863) (lf 47830836387863)) (lf 57729796874311) (lf 16712122584) (lf 14227767324)) (node (node (lf 11476983971) (lf 7010483400919983849484) (lf 11476983971) (lf 11476983971)) (lf 12396576851988690042896) (lf 3522875) (lf 15704342592))) (node (node (node (lf 1335435) (lf 1117002666804314176) (lf 1335435) (lf 1335435)) (node (lf 12416606357) (lf 972859989864153110) (lf 12416606357) (lf 12416606357)) (lf 15369781444) (lf 126452897726488)) (node (node (lf 647199) (lf 1117018059967332438) (lf 647199) (lf 647199)) (node (lf 15235375299) (lf 1071964470836527172) (lf 15235375299) (lf 15235375299)) (lf 131407411994799) (lf 109955994976280)) (node (node (lf 31338296188951) (lf 7674728314962298044424) (lf 31338296188951) (lf 31338296188951)) (lf 114912455614661) (lf 3211529) (lf 5771886620)) (node (node (lf 127005875298467) (lf 792710507210866700) (lf 127005875298467) (lf 127005875298467)) (lf 5839167571) (lf 3490125) (lf 737366))) (node (node (node (lf 13221568645) (lf 1117018059967332416) (lf 13221568645) (lf 13221568645)) (node (lf 135802102669479) (lf 972862188887408666) (lf 135802102669479) (lf 135802102669479)) (lf 131407143297191) (lf 16107044871)) (node (node (lf 5436088337) (lf 6051162634893771505672) (lf 5436088337) (lf 5436088337)) (lf 125908377215173) (lf 16175186096) (lf 128649974513688)) (node (node (lf 85231410240267290920763402) (lf 6493920523659648335884) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1663051) (lf 3293463) (lf 136347495645212)) (node (node (lf 26941055131685) (lf 7231817312605183361044) (lf 26941055131685) (lf 26941055131685)) (lf 118761551593620) (lf 3440987) (lf 131948912050220))) (node (node (node (lf 40133852209157) (lf 9150539933640156676168) (lf 40133852209157) (lf 40133852209157)) (node (lf 16644513974) (lf 972867686445547556) (lf 16644513974) (lf 16644513974)) (lf 66527500738633) (lf 128652189450304)) (node (node (lf 1812127763) (lf 7969660047360073564168) (lf 1812127763) (lf 1812127763)) (lf 98531217785703672605851654) (lf 7986798679) (lf 131948912230424)) (node (node (lf 2080595991) (lf 7674521151578461880332) (lf 2080595991) (lf 2080595991)) (lf 114912724082885) (lf 3162411) (lf 109963377180726)) (node (node (lf 7449600047) (lf 7453367392674450538516) (lf 7449600047) (lf 7449600047)) (lf 16711885013) (lf 3457387) (lf 900819985864589366)))) (node (node (node (node (lf 286739) (lf 1117009263874179130) (lf 286739) (lf 286739)) (node (lf 131953275027600) (lf 7453250300183650320406) (lf 131953275027600) (lf 131953275027600)) (lf 15772475619) (lf 9059926040)) (node (node (lf 42334217805837) (lf 1117004865827717196) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362477601) (lf 882809987549134910) (lf 4362477601) (lf 4362477601)) (lf 62129856929895) (lf 475160)) (node (node (lf 84023517438318590189256710) (lf 747672311913824264) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 57729259986953) (lf 1958079) (lf 15704342556)) (node (node (lf 15235113123) (lf 7969714092754625363980) (lf 15235113123) (lf 15235113123)) (lf 12396716465226405969936) (lf 3309887) (lf 13422477384))) (node (node (node (lf 1597603) (lf 116554004594752) (lf 1597603) (lf 1597603)) (node (lf 1515669) (lf 6789122479731647971354) (lf 1515669) (lf 1515669)) (lf 15369535652) (lf 9328656412)) (node (node (lf 1187975) (lf 1117021358502264922) (lf 1187975) (lf 1187975)) (node (lf 55531042054213) (lf 972891875701358672) (lf 55531042054213) (lf 55531042054213)) (lf 1974385) (lf 136347495268376)) (node (node (lf 48932092846103) (lf 7969885227341442498568) (lf 48932092846103) (lf 48932092846103)) (lf 114912455614601) (lf 3326217) (lf 131948912050204)) (node (node (lf 1035927981061849222) (lf 972854492306014220) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14295916691) (lf 3293521) (lf 16643981402))) (node (node (node (lf 13221666949) (lf 1117021358502264896) (lf 13221666949) (lf 13221666949)) (node (lf 135802505322663) (lf 7231952427191074488352) (lf 135802505322663) (lf 135802505322663)) (lf 1071983720075411622) (lf 16644137080)) (node (node (lf 11879456909) (lf 7305541231908302716936) (lf 11879456909) (lf 11879456909)) (lf 117111747289221) (lf 811091) (lf 954873077803057176)) (node (node (lf 10403070090) (lf 7305577262904345001996) (lf 10403070090) (lf 10403070090)) (lf 129206375243971) (lf 3375389) (lf 1117024657037197340)) (node (node (lf 1351106279510458404) (lf 6051252713483388846100) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1777753) (lf 3514795) (lf 109956934729772))) (node (node (node (lf 9740205143286557491204) (lf 1117002666804428872) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1414164371814629418) (lf 7010555475006696325162) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 13282196226605860044872) (lf 1026930675532202056)) (node (node (lf 14161207443) (lf 6789077433839769534472) (lf 14161207443) (lf 14161207443)) (lf 127007083520195) (lf 16712130791) (lf 1035953265466703896)) (node (node (lf 35736342732825) (lf 6272586616372495335436) (lf 35736342732825) (lf 35736342732825)) (lf 936861435992506508) (lf 3522861) (lf 524346)) (node (node (lf 16040468655) (lf 891794097059708948) (lf 16040468655) (lf 16040468655)) (lf 190221619183690) (lf 3309935) (lf 8486403093894271664182)))) (node (node (node (node (lf 1138821) (lf 918844280247222336) (lf 1138821) (lf 1138821)) (node (lf 3959873587) (lf 7969822184643240591382) (lf 3959873587) (lf 3959873587)) (lf 15772442787) (lf 109960223064088)) (node (node (lf 112159850864778) (lf 1080980466318360660) (lf 112159850864778) (lf 112159850864778)) (node (lf 13356277955) (lf 891820485338775620) (lf 13356277955) (lf 13356277955)) (lf 13503521126143398363182) (lf 704536)) (node (node (lf 100065692762246) (lf 792708308187611144) (lf 100065692762246) (lf 100065692762246)) (lf 57730333745221) (lf 925761) (lf 5771722780)) (node (node (lf 1315106069256880132) (lf 7010528436916257636364) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 16174948557) (lf 3162439) (lf 128656283091016))) (node (node (node (lf 1409359877) (lf 6040502336) (lf 1409359877) (lf 1409359877)) (node (lf 1499191) (lf 7674566195271317061658) (lf 1499191) (lf 1499191)) (lf 57731273252903) (lf 12214255627)) (node (node (lf 95667176423558) (lf 8855491123045232099428) (lf 95667176423558) (lf 95667176423558)) (lf 117111478853827) (lf 7584211025) (lf 136347495383064)) (node (node (lf 48929945329673) (lf 936823496263729160) (lf 48929945329673) (lf 48929945329673)) (lf 119310502109321) (lf 3244303) (lf 1035937872303685660)) (node (node (lf 58827831877675) (lf 6789077440436839301140) (lf 58827831877675) (lf 58827831877675)) (lf 1531270608053633044) (lf 3424597) (lf 131956831289446))) (node (node (node (lf 188423) (lf 8412634141893413404744) (lf 188423) (lf 188423)) (node (lf 9076626847213796245654) (lf 936836690403262496) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 62129454243941) (lf 1116992772475125814)) (node (node (lf 14026940553) (lf 630578721601978376) (lf 14026940553) (lf 14026940553)) (lf 7822338331541218279556) (lf 2023603) (lf 1026932871938015256)) (node (node (lf 18143888187405) (lf 666609717644263436) (lf 18143888187405) (lf 18143888187405)) (lf 128656485138570) (lf 3244321) (lf 13690830892)) (node (node (lf 3288719399) (lf 6789122476433113088020) (lf 3288719399) (lf 3288719399)) (lf 66526426882121) (lf 3457381) (lf 1117004865827602476))) (node (node (node (lf 900799099506311300) (lf 1117002666804461640) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35738356244535) (lf 882798992432857130) (lf 35738356244535) (lf 35738356244535)) (lf 1630363545429098538) (lf 1117004867103031372)) (node (node (lf 1220629) (lf 675614717875765256) (lf 1220629) (lf 1220629)) (lf 126457260597382) (lf 16577781943) (lf 1117021358502264856)) (node (node (lf 1335331) (lf 7305604284502109274124) (lf 1335331) (lf 1335331)) (lf 5436465227) (lf 3260721) (lf 16643981370)) (node (node (lf 12819226791) (lf 5903651740395191353366) (lf 12819226791) (lf 12819226791)) (lf 1777825) (lf 3424627) (lf 9150666024534118629430)))) (node (node (node (node (lf 1204359) (lf 1026930672914726976) (lf 1204359) (lf 1204359)) (node (lf 12282388643) (lf 7674737329858134196246) (lf 12282388643) (lf 12282388643)) (lf 1603338648727339076) (lf 9060401176)) (node (node (lf 647185) (lf 9150621005030519259220) (lf 647185) (lf 647185)) (node (lf 13624729795) (lf 8781560013969997512772) (lf 13624729795) (lf 13624729795)) (lf 132507192090799) (lf 15704342552)) (node (node (lf 13745439023113) (lf 828737105206640648) (lf 13745439023113) (lf 13745439023113)) (lf 48933703852041) (lf 3350935) (lf 1116992771199516700)) (node (node (lf 10846928735012479320070) (lf 765688909446594572) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 132505178546321) (lf 3342663) (lf 136353133035596))) (node (node (node (lf 4630814725) (lf 136347495612480) (lf 4630814725) (lf 4630814725)) (node (lf 101717107957927) (lf 7969822186842263846938) (lf 101717107957927) (lf 101717107957927)) (lf 131407143526567) (lf 1138752)) (node (node (lf 2214731785) (lf 9150666053121420951658) (lf 2214731785) (lf 2214731785)) (lf 125908377182403) (lf 62129454063665) (lf 5771886616)) (node (node (lf 48932092911641) (lf 5903624713299868942348) (lf 48932092911641) (lf 48932092911641)) (lf 936859236700815496) (lf 3195157) (lf 116554273030172)) (node (node (lf 95668988559498) (lf 6125012668180596998164) (lf 95668988559498) (lf 95668988559498)) (lf 119311307415701) (lf 3408215) (lf 1116992771199516716))) (node (node (node (lf 1237127) (lf 9150503904843137646664) (lf 1237127) (lf 1237127)) (node (lf 66524816023607) (lf 765702103586127908) (lf 66524816023607) (lf 66524816023607)) (lf 62129454243913) (lf 136348770959418)) (node (node (lf 7674638256168252833928) (lf 6493920521460625080328) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8412670172896167501956) (lf 135255098540210) (lf 1053958868151468056)) (node (node (lf 1279039888305586188) (lf 6272568601973985820684) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 42336231399437) (lf 3227943) (lf 15435874348)) (node (node (lf 4228243499) (lf 7674566191972782178324) (lf 4228243499) (lf 4228243499)) (lf 48933972287513) (lf 3309929) (lf 136347495645228))) (node (node (node (lf 221195) (lf 9150611991234194735176) (lf 221195) (lf 221195)) (node (lf 11732412989545260630046) (lf 7453367408067613327408) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 131407411765419) (lf 229400)) (node (node (lf 14295408773) (lf 7305631303900850290696) (lf 14295408773) (lf 14295408773)) (lf 48933166964805) (lf 8120901689) (lf 475164)) (node (node (lf 11208532131) (lf 6051252709085342334988) (lf 11208532131) (lf 11208532131)) (lf 7449731147) (lf 3391803) (lf 704576)) (node (node (lf 1450033) (lf 6789122477532624715798) (lf 1450033) (lf 1450033)) (lf 1859683) (lf 3375481) (lf 918844280247222330))))))
set_option maxRecDepth 524288 in
private def p20058 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2420ddc081037517a630185f68b83180c2e045d58c0617522eec5fd0bb9173e3028b6a8b2718142f445878b26161a2b7c5930add172e2e785ca8b77173c2dd45a78b9e169a2d0c5cf0b41179e2f985e68b4b17cc2d245d78be6175a2f7c60b0be9178e30585e28b2316442f845e18b2217822d8c5910b6117362e685ee8bbf17342ef45958c0e16522acc6070ab113462fd84d08bf317e426845f58bea13425cfc26b02d2077c13c4b8380b22e0a59ec0e700ae2cf25b1c06116c52bbe0448aee95d702245754aed81122bb2570c08915c12b160318ac48133021404c4abb80c22aea0d5c06103550d560458354836701840d941af80c206ba0d6c061035906c603081b0837f02240df41c1811207020e1c08903852afe0448abe838b02240e2407b80ba01ea04ac0850129024e0428092812f021404b407780ba01da0a5c08702950bd603182f485ef018c17b4b9d853e0bc203ac04700e92ac60308ab0973707ec05b4b99882a00c25cbc0e9022d15b62f9856c96bb03045ae411b80be046a08bc05f022d16260ec80c5051208122b4c07f02d209ac0f1817d047615a217cc06305f115a60dd85690c0e162413f4b2581b60e8a2c7c5cd0b1d157e0f1816904d62c9413f855f0bfa162a5cac0e3023a04325c9c02d05b92e460438542971f01841228116971b05fc0ce4b39967206ea560c089158114e602e804500ed02ae29c80aa971701145674b6d808a2b7a2a1c0dd016d01ce010801b00e514de02a80ab00aa14dc2fe854316da04325c4c39b09992e1e0408b5e970b165c292459f8b3e02aa5c1c1dd16492e0606e8b488b47181c2d14b49811207a405b435381160d4a299c055015614cc302852500da0014595410f81562d240874599815614cc29b86050bfa14942cc806b000e0b925bfc06103d602da5bec39709992de60b4807f16f12dee11d856296f3039c11d8b5e96ef106c0ce4b7386ee015414a8b7296eb01545b9c30905cd2dc605585370a5201b229ec53d01552dbe02a8125021d2db611b81aa96d714cc0554b6986420e32595cb2b03412d9e02a803900d12d3e29485749687049405f81d70ac52cde02a803b063601aa2f6c2890411158e02a85ed0b9a158c0cf800f000a2cda2f6c0550a5a151c5a7459f9686068a2c6c5ed0b19046602f81188a9716442cf45358a6a02aa0a3c26b0156152c0a34acb81560e345658532967f07bc262453f806e015405f815100d603ee29f80fa963705fc59f460980c22c6a2bfc6090afd2c5e02e8043162d2d96067820a96b302140678b588a3b14742d84b6383d606aa58dc1eb1635171630485c48a7714ec05545b58c1216d258fc0cd163d14fe29f86070a4d147e065851e965b017c5964b3981562ce42b445678c0a159a5b0c5fd0abd14a62fe852896bb01645ae4b5f80ae02ac5a481148afb182c2be45738ad215cc1034b5d806e01a2298c6070a612d6e59182069663134459885d096b3012c0494b51810201640be8b51037215745a3c6070ad12d0e5a3855e8ab701645a8451f810a0104049451d8156147c29e45198ab6158c28c851d0a4a16745a14b578a6e02aa5a1cb4300d92d562fe859896a7158c2e6859c96a305f40d0451b80ae030409580ab0a6614dc28c851b0a4a150c5a7c069000604322b9c6070ae52d3604580b6968b2d140554b4b8bfa150a5a4c543168f17f429b4b458a72061408645798a3a15e25a1c00705cd2c7e0428b1e8a8318142a04b4180ae00e405f8125164301a40558b210a492cfe0fb8061048206aa2a6c5ed0a992cce599855a967b059c0864b3b8c0a156a2cbc6050b2d152e2a58b398c0e14d20a6c087029915162a285ed0ac12cde0868069166b1504599c6050a492cc630585f496530224594435781160d5a597c51d0ac52cb612181169657158c055851d0a752ca60f981c2964f0cdc03c414f810e053a592c17d033d053e075814e964702ac2b88b218c0a14ca58fc04901252c7603081f7163705fc0d5407980ba01e258cc06103ee05fc0d64335808e0cd258bc0d300e52c56043814e9627128428841898312062c26f4159828a0562588c4e705c60f2a2fbc5f709a12c3e2a885b78c0616da2e1c5c30c16153a586c4ed0a212c2e2768508961313b428345238a46170c1f74b07872e1312582c5cb0b9e1612581c3b307de2c062d98aff8c16170a57ec0d9041514861e5834b0b820fbc29085c695f70fc457cc4d10b8e180c2fb4af787962bd62d985bd8c1616f2579c4df15e300ac016841895df063c0fa81c095db07cc0df4aeb83e20702574c2cd06d92b9e1e88ae5874e0eca571c019005a0b5a570c181037d2b7e02e80d500e52b7614f835095b7022c14f835695b32b6449a8307125d2b6656a8937061624b256bc55b0c0a15c256ac31d060a24c20c2c5ed0a89060e0c1818509bd0bc603182f095a713142668ad183de02da567c0d3159b0174039407581a6017419b8074959718142d4435181160d42563c08b05322b1a179c063064e0a5c1794ac980ba0cbc179433580ba035c19a8074958f0d9c1a84ac5865e0bc2561c19b033200c2560c1f503852afe0c381be8ba718242e94abd86960fca55dc44715612ae61ce80b6829703cc0a54ab789b21354228844b03f206aa55ac3ad075e00c2559c21704ee09ba558c18703e206ca3b5c25f0ed5) (ReplayFast.packedGroup 6 0x26cc4ff8c6d11c231be09388d898db017c02e813318d7047447749ff80be26cc02e88eb11ba048447e49d7803e005408049b3936604ec0928131136d26ce4ff89d7025626ca4ffc11f026a27fa634c1a30a8a044a50ac135023e2852633c06300c212842294a25861e2892632cc6505b518963138c650c49130e05a80af0985185e313861705c6187a57dc4e915f53196031806118c7101c2284c61959a006c0d542e58a56166c18482e5000e01aa62fc47f0902112a13cc16504f131760eb86048a3314640d04c5b85260bfc1724c5982f22dd60f281a081972dd42d640418082032a593c047164d0da61b48c5785320d4262ac4f50a21314e0c481aa81cf059c073811298a30a9c26f4c4f83ba068a626c0ef022d17c60b581128197032c03b4203810611cc0be8605034217c42b282030b22124a625c849094a2132624c47b188f0a9c1aa4c458bce1722621cbe106e1310608c8258987f138c2898515107930f602f8119004a02da61dc061035a009c05b4afb842e051457d45c387e2056e2e1815a876f023c1db4c3985f20d0261bc04300f1300e201841e975710245d58c03090530d6203842697bf0d8c2d385d885bf100c16f847485730ae41658030876f057c58783b6972700645c94bc9809a0262589cbc900d92bd625084c489d70e9c2754a1d881e1294245496789e62c4a4b1ca1d12ce0d6c4b14a1d86ba0d7c50e4a7589b210a24adc08f12b517e62fc89c38b760eca4d8c9d71386054c4a449839306271413589b094d30f941e04a6186fe274e24b85cd0a7525ce4e781531281256e4ad896d047625ca4d8c085010e26c44e249a18396071c4d049919322072453049c1811602141cb83708843100c2104983811227044c1815302aa274a4c1c9c1010a02244a281511305192e289864a947f0d2c1f74a2d874e0f541da44eb89d604241ea80f9079a2bd41da4a0f836e0d2c53a8a0f047629a24fbc403036e0d2c23c49b1945a08ec4d889f702ae256a516c085010e28ac4df815712d9160e2f385828baf175c20f49c1810a0224043896f145a055c4e04a3186fa2f7a4ecc08b0112121a4e2c085010e261e4e28a3f13b205544c349c5938a28c24bcc15702a225e24e2c9c502ae25ca51fc15102a6252a4c7c155131d26ae4f28a3f02aa26aa619c1f1030e06b2618c1eb185906360c6818f09bd30be04081d50a7530b60bf81ac98570dfc14a843b05d530a606c80b6984f00b46068ab50201309623384631101308e22e846108b221f2610c0511761307e1ae835b12992f465e882e4983b2554096893a9837036c06689529833111c0d9449588e6125260bc08903e602da60ac48515b5304e07180e7127930460788b14821f015c0874c0f80a200c2606c411181713dc26f41b983aa05ec0e381b898130e0421982e6980f12e41044c0581d6045a285c1f30505084e27882650a15083610980b104190576587815c980707d45704c01853e0bd216fc41f0baa179216ac2d5003a0b7a04ac0d10129133e2da85d3083e133c1d94bff858e0f1a569c0d915a52ff61cd83fc85371364214842700a20a6c16b4bfb843208d25fcc2cd085916de2db858097ef10340184bf58b8e16dc1da457d881a102c018454f8afa153a2d2c5a50b912fce1d080b697e3100c23c4bef87520fca5f6c0590b3a2d545978b57001606825f5c08306fe173a5f4c085019a02da5f3c29706520bc25f2c04d01292f8e135827e97c30d4c1ab829906e92f7e14a830f17bb0b9c5c2806c97b7036c05b427983b20a2413c4bd98076030418d806c97af103c2414bd583b20a2429d858f04f12f4e01d830305ce2f465c2806a979f007c58a4bcd82d608ec0484501863a14042374573838e05ec2b94339867201ea5ccc41717312f2e21e844309bd130e261821085470a8c15084de828f02040ef8146967302040ef826b16712f2659981a0978f2cac16b4bc58bd2171c1f74bc381b205d25e0cb33033d2efe01682f8977b009408b4bbb846e046a5dcc5b107192ede00c8acc976b10242134487893a121a5d9c05f016d15560f685428a6308dc08b407d82e201f4298855497632cac16d4baf8342004c1734bad83ae10d425a8492975710242444ba9894602da5d3c29705e12e9601782d89743173c29e85250a962e825d1c18303392e86036846d800e0b9215ac1a10aba15942ca854b0bc20ad417483d308d9161e55984d18b0e13425cac29705f12de621882f896eb14a40364b5d852e0bd207dcb5d006e03ea5b7c43716d70a4c1734b53872613322b9c1d50ae606e25a8c54116792d0e294806886d703441b580949683090c08d4b35840e145c1024b2b853a0a6c26f4ad580d22cd459e460b824a2cf2074c0e90231181e5a982e68a6f018429b460580b22caa2cfc0590b3d146602d85188c07058c5a0455f80b2157a2f6c1d90bd914fe0f18b7881cb039429f45fd82c62e522fdc0630a8517de0b18b6e8beb058c5a145f386f22dd22f8c1dd16a10d3618f8ad480db0154036406980aa01a2037c05500dd01ae02a806a80e30154038419f80b2067a0dcc0810371052603f814885d3016c17442e780b60b9a176c08306990b9602d82e485d7016c17641a580b60baa0d1c0590349068602c81a0822b01640d1411380ae0452088c0570221043602b81128123015c086407d80fa)) (q (ReplayFast.packedGroup 6 0x10ec28c48f983ea02da479c17f035523c60f581b08b331664000800d17a1238e066809291b305fc0d748d7881210a246ac0c10a31233e26e825685d30a4c17448b581a2025a2c4c1c70b1118ae0fa847f095914665ee85188c5305f4627420f841e263c51c413982722362309c4650c25189e232845f08d222d2312c30901c5187e3cd845d0f29186e30d8ad88c3b0354108434d8c3624dc1a689388c37238c4f546178f26184e23487b48c1f115c23284631105183643f8c2310f10f2e20980308567061c575403f807e0c4c20e82b2871710541a78482832f113c2258251022d03ee0f581ac817712fc56540b582f2067c0cb85590ab90256026809280fb239c09589b880a701e400e82f0807b10ec5ba401580be025400a803d00a60c341878a2680a7017c02e88f5061623da01ec3f500be017400a803d18e623ca01ec095002a017c1848a24802b025401e830306120c3c00a8aa307ea02ea01ec0150176025402e83f51905008e1d483b2802b00f405d83cb00ba01f400a811f07ee0fd448040158176014c1f380fb0176014c28282fb012a008c00a80b480fb0f2c08e80bb01f6025417d8023002a01f428283e7016b319430b407d87960474029c62b012a0bec30b88db190100f617d80fb012a0f2c01180150716047401e82d90c2e101c1168428807b0f2c1c5811d0c1a0254183830900c201741ac890f007a075c029403d812a01741848307079604740b180c7007a235c05a8b65122d00f601e807c898305e462e438b812a02ec18483f718e1014e063816306f2014c260838a8bfb058c062810e8aaf08dc285451d86062a8a0b8c3b109bd02ee04a89ed02e202541878303061a2a9404a83cb02e20fe4186830f0176296408f8bcf0c1e083e0ab815112f505c61e58171012a048c6334171841e01741e58171120602541fe8939060224a405d88d502ae183a0b8c1710129083e04a83cb00ba0474481817187f227b207dc3cb00ba184c07d8171023e048c48e417181f6025402f805d11de0c3450b40fb879603dc30989ff00ba025402f80fb11de0c241fd8a1481f7017430983cb023e03dc4ff83fb18f2246a05dc01506d5025607d80bb012a018c1fc89ea81f70fdc05d40e398fe0c5418d8aaa8177018c0b880bb0a3a292a05dc3cb00c605c404a801f0176018c02f8a0301c603dc47c806101f629220b8c06300be05c40b18161179e27ea0b8c171012a0f2c09880bf006e2d0c2ab4171812a0f2c09880bf02e2007c03183cb0177187458a8976812b018c02e83cb016a02bc00a861b0c3e23fc312892d0bfa02ec06288cf122a02541cb820e8bfb0174031805f11e204742fe462580ba018c02f88f1023a189230fc05d00c6187c1fb892e8c3f0174031805f11e2048c30f461b80ba018c30d892d0c4e0d34497462780ba018c1e5805f11e2189c08e83f711fd189e1fb805d00c6186c49683cb11fe189606385fd80ba018c02f88f102c6038c030890d016a014c31281710aae2d2c2fe8bcd046e0a0c490462580c601740ab88cf0c3b02bc00a809280fb055c03e461b80ba018c02f88f1079603dc1fc88ff023a322402e806312622464313862b0a0a0f9c30d83970c52117c23286248c37187417d806300ba008c00a861b05ae0aac491462780c60174498846108d2189c46d862899130174031892f07ae0f44315861d0a0e321e26a83c2990b13641e24c83949e24ac17e8936949f0c1c52745f5847617d263fcc7f1525320628986288a3b02d4057820a871714741c54c7d82f2067a559c1b7156531ee61f850298ef03040eb85cf021e1494001806894a70c2c18b892293db018c02e88e314a50c8e4f68a9506462a5a4f6c31913d9287e181830f061a2a92509c17d0c09238e186830f06122aba2adc1dd0ab50f2e1e58a1f00c6238c5094a1f8796018c02e8a1f15b224c4031805d14a72b6449c806300ba2b641828936943f0f2c031805f00ba0fe4471891911de247463d88fc93af24c417f892a926731dc49748e3845e238a311c4a50a210f2e1fa88e30796188c4eb893305fa017463e892a9267238c1e5862313ae017449b48d392660d7c46949d780ba0c1c1808c7d124d188e1e588e300c601744968623062631f4491462387960174031893087970f3c471806300be320418a831b0606275c1f383f5143e0fdc52981250c56187c27185030bfe16f41e583ab0c45320647183f513ae0efc0318c8115260c3c5514c8180c60c2463fc321152d31f61df89d698ef24a4180893893db0c6c55649eb93d60c7c1908aac93d72aa41918aaa91c731dc03189ed13d6018c02e88e3064227ba4f6cc7700ba018c47189ef06460fd44f64c7798ee0c24187830d13ea0fd44f94c7780ba31dc18588e898ef017447383f518ee239263dc12918cf0f2430f4a4f8602249a51ac4070851114e0f18b7a889f114c269844e9427284c191830d1511284e543830f1519262e5098125149d25de4bb8a3502aa262a4bbc15702a225da47cc06300be280c08f89dc91b713cc63348c591862374460815311b5230e46188c502aa23e2461c15702a2230a63cc06300ba2464183891e98ef018c02e88e9060e238a5eec013000a2f7263ac50f04b131ce031805f00ba23dc18388f098e3018c02e8905060e23fa636c401083d27fe02f805d13fd2f4e1498bd293ff) (q (ReplayFast.packedGroup 6 0x8145b345238752100c158841f0696148a51fcae5074e2bda517c3ab147d25c6670897102aa28ba05ec1cd017a2d842ba8b348937126c5eb4ce182ae25c24b6c15702a225b2519c1e3022923fe1c088fe93c307d40e04989855a107a283c3e70a0d25d64ba815502a226224bac97502ae28ca4dfc9bf129d26164c2894293a3007403b49cd92aa27340a989e09393271c0a989da937f27740a989c8930b26fc0a989d08c0f25344a1894f070205e414982ff0c0d25c64c2815112e1337e66f87b50f7a115c3dc4cdf99be1ecc22e87b099bf116423187b698df00e40354b4f836206b4123818893e706340df49ef93e60c244f749bb824a26ea4dac18d15d908165a7820491db0a541be82e684e3085c1384133826631ba46fc9b511da237a66ec5790bd931be0b689b318de23f2591c1db164627aa66dc94b127624f44a1856912891a1e34485130d0d047608e81271291336619a83fc99af0754104433981ae0ce266ac18703e206aa669c29f05f1178621a8c590aca17842354cd1801a004c3024ccf860a0e1a666c1f90361332e250844a993b0ddc1c44af587362bd2355c6ab19393326028899c960b2c141f848d583ae23525b8c05516e100fe1ad803e98b70de41e48c5a998f035c662c05d016d330e06983fc99830a7c56d8c15081e0be265fc08903e202da65ec327174d063e0e181bf031e120a4dac131024a26d265dc409090932e624e84c6996f12742424cb5818201b2659c2c7084d2f8608f811d120926e6031806100be13dc4dc84db04b12dd65ba8be0984f111c65049eb83b627aa4c7c169131d2f560178c2694c3020c5304b4580ae2d125e8c16517a9181e21d8607007917de18a803b00d50b9609282e5061206142fb801100062f4264fc04f15c60402635c44f089a10441784b0f82de29ba021c04300ed12ae27984ab0a2129c6632896694df0ea407c83b5161e056250bc1ef1851279603e89e5123a047c50b4a63810a022c1b94933864624ca52ec4d509ae03d252dc40b057e109a476c131023a23b2335c3db07c619aa502c44509bd26e627b8450934b098434842498492137a24fc49f140a13220e7c1b7039d0f7664f83d307ba206a47ec9b311fa31ac4704997857e0eb41e24991932229bc4cb81cd14b5267604589b89327264c53889a50396298a4c9c993038e07344ce49939326072452e4cb1815a02cc1054a0583d207bc24248f583d206fa09ac04700f101f603e8135024223d24dcc2990061240e26d842891cf240c4f088e7024a26e2481c90311ea04c45024903823a047c4814caf83e60702152c2a506a132b608c8256995707dc0d648a59902229444d421f89ee087c26f45e38bc611da654c257194f03bc26f4ca58912127c0df4ca384360874018421f843e328a1b5c04d06d5328e11080308c8300543204ca183f206b2101c1e5040531de02c8c768dbb0f7c36e459980b616624d0c78b0fb31db412e86a28d1b098c12f868c8c3f187c3cc46e382fa268236ec6dd10690f7e1ef83d307be0f8435f46e187b61b821efc82f07b61af21e8c6e307a20f7c1ea886e8f9f228c37c83d511551b7641f83d50d951ab61ee83e30db91a9e35387cf07c61ab2353c3d707b61a9a355c6ab07a60f8435646ab8fb20f6c3554c9f90320f5c41746e391321b8c1ec886687a31b541e886e8993b1f6c3ee83d50d5d28962898a2499372c5c19e4c9988b622f264bc39b0685325623384630f31324e30085028f8f145428987c69923144c647c5150f1132361d483a7106d322e28a883299130abc2328bdc98a30ecc62885b299070ac4157885499030ea41d58898988b0e6405b4abd988a2af263fc4bf16b50f2e20883ca98f30aec1e24c7380a20b64017819c98e30d1c1f74c658942131c2aa84c48bab175463245c58b8a0fc2633c2b1055e21722d2c3ab0b49318658485d9079e16ec01145a598c20fc21b1c5a506c5148e29185d089e313c4132850898cb100c23b4c618b820f3254dcaef06ad168603180b6864b17642d08324943f13345b6833e935b0a8c17c44238562008c50f842285570aac5508a9b06ba26b262ec1f918a5314657f83f0989f05fc2284c25880e10aa611c01b005e0b5a605c407181530661ab8372980f069c5fbc2f108a1171e14c83548b8317042e348b7916e118c234887a916f22dc233888497e307ac2634bef8826137a5f1c049019e024a18bc31d062e0c2c5494bdd9806270e4e185d8914b0e9c4524af989d22be24ffc2b113fd2f3e2e6859c899f0ac42674b75872e0d4a5a1c39b099525ee06a897a967f177c2ce42d1885e10a41688bf696732cfc2664b0180960262577c2a518a12bae1cd84c495cf0a9c20c4ad985622b92565c29f06a92afe1528356949f13bc22a4a4b88c21ec22f2c46308ca221a2eac5e50baa300a524cb0504e528e62f38bf0944b14544264395872a02da50fc5bb0bb12856279845494070b0c61a461b880e186a108c0dd0421186e277844a869b186c1a649ff87522fbc58083b293f70abc57349ed865a113a0a3c169028d26860b48b3885cb030c1724991934226424f5c0c9180d263e0ef8be28c4b0e0c312497b83d63182490c30f149d0c8e50f832292371164612491983da30a22f6c0c50bd9039609880e4922b07e460c490f83e62b82486c47d15dd24060f88abe91ff) (ReplayFast.packedGroup 6 0x3476040812502c60774301845306f6346e4cd894a9a33049468bc117127504362cb85411a2e08dc126824112762524095810c9a2f2aec558894f0862341c0d24d0d846e0934073893a9683255c25f81ff070605b406f8d0f066224ec4aa8b41129204fc6864d1585f602e44a98c1b01ae0cb449f88c112aa04f609e8070937f2ae44df8d1386f6254a4dfc1db05f62ae44a984b9071a26fc2494d1192922c6c4a04d0f81a624fc06b895301aa251c198895712aa12fc0948d0d899a1a82685c43512ad342602e80d5016d2cf611b8241049a24ec08e8b3c9a0f0c2418689531a0b0fd44aa4d0382ca07642e74b85861e0b9c5c280709a0302040ef8b5699ff027c053837906ee0dec4a7895112b2022c6698a17087a251a5c0c1d703ba251c5c0894499fb027c0538c1b01b20de41bb837b128e253c4a88959087a334a665c29f1589303e5958c0e998b09044a44caf897e255a64ec16302c224ec0a7c14f127931361268942983f10dc4ab4bff81a6306c4608b3f00723022519c03914611d761bd895880e705fc4a0841d00e510ae4a28941128e071c3ae441d8316061c4a2819301aa251c0e3841d0656255c2158cf90eb9107601782f080eb0a4c59f8379046201d45ff841d128e12fc5198437128607e40698cc49813030c0364a3394660b9a5ffc07517eb01741188a1680eb2eb44aa8075129a0a4c4ac846f0966251c5b68a62975b034c1708383079e2eb419d807a975b011c5674b7b819212fc1c64b3f86120c1417e88c11667255403a894c9627071c1034acb850a335a531c433129a33e41808c0914672cfc2354a138102284a514c50b1289282e06b8a0b05f614e2505c957096a07941c0843b141617ac24b4a0b88760e045aa8b6105ce004c01e4a018192079418488fe93e325342e3c3670b8d27ae1188b9a938b0fe449f4591938a25142ad85650b2227ac24949c580ba305c069893f02c62712248c4350ab615942c8849113d711c423989e995b62542487c17702fa32bc4a24491896a10d40eb8490838712d421a81d70c0a02040058945034207cc2b281c30b2211c4249460583ae1814260817d1282243c4a249cf814e254c237894f053e12d456e835706b211c41c48bad137f17342d742ef92a610c40eb84a7046201940ff853306f20dec4a7895900c610f449f80df1736252c2fa893b05de2e72253c00100162c4a21ec43100c6111c4a1895703ae08c42538bdb016e254c06988c1064226f44a8843d173926f604183770a6510f64ab895301a623041908447128610c4287894b05de24ec4df823b129a28cc5998bd885df0bbc118843d0862018c4de823714662cec292806d00660464077821e894f255c223894303ae10c40fa84a7128a02040be855b0c0a15942d889cf07f2254c1bb8b9d12a1273e17d83f912a612fc1bb838f12a20d6456549cd82d627160a7893a937f24ec56e84471286018c1188a17128e075c1b389530192143c4a5816b0116018c223894317ce0a644a58add06ae26fc25389b3016e034c46049bf974e10f4031829901160b1416089bd043e03bc1d849bd822e31340768bca936724ec60e8b7a936333544a249a388de255a2eecc33128911be4d189eb09720324183837908de16b41c6446f897210cc18385dd0a2a11ba4d1c307097203241bc8bb90af5266e2878958932308c425984b512a6251c0f685fa926b10ec149838105d524a649a892906122a8249ac2fd060624d24b8c9711361258634185150d1125764ae81cb038e25824aec95d0392282a4c5c98b027604ac5004981983e27a21afc98113e20d7c4a9498186c20d6c4a840cb8186032c47e497f984e111c4b7c02f05f116ae1bc83050719168e00e82f485bb014416e42ed86b623f423985ab0b460bb2495c47106ad23f61ad8c9c91d714543c248dd903e145443f449583c21252099c3a917ea0fba021c0d7008504864d988fd0266237409088ea8ccf0c2417e892a8ccb0c4c554466381aa01ea32ecb09093a0fd4262463f880e1284279863f0895196604789a28c97136426a8cca876b0e9c1e983b4846308c4325462f875203e41da4231846227044ec85150c6a18bc33386650cc61964043c1b7011602140448087011e266c4b7834b028a1972107c20f139925de1f28bfc92e70b34531490987ca2ffa327c3e50785192e32582308c7f00a425084c507360bc22f1c4d709b6112a2b5c1cf036e178c2b540e3861e038a31dc3f7161108c6118864e8c7325cc4de462d92fe28a40aa89ce846313c431d8b0b0c5a18e431f80b304ee0a0c4848977046227124bbc0ad02e9242605982830c7e18e413b80ad0416264431a48cb82aa2602464c977137d231e4648909118e071c46549098392072c4844991810a02244c84cfb81660a0a67cc941083a2532488cb5505cd241e287844e9193232448381cd12213386279840f19c133de1c982c306ea10bc5ac8b52990b0b346428bf897df13cc5f74cf58a2620f2679c5130d9133c62008b319662107a677c8650a26219a57dc40115f533b60c08cc899d70e7c2664b2381922c8a674cccd11e2131a673c4a50909339622a8c530496137a629c1f718a532a612b8ca902312cd60c48b3499c724042264ce1894a112a5d2c01b17492cd60fb824b03550126024809895ef13cc252844c85b30b741f282d8840b)))) (q (q (ReplayFast.packedGroup 6 0x256412889e9005a0be44a7811b013a250c21d80eb127a01fc0038169046e167a4f4c38106fe347a2eeccd312a1094612884f7023509464ac80eb127a05a404e894300b203bc0768007005a00ac26f840f038225140be826b04a206ec29ac473072b0d5c4a84287805a007c012837b07020d544a9894f072a0bc2128c07f000e2d1c29a838106fe27a44a7409d81d624f403f80ef01da001c04e823704a2093412284df129625240b485dd129e016c0f385f3081e25641598381128a2c6c29d858f173e0a141438947178624fa58dc01f004a2b5605c80b68bbb027407680ef04a2137c015844103591126220844909bd077e4a98c1b01ae24fc4608125061e01c2003c1df12b2001c25285dd03a6079e01581ac83bf001c2ee81d3005612340ef8bd70359077e2ee81d3005606ac00381e1128a12040f3894b091a077c2ee81d30056093c22581ac83bf177401581df129625fc4ac81e1140b2bb44a2497f805a05ea0efc5dd005a079c4ac817b888e0be204ec02b0355001e2ee800712b207841598944800f1774054809d03a600b400c801f004a00ac05b81c1128a07540ef89471296342406c88c1127e06b4218843f088e05ec4ab894f12822c6c3048949046e087c12688f9027603cc49d800715aa24f2315c1ad0be710fc50245dd9286078c4a581e51335165e08c893a8493015c02c8c4d127503161bd838106fe254c4a78951011617ea008c93f0172019406f812502c608dc0088091030a14ac03880c512ad00460708b15182500260b58057018604943158c5b0a4a14a42cb854101220024008824912b225fc4a783790be6340421885dc98b7030c488cb8500d518ae0b58057018600040038003007202444a08549169630c42a584310be6253c223895904930dec0f38b56844325344a7829306f2016c04582fb018608844ac8249127e18ac02e80d51a122dfc5a481ed128625144a5843b02ca2444680462b87060cfa124c38300ea0fdc19e4221870607bc684833e827f152c4a682fb01860e3c4a7805b06f216ac1498c5b199e12bc25c82e712760d644ac8431189218ac2878945129602040b282891a06154c0b9813f0232046c4a4822101de09221c7c2fb0186255c25f838f193b0d6456e438781860e0c4a8835f06ee0e1a2cac1ef0462342201fc1d702f206842ae8595173a2f9c1788951129a0a4401f4c698aca2cec2a5852505ce001c03749d181ae01ea366c95705e20a7c14b894d13a2254c1b7835f06261b324e8c2f101ae27425fac1d303b634244a34bb38a1e252a5d6cb2f0c512e16190895696df04a44aa40c78b620e1a061c0c3018e298a5adc2fb066e255c5b7894c9667103c23f844c818b0c6c187894d129e111c17940c1818a0304531c93f00ea2302518c1db14c523ce1c0837b06fe253c4a98951065a2e72102c8c112960a240ec80bf11e6250401c8205038e25140c38abb156207044a7843108fe28c44a84ac999aa02044a24a63896a0822519c237035512460318231016e305c0fb81ed128a250c24889468043061c4a2817f1282009c01081e112b22e6c4e9c1e112b207544a3817b12dd25ee4bd8431199925ee04e897b128e1824519894092f707544d848f9849a090449d894902562e12301c0d50acf07ac2a2c23100c202da15ac0d9176500fe01f895680eb159c4a782b512ae08c402e807512aa2eb44a98335129a0a4c5c58acf0036180c47c81ad194207ac4ac8545128d23e60d48bda8c072b3c00d89570ace253c03a8955175a254c19a8b8b19f20ad466a897b035e309421545e196fe251a2b3c957056a01740698231016e07e44ac8b7f128e12d465f8945171601ec4a0832f038e132c3b0430b865e274456442e984762e0c2b2854b07920ba215ac94312ae034c1858959056a251c5b6807b159a250417d804719f201d42f089550966181c2acc32f12a50ad615a894f12ae12d4069807b17160bec1958367928233e42f0430b9286255c0698bf5128e0ad44a7836700f62e2c1958cf9085e10aa15ac95700ea25545d68953066a2534149830b086e075c0698acd171600cc4a08cf902f20ad203ac95701a60ce403d8b8b12a60cc44a0894f00ea2eb45994545896a298a293c2fb06360bd414b894c86cf034c02e808911f1081e21881f1128a07ac4a381f912b2015c0e98c2f0b9a125c0d1c4b512ad03260f88945010207ac4a381f912b2015c0e980c906f612e44e9400f82d6015c11d820716ae2d7c5b0800f0345081e004800b18d1039e0e981eb03da250c4a5817d0476068c2a280e684070dfc10141b982c605940cac93b049a252a0bdc081088e253c02d8957017202c4056817b1182035c0698d0912a624fc4a38379097e07540e38c9d16b505ee0bd8193088e253c4ab8431017200e4187806d14621494293852d12a2159c30185590af2251c0ea81c703720654103847119f212fc14c895306ce0d52301c0dd12a6180c1bc837b129e111c4ac460381b224fc05c80810c06077c68d4ca7849a045c602c0ed194d180e02a86030b9e24ec0b08165127a252c1268c0498df2f9c4aa496f81ba254c69080b901aa230406e895301b224fc68e8943016231bc4a7896f035931be06c893f01aa230409281630102015406e895301720c2463785250a52173c6808d1b83c2346a690c37706f2347e4a88cd3129d) (ReplayFast.packedGroup 6 0x5261fd893e822b00b408a82f0827f01d43668129127d045604e82fb022a0614295813f1182057c4a18149128e09e460e832901d703ac4a64279818201c2128c32d064e30744ab8b37129906ee1bd897f12b10526015814903d606ea0afc13f118204540c2852b0a8e2cbc17d8007047a057c4a3809f029104fe08a85490b620bec03a832f06560cc449f8953129a25541c3813f128e05242ca875c82bf0bec003815f00d908f665a815f800a067a08ac2fb013a24ec016823d1296094404d80a702c6059c49f893d01e203cc0af894305f204545e58c1b01b6256208ac149128e001c01682f908622f2c08a89590aca12e45dc415f83ee057a128c23d12960bec04e893b000e0384016801f004a02440d782f9118210c460e812502562f9c196893f129225344a98957123200ec0618cff128e080c25f894316e2111c12084cb0ca908f617d809d1276001c070802d003e05ac04882f9086206bc4608c1d024a2f9c196893f129a254c4ab8cff0076030c0a48203128e250c25f844716e2132c3244203894e167a0d7c07506622dbc49f4149813a24ec02b800701c200b40d781ef03d607b40f489591286252c4a2816b010205245ab80c312a60bc41968957086a18a4597832f0a8e230460e8bcc835f027449d800701c2007c01280b70bf6342405c80d912a6230449f812502c602445a28185000214ac488415f813a24ec0158167127a052c0788449035903b6040809d1276001c0708025005605ac076894702be250c0f58b7f1a120364460893f024a06bc5a281bb818a256422381ac835f07ac0bdc02b146503b6076893d01e603c4016815f04a2250a0afc09d127605ac003802d047605242c5827e82932d845bc862881db027413a81b5028603b40a4895115b611c466d4149813a24ec0b580ed128608ec01682f90862080c31489590ac210f42c68279127d03b6003809d127605ac02b81b501da30bc2e6802d02f625645df8431088230544ab8951096a11cc249414796be03be11b81ae81db00b40bd895906fe33044a840eb97b2255a04ec02d01da027417c894e813b02740a4895903f2250c07581f5128a05f40038c1f034103ae04e814912b207e44a1805901d624f40fd894b03ea2514135817d03de251c060814700fe001c016855d16c22d1c5ab81bb06fa11c41ca40ed813a05244ac81f9128607d44a281ef128e03040fd894b01d624f407780ed08622f2c0af894e829302740a4894703d207ac4a28943047a157413d84310ab509ee11e855d013a05244a381eb128607a44a2817d177e00f44a7423d81d624f404e8149128e07b44a581e9128a09ac0f5894302fa001c0168b47037611c429a414981de03b40168149128608f44a7825188920be211ec0eb127a02740a4894303ee252c0f8894504d6051c060807f000e08f44608055070202ac2c6825112920a1413d4251848a046a11ec09d01622eda11cc0c1087613044a089a31416254a0a4c02d003200ac0a4837b07020dfc4f48953129e254421882f1197a332c17d894d1182255c25a8bd906ce14b42ef8b7708d5052602c80c1028e03ac49e807f000e14ec2bc8149129608e44608075127e068c2f64239828e03ac49e807f000e00b411e894f087608e211ec2f905e210c417d8532829303040e18956828f027405880eb127a001c00f8025013605840b4893f12962e6c03a81f712b223044a180db129e341c47f40db8922255a04ec02d003e009404e8943016e02e40a4895904a2254411e894f050e24fc06d82b5128e051c17882fb139e255a0a3c025003e02dc143893f183605244ac82b5128e0dec05c8147129602744a180eb127a01fc1458604850f08f44a7825112a205244ac8025003e02dc05c802d05160fb40628287128e11c44df82f087db03ac49e8161051609444a8814912b2009400f80b7017202744a1805900fe001c016853b0b9a24ac24c428b8292256404e8d0b128508f60a48959004a007c05b80b9013a250c075893d000e10ec1c0823c84a305244ac8025003e02dc05c809d128603ac49e800706fe09444a7843b047b0a2c49f816104790a2e05c807518362cfc47f88c084a305244ac837f028e252c04e894301de03b4003802d05f210c427984df081e255c4c884970bd62d8448781a0847b01fc11ccbbb0b3d05265d9814784a22c6c075893d013a250c07780ed0056051c2188bcb129e057c0a4894482bf05a4003802d02fa09ac509855b06fa15744a88b4706ae11c40dd4149838211f45cf4147804a007c05b8251163603ac49e809d128603bc076802d08f6051c4a88ad506ad051e0168251163603ac49e800702d202744a1805901da03bc012801f016e11ec2bb858d0a9a038401586e303822514286826b028e263c26f814904f608f411c83ff07da17a42a8828b02bd1b8e02c84710a1a137c23e86e295ab0164238847f0dc71b8c4a2447b85f2253c1bc895308f60df44a8447b874211ea2bbc251163603ac49e8169013a250c02c807f01de03b400380ab0aee0de41bb894f12a22f2c6694577805a03b407782510a5603ac49e816900fe001c04e894300b22c6c0558025003e02dc2bb85610056254c60d8543127e251c1448209095e2b544a7837d12a211ec218855b128a11fc0e0447b895a11ec5cfc50d09bd2b565e58d1505e9094600f802515aa)) (q (ReplayFast.packedGroup 6 0x24ec00380e103f607d44a5894502d608ec5c3403d81da253c04e893b0792255401e80ed129e027449d83c912aa031c035894301e2252c076894f183e01ac4a180070056284c50240f181da253c04e893b00d6250c11d80f112b2039c60f800700d6167c4a140f180d6250c076894f000e10ec2cf80ed129e01ac4a1843b091a00b404080830c8a25144a8835709022852035c06b01e207ac4a380c1013a24ec0fb894b02d6081a078c06b03e22514040800703d6251c060809d1276015c0fb894b02d6173c2a9853b0b1e038401580f1127e0a240a3816b02e6042413e40f1813a24ec076894f01e20f240ef40f180d607ac4a380c1013a24ec0fb894b02d607c44a28081000e0384015814680d7004c49e80f301e2027449d800701c200ac58d806b022225642f980e7036608dc5af816b17650446035811d01da253c04e893b01c200ac0bd88c10612079c21881a50b3606140d582370be204444a5812b198901ae08e80ed129e027449d83c912aa01ac0dd895902f6230409281ae8377004c49e80f301e200ac315406b823a2c6c009893d01e603c404e893b000e0384015806b118201d449f816302f625642f980e7036608dc5a2417b81da253c4ab860308de251a035c0ed129e027449d83c912aa047458d800701c200ac0358537018f058c0d7406b81da253c184802d010600044a8806b06a214bc1ac80c6823b2c6c076894f013a24ec00f802512a62f6c49f80b702c6035c4608125023a0f24682411d81da253c04e893b000e0384087859901060c0c08ac951158e2532073c02d0102020c4a280e712a103ee4aa8b5b00f103be60f80aa81cf11fc1ab40ab97da3344175401381ce004c4ac80ab1286027449d816700fe03b44a7800701c2007c01281ef163602dc68480d901ba230449f8953024a0de413f8b4481cf027449d80ab1286039c11d80ee81cf251c07380ef9296004c4cd40e781ce03040558943013a24ec0b3807f01da253c02b800701de14ec29f858f079225541fb827d051224fa077c0ed129e027449d801f004a0de405b895301ae306c46085f5127d039e060801312b202ac4a1809d127603b44a7802d03f607d44a58945047606ec1be895109520d5a009c0ab1286027449d816701da253c003843b0702004c0738947018203bc11d82851295039e00980ed129e02ac4a1843b013a24ec0f481ed128a252c073823b079203bc4aa803d81860fd44a94013963603b44a783810156250c21d809d1276059c03f8057000e14ec29e8b2f0a9603bc07d8947047200f44608013000a0bac0848b2081f7027449d80ab128603b44a7838102ce001c03f80570a7a152c29d85cd087600b424b8499095e11c430e88c10422254c1ab8b7312a103be076894f0702027449d8167000e01fc05589430876167a055c02b015603bc06080fb128d03be0558115005604740f881f703d625144a5894701de06ea08ec0ab03cd0456076894f013a24ec00f802500560e041bc895912a607e45ed8543036602dc06b8011118102ae076894f005605ec0fb8b1b0156251c0d58237048204541c0899a822b252404e893b02ce01fc00380e1168a146c08e8a62815700ac5b1807f013a24ec0b3800702f607dc58d805701da253c08a895306f202ac0c28d0d167a0f2449f81df87ee255208ac14301da027400f802501ba2b4408a417b82f6255a0ddc0ed129e027449d807f02ce03840038b5f0792255402b826b17a206be1fb893e82f7252c0a180ed129e027449d801f004a04540fc8b1b02f60de405b89531836077c06e80d7127e14944a388c10a82182c0928237040905ee04e80ed028604540fc8b1b086224ec0b3807f129e015c003801f004a14ec29e85cf0b1e152c292817b016e077c18382e7052a25444c7894508fe0aca08aca5d0bc6112c26c80f481db06ec4608bbf0862045411b809d1276001c01680ed128608ec4a581af01360414285894502fa068459d852504f506be0768943004a027449d81150476252c0038bbf086206bc1428237050e251c2fd89530186284c5144287837623040d78bbf0862001c01680c105e20bec2538532850b07b40f98947128a030450940ed835e2efc08a8237013a24ec02b802b088e2d8c66a81ab12b2255c4a3894503ee12d4060894b02d603b461782770af2335a0ddcbbf0862045411b809d127600ac03a893f02c60a144a5823b128606ec0d5832f0192254a142c1bb013a24ec03a893f02c606bc00f8025065e343c4a98957016e030c0fd81ed03ee25644a381c3128506ee00c8078835f027449d801903762304143894b035e0a12143c1bb1182029c5df8431022a08dc04e893b005a00ac11d8943035603245628952850b06ec460809d127600b400f8025050a02dc0fd8959158a344a142cd0f0d9906be0d780788377045411b809d1276007c012802b0376307409288f3127e256448a89430476252c0fd8cfd016d06ee0dd809f005a09ee03882fb05e106ee08a809d127609ec4a9837b12b206ec4a1827f84762eca13dc02d05e204544ab8279128e0e7429685790a4a2cec04f8bbf022a007c01280b704f6250c22381f7197e25644a58945146209dc076427b977e10c408a809d1276007c11d855b1296305c4a24279813a24ec00f80250aaa03744a58b7f0476250a0afc03b0186032c1c48c9d12a1) (q (ReplayFast.packedGroup 6 0x1cc4ac81fb129605940fa8945010216544a3895703f2250c02c81d30182039c4a984bf0bda15c42e783770bb901ce4ab823100ba001c0398431086a10cc4a1894f18662514073895301860dec25980f1128201140bf8c2d006202c41488297053e01dc4a6895105f60bb2078c95700e610cc4a78435128610c407880b1083a06b2078c95700e610c4219894f01ce254c259837b018610d44a18c33128a0784118807705f60e342d7857916fe2c4c4a340778b4601da073c0d7061501ce03980e712a60cd419c895501e203ec303894081f7039c4a98073129e0e044ab8335129a0c0414982e70b3a2cbc078894301ae017450589471692156c4a240f181e21914039894f0702255c0738953066a2534180829305ce152c06b805b046201d449f8c33128a078407d81b90a7a03042f040fb9866251447888d9128e25040e3875e81e301cc4a7838112ae039c4a98335129a0c0414982e716aa016c246823100ea24fc02e8007089e03c4022817f00621044225819709ee24ec3048cd5163a058c4a389451296030468040f1891a01cc22780e712a60cd406b805d184a32fc4ab80e712a60cd467c80d704622dfc21540e780e6253c4ab846f128e198c073895500e6253c4ab846f128e0c1c25980c3066e25340658b550b5a088407840e781f61914039894f12ae0c1c25980c30702016c11880750b5616b42d88b55034a0f2449d80e717ea14f207dc073129e255c237894701aa12341188b7f089d03c647e895080e708c4078894300e6251c06a8b7e80e703c44a1807300ea24fc07d894b02ca0a24088895306f6043a088c0d7065e01ea087c957096a07fc2468953099619243238b2281f7255c25a81ff091a08c403a893f03ee331c0d58953099606e4120824906f62524324828d164503c64ab823117ea01d449f80f1014e05940b0894b127a26442c840f192ae08c45fa8075127e03c44a380c1096a03ec2f6809d129624ec0e1837b11e6254c4aa832f027d03ee02c823100ba001c2ba857116c22fac0d08c5912a205dc4a0829f008a00c2078c23100ba03545a48d09128a07b44a580f1047601ac49d40f1800e157c076cb15127902760608075127e001c10485ed051a02744a540bb83ae0de4183843716f616b45aa8b61175d028e0518075127e058c4ab84bf018208c402e831d027e343c05d837b06ee25644a88b9b071e252c66e85ae8177075c02c80ba8147075c4ab80830146002c4a8829f01da255418e8b7b0b5a2d845bc81a081db020c4a883311739039e49f8161029d0386022807881970de417e8b6a818f031c0f580ab1875031e4a382f9018e255418f80c3005e0a4414b829f129a25441bb8c33194225144ac84b905d9031e5f38b85129a0be4669803b005225444ab80bf128e12fc06540bf96fe02ae00380dd01b2254c49f80bf1a3204ec0558948817f23c461889410072036449f80dd12a6015405c81b900d214a46198d21128a34044b78194815708dc1228241127600244a5409f800e0f2449d824d022d027659689488137075c06080070a522d84038823d0a623072048c38303ae030421889bd05de2542037c93b02d626ca02bc0c312a602fc4e2403d918202fc49f80c1128e030c4a9809f000e07bc0f581e912b2250c4a284350ab600f44a7830f18d2046402b403d918200f4035c007023100f605f893f0186254c49d803d00af0fec60e403d8182251c0f5894303da252c11d81ef12b210d40f489450ab62cec2928561030a026c048800300de00ce17d831b174e253200fc1eb0356093449d8241129204ac00f894f035a10c41498303007600cc4ac80c505ce152c297806e806710c40308957006608c400989528067030c1bc88f8803f07ac0d5824d127609044a4824b035a13dc2188061000e309c151844912b2255c30180c50462264446085fb006204ac4a9803301860c8462d852d0a5e177c2d8850108d60e244aa841b06b2007c4a6835106bd007e19483b905a900460308cbf128a14942c98231016e2dfc0fc894712b212d41bf8494801f24fc460800f0022130c4a3400f8462003c009c1ef0a85004603080131285003e49f88c1128e003c05b80131286143c00888c1001e04941028956802717d45d9400f83f207ec4a185f51295001e012801f005a027449d80ed129e001c1c0837d06f225644a8895306a20fe449f8c45072207e40f781fb1286251c4a589d10bea2302003c013127a027449d800701c2007c012803d001e02ac4ac80e7016e015c4a98c1b1722035c49f8947118204942fe405780d6015c49f406b81da253c0358943167e009400f80ab12b2285c4a380751182307c46a4057801e02ac4ac80e7163600f4035894301da253c04e893b00ae001c070801902c60b940878b57118204a45aa80fa8157003c58d803d002624f4076894f013a24ec00c801f0156251c5c88953018e24fc1728adf1181031e007801f0156251c0128c28815703b44a7806b128610ec0078b1b007a027449d8007003e00940558163127e01d45ed88c11402254a007c03d00d6250c076894f013a24ec00380f1018e256421d800f129607b40f98947128a268c2ad89530aca152c6158935022903c601e806b128603b44a7809d1276038404d80c30182254c4a3827903de07a40898959128a151c21d8bac818f00f40358943013a) (ReplayFast.packedGroup 6 0x254405b81f512b2026c21884a705f62e7204dc0111286342c322408b80b2253c04582f0812301bc4a9806100b2253c01080111286075c00688c1018201540408a1316ae10c42948075129a0a5c17a808b801a23040108011128601bc4a9852900ea253402c894f05f60ca404d407580760c54604406f80c201644a78063004200444a181d7001a2304060805500de255c11880b703ea2514040807516ae284c294843117b20bcc4a6407580de01644a78063046202dc0fd894b02d2273449e406f92ae01bc4a8895900b2253c01080111286075c00688c10182015425a8435092229844a58165138901be02c894f19a6004402c894f00c62d3401081ff12b201d40fe894b1286075c00688c10182001c04589ed00de045c27b8b3315b5022e02c8b9d129d01d602c80db129d018602c894f00c60084008894303ae003446080c100d601840378c1d1296305c4a2808b12a601d4048895905e6253401d80690a4a255c59d84350ab5022e01080111286075c060800d118201ac030806f129601644a7806306f60ddc4ac895101162e6a048c059129e018c03a895906fe254401080111286075c060800d118201ac030806f1296305c4a284310ab62e7459d852504a101d601080111286075c060800d118201ac030806f129601644a7806313d50186479895900d624ec0538059129e0084060800d17ce25340308953065a003c21e82f680c3003446080a700b2253c010801112860ddc18a89510122334a02cc00700b1017e11b8007020a345a02dc007020e165a02cc11900b2254c006893b00be016c4ac405f801a23040108011128601644a981d7018223fc1868d0480b70fe40074059804200444a181d7001a2304060830906f2307c28c405780aa173c5ab8b71174214945b0800500e204240cf40118a8a07e44ac80210022254c0fb894b001a230400389a3129e031c21881a9022e24ec0b580c880231514010801103f225640d181f1128a07dc4a582fb01820034460800700ae0164292857100e22b2c2f68949127e0fec5c78c1c80b30204060800d1182015468189c480af07e44ac81f7129600344608381129e0c9c02c8956802315140f8894503f2256401080c1001a23044ab84b5002225042b9805708e211cc2ba89510a52171c5ec894c802300842a281f912b2255c25a800d118207dc4a58061000e05fc0088cc900b325345ec852d0af217b44e2401182fe008400688c10a8a07c44a281f912b202cc030800712a211cc0088bd9129a01440188297053a253c245830f0f2d015e0ea8b128043251c0108956807f252c11d8d16807b0c2460440339a3224fa010c00d118208c4010843100b600841188435086e25644a781ef0b4100860108643004200cc0318061120d00ce00688c100c2250c031894f00be015c49d8007129626e40f1806f02d600fc22983791a3205244a9402180422564118800d118201642b38943089e07945a480b7128a00f40f6855b12962cec292803300e201ac49d8c1d02d608ec47982028067003401988c080e731bc4a6405984620034460805900b702fc4a1405980422564118800d118207945a480b7128a00f42ad8b3b0a4a01644a78381007d016600688c10a4e0034460807100da00ec035894d183a0a5c023c32905e900fe1878518804308c4568400d801a02744a3400d801a0164218803f129e01cc4ac895704620174003802112a60cd405b894d03f207d40fd83010146250a010c00d00e625644ab823100ba12fc07381f9016d003602c807312b202ec4a18445087e255c06a894701ae254c25f803f129e0c1c1bc8075127e003449d8b7b0b5e15e42f68ca71295003605d894312ae03544a380d712a612fc01f894f060e0de405c80590862016c03a893f00ba001c0b18b7b0b5a16bc2d48b550af20b9c06585ed001a0a544a6894b0b9e25440238021133902ee01f894f0176255a02cc03f129e255c02c8943018602ee06a80d7128e02ec4a940c380b201cc4ac823100ba030c0738ad1128d039e4a1823100ba02dc4ab803f129e10dc039895900ea24fc0fa81fb128a252c2ad8ad70bd9030e01f894f12ae01644a1843700e62564118805d000e02744a384bf12a60cd405b894d03ea07ec18080a3928a252c19c895505d2165a04ec0730b2a256202cc07312b201d449f81f9199a30cc6508c2d0372251400d8941159a020401f894f00b6255c05c80d501ae251c4a981d5038e0de463f403f92ae01cc4ac8595128e016406b8953097e01d449f809d0b5e15e42f6894b007e2d0417b409d807e255c03989590b2a251c02c80d712a612fc060807705f100fe4ab807312b216544a3805901ae254c25f80c1046201740038431088e250c0eb803f0aea15ec5b085b1034205dc0bc8941008a00c403bc297053e25344a8831311f900fe03b894500e625642ca894712ae111c4a181d7088610c402c80d712a612fc060823100ea24fc00385ed041202744a5828d12762d044a480c3128200fc051895481870174022818100620894151407780e625642ca894712ae111c4a181d70862016406b8953097e03042ad8b610aea2c4c04e894112760114687807880b301cc4ac8595128e255c1188075127e017405b81d303f207d40fd8943128a252c0be8059086206845b085750b1217b44a084bf0ab214e202cc075127e))))) (q (q (q (ReplayFast.packedGroup 6 0xa641ab4005800a269c4ca81c7133d00861c88374800f27940038021136e04dc4774021825a048c470401f89aa137412a401192520c54497400f86960d8c517400d85820f1a005c0d10125002624784050ad5001e03e812f028204e2002c00514e6072c5324005839a072452f40038c1a246c30788888003000c11b800f128601ac49d800100220014304894113a626c2002c003046e003c4a1806b12760034460800b127e049400080a9002202e44a380df03b607540028959128a253c4ab8ab112f610c4222895117a6317c4f8400380d624ec00688c1001624fc09280110172001c0018947000a253c4ab830f00e22c542928b511279000e0078943000201ac49d8011015e02b400688c1000e02ac004894b003e25144e981e112822564304817f088a092c001401f8012252c0078943030e2bb2004c01101ba254c007894300d624ec00680091181003e007800103ae08344a3400f80d624ec00688c1001624fc09280110172003c4a08b670a5e16c400080af1702254c05484af16d2255a007c00103ae251c0ee894503ca256400880b10302083424e81c08017000400880d9128e07644a581d5128a076c4ac81d7128602a4052800d118200144a7800b0a4a043404f81de8017004460d800d118203644a38005129e0c2400081d91296075c4a1806b127602e40388bff02563442002c00103b2252c0ea894503b625640eb8943088e2aec125824f1359000600880af0002001467f8c1a800b0004006800f0022037c00289510016253c1ce8b9c800b01ac49d800d06fe0012007c001014e01ac49d8011017202c400688c101ba03640628953127e256400781251286143c229894a801f002c4a7800d11820dec4ac8447018d002e035893b002200341bc838112a6306c002c00f12b1000e02c801f129900060028943000201ac49d80110162003446080030256252412082828007000c035893b02ce0182001c005128601fc035893b002202e400688c100aa2c840018039168a250411b808a800b00144a08179002202c4000800b0a4a2cec0cf82370505002e0028941001a230401c806b1276004405c806900da049449f8b8518350016035893b002202bc00688c1000e00cc092893f1836002c2928075129a00142b28b610a9600840408083128a33b44a84021801a2304008806b1276049449f8c1b00ea253460e80b900aa2d5c02d8be7129e0c24236803c800b0044035893b001a23040198125127e306c005852500ea253402880050b5203644a38c1d017206840cf843100be04240108957129e12fc03b8046800b00344608075129a004405780ad000e05dc0028031007a0a5c4a7400b80020034460806b1276004405c8055000e2cec00585cf02ce03b2005c081001625142ab819e806700ec4a3800100d624ec008800d118200fc02b8163127e306c01985250a5e2cec2d88067129e28044cd4067802201ac49d8163127e306c05780ad001a2304003806700de2534657815e80df014414b803102ee06842188b9480cf0044035893b02c624fc60d800d11820c5418f807280670044035893b02c624fc60d80b9001a23042fb8071129a2cfc18f803280af00ec4a3806b1276004405c800d118201542e78b57164231dc2928b61000a01c40d082fb05c610c417b894e807f01ac49d8011017200344608081014225142ab856280770004035893b002202e400688c101b224fc0b18563046e00ec0408a28807701ac49d801101b224fc0b180dd12a602e400688c100aa173c5908525007601c401f894d061200ce4aa8be7129d0006035893b002202e400688c1129605ac000894701b224fc092808908a6250a000c01101720034460805500d624ec4a5816b00ae2d5c5b08b4b0b9e14940008033129a02244a1823b08a6167c11e806f0862019c01e8b95129d0226000800d1182022401c8941011705fc00880b103550226000806b1276252c0b5800d1182015400880b900ae173c29280071642346449f8089183500ce00688c10076004405c800d1182001c03a8069183600ca02bc00100d624ec4a58057128608ec31b4057959200064a5800100ae250a044c00d1182004405c8b8500d9015e02b807f80fe018649e80071629015e11b806b127605ac00880b9001a230402a85cf16ae14945a5806f00ae0184075894680df01ac49d8011001a23040038c1b127e182c076406180d624ec0b5800d1182004405c8237015e02b40038057128e146c4a4823f048e01644a08039170a2dc202cc17f181d015e008800d118201ac49d823700130364004893e800301ac49d894b02d6004405c800d1182114c11b806b1276252c0b58011017200344608c1d024a24fc60d80d9128e01644a68be7129e0c2402b800100162f0465a4059807601d418a8b710a4a002c59d819e807f0c7c09e4021802202e40774011807e0034460806b1276058c49f801107ee3072008c059129e00444a1803f00d624ec0b5894b00c6305c4a280210a4a2cec5c1810b0d2d0086037895300b2253c00688c10042030403a8071129a0bec5d3403f80de254c0308059129e018c01080111286075c00688c10182001c04889450112253401d831500ea2dc4292800b1676067c11b8c17007d022604889450112018402c894f00c60084008894303ae003446080c100aa0a5c0458b570106) (ReplayFast.packedGroup 6 0x5424e84c519722764241855509a600f20a1c2b10a2a220c63685d90b76026c01140a5802a155462a40138a2a1fe2001c1cf0f2206bc0098003039202061a5819e8007000c44285171045004e0d48cef000606840098875110a05a429140138346005400182d503420ac4040823102e60d2c1a984bb097a12c454c8a7f00262a7a040c2b101020d2c60182df096e2f7a040c513110d000e0e78003103206e4001c081000602940d782b1028621d4439817b0bb216ec58483cf15b221a20a1c1af05620204001814307522c241e78c50814b13b420780a480070204001840f09e602960a58c1109bd000e0d48cef0102000c0a181a1034a0ac443a8881014a31b20d2c1cb0562050c0bd81a3014b174457f83a907e1020604082a5014a073c0e4816301020e940d782b1034a070c5848873079e270c0bd41a5835e058c0e18874831b338456e80a48103063456e808106a20a9c0dd81a5039d074e57c83ee837713b426f84a5149e2cd458641a5834a07220dcc51710c906961a381a510e221d44398c8302f617642d383650fa2023c39941a5868e06bc0cfc2b107522c241e78b02810306a40c68add19c2063456e81a519de06ec00182d50752067c4048889110221f404084e10802290453b826d1661067e00182d503420ac452081b9033d072e2898882837711fc67781bb1112220443e8081015221b20ddc00305aa06841588a41152e2a9c4808a6b0876201c0dcc145037506360c681b90396073e42e8517102d072e50e81cb10e2218c43a8873190605ec2ec85bb0da6018c43441cb943a06bc0e181c990ca145c40c41c385621e6402b85171042318463641af835e21f20dcc18d0352287416a81a500060684677847107520ac453b8a41153a0d240cf826b04da2a3c287848b154e0ffc20a81e116620bd454b8439039223b20cfc2b11016201c0548802831b067c0dc84ed161a063425481be837306a40cf81a5039e000c16a81cb034206e440087cd028a023c5208a4312fa0d6c45a8a4483730ea41588a8f148205140dc81c2839f13cc31141cb85aa000c0d08cef07520ac45478a410376070a0e4cbcf0931070e4048889110209a42708cf08377144c39c41b98a26202a0d8c4e7080213420d7c517103d06a642f851310b9069643a81a38a2621da0d0c87f0a2621f20cfc1f30a1e063a0cbc5150e45065600a8b98832312a42884187882a0d420c2c1850daa09743f8418584be098c358417f980a046203ec07d119904ee47b813b140d04ae0958127120905f60db85d481570abc20080aa80c70f54572405d8a0e0f9c64340158c7a1454326806307d22c240be817f04b60054339863d0a2e017433e406382fe096c320405d80c6017464b417f8c7a1454585864c82fb145431e417b8802115c20f41798f361ed422d87b881b3036449b851d155505de26d84d709ba114462e85e281b3189406c893082af03e41da415582ae18e20a8c15102aa054c4ef4151800205444c64173916e22e42f288be82af18b40ab815112d505ae2b781ce82d305a464a86170f6505a63de86130f35059e180866482cb2a9455682fd155d058e0b188250a26209a0b1c5150a2e222209cc13901c1058652689a702a628f20afc34b13fd056610086fa82671b24419884d108220ac39780f9069604ca0a7c3e5078d052655a83c4828f32ac6508c548283053407a413f875620c209ec7f710a209dc40a407792c601dc4b28361144504e60228acd016230b409c8c35171904e65c5833719b104de3de876304021e2a097cbfd0736326a094c24118a9048e17188c8823b0f4c370411588b22f72089caa714ee11cc54e4111811e25a2087c397099a0dc40678094821b135c26d844c812b0dc404a836c82170eac044c1450111041e14084aa820b01cc22a40fb89b20eb46738356818309dc06040f18f06119c3bc40c1828a0ea45828270803f007c0fb80c081df09dc13840ed93c62f8450340eb98222bcc58a4041808204d4073c33906e90376224825681b70eac290405588be015206cc3070ccd031e06389668197103c57b40c980522f52063c8db18c9026e04d83d0818b1a343ec40c388ce292a060c4d5119d00460088929061a0c1417f8926802300440608319062224b2060ca93063e248a008c011152902fe0fb81b08153100422c83d3015102ee0378966817326241568324815302a457240b3868a2e541a140af834e0642055c9fb0153175c2dc40a785620e9c07c83b68023004455440a5894a2f5a051c4f51959028620784130381027e1cd83ea813b0b0c213409b81360f5c356409b81360f6c1f0886081371b3c1e986d0812f2b4c266407580ea25744af409183ee06ca045c14502de09dc0ac854f04e102261a58abd08e9020e0a282708103319c43282ad111501fe161842e80fb249c1ae892480ef258c50d4075811a257450481cd141901ce15182f080e3006c015810080df07dc141406d816205d2035c02b005e308c16882da80d3033404b406786ae0dba030c4770b0609ba02fc2a305e9016e1d58a2f0b822c4202cc509044a137a02bc05708ae117c3c940578f2a11943d8405588b61eca001c0030c4e015423384611165015631388bb0836189c64c4047805e06fc0e281f5071500fe0158019033900f624e8510807713640cd82d3085900e616783c48067)) (q (ReplayFast.packedGroup 6 0xe4c03f82c3013a2d4c5ac840b00cd068e0c285150f0611643c241a1989e05720c2c0150a2a13f427984a112ce06140d082e10c96314c22740f181e214543bc4185960e128c5be8397030a082a052c08f014903c623088eb01e213e404c816281e302642348c8e81c7038c4908923062624b206fc68d04c21d92052c0f90001026611880c6802b03c406f801501320b1c11881990336067c5344099858e10ba00ac09901be13d4078823114b608640cc819b0286067c26f84250029026607880df03a607c4052842f059a2d7416981e903ce08c407e8099039e05341d084cd178607f20b6c2bd084d037e0d181f309fa03c427a8a3503da084c0f58231020e06a40d1820d016e280c0cd809901be05b41084213986a03c2108c5150e02144c3fd88330d9229bc42041ed834607b2104c4f5188104ce28985150265081e2038c63052e2fda0f6c5150f1211a43bc41a38346029428780f1046213d4063819903da086411682528347029428781a2840b1c043b781450f01068e11880f1085e068c21480c7081a07b4154821903ee13d412c8103187a076c6758d0901660f3c10285150ef9081628a8c8d076613ec2d985bd079a1dfa052c231098a029426342038a2a1c020d1c0f1046210bc21481f7034602dc1d084cd019e2dd41b88ae3023207dc11884f5016e0e8407884c5018e10340f684db18e907f628a877903de1c020fdc4f503be14440fc825883e714540f941f78502128c62a406380461a6403187a683e707cc3c441f5881610340a141f388ba1e120f8c1f109f2187a0f8c46908c21eda0e9c40709ee08c461282d3057e301c0e941ef91920c3c18388c311c907b60d68ca117e107ae195813918c507a6118842f08520b4c0e841e781c204d421741a3846212740d140f183ce03c422c88ea83cf14543c1417b805e00740ce40c3818605ec061879283cb067c26f41d3833e074a0edc39f016d056e01f83b08193007406440f182b612840ad8aeb01e106860d084e30efd06863bf877b0f02036c3c340f18a2a03c20cbc3d707c61a5a0a1c0ff028506165be80cf1885056e0778463191d050e07e803081df144c28a88448027085c0db80ee8007000c0f38012824f05141d581e881df0d2c1d5814514920fca009c0130daa004c28a86b8811b056c1f9401391ba03bc0cb880b03ca209c0b7886f0faa076c43b83ab0026221c0f4885f072e310c04685c2802721bc43b83ab1016209c0ed81a1030e050c27a888300261fc2077c8dd032e076c07781eb04c2061413184f510361fe40c383db09c6208c40e8145075607a42e288170b7e0e5c621808d079a049c2e141eb83b6065c46e85151036138c1ed87f90cc220740a283ab0b8a18042818459018e20820f4cabd13ed061e24e81a1030d06160c287e680eb01d409688c683cf0f9c58441e5828a21da0f0c76704c21a4a0efc4ad0a21077611281d482c308040b0407d80fa234c1ad836111a1076e0b184ed0a0e000a0a4c17f04b1041626c84dd0209005600a8148812f005404b406b802a01aa0ecc0150795075600a8c0e83a7005410f41d1802a15f20e7c0151751072e00a8ca28393005462241c3802a0b420e0c0150571032600a80c8837700545f441b9802a2fca0dac0150a8506be00a8ac2816f005405b41a9802a2ae2018c0150061067e00a8ab482bb005455b41158b66085c2f740ef8f8614543ea40a9899e324a001c0030f19004e200821709d2134407740038ee2000c00980a90f261e44278801507522704538811510421f9c57d8722822b04543f780c10e6d04561d484010ece085c27485e90b0203bc0a28702807b135c26d821b007a2bb465b40138026067a066c1c113c207cc2884013802602a400181a1012a0f3c0ae8114812b0e5c1fe8c43019a238c04a801d06ad05761cb8197028a06a4621808d0d7218bc07c815c835305141d483970a2a1f5444381b718860fc404685c90b8615b414781d083430e5c24e84c4832f065c39c416b879e0ff2009c013101502ee0a2862f0b6e09c2054c7990a2e1de2040c0bb0841018602688e2800702a4001808110aa214c42b83a90352216c20184f100c102ee0b585da80c3205c3ff84ed0fd6018442c84a1017631aa030c277042e018427481a108e6161a030c21700c206dc3e541a989da069624e8187807a061c0f9818f054a26d2040c0810f19068610b81d2810302a400181a10cba1e440408796834300543378a71100a21c41d48879034221ec1a5840507de17242f38479036e1f4a0d0c87910e2061c0da8c330342139c43541a1893a13b401e8275100a0ea40d281a9034209bc1ff85850906172c63841a9842a084c13283cf04ae040c43585a5028a1cd20c3c487030e32da0d2c275100a1fb4141821703e606841ff8cb6815302a440b851510bd050e4b384a109e6103c0a1849a834732e405284c4834317a45e28581068e09bc0da848682f711643ca40a98152045643b8515103902a600188dd0152067c08a817b0cc2031a0bdc5150cea031a08ac3a9056205ec413882310420f7408a417b82f606820afc40306960ea4158815f15b217e42dc826d147106862918515110d02a6054819f90ce145440c40a98006127405484f3081e126c4b3814395ba0a9467240a991ba0ac40a18827104202a440d4143828605ee28a817882e7) (q (ReplayFast.packedGroup 6 0x22f44558815114622ec3fb8083074e06c2041c74f102a04f43fb8083116103e6428874f0f9e1be40b7826e814f17642dd85170d9603e405341e587ca09dc006404395122a1402181e484ef0b041f281c300410456427874d102622bc4508b0f0ded02ee05d82170a2e1b2c3f4884b0ffa20d464680f9014e13a4200811481f31cc436580f9106909d657384de810f19ec319865f0ca619dc043867884ab0a4428b828e842f229c37a827707aa2272052c0a50d9506ce5de8cfb0c66197c4c18656800325d44e4800082db1fd444d8899113e2274407816d190206c610b81b082db1fd445087db1566203a053c83f145a20d2048c1b3012205b2046c0a502de09d4053889b0fb622344078c8106960514047808c82e705cc0d2825509a632da0afc2750e3e1d2c39d87490e8a1c843a384e907aa057a13ac0f900020a240478274848f091c1e342918f921cc43f4882d107e1ff44218013109d02963e48731105a029441a428f917e22543fb88ab0fca1d3c4588013102905ae0d4816a851b2b04594851083bf0a0c0ef4011802209720c8c1bf15da0642145caed121a1442138c74f102a1be41388850817704f43e780ba85131f243e086af0f7e1c7404587de84e31fdc04588b0803b00742698270850f0d4424442858fca145c3e4411f91be275447d811f13f905c6595817084e314341a8848284bf0d0412f418d834a0d4413840ef85762bbc1b9800b06d902a62898515187e02a4077411d823a06320abc15701dd0636036818d01dd09fe25284f300de144212accb911ea00bc1a841a38a26145436483db107906362898c3f0a2a02a40c681a282af144c03684711916145439786c902ae11640d18c4b09e609520abcc7b0c0216d40ab427d8e361a0422c80ec84f70e6c1f2826c84ab103c671848480fb147c19b802080ef095403e811f00ed03c607887ce84770efc02741618476058213cc3eb05e208520b0c6890df21b2c0b086ae817720543a787f70df2228c05d88b084ef1bd444e88ad10221d24587884684930e8c13640ed81da092447441d583aa08d2027c0e3009d09b60ba83fc82cf0b5410a4047882a011c136416582ca0c5c13b8aa3060a2a5a0b2c16502ce2a841838a9484ef0c4417f8aaa84e3134c138423b847611a423386f284eb20343f9888f011620b2139c5170d9509c66528482824f1bdc34486e90dda1adc37a86db024e1aba085c7411136203c446810b1131029e3f1874d117222a445080a7112509be45186f90e9e22c4537881484db0d3c24441258256247c5288125143109ae5368a7b144e291c2b48a90847308e4095891e84c30364130834c83c3187c0f08a8c84d3296c0d742638e1a11843894261877e327a12ec25d0e71097e10a800284bb217c43386d5014a1f520f8c1f10f75094e52b830914a903b6076813113750856499832314a608520a9c8c9118a0c0c4ba800104a6054c4e3425586be26044f3425393b60c0c4ee42519216245c0e38912849f0db460080d8849700b416d424997c223da0f9c1f30d4507f6206842c839b26bc5408a67144e07340fe424787f60362122c003047f0fd406c423d874603620f0c1e10f3508ee37c84650de908461fa82f701b1065e0cb82108473262c181831b02562a22110c1f50d4507f63a881fd0d15013e02782da827719c4334865b0ca218c4043866c825704ac09d421f8dbe1bc437584230db1040617b893281c700b400e810081030bc400840378d6a1b5c04086a8806b00dc01a800081b3038c06c42158646275a109c6af07b21f72108c6a307b21ea20d0c4d909aa0682084c6a30f521db41028109144108163d482e30f7107ce3b681090f5107c63cf834b0f5d07b60f68a8281730e1405c41ed923a0c0c54340d18cd618841eb86188127321416689971832012c04980d106ae2ba20ecc4e109c620e20e1cb1f01260e641fe416d83f2144209fcc8d027d04b60b681af038501b6036812d0409061616081ec825b07cc1ed81f100db145403683df03e501b628a806d09fe07ca036c12d03e6076435c86a5079e13e434185130d9225dc036809503760d4c36086bb0696023c0c2412d8a2a04b40f983e307b60f3c40d82c707821364213412d8a2a07cc1f183db19ea000c4bb806d02ea06ec069812c830b099c4d4412d879e1c9c3e28185012a20dc1a988290696023c4b2812d11a1081628a86c683e714543c3851503e61d920fec1090eb5055e0ab883c83eb145467940a9906602a441541f38a2a019c27281f30a0618042bf87530ede085c0db820504e507ce27c80c51349010e0218303123d07c628a883a83db0e445348abf06d905e65fc897303ea3212061c0c302f101ae013806a838705b40e141eb872e0dd2063c63f018d05b6205816c817b075c05e406b803601aa0f2ca8515120bf454541d987c60762082c4d50209072e27981ca823b144c08e41d987ae1afa0e5c1d903c900e626e8c790436050c01c81ca81cb291c4fa8a5901ca24e209fc13f105d07a616482b70286067c32740678a26019a0e9c02f05420572033c067191d068e42284591091061608b8b97075e0f0a08ec76b0f1103c608e889707c21b9a067c5150db9019e00a80f103462e241cd81850236019c59c820b019e33a4141814d0a2a1c0410287530ef6256c3b241cf930a25b44658a2a80cf) (ReplayFast.packedGroup 6 0x11a027c6dd0a2e03c2004c007043213d426f840d1816051c004403581260faa004c007043213d426f840b181600d421283c507d6002404f82f9143d00260038219006a13d426f81930812302c6488008806b001c0a683cf043213d426f840b0812302c1ff800b17f610bc12d82a90066018c0b6803507d62bac5c482cb091a32c40e880f50206013c00a8115114a042c1d985b90bce07c423a404f809e14540ec813f0a0618042ff85b50b7a0ecc1e6882e806b001c10c842f09ea137c204814d00c62c9c16983e5046200d2046c0050d1500d600384f50432302c4d6842f09be102c204816d179207dc0198bfb029a106c005823703a202dc07a83a1048613345e18035002a023a01ac035009d01fe393872d0e521c8c395872503b20b8c06d40358406073c4c388c502aa078c01a80b480c710bc154800717f6096c1e7800b041a011c0338c7b0c0216d404683eb00fe2f2403180050eb10236033820d085e024c5e48005011714543a9402b82660072005c00b000e13d4146400b9202001c27a821901161364005818115da0522005c08d0122001c27a81871202001c10c808b09b213d40c8802f00560ec41e380cb037a006c11b800b001a0a940c784f502fe31d2005ccdf041a01e40018b5d032e0d345408a6d14ce002c0eb8c7d017a26ba048c00714ea022a046c0070116023448084f50322006c015802f07620ee404880cb029a0f9417b811900f2000c06180ed01b2002c0a9867e81232b3c1f282f1048e000a046c00709ea29d40c08190811713d44da89f309523152044c00305ea0852041c1db0165008e3d080230f5501b610681f10ec61c4c3cf81370cb1013e3bb876303e21eec0db8a78809322e44088749115a22440a2834b1485004e009873d07561cfa003c14d000e099c4d0811b0eee1c4c3d781f3028a27e2023c20d0ec61eec3bb8713026e1ebc0db81451475001e00381b100d900f620280888073100c20287b080270ea41d38742800f00f40368013000e011c4e0822b007202743c54047807a011c036878b0106001c023803d00da1e2c66f821b038a004c02480f7172e0474045404989ae13741e183f70121011e00382291205004e009803d800e00f4021cc91021100b6669833e800f001c1198121000e010c071802d008e01240b6849d15d501260908043000e01c401680e3031a004a023c0e3009e011a016c0bb005a055c06f813c808f30dc1354043800e01240218b7d160e043c5f1849d16e9010e090800701fe01240f280c301e603dc106804300da26843c5828904e2080453e4043800e03fc02481e5186e0484001804705ea010c0e1800b04760362021c00701fe01240f2804705ea0484061800301e630dc5cb8197039a08ec1ba804307f603140958690809301240b980128093001c5cb812119be012407980fd01fe0834046814f024a0f940e681a3022104960468cdf172e000c61b814119a609845638124829f134c20b828b032a001431a4141986e000c66f8b970912120c25482f7037e09845d28125964a010c092813d818a1a42084c1090f7904860038121046605e446b8141012a01fc1f541218242004e03680128243001c11988d6823b07cc3b18777036e2842088c1f30f3e1d8c088871281e708bc003408f811e1c4a009c0130ec5002600487bc81831c440ac8700811f1eec3b187770f3e1e6c10281b7011e2662009c7af0f761c4c3d4876d0eee004c3cf409d8f5e1e94389876d01821dda041c517010500263dd87b90ec61ddc09b8008811b01b412a4007800e005c0568bbd02ea2b3413381210c2900b628980f0800f099c11a8007005e00b40bd840b162a265c046806d02822684079809d07d60252079cb01084e07041f5809b04ba2a344d58262811b001c133823502f6011c5d58c5717690076052851701f1001e1338235003a001c0a080f302da01b409e8127160202340af874c81e701b44d08267046a066c0d7814f19ee0e6c5808b8902362ce408e8b6d15fa03cc09089710d11053e1f5809b01c20bd404a8b0105ae07b412e414180da03e4084c5170f15001e00e806d04ce08d40a78141007e045c084818512ee0f940938b8b000d042601f811700da000c06182f50211050613381410469053e03689a104ce08d4106814119be04dc53e41418332066c0d7819f023b046c0a0401d84ce08d40a7801d0812105c0ce804500a2012c08e81eb0319047605d826b187200841e7811c803b053c133823503aa07840ce803f008a014402583b109be0074010826b84f2000a0f0c267046a053c0ea826b03360782135c18d072e32dc24f8ae083c32eac13381e1176908e619e8cc304d907866698ac703c20b0c1a841e187d6026c03c834d03c10756015818107622e7c24240df81be055a0a7c267046a053c26c84d30812105c1e2803f03a9053e133823504d609bc0ce803f008a01440258117162a0f140a783c709aa017c00180c307ee08e40a9896084df099c11a819b035e067c26f811b029a2972135c267046a236400d802b0302066408b8b15050e32dc2428cdf03ca12a40018079032e143426f828308e209ac1dc824f87ea093a0d9c1c906dd022e40987690dee1d3404588ae836309fc06541238d0a1bbc09186e482df07241b8416d86ae043a048c21b012200e209ec16d1069024604881b28107)))) (q (q (ReplayFast.packedGroup 6 0x16c3ee402d801200d4016803d008305ec0ad403f89b20a94244402d800e13d400484d902fe002c10c83af054a12240fd803d163200b201ec015001601a401a8cdf041a010201ac0090057001c27a84d902fe007c2144017854a287200ac03d002a0024015817b007e00d41d8817b000e041c26c84f504320ee41f280e100e6000c5fb80d9171a005c0e44035802a00ac01f817b00120ec400a8b01000e00ac01f8b1509ea002426c817f007a08641dc83e501c201cc001864b02d2011a015c03d001601240158a03006900ae005803d0092031c0048015079e2c0401583ad07720ebc1f2826905e20384056823d027501262528cba807b012c00a803d007e05ec02480088097001c00a803d007e2c540bd84f5001213640bf821916020ec41dc83e50186017c0708003048e054c076867e809300cc1d84047848e054c0768686807b001c27a800909b205fc00a801f833208b400f40398d761b1c34186c50d8200f4359401f89b20864654801f035900b61168cac802b002c00484d9000e005453a8bfb04b613d40bf802d07d60f3c26c8ce715ea02a403e8391020e053462181bb016a03b40fa827301f100b626c8ce714ea0f3c1d683b907ca052c07d800305e2192c106816907ea03641b680650a3e00143e380490fc61f943eb84030171008e28f80e6802b00240038a75079e136400584f50432005401983eb005a2cac0118cb702d9008e1548007001213645fd825b0016337c025814b008e008c01c8a248097083466f800b09120da4020c005014d00ce1dc83e5000601041274015800e13d400484d902fe29d40058219002a07dc4d6814b00660fac04f8b890416035419f8045972605c2019ca7509b232dc1dc83e50006030c01983390cc61332019c24701b203b41d088b50246049c105800502a609f200ac007001229d45fd825b079e0244003800914ea083466f84f509b205fc005821907720f94001805f002a147c00280218f8e0a1200ac20d19be091c06c80ed116a0232004c00709ea086426f8009006600842078bef181a00540838357033a005c0258051036500560038219004213d426f840f002a00cc1e1800b020e02540a6820d014e011c033806d000a026c04281bb02d5008600a80330012001c27a8081030605ec0ce8045009601440108088810300cc00a8009078601de003800b00ee07dc04a809d197101de66f820d00da026c3558391000a147c059406d94ce29ec54081c7014d018e04080028067001c00480150066018c10c8c0d07860b7401f811917de0674022821909ea08b406e825e80c7005400383c317f6096c10c84f509be00cc20780090016041c0348c47013a00dc2508b4305aa026c0474037809e02a2019c0150012001c27a83c30066060c0bd819d05ba011461c8088806700541e180070012086427a84df00162fec12d8069006607dc0d2809d15e204642638b4f18e900ce66f820d012200143554015800e086427a803307d601b401b80150312018c030851102720fd412682411956037419f403780da001c01983eb043213d426f802d081e30341c8835706d900b61c8836d00fa00b200ac06d00660024003821909ea137c0058097030602ec2078c0d06aa041c0c983eb079e13d4580803f033a32b408c8017008a096c0d480a909420fdc26581ff006e005409380a500ee1e7439d888f161e203201bc0ed024e087c28a8113006e1b0c15886bc8177001c27a8097030600cc10c84df079e002400384f5043205ec01f8419195a063412d8090812f00cc003821909ea137c1e7800900162fec12d8097081e02a4250809f098902a60a680a9016b005402340a9829a02a40234097800e2fec12d8033043213d426f83cf0012024404f81a515e2082428784c480db002400384f5043201b40c4806300c201445c6406d80660fac1948009079e001c10c84f509be0ffc04b840f17de113c250806d058a06745fd825b016a005408440b58552008a053c7530a2a1d8a036c00709ea086459583cf05ba0b641aa8bfb009a096c03680670151025e01983eb0012001c27a8097058a2e8c01983eb012e0ccc1548007079e002410c84f509be2fec12d80a7098a043c24e8a9a814f0ffc66f80238046085c3de80a7083d008e63d86010ba616d420f8022812f00cc00384f504322cac1e7800909be0b7416c8bfb0036096c20c818d0123337c054810880c3001c0948bfa8067002400384f504320f941e2806117f600cc120818918aa018e2f98ca080c3060c028819c80670aa409a80090006001c10c84f509be002c019840f17ce113c24684a1041a05a4031800504a201841b589ef04a604c4347869b02fa1a7a019c00709ea086459581350012000c26f800b01862d740488af1083203ac08c8027174a09640b68033050205bc023806101da07d2048c00709ea02440c3820c812332e4031800504a201841b589ef04a604c411040638ec2145c3a940098012001c10c84f509be302c1e18409000e13d40a682190816018c212819b012230e402f809b042a058c0fb8095160204ec12e80b700ce0e8404b80e481230384566839d135a0cea031c0070812002c03181f7012a01a404e8b890136024204eccb1178606d41fe4091899a264c31a81b880d301a445a83fc811f264c31a87570eb21d540dc82aa80c70534204800b1922) (ReplayFast.packedGroup 5 0x139c51f400b88ca02aa004cb270045001e0048233000e010c0fb8009001a01c400580990359003600380430012086407e80ff001a05e411780a31202001c10c84f501de270401881a7031606240198010801b0024003804303ee13d410c81a5001a1284064800f034e0acc0a18085015a082c13d8087099203441fa899301150036004800709ea010c0fb800f035a009c017818907760ef40fe81f709ea086400689ad037204bc031400f801203f4003821909ea08bc656400d962e25dc61b400b800e002427a821901d208bc12b4009801e005400484d900160034008ccb70129003600780150012136400580070022339c0838abf002e002400a800f000e002c26c801119ce041c55f801d09ea05fc0a6820d04320eb41e3800d059e04d40018073069a2fdc1b583f903922e34010801e803b024c00bc017004a00a41d84017839205bc0dd83fc80230024008802b0082005403b800e8023001c27a8015001e08644d6800909b205fc0a6820d00160f1c006802b059e030c0018079069a0dac56383f9091203b40fd8161050205bc068801e801f003c00e8011005a00240208016805b001c0078011094207dc00e8015078e005c639809d1685005e00384a103ee00540048061013a2d0c0824011802200740048041001600240078017000e004400e8bfb04b600da008c009003a005426c800709ea08641e38011045a01445c68ca8802300541e38069000e002426c820d003a002c0078219015e0044010823103d100860018169000a1a9c109401f841e239c308401d801e031c00f8a35009e2c0400e800b0012003c00b8132803f003c063801500120eb41d78909003e06bc0568248803f00540348009007624241d78007001e031c005801709b2086400880af039603440434011841a264c010400f802a002426c800709ea086401689ad001e0044022801f073608e200fc09b0006007c4e88100803f0b540b280028023004400780cf003d0046003821909ea002426c8015005a003c214819b160226b40fb800b007e021c05b83a1002233ac5b680828023001c27a8219178e01e4008401f800e002426c802d03ee00542148b01001600fc0a6801f19622db45e185150106083c03f401f805a2e24004829b001f003c00a83c7000e13d410c802d03ee002426c817f013a131c2878259035a2e245d2400f800e13d400484d902fe007c004803b09b200b46598079002a0f1c154800700d213d40fb800b02fe00fc1d2809d006a00e400782130fa9003e46380750daa1b6c37486ed0dee0c7c007403980d203440dc84c9091a1a9c03a8515007100d64c9808b0faa1f8c3f087d70fbe)) (q (ReplayFast.packedGroup 4 0x912002c01f000a002c03d80d701aa1332005c00d04ce0014008800b0a0a088c17b8021072e043c06c806b0cba2afc13a402185aa0842005c00d000a004417b800b072e0d32005c2f702cd0016008800d0042001409a8267004a009c01481170c7603b400540298032092a005c6950d2e1a7434d800b0d41009e02e8266804b099c11d8b08801b004400140058022099c00e8505000a03841128024800b007400f83cf0022009c01486630672147c03d805300f202c4069801b00322c540018001037e00340108004801b1c6438b871b001a1c52014c011003a0bdc122402784ce14141138c37004b017c122402180aa015c3db401f84ce0f9c00ecb0904cd0046133801d00222c2200ec0bf199a2c32008c1e707ea0044116842e8023099c276811b05ee0f9c11783f7003e308c5718b1503ba235c0668353003a133459c8b650506008401188c500220c2446440238e1e1bfc38486fb0e0a283c37e401d84ce0f9c117801d00431d9c349878f0f1a13ac381401d8236007400fc12d029a08741168a7501e9007613384ed07ce0fdc08d82f718462b8c58a81dd11ae083400b811f01da077c0588be503de030200bc6910a2e1a8200ac7830d361c2c3b98b0f0f55000600088c905fa00460a88a3702a225e44e5400f961e1dd2006c2af05c6) (q (ReplayFast.packedGroup 3 0x13bc6108001044a099c00284ef00e600740058001803e08bc133801d000a13bc009800d0236147c03d805300f204d419c80b101a605dc00d8019050606ac58a8011089e002420780a11892000c0008022801b08bc010821d003a001413381170026000c1e783f7004a06c40068015002e03b4232800e802b00543d0400f8f5a1e2400787a2804b259c250806f021900861338005003a004c277802100d60b545d8804d174e057426f840f07ea310a010c267000a0074009800309de01cc11f401389de10bc103806b035607e45f3861a8023137c0e98bf6801b004c38887070e1632243874005846208b4002400b81c2) (ReplayFast.packedGroup 1 0x1c5848b0b07d20994133822f000a0004004840700ba000a004c22509de016403981a0800700041128267000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20058 : (runProg 6 (evenMask 217) (s20058,get4 s20058 0) p20058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h84 h90 h94 h111 h112 h116 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u127 (R u112 (R u111 Z2430 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2433 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2435 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2437 111) 112) 127)
  have u48 := (R u112 Z2454 112)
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
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s20058 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5522 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1197,Z7194,Z1197,Z1197⟩,(R u57 Z2509 57),Z3859⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z5699,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u127 Z1597 127),(R Z7728 u116 116),(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2764,(R (R (R Z4734 u76 76) u78 78) u86 86)⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z6788,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,Z1821,Z3091,(R (R (R (R Z4908 u20 20) u78 78) u84 84) u96 96)⟩,⟨⟨(R u65 Z843 65),Z6933,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1996 7),Z3593,(R (R (R (R Z5119 u20 20) u84 84) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5593 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 Z1277 121),(R Z7276 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2582 u54 54) u58 58),(R (R Z4016 u76 76) u107 107)⟩,⟨⟨(R u7 Z308 7),Z5784,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u65 Z1700 65),Z7808,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u127 Z2856 127),(R (R (R Z4765 u20 20) u76 76) u84 84)⟩,⟨⟨Z549,Z6849,Z549,Z549⟩,Z1837,Z3333,(R (R Z4977 u78 78) u93 93)⟩,⟨⟨(R Z940 u20 20),Z6983,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u112 Z2076 112),Z3658,(R (R Z5151 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5629 u96 96) u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1372,(R Z7375 u116 116),Z1372,Z1372⟩,Z2655,(R (R Z4142 u20 20) u84 84)⟩,⟨⟨(R u7 Z340 7),Z6713,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1749,(R u64 Z2898 64),(R (R (R Z4830 u76 76) u96 96) u109 109)⟩,⟨⟨Z566,Z6887,Z566,Z566⟩,(R Z1868 u116 116),Z3422,(R Z5019 u78 78)⟩,⟨⟨(R Z1072 u86 86),Z7056,(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R (R Z2183 u110 110) u122 122),Z3719,(R (R Z5233 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5663 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1404,Z7513,Z1404,Z1404⟩,Z2674,(R Z4424 u96 96)⟩,⟨⟨Z387,Z6738,Z387,Z387⟩,Z1765,(R u57 Z3020 57),(R Z4865 u76 76)⟩,⟨⟨(R u7 Z707 7),Z6906,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1937,Z3503,(R (R (R Z5070 u20 20) u84 84) u86 86)⟩,⟨⟨(R u7 Z1145 7),Z7078,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2258,Z3800,(R Z5305 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5529 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1207 u20 20),Z7203,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u121 Z2538 121),Z3875⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5705,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1614,(R Z7752 u116 116),Z1614,Z1614⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4749 u76 76) u78 78)⟩,⟨⟨Z503,Z6795,Z503,Z503⟩,Z1825,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R (R Z4913 u20 20) u78 78) u84 84) u109 109)⟩,⟨⟨(R u65 Z851 65),Z6938,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2053,Z3608,(R (R (R Z5124 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5599 u96 96) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z7293,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z4038 u76 76)⟩,⟨⟨(R u7 Z316 7),(R Z5812 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1712,Z7823,Z1712,Z1712⟩,(R u127 Z2866 127),(R (R Z4773 u76 76) u86 86)⟩,⟨⟨Z553,Z6859,Z553,Z553⟩,Z1846,Z3353,(R (R (R Z4983 u78 78) u96 96) u109 109)⟩,⟨⟨Z961,Z6995,Z961,Z961⟩,(R u57 Z2089 57),Z3689,(R (R (R Z5163 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5644 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1377,Z7416,Z1377,Z1377⟩,Z2659,(R (R Z4179 u20 20) u84 84)⟩,⟨⟨(R u7 Z344 7),Z6719,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1753,(R (R Z2928 u118 118) u128 128),(R (R Z4835 u76 76) u96 96)⟩,⟨⟨Z625,Z6891,Z625,Z625⟩,Z1873,Z3430,(R Z5045 u78 78)⟩,⟨⟨Z1079,Z7061,Z1079,Z1079⟩,Z2198,Z3738,(R (R Z5245 u86 86) u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5672 u107 107) u109 109),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1459,Z7572,Z1459,Z1459⟩,Z2683,Z4472⟩,⟨⟨(R u65 Z415 65),(R Z6746 u116 116),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1789,(R u57 Z3033 57),(R (R Z4874 u76 76) u107 107)⟩,⟨⟨(R u7 Z719 7),(R Z6915 u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1957,Z3519,(R (R Z5098 u20 20) u84 84)⟩,⟨⟨(R u71 Z1158 71),Z7147,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u112 Z2285 112),Z3818,(R Z5441 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5575 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z7236 u116 116),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,(R u121 Z2547 121),(R (R Z3976 u76 76) u78 78)⟩,⟨⟨Z269,Z5741,Z269,Z269⟩,⟨Z1659,(R Z7792 u116 116),Z1659,Z1659⟩,(R Z2847 u63 63),(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96)⟩,⟨⟨Z517,Z6818,Z517,Z517⟩,Z1829,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R (R Z4918 u20 20) u78 78) u84 84)⟩,⟨⟨Z859,Z6950,Z859,Z859⟩,(R u112 Z2067 112),Z3613,(R (R (R Z5130 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5609 u96 96) u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z1328 90),Z7298,(R u90 Z1328 90),(R u90 Z1328 90)⟩,Z2613,(R Z4076 u78 78)⟩,⟨⟨(R u71 Z321 71),(R Z5835 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1729,(R u64 Z2883 64),(R Z4801 u76 76)⟩,⟨⟨Z557,(R Z6867 u116 116),Z557,Z557⟩,Z1853,Z3373,(R (R Z4989 u78 78) u96 96)⟩,⟨⟨(R Z968 u84 84),Z7037,(R Z968 u84 84),(R Z968 u84 84)⟩,(R (R Z2131 u107 107) u109 109),Z3696,(R (R Z5178 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5650 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1387,(R Z7451 u116 116),Z1387,Z1387⟩,(R Z2663 u116 116),(R Z4208 u86 86)⟩,⟨⟨(R u71 Z364 71),Z6725,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1757,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4840 u76 76) u107 107)⟩,⟨⟨Z653,Z6895,Z653,Z653⟩,(R (R Z1919 u103 103) u109 109),Z3454,(R (R (R Z5058 u20 20) u84 84) u86 86)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z7069,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2244,Z3775,(R (R Z5250 u86 86) u109 109)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5681 u109 109),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7639,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2719,Z4500⟩,⟨⟨(R u65 Z430 65),Z6757,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1813 u103 103) u107 107),(R u121 Z3048 121),(R Z4890 u76 76)⟩,⟨⟨(R Z780 u48 48),Z6922,(R Z780 u48 48),(R Z780 u48 48)⟩,(R (R Z1974 u110 110) u118 118),Z3545,(R (R (R Z5103 u20 20) u84 84) u93 93)⟩,⟨⟨(R u71 Z1167 71),Z7158,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),Z3825,Z5452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5588 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z7255 u116 116),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2556,(R Z4004 u76 76)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z5759 u107 107),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u65 Z1692 65),Z7803,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2851 u63 63),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109)⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z6841,(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,Z1833,Z3318,(R (R Z4931 u78 78) u86 86)⟩,⟨⟨(R u90 Z899 90),Z6975,(R u90 Z899 90),(R u90 Z899 90)⟩,(R u112 Z2071 112),Z3645,(R (R Z5135 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5620 u96 96) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1352,Z7303,Z1352,Z1352⟩,Z2630,(R (R Z4132 u20 20) u84 84)⟩,⟨⟨Z334,Z5858,Z334,Z334⟩,Z1741,Z2888,(R (R Z4826 u76 76) u96 96)⟩,⟨⟨Z562,(R Z6879 u116 116),Z562,Z562⟩,Z1862,Z3386,(R Z5000 u78 78)⟩,⟨⟨Z1046,Z7049,Z1046,Z1046⟩,Z2164,Z3712,(R (R Z5185 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5658,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1393,(R Z7484 u116 116),Z1393,Z1393⟩,Z2668,(R (R Z4372 u93 93) u96 96)⟩,⟨⟨(R u71 Z368 71),Z6731,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1761,(R u121 Z2961 121),(R Z4855 u76 76)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6900,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1924,Z3489,(R (R (R Z5063 u20 20) u84 84) u86 86)⟩,⟨⟨(R u7 Z1137 7),Z7073,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2251,Z3782,(R (R Z5268 u86 86) u107 107)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5693,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1574,(R Z7676 u116 116),Z1574,Z1574⟩,(R (R Z2744 u54 54) u61 61),(R Z4644 u109 109)⟩,⟨⟨Z453,Z6764,Z453,Z453⟩,(R (R Z1817 u103 103) u107 107),Z3071,(R Z4901 u76 76)⟩,⟨⟨(R u1 Z814 1),Z6927,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1984 7),Z3550,(R (R (R Z5115 u20 20) u84 84) u96 96)⟩,⟨⟨(R u71 Z1174 71),Z7178,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u112 (R u111 Z2489 111) 112),Z3840,(R (R Z5509 u93 93) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5523 u93 93) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1198,Z7195,Z1198,Z1198⟩,(R u57 Z2512 57),Z3861⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5700,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1600 u79 79) u93 93) u96 96),Z7744,(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R (R Z1600 u79 79) u93 93) u96 96)⟩,(R (R Z2766 u118 118) u125 125),(R (R (R Z4738 u76 76) u78 78) u96 96)⟩,⟨⟨Z493,Z6789,Z493,Z493⟩,Z1822,(R Z3095 u58 58),(R (R (R Z4909 u20 20) u78 78) u84 84)⟩,⟨⟨(R u65 Z845 65),Z6934,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2030,Z3594,(R (R (R Z5121 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5594 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z7278,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,(R (R Z2586 u54 54) u58 58),(R (R Z4018 u76 76) u109 109)⟩,⟨⟨(R u7 Z310 7),Z5786,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u65 Z1701 65),(R Z7810 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u127 Z2860 127),(R (R (R Z4766 u20 20) u76 76) u84 84)⟩,⟨⟨Z550,Z6856,Z550,Z550⟩,Z1838,Z3341,(R (R Z4979 u78 78) u96 96)⟩,⟨⟨(R Z942 u20 20),Z6986,(R Z942 u20 20),(R Z942 u20 20)⟩,(R Z2079 u103 103),Z3663,(R (R Z5154 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5630 u96 96) u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1373,(R Z7386 u116 116),Z1373,Z1373⟩,Z2656,(R (R Z4170 u20 20) u84 84)⟩,⟨⟨(R u7 Z341 7),Z6715,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1750,Z2914,(R (R Z4832 u76 76) u96 96)⟩,⟨⟨Z599,Z6888,Z599,Z599⟩,(R Z1869 u116 116),Z3425,(R (R (R Z5021 u78 78) u107 107) u109 109)⟩,⟨⟨(R (R Z1073 u86 86) u93 93),Z7058,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,(R (R Z2185 u110 110) u122 122),Z3733,(R (R Z5235 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5664 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1413,Z7518,Z1413,Z1413⟩,Z2677,(R Z4428 u96 96)⟩,⟨⟨(R u1 Z389 1),Z6741,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1773,(R u57 Z3021 57),(R Z4866 u76 76)⟩,⟨⟨(R u7 Z710 7),Z6909,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1945 u46 46) u54 54),Z3505,(R (R (R Z5071 u20 20) u84 84) u86 86)⟩,⟨⟨(R u7 Z1146 7),(R Z7080 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2262,Z3801,(R Z5308 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5530 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z7204,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,(R u121 Z2541 121),Z3881⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5714,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u64 Z1616 64),(R Z7761 u116 116),(R u64 Z1616 64),(R u64 Z1616 64)⟩,(R Z2771 u125 125),(R (R (R (R Z4751 u20 20) u76 76) u84 84) u86 86)⟩,⟨⟨Z512,(R Z6804 u116 116),Z512,Z512⟩,Z1826,(R (R Z3120 u122 122) u128 128),(R (R (R Z4915 u20 20) u78 78) u84 84)⟩,⟨⟨(R u65 Z853 65),Z6939,(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z2054 u48 48),Z3609,(R (R (R Z5125 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5605 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z7294,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,(R (R Z2610 u116 116) u122 122),(R Z4042 u76 76)⟩,⟨⟨(R u7 Z317 7),(R Z5814 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1723,(R Z7825 u116 116),Z1723,Z1723⟩,(R u127 Z2869 127),(R (R Z4774 u76 76) u86 86)⟩,⟨⟨Z554,(R Z6861 u116 116),Z554,Z554⟩,Z1848,Z3355,(R (R Z4986 u78 78) u96 96)⟩,⟨⟨(R Z964 u84 84),Z6997,(R Z964 u84 84),(R Z964 u84 84)⟩,(R u57 Z2095 57),Z3690,(R (R (R Z5166 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5645 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1378,Z7437,Z1378,Z1378⟩,(R Z2660 u116 116),(R (R Z4180 u20 20) u84 84)⟩,⟨⟨(R u71 Z361 71),Z6720,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1754,(R (R Z2929 u116 116) u128 128),(R (R Z4836 u76 76) u96 96)⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z6892,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,Z1879,Z3443,(R Z5049 u78 78)⟩,⟨⟨Z1082,Z7063,Z1082,Z1082⟩,(R Z2210 u47 47),Z3739,(R Z5247 u86 86)⟩⟩,⟨⟨⟨Z163,(R Z5674 u107 107),Z163,Z163⟩,⟨Z1461,(R Z7610 u116 116),Z1461,Z1461⟩,(R Z2689 u20 20),(R Z4480 u107 107)⟩,⟨⟨(R u65 Z424 65),Z6749,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1790,(R u57 Z3034 57),(R (R Z4879 u76 76) u109 109)⟩,⟨⟨(R u7 Z722 7),Z6918,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1963,Z3527,(R (R Z5099 u20 20) u84 84)⟩,⟨⟨(R u71 Z1161 71),Z7153,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2292 u76 76) u107 107),Z3821,Z5443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5582 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),Z7249,(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,(R u121 Z2548 121),(R (R (R Z3978 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z5748,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u1 Z1663 1),Z7798,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2848,(R (R (R Z4756 u20 20) u76 76) u84 84)⟩,⟨⟨Z518,(R Z6827 u116 116),Z518,Z518⟩,Z1830,(R u64 (R u62 Z3275 62) 64),(R (R (R Z4919 u20 20) u78 78) u84 84)⟩,⟨⟨Z864,Z6955,Z864,Z864⟩,Z2068,Z3620,(R (R Z5132 u20 20) u84 84)⟩⟩,⟨⟨⟨Z35,(R Z5614 u96 96),Z35,Z35⟩,⟨(R u94 (R u90 Z1331 90) 94),Z7299,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,Z2619,(R Z4116 u78 78)⟩,⟨⟨(R u71 Z325 71),Z5854,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1735,Z2884,(R (R (R Z4813 u76 76) u93 93) u96 96)⟩,⟨⟨Z558,Z6869,Z558,Z558⟩,Z1855,Z3382,(R (R Z4994 u78 78) u109 109)⟩,⟨⟨Z969,Z7038,Z969,Z969⟩,(R (R Z2157 u46 46) u58 58),Z3707,(R (R Z5180 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,Z5653,Z88,Z88⟩,⟨Z1389,Z7469,Z1389,Z1389⟩,(R Z2664 u116 116),(R Z4248 u86 86)⟩,⟨⟨(R u71 Z365 71),Z6726,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1758,(R u121 Z2955 121),(R (R Z4841 u76 76) u109 109)⟩,⟨⟨Z654,Z6896,Z654,Z654⟩,(R (R Z1921 u103 103) u109 109),Z3469,(R (R (R (R Z5060 u20 20) u84 84) u86 86) u96 96)⟩,⟨⟨Z1129,Z7070,Z1129,Z1129⟩,Z2245,Z3776,(R Z5252 u86 86)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5682 u109 109),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7641 u116 116),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2735,Z4506⟩,⟨⟨(R u65 Z431 65),Z6759,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1814 u103 103),(R u127 (R u121 Z3055 121) 127),(R Z4891 u76 76)⟩,⟨⟨(R Z783 u48 48),Z6923,(R Z783 u48 48),(R Z783 u48 48)⟩,(R (R Z1975 u110 110) u118 118),Z3546,(R (R (R Z5109 u20 20) u84 84) u93 93)⟩,⟨⟨(R u71 Z1169 71),(R Z7165 u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2320 u46 46) u61 61),Z3830,Z5462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5589 u96 96) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z7266,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2560,(R Z4006 u76 76)⟩,⟨⟨(R u7 Z304 7),(R Z5766 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u65 Z1694 65),Z7804,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2852,(R (R (R Z4762 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),Z6843,(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,Z1834,Z3322,(R (R Z4932 u78 78) u86 86)⟩,⟨⟨(R u90 Z910 90),Z6976,(R u90 Z910 90),(R u90 Z910 90)⟩,(R u112 Z2073 112),Z3647,(R (R Z5136 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5621 u96 96) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1358,Z7332,Z1358,Z1358⟩,Z2632,(R (R (R Z4136 u20 20) u84 84) u93 93)⟩,⟨⟨(R u7 Z336 7),Z5860,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1743,(R u64 Z2895 64),(R (R Z4827 u76 76) u96 96)⟩,⟨⟨Z563,Z6884,Z563,Z563⟩,(R Z1865 u116 116),Z3388,(R Z5010 u78 78)⟩,⟨⟨Z1049,(R Z7051 u116 116),Z1049,Z1049⟩,Z2166,Z3713,(R (R Z5188 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5659,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1394,Z7503,Z1394,Z1394⟩,Z2669,(R Z4376 u93 93)⟩,⟨⟨(R u71 Z369 71),Z6732,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1762,(R u121 Z2962 121),(R Z4857 u76 76)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6901,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z1925,Z3498,(R (R (R (R Z5064 u20 20) u84 84) u86 86) u107 107)⟩,⟨⟨(R u7 Z1139 7),Z7074,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2252,Z3783,(R Z5275 u86 86)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z5694,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1577 u63 63),(R Z7683 u116 116),(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2757,Z4716⟩,⟨⟨(R Z461 u26 26),Z6782,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1818,(R u64 Z3076 64),(R (R (R (R Z4904 u20 20) u78 78) u84 84) u86 86)⟩,⟨⟨(R u1 Z817 1),Z6928,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1987 7),Z3551,(R (R (R Z5116 u20 20) u84 84) u96 96)⟩,⟨⟨(R u71 Z1175 71),Z7181,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u112 Z2498 112),Z3841,(R (R Z5518 u93 93) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5526 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1203 u20 20),Z7198,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u57 Z2518 57),Z3866⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5702,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1611,(R Z7746 u116 116),Z1611,Z1611⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4745 u76 76) u78 78)⟩,⟨⟨Z499,(R Z6791 u116 116),Z499,Z499⟩,Z1823,Z3107,(R (R (R Z4910 u20 20) u78 78) u84 84)⟩,⟨⟨(R u65 Z847 65),Z6936,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2042,Z3595,(R (R (R Z5122 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5595 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1316 90),(R Z7285 u116 116),(R u90 Z1316 90),(R u90 Z1316 90)⟩,Z2596,(R Z4026 u76 76)⟩,⟨⟨(R u7 Z314 7),(R (R Z5794 u107 107) u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u65 Z1703 65),(R Z7813 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u127 Z2862 127),(R (R (R Z4771 u76 76) u86 86) u96 96)⟩,⟨⟨Z551,Z6857,Z551,Z551⟩,Z1844,Z3351,(R (R Z4980 u78 78) u96 96)⟩,⟨⟨Z943,Z6988,Z943,Z943⟩,Z2083,Z3675,(R (R Z5155 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5640 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1375,(R Z7390 u116 116),Z1375,Z1375⟩,Z2657,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R u7 Z342 7),Z6716,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1751,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R Z4833 u76 76) u96 96)⟩,⟨⟨Z609,Z6889,Z609,Z609⟩,(R Z1870 u116 116),Z3427,(R (R Z5027 u78 78) u107 107)⟩,⟨⟨(R (R Z1074 u86 86) u93 93),Z7059,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,(R (R Z2187 u110 110) u122 122),Z3735,(R (R (R Z5238 u86 86) u96 96) u107 107)⟩⟩,⟨⟨⟨Z141,Z5669,Z141,Z141⟩,⟨(R u90 Z1424 90),(R Z7520 u116 116),(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2678,(R (R Z4440 u96 96) u109 109)⟩,⟨⟨(R u1 Z392 1),Z6743,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1787,(R u57 Z3022 57),(R (R Z4870 u76 76) u107 107)⟩,⟨⟨(R u7 Z713 7),Z6911,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1949 u46 46) u54 54),Z3506,(R (R (R Z5089 u20 20) u84 84) u96 96)⟩,⟨⟨(R u7 Z1148 7),Z7133,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u112 Z2279 112),Z3805,(R Z5310 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5540 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z7227,(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,(R u121 Z2542 121),(R Z3895 u76 76)⟩,⟨⟨Z247,Z5715,Z247,Z247⟩,⟨Z1623,(R Z7764 u116 116),Z1623,Z1623⟩,Z2825,(R (R (R Z4753 u20 20) u76 76) u84 84)⟩,⟨⟨Z514,Z6811,Z514,Z514⟩,Z1827,(R u127 (R u111 Z3254 111) 127),(R (R (R Z4916 u20 20) u78 78) u84 84)⟩,⟨⟨(R u65 Z854 65),Z6941,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2055 u48 48),Z3610,(R (R Z5128 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5606 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z7295,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,(R (R Z2611 u118 118) u122 122),(R (R (R Z4052 u20 20) u78 78) u84 84)⟩,⟨⟨(R u71 Z318 71),(R Z5826 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1724,(R Z7828 u116 116),Z1724,Z1724⟩,(R Z2874 u103 103),(R (R (R Z4775 u76 76) u86 86) u107 107)⟩,⟨⟨Z555,Z6864,Z555,Z555⟩,Z1849,Z3357,(R (R Z4987 u78 78) u96 96)⟩,⟨⟨(R Z966 u84 84),Z7012,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u121 Z2117 121),Z3691,(R (R (R Z5169 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5647 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1384,(R Z7442 u116 116),Z1384,Z1384⟩,(R Z2661 u116 116),(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R u71 Z362 71),Z6723,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1755,(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z4838 u76 76)⟩,⟨⟨(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),Z6893,(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109)⟩,Z1894,Z3446,(R Z5052 u78 78)⟩,⟨⟨Z1088,Z7064,Z1088,Z1088⟩,(R Z2212 u47 47),Z3756,(R Z5248 u86 86)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5677 u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1464,(R Z7628 u116 116),Z1464,Z1464⟩,(R Z2690 u20 20),(R Z4484 u109 109)⟩,⟨⟨(R u65 Z427 65),Z6753,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1791,(R u127 (R u121 Z3045 121) 127),(R (R Z4881 u76 76) u109 109)⟩,⟨⟨Z758,Z6919,Z758,Z758⟩,(R (R Z1971 u110 110) u118 118),Z3531,(R (R Z5100 u20 20) u84 84)⟩,⟨⟨(R u71 Z1163 71),Z7154,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2313,Z3823,Z5448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5584 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1235,Z7252,Z1235,Z1235⟩,(R u121 Z2550 121),(R (R (R Z3980 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z295 u78 78),Z5750,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u1 Z1672 1),Z7799,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2849 u63 63),(R (R (R Z4758 u20 20) u76 76) u84 84)⟩,⟨⟨Z519,Z6832,Z519,Z519⟩,Z1831,(R u64 (R u62 Z3277 62) 64),(R (R Z4927 u78 78) u86 86)⟩,⟨⟨(R Z887 u20 20),(R Z6957 u116 116),(R Z887 u20 20),(R Z887 u20 20)⟩,Z2069,Z3633,(R (R Z5133 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5615 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u90 Z1338 90) u122 122),Z7300,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,Z2620,(R (R (R Z4124 u20 20) u84 84) u86 86)⟩,⟨⟨(R u71 Z328 71),Z5855,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1736,Z2885,(R (R Z4815 u76 76) u93 93)⟩,⟨⟨Z560,Z6874,Z560,Z560⟩,Z1857,Z3384,(R Z4996 u78 78)⟩,⟨⟨Z1023,Z7042,Z1023,Z1023⟩,(R (R Z2159 u46 46) u58 58),Z3708,(R (R Z5181 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5655 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1390,(R Z7472 u116 116),Z1390,Z1390⟩,Z2665,Z4359⟩,⟨⟨(R u71 Z366 71),Z6727,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1759,(R u121 Z2956 121),(R Z4847 u76 76)⟩,⟨⟨Z657,Z6897,Z657,Z657⟩,(R Z1922 u109 109),Z3470,(R (R (R Z5061 u20 20) u84 84) u86 86)⟩,⟨⟨(R u7 Z1132 7),Z7071,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2246,Z3778,(R Z5256 u86 86)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5684 u109 109),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1553,Z7654,Z1553,Z1553⟩,(R (R Z2740 u54 54) u61 61),Z4508⟩,⟨⟨Z436,Z6760,Z436,Z436⟩,(R Z1815 u107 107),(R u127 (R u121 Z3057 121) 127),(R Z4892 u76 76)⟩,⟨⟨(R (R (R (R Z805 u76 76) u78 78) u79 79) u96 96),Z6924,(R (R (R (R Z805 u76 76) u78 78) u79 79) u96 96),(R (R (R (R Z805 u76 76) u78 78) u79 79) u96 96)⟩,(R (R Z1976 u110 110) u118 118),Z3547,(R (R (R Z5112 u20 20) u84 84) u93 93)⟩,⟨⟨(R u71 Z1171 71),(R Z7168 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u112 (R u111 Z2485 111) 112),Z3833,Z5471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5590 u96 96) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z7267,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2576,(R Z4010 u76 76)⟩,⟨⟨(R u7 Z305 7),Z5777,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u65 Z1695 65),(R Z7806 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u127 Z2853 127),(R (R (R Z4763 u20 20) u76 76) u84 84)⟩,⟨⟨Z547,Z6844,Z547,Z547⟩,Z1835,Z3326,(R (R Z4935 u78 78) u86 86)⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z6978,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,(R u112 Z2074 112),Z3649,(R (R Z5138 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5622 u96 96) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1359,(R Z7351 u116 116),Z1359,Z1359⟩,Z2651,(R (R (R Z4138 u20 20) u84 84) u96 96)⟩,⟨⟨(R u7 Z337 7),Z5866,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1744,(R u64 Z2896 64),(R (R Z4828 u76 76) u96 96)⟩,⟨⟨Z564,Z6885,Z564,Z564⟩,Z1866,Z3390,(R (R Z5012 u78 78) u107 107)⟩,⟨⟨Z1062,Z7054,Z1062,Z1062⟩,Z2171,Z3716,(R (R Z5190 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5660,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1400,Z7508,Z1400,Z1400⟩,Z2671,(R Z4408 u93 93)⟩,⟨⟨(R u71 Z370 71),Z6733,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1763,(R u121 Z2963 121),(R (R Z4859 u76 76) u107 107)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6903,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1928,Z3500,(R (R (R Z5067 u20 20) u84 84) u86 86)⟩,⟨⟨(R u7 Z1141 7),Z7075,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2256,Z3795,(R (R Z5283 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5695,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1578 u63 63),(R Z7695 u116 116),(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2758,Z4722⟩,⟨⟨(R u90 Z476 90),Z6783,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1819,(R u64 Z3088 64),(R (R (R Z4906 u20 20) u78 78) u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z6930 u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1990 7),Z3589,(R (R (R Z5117 u20 20) u84 84) u96 96)⟩,⟨⟨Z1177,Z7191,Z1177,Z1177⟩,(R (R u112 (R Z2506 u110 110) 112) u128 128),Z3854,(R (R Z5519 u93 93) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5527 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1205 u20 20),(R Z7200 u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u121 Z2535 121),Z3868⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5703,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1612,Z7750,Z1612,Z1612⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4748 u76 76) u78 78)⟩,⟨⟨Z500,Z6794,Z500,Z500⟩,Z1824,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z4911 u20 20) u78 78) u84 84)⟩,⟨⟨(R u65 Z849 65),Z6937,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2052 u48 48),Z3596,(R (R (R Z5123 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5596 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1317 90),(R Z7288 u116 116),(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z4030 u76 76)⟩,⟨⟨(R u7 Z315 7),(R Z5805 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u65 Z1704 65),(R Z7817 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2864,(R (R Z4772 u76 76) u86 86)⟩,⟨⟨Z552,Z6858,Z552,Z552⟩,Z1845,Z3352,(R (R (R Z4982 u78 78) u96 96) u107 107)⟩,⟨⟨Z958,(R Z6990 u116 116),Z958,Z958⟩,(R u57 Z2086 57),Z3677,(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5641 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1376,(R Z7393 u116 116),Z1376,Z1376⟩,Z2658,(R (R Z4177 u20 20) u84 84)⟩,⟨⟨(R u7 Z343 7),Z6717,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1752,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R Z4834 u76 76) u96 96)⟩,⟨⟨Z620,Z6890,Z620,Z620⟩,Z1871,Z3428,(R (R Z5034 u78 78) u109 109)⟩,⟨⟨Z1077,Z7060,Z1077,Z1077⟩,(R (R Z2188 u110 110) u122 122),Z3737,(R (R Z5244 u86 86) u96 96)⟩⟩,⟨⟨⟨Z156,Z5670,Z156,Z156⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z7562 u116 116),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,Z2680,(R Z4456 u96 96)⟩,⟨⟨(R u1 Z398 1),Z6744,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1788,(R u57 Z3032 57),(R (R Z4873 u76 76) u107 107)⟩,⟨⟨(R u7 Z716 7),Z6912,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1951,Z3517,(R (R Z5090 u20 20) u84 84)⟩,⟨⟨(R u7 Z1149 7),Z7146,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u112 Z2280 112),Z3806,(R Z5431 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5549 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1232 u86 86) u96 96),Z7232,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,(R u121 Z2544 121),(R (R Z3974 u76 76) u78 78)⟩,⟨⟨Z267,(R Z5730 u109 109),Z267,Z267⟩,⟨(R u64 Z1626 64),(R Z7774 u116 116),(R u64 Z1626 64),(R u64 Z1626 64)⟩,Z2826,(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93)⟩,⟨⟨Z515,(R Z6816 u116 116),Z515,Z515⟩,Z1828,(R u127 (R u111 Z3257 111) 127),(R (R (R Z4917 u20 20) u78 78) u84 84)⟩,⟨⟨(R u65 Z856 65),Z6942,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2056 u48 48),Z3611,(R (R (R Z5129 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5608 u96 96) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z7297,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z4072 u78 78) u96 96)⟩,⟨⟨(R u71 Z319 71),(R Z5833 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1726,(R Z7844 u116 116),Z1726,Z1726⟩,Z2878,(R (R Z4782 u76 76) u86 86)⟩,⟨⟨Z556,Z6865,Z556,Z556⟩,Z1851,Z3359,(R (R Z4988 u78 78) u96 96)⟩,⟨⟨(R Z967 u84 84),(R Z7032 u116 116),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u121 Z2119 121),Z3694,(R (R (R Z5170 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5648 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1385,Z7445,Z1385,Z1385⟩,(R Z2662 u116 116),(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R u71 Z363 71),Z6724,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1756,(R u57 Z2945 57),(R Z4839 u76 76)⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z6894,(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,Z1903,Z3451,(R Z5054 u78 78)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z7068,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2242,Z3763,(R (R Z5249 u86 86) u107 107)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5678 u107 107),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7634,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2691 u20 20),Z4492⟩,⟨⟨(R u65 Z428 65),Z6754,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1794,(R u121 Z3046 121),(R Z4889 u76 76)⟩,⟨⟨Z770,Z6920,Z770,Z770⟩,(R Z1973 u118 118),Z3534,(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96)⟩,⟨⟨(R u71 Z1165 71),(R Z7156 u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R (R Z2316 u46 46) u47 47) u61 61),Z3824,Z5449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5587 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 Z1248 57),Z7253,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2551 121),(R Z4002 u76 76)⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z5758 u107 107),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u65 Z1689 65),(R Z7801 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2850 u63 63),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107)⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z6837 u116 116),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,Z1832,(R u64 (R u62 Z3279 62) 64),(R (R (R Z4928 u78 78) u86 86) u107 107)⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z6973,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,(R u112 Z2070 112),Z3642,(R (R Z5134 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5617 u96 96) u107 107) u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1341,Z7302,Z1341,Z1341⟩,Z2623,(R (R Z4131 u20 20) u84 84)⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),Z5857,(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,Z1740,(R u64 Z2886 64),(R (R Z4824 u76 76) u93 93)⟩,⟨⟨Z561,(R Z6876 u116 116),Z561,Z561⟩,Z1859,Z3385,(R Z4997 u78 78)⟩,⟨⟨Z1032,Z7043,Z1032,Z1032⟩,(R (R Z2161 u46 46) u58 58),Z3710,(R (R Z5184 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5657,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1391,(R Z7481 u116 116),Z1391,Z1391⟩,Z2667,Z4364⟩,⟨⟨(R u71 Z367 71),(R Z6729 u116 116),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1760,(R u121 Z2957 121),(R Z4853 u76 76)⟩,⟨⟨Z663,(R Z6899 u116 116),Z663,Z663⟩,(R (R Z1923 u103 103) u109 109),Z3471,(R (R (R Z5062 u20 20) u84 84) u86 86)⟩,⟨⟨(R u7 Z1135 7),Z7072,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2250,Z3780,(R Z5266 u86 86)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5685 u109 109),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1554,(R Z7665 u116 116),Z1554,Z1554⟩,(R (R Z2741 u54 54) u61 61),Z4548⟩,⟨⟨Z440,(R Z6762 u116 116),Z440,Z440⟩,(R (R Z1816 u103 103) u107 107),(R u121 Z3059 121),(R Z4899 u76 76)⟩,⟨⟨Z811,Z6925,Z811,Z811⟩,(R u7 Z1981 7),Z3548,(R (R (R Z5113 u20 20) u84 84) u93 93)⟩,⟨⟨(R u71 Z1172 71),Z7173,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u112 (R u111 Z2487 111) 112),Z3837,Z5506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5592 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 Z1276 121),Z7273,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2581 u54 54) u58 58),(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u7 Z306 7),Z5781,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u65 Z1698 65),Z7807,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2855,(R (R (R Z4764 u20 20) u76 76) u84 84)⟩,⟨⟨Z548,(R Z6846 u116 116),Z548,Z548⟩,Z1836,Z3328,(R Z4964 u78 78)⟩,⟨⟨(R Z938 u20 20),(R Z6980 u116 116),(R Z938 u20 20),(R Z938 u20 20)⟩,Z2075,Z3651,(R (R Z5146 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5623 u96 96) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1369,Z7358,Z1369,Z1369⟩,Z2652,(R (R (R Z4140 u20 20) u84 84) u96 96)⟩,⟨⟨(R u7 Z339 7),Z5869,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1746,Z2897,(R (R (R Z4829 u76 76) u96 96) u107 107)⟩,⟨⟨Z565,Z6886,Z565,Z565⟩,(R Z1867 u116 116),Z3413,(R (R Z5013 u78 78) u109 109)⟩,⟨⟨(R (R Z1070 u86 86) u93 93),Z7055,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,Z2177,Z3718,(R Z5220 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5661,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1401,(R Z7510 u116 116),Z1401,Z1401⟩,Z2672,(R Z4416 u93 93)⟩,⟨⟨Z386,Z6737,Z386,Z386⟩,Z1764,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4864 u76 76)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6905,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1931,Z3501,(R (R (R Z5068 u20 20) u84 84) u86 86)⟩,⟨⟨(R u7 Z1143 7),Z7077,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2257,Z3799,(R (R Z5290 u86 86) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5696,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1579 u63 63),Z7706,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2761,(R (R (R (R Z4733 u20 20) u76 76) u78 78) u84 84)⟩,⟨⟨(R u90 Z486 90),Z6786,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1820,(R u64 Z3090 64),(R (R (R (R Z4907 u20 20) u78 78) u84 84) u93 93)⟩,⟨⟨(R u65 Z840 65),Z6932,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1993 7),Z3591,(R (R (R (R Z5118 u20 20) u84 84) u96 96) u107 107)⟩,⟨⟨Z1182,Z7192,Z1182,Z1182⟩,Z2507,Z3858,(R Z5521 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20058 ok20058)
