import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s31631 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 15302099044) (lf 286731) (lf 286731)) (node (lf 11745452199) (lf 918836590779400246) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856248672326) (lf 855785093665898508) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3178761)) (node (node (lf 5435957257) (lf 1026930672914726952) (lf 5435957257) (lf 5435957257)) (node (lf 8523341871) (lf 8265123239698251857992) (lf 8523341871) (lf 8523341871)) (node (lf 15772475619) (lf 111060741341206) (lf 15772475619) (lf 15772475619)) (lf 3227973)) (node (node (lf 1270031589404983306) (lf 954873083708735560) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 57729796874249) (lf 9150639020528540401750) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404873) (lf 8560226089090658467876) (lf 132506789404873) (lf 132506789404873)) (lf 3506545)) (node (node (lf 15369347237) (lf 117661166649416) (lf 15369347237) (lf 15369347237)) (node (lf 16040730831) (lf 90169080578056) (lf 16040730831) (lf 16040730831)) (node (lf 132507191877809) (lf 12752191550) (lf 132507191877809) (lf 132507191877809)) (lf 116556688949259))) (node (node (node (lf 188423) (lf 1026938373254447190) (lf 188423) (lf 188423)) (node (lf 1080961229026328720) (lf 8412670160794827784246) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1558297154224275530) (lf 8559964871516177481748) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178773)) (node (node (lf 1812111379) (lf 116556688949288) (lf 1812111379) (lf 1812111379)) (node (lf 5033746499) (lf 8486457149184428113996) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 114359544709146) (lf 61029942616103) (lf 61029942616103)) (lf 3178833)) (node (node (lf 87971467575436) (lf 1026938374328189014) (lf 87971467575436) (lf 87971467575436)) (node (lf 1044945627757707400) (lf 1035951068054077536) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13355938164155175485482) (lf 8191210143922015158310) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3416479)) (node (node (lf 26940786663461) (lf 131955086458956) (lf 26940786663461) (lf 26940786663461)) (node (lf 101553310987325458780586000) (lf 8560081958509419560968) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 999910180299456586) (lf 1859795) (lf 1859795)) (lf 10200875032))) (node (node (node (lf 352267) (lf 13422362664) (lf 352267) (lf 352267)) (node (lf 101717107957927) (lf 1080973874214862920) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701911) (lf 7453367392674450538516) (lf 69825498701911) (lf 69825498701911)) (lf 3244321)) (node (node (lf 84023517546408279848181766) (lf 1117018059967332392) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 14295834821) (lf 1026932873683042380) (lf 14295834821) (lf 14295834821)) (node (lf 135805189808295) (lf 1071957877122252832) (lf 135805189808295) (lf 135805189808295)) (lf 3473755)) (node (node (lf 12819112095) (lf 1053968768185483366) (lf 12819112095) (lf 12819112095)) (node (lf 128657491869899) (lf 7231790284410349322248) (lf 128657491869899) (lf 128657491869899)) (node (lf 69826572574767) (lf 12349423658) (lf 69826572574767) (lf 69826572574767)) (lf 116559775957003)) (node (node (lf 1342130966160039946) (lf 128657222615126) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 132505178546321) (lf 8560172030501967134728) (lf 132505178546321) (lf 132505178546321)) (node (lf 16712130743) (lf 8781695118660283990078) (lf 16712130743) (lf 16712130743)) (lf 131951596797976))) (node (node (node (lf 918828892453732493) (lf 1008906378532012072) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416630936) (lf 1053965470590124128) (lf 12416630936) (lf 12416630936)) (node (lf 193520556818464) (lf 8560009908611962896406) (lf 193520556818464) (lf 193520556818464)) (lf 3326251)) (node (node (lf 1261025489527668744) (lf 15704883306) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 127008023060679) (lf 1080980467258097748) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500754985) (lf 8191102056431446442020) (lf 66527500754985) (lf 66527500754985)) (lf 3359079)) (node (node (lf 123705863954589) (lf 136351656640566) (lf 123705863954589) (lf 123705863954589)) (node (lf 114362968260748) (lf 7231817306008113594376) (lf 114362968260748) (lf 114362968260748)) (node (lf 1080995317645164718) (lf 7674728336952530599984) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 918834384642424839)) (node (node (lf 95119165653132) (lf 15033417824) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698586323) (lf 6124994649384040972300) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884026638398) (lf 127556637229126) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 125354795368488)))) (node (node (node (node (lf 1155209) (lf 16644276344) (lf 1155209) (lf 1155209)) (node (lf 16040452263) (lf 1008908583326974006) (lf 16040452263) (lf 16040452263)) (node (lf 122609976631447) (lf 12349177868) (lf 122609976631447) (lf 122609976631447)) (lf 3293449)) (node (node (lf 9731940489) (lf 1117002666804314152) (lf 9731940489) (lf 9731940489)) (node (lf 105015844192430) (lf 1008916276150272072) (lf 105015844192430) (lf 105015844192430)) (node (lf 1603338648727339076) (lf 127553416003606) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3260743)) (node (node (lf 120409073885339) (lf 109962706534472) (lf 120409073885339) (lf 120409073885339)) (node (lf 12101532530700077006856) (lf 8486511200076538052698) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 136904835899593) (lf 8560289139485441769508) (lf 136904835899593) (lf 136904835899593)) (lf 3424627)) (node (node (lf 56628540153895) (lf 126457259802696) (lf 56628540153895) (lf 56628540153895)) (node (lf 14966972615) (lf 6494001586253917896712) (lf 14966972615) (lf 14966972615)) (node (lf 16174948529) (lf 891820490707484740) (lf 16174948529) (lf 16174948529)) (lf 1053962166686400523))) (node (node (node (lf 40134926016521) (lf 125354795581540) (lf 40134926016521) (lf 40134926016521)) (node (lf 3691405347) (lf 8412697182392592056374) (lf 3691405347) (lf 3691405347)) (node (lf 12765570287405265141786) (lf 87970862596116) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3293461)) (node (node (lf 10537345173) (lf 1035945568885194792) (lf 10537345173) (lf 10537345173)) (node (lf 55530505150531) (lf 954875279644983372) (lf 55530505150531) (lf 55530505150531)) (node (lf 108203214782563847118798886) (lf 130852219371546) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375445)) (node (node (lf 2214846491) (lf 1008926174841929818) (lf 2214846491) (lf 2214846491)) (node (lf 58829979623499) (lf 9150621013826612281444) (lf 58829979623499) (lf 58829979623499)) (node (lf 129207851638955) (lf 108862791794726) (lf 129207851638955) (lf 129207851638955)) (lf 3441023)) (node (node (lf 57727649128487) (lf 119860995244116) (lf 57727649128487) (lf 57727649128487)) (node (lf 123709085573325) (lf 936849886690279432) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523817079) (lf 14899675230) (lf 8523817079) (lf 8523817079)) (lf 1080958478770372632))) (node (node (node (lf 1207006482650996746) (lf 14630469672) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 101717107859607) (lf 981896881435787340) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195727) (lf 7674755343157132083220) (lf 123710025195727) (lf 123710025195727)) (lf 3162407)) (node (node (lf 118209782161559) (lf 126452293746728) (lf 118209782161559) (lf 118209782161559)) (node (lf 15369609413) (lf 8043744303011894837332) (lf 15369609413) (lf 15369609413)) (node (lf 9076843046387410583718) (lf 107762877497376) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375457)) (node (node (lf 14966579355) (lf 131952939090032) (lf 14966579355) (lf 14966579355)) (node (lf 42336231399437) (lf 8559955857719852957704) (lf 42336231399437) (lf 42336231399437)) (node (lf 110620845065368920025317422) (lf 8191291210914331230250) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 13690830859)) (node (node (lf 129205167038635) (lf 123159932829786) (lf 129205167038635) (lf 129205167038635)) (node (lf 8855446076609906966672) (lf 114358336749576) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2039929) (lf 114362363281476) (lf 2039929) (lf 2039929)) (lf 8855355973274968883224))) (node (node (node (lf 1433745) (lf 112162668904488) (lf 1433745) (lf 1433745)) (node (lf 16644513944) (lf 1080989267377651812) (lf 16644513944) (lf 16644513944)) (node (lf 15101321425) (lf 91269531746326) (lf 15101321425) (lf 15101321425)) (lf 3359031)) (node (node (lf 101715094462601) (lf 900819992575541302) (lf 101715094462601) (lf 101715094462601)) (node (lf 126458200129735) (lf 8855419057754612645974) (lf 126458200129735) (lf 126458200129735)) (node (lf 62129454227497) (lf 96768029491236) (lf 62129454227497) (lf 62129454227497)) (lf 3391851)) (node (node (lf 1008894837821505688) (lf 14228602964) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 5436465223) (lf 8781343808202534502408) (lf 5436465223) (lf 5436465223)) (node (lf 62129856913457) (lf 114361021104176) (lf 62129856913457) (lf 62129856913457)) (lf 1080963973643681803)) (node (node (lf 3288719399) (lf 136354743648356) (lf 3288719399) (lf 3288719399)) (node (lf 46734814781461) (lf 7453160222693544607756) (lf 46734814781461) (lf 46734814781461)) (node (lf 16644964576) (lf 8560226109981379395658) (lf 16644964576) (lf 16644964576)) (lf 1409180)))) (node (node (node (node (lf 1220749) (lf 125356809093220) (lf 1220749) (lf 1220749)) (node (lf 7583703087) (lf 8633977046484216512566) (lf 7583703087) (lf 7583703087)) (node (lf 999917328870719638) (lf 7674755338759085572108) (lf 999917328870719638) (lf 999917328870719638)) (lf 3293453)) (node (node (lf 10805715081) (lf 1008918473160097832) (lf 10805715081) (lf 10805715081)) (node (lf 860289795624386718) (lf 1026930674659786824) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 128108474179749) (lf 7674611231267590848538) (lf 128108474179749) (lf 128108474179749)) (lf 3457353)) (node (node (lf 119859250954395) (lf 1080976072298594380) (lf 119859250954395) (lf 119859250954395)) (node (lf 128107132035271) (lf 8634103167064992415834) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117024664621465800) (lf 96768163708966) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3408249)) (node (node (lf 88859811120682653817520134) (lf 13422805064) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712209) (lf 91268592222216) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 999906881764573252) (lf 974899) (lf 974899)) (lf 123153758814219))) (node (node (node (lf 9740205152083120300038) (lf 117659287601192) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1499191) (lf 1035927978309894198) (lf 1499191) (lf 1499191)) (node (lf 122060489244874) (lf 91269397528596) (lf 122060489244874) (lf 122060489244874)) (lf 3277079)) (node (node (lf 116558702772373) (lf 1035947767908483112) (lf 116558702772373) (lf 116558702772373)) (node (lf 55531042054213) (lf 8855401037858544992332) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777063) (lf 8560036935707285307424) (lf 131407277777063) (lf 131407277777063)) (lf 3490133)) (node (node (lf 2080595991) (lf 1117012565899018330) (lf 2080595991) (lf 2080595991)) (node (lf 120410416455883) (lf 9150666050922397696102) (lf 120410416455883) (lf 120410416455883)) (node (lf 129207784521898) (lf 8560226090190170095654) (lf 129207784521898) (lf 129207784521898)) (lf 10200743947)) (node (node (lf 57727112224777) (lf 128657088397396) (lf 57727112224777) (lf 57727112224777)) (node (lf 123709085556937) (lf 1071957875511640072) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523800679) (lf 1071978769453793374) (lf 8523800679) (lf 8523800679)) (lf 112160387203096))) (node (node (node (lf 13758505101) (lf 15704342568) (lf 13758505101) (lf 13758505101)) (node (lf 105015642742935) (lf 112162669314124) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245099679) (lf 122055723565076) (lf 122610245099679) (lf 122610245099679)) (lf 3326247)) (node (node (lf 117659959230615) (lf 13423181896) (lf 117659959230615) (lf 117659959230615)) (node (lf 56630687899719) (lf 8855401042256591503444) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243941) (lf 8191291205416773091360) (lf 62129454243941) (lf 62129454243941)) (lf 3490145)) (node (node (lf 8191210140627843104918) (lf 116560447045686) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1495237412451287052) (lf 7453160220494521352200) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192058063) (lf 891813893100847152) (lf 132507192058063) (lf 132507192058063)) (lf 15301640203)) (node (node (lf 128655344107691) (lf 131956025983066) (lf 128655344107691) (lf 128655344107691)) (node (lf 5839167571) (lf 127552476479496) (lf 5839167571) (lf 5839167571)) (node (lf 25233924200) (lf 127556503011396) (lf 25233924200) (lf 25233924200)) (lf 8265123213309972791320))) (node (node (node (lf 1695919) (lf 123157785346088) (lf 1695919) (lf 1695919)) (node (lf 102816351084699) (lf 8412634141893413404744) (lf 102816351084699) (lf 102816351084699)) (node (lf 1859683) (lf 96767089967126) (lf 1859683) (lf 1859683)) (lf 3408193)) (node (node (lf 101715631349897) (lf 1053942379906416694) (lf 101715631349897) (lf 101715631349897)) (node (lf 57729259987013) (lf 8634085150467459645526) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 999900283352629284) (lf 66528037642313) (lf 66528037642313)) (lf 3285391)) (node (node (lf 2617548835) (lf 15302344804) (lf 2617548835) (lf 2617548835)) (node (lf 6375989323) (lf 7305631303900850290696) (lf 6375989323) (lf 6375989323)) (node (lf 1657386792662138928) (lf 122057602613296) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 125356808634379)) (node (node (lf 7449468971) (lf 136354877866086) (lf 7449468971) (lf 7449468971)) (node (lf 186922681532436) (lf 6272586616372495335436) (lf 186922681532436) (lf 186922681532436)) (node (lf 3260675) (lf 130855843250256) (lf 3260675) (lf 3260675)) (lf 12215091254)))) (node (node (node (node (lf 1613973) (lf 963886878959517780) (lf 1613973) (lf 1613973)) (node (lf 132503030849709) (lf 7822338321638029361206) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798001593970114710) (lf 127552744914956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244303)) (node (node (lf 14027071633) (lf 963886874261880872) (lf 14027071633) (lf 14027071633)) (node (lf 401441) (lf 1080973870188331080) (lf 401441) (lf 401441)) (node (lf 125909249589412) (lf 999900282681540634) (lf 125909249589412) (lf 125909249589412)) (lf 3375437)) (node (node (lf 86322065875085) (lf 1008922876307046484) (lf 86322065875085) (lf 86322065875085)) (node (lf 128107132035209) (lf 1080983765792981082) (lf 128107132035209) (lf 128107132035209)) (node (lf 1630363545429098570) (lf 999900283486847014) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3506553)) (node (node (lf 12215238823) (lf 123158993305676) (lf 12215238823) (lf 12215238823)) (node (lf 62127843418185) (lf 828759097586614280) (lf 62127843418185) (lf 62127843418185)) (node (lf 1666396739890462770) (lf 1044943977549987910) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 85772107841560))) (node (node (node (lf 110511187435657) (lf 126455380754472) (lf 110511187435657) (lf 110511187435657)) (node (lf 11437512784544503578662) (lf 981894682412531784) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999919527894007962) (lf 8560081965106489327636) (lf 999919527894007962) (lf 999919527894007962)) (lf 3522841)) (node (node (lf 47832446984211) (lf 123153758814248) (lf 47832446984211) (lf 47832446984211)) (node (lf 117111747322053) (lf 8855446073854818779212) (lf 117111747322053) (lf 117111747322053)) (node (lf 127008828350631) (lf 909828290536620064) (lf 127008828350631) (lf 127008828350631)) (lf 3490135)) (node (node (lf 6375596055) (lf 1080987067414872160) (lf 6375596055) (lf 6375596055)) (node (lf 119860593524939) (lf 7231754255613330292744) (lf 119860593524939) (lf 119860593524939)) (node (lf 69826572574823) (lf 8781650069469870669862) (lf 69826572574823) (lf 69826572574823)) (lf 125354795368459)) (node (node (lf 10920940892388331913224) (lf 119861129461846) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 123709085556881) (lf 7453367386077380771848) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798647) (lf 8560172060188781084734) (lf 7986798647) (lf 7986798647)) (lf 123155503644696))) (node (node (node (lf 11611119757) (lf 102266795638824) (lf 11611119757) (lf 11611119757)) (node (lf 9076626847213796245654) (lf 1026938375267713110) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926440472734) (lf 8781343815899115896854) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3195179)) (node (node (lf 13745439023113) (lf 14631141466) (lf 13745439023113) (lf 13745439023113)) (node (lf 98531217821735768226848774) (lf 1026937271729553492) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642343) (lf 6494001601647080685604) (lf 66528037642343) (lf 66528037642343)) (lf 3391845)) (node (node (lf 6509830169) (lf 125356540198966) (lf 6509830169) (lf 6509830169)) (node (lf 112713566560397) (lf 8781325793804024987656) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317913796814) (lf 1044936280431722544) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 16107044875)) (node (node (lf 97318390243469) (lf 126458870415456) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 7231790286609372577804) (lf 6107619411) (lf 6107619411)) (node (lf 69826438225983) (lf 8191264204709729747014) (lf 69826438225983) (lf 69826438225983)) (lf 1277992))) (node (node (node (lf 3288473613) (lf 12483280936) (lf 3288473613) (lf 3288473613)) (node (lf 102816283967642) (lf 9150539933640156676168) (lf 102816283967642) (lf 102816283967642)) (node (lf 6778806307) (lf 7674728322658879438870) (lf 6778806307) (lf 6778806307)) (lf 3522881)) (node (node (lf 828746454143238280) (lf 126456320852070) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 57729259986953) (lf 8634103164865969160278) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404901) (lf 7674728330355460833316) (lf 132506789404901) (lf 132506789404901)) (lf 3408241)) (node (node (lf 55528088969251) (lf 16644522104) (lf 55528088969251) (lf 55528088969251)) (node (lf 7449862223) (lf 6125057697579801018376) (lf 7449862223) (lf 7449862223)) (node (lf 16175194345) (lf 8781695110963702595632) (lf 16175194345) (lf 16175194345)) (lf 1053954470104891403)) (node (node (lf 11879702699) (lf 15704506474) (lf 11879702699) (lf 11879702699)) (node (lf 117112082825364) (lf 90169349013516) (lf 117112082825364) (lf 117112082825364)) (node (lf 3482023) (lf 127558247841886) (lf 3482023) (lf 3482023)) (lf 14228357204))))) (node (node (node (node (node (lf 286739) (lf 15436316774) (lf 286739) (lf 286739)) (node (lf 12819226795) (lf 954865387798429750) (lf 12819226795) (lf 12819226795)) (node (lf 12618104422856248672278) (lf 882806691430170636) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3211529)) (node (node (lf 3288604689) (lf 1035937872303685672) (lf 3288604689) (lf 3288604689)) (node (lf 8523341855) (lf 981894678385999944) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 114359276273686) (lf 1876069) (lf 1876069)) (lf 3162439)) (node (node (lf 10404368998033136959498) (lf 981894681473007688) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12101532530700077023300) (lf 1080981566769725526) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 136904835915977) (lf 122056797306916) (lf 136904835915977) (lf 136904835915977)) (lf 3539313)) (node (node (lf 15302230181) (lf 119860189937736) (lf 15302230181) (lf 15302230181)) (node (lf 13893198023) (lf 8191093033839028895752) (lf 13893198023) (lf 13893198023)) (node (lf 16175145169) (lf 999903583229689918) (lf 16175145169) (lf 16175145169)) (lf 117656200593419))) (node (node (node (lf 319495) (lf 119857237442650) (lf 319495) (lf 319495)) (node (lf 131953275027600) (lf 8486457137089800208438) (lf 131953275027600) (lf 131953275027600)) (node (lf 1558297154224275482) (lf 6493974571253223391252) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195157)) (node (node (lf 1812127763) (lf 981902372551442472) (lf 1812127763) (lf 1812127763)) (node (lf 5570650179) (lf 8634031101774372962380) (lf 5570650179) (lf 5570650179)) (node (lf 57731273252903) (lf 8191291202118238208026) (lf 57731273252903) (lf 57731273252903)) (lf 3244369)) (node (node (lf 86321998758028) (lf 1035945573582946390) (lf 86321998758028) (lf 86321998758028)) (node (lf 1044949476249747592) (lf 1080987064327864416) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407411962059) (lf 8560145025396877279270) (lf 131407411962059) (lf 131407411962059)) (lf 3359103)) (node (node (lf 22542605918217) (lf 136353133035596) (lf 22542605918217) (lf 22542605918217)) (node (lf 101553901283135817486237712) (lf 855785093397463048) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859763) (lf 1044946176573243466) (lf 1859763) (lf 1859763)) (lf 1026904284635398168))) (node (node (node (lf 614411) (lf 13690830888) (lf 614411) (lf 614411)) (node (lf 101717107957911) (lf 1117002671233892424) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825364451415) (lf 7674728321559367811092) (lf 69825364451415) (lf 69825364451415)) (lf 3195173)) (node (node (lf 84023517546408279781031942) (lf 125352782102568) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15369576645) (lf 1035940072937799756) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266394310) (lf 104464342564896) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490139)) (node (node (lf 14966595743) (lf 1117019162968784998) (lf 14966595743) (lf 14966595743)) (node (lf 1679437) (lf 7453151213295266594824) (lf 1679437) (lf 1679437)) (node (lf 69826438324327) (lf 999900283755282474) (lf 69826438324327) (lf 69826438324327)) (lf 12214255627)) (node (node (lf 10994736874783047434250) (lf 131955757547606) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8855446076609906966728) (lf 108860778528776) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16577781975) (lf 108864805060676) (lf 16577781975) (lf 16577781975)) (lf 136349643374616))) (node (node (node (lf 385041) (lf 1026920777309929512) (lf 385041) (lf 385041)) (node (lf 16644513974) (lf 1117015865373425760) (lf 16644513974) (lf 16644513974)) (node (lf 1585320401457250336) (lf 6125057705276382412822) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3211569)) (node (node (lf 101715094462613) (lf 16107536496) (lf 101715094462613) (lf 101715094462613)) (node (lf 127008023109831) (lf 8265123247394833252438) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273269289) (lf 8560036937906308562980) (lf 57731273269289) (lf 57731273269289)) (lf 3424615)) (node (node (lf 88521223381137) (lf 12214845494) (lf 88521223381137) (lf 88521223381137)) (node (lf 112713499443340) (lf 7453178234893030866952) (lf 112713499443340) (lf 112713499443340)) (node (lf 1076488969238724782) (lf 107763951239216) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 918834384642424843)) (node (node (lf 96768634421388) (lf 126459138850916) (lf 96768634421388) (lf 96768634421388)) (node (lf 14698602707) (lf 6272568601973985820684) (lf 14698602707) (lf 14698602707)) (node (lf 2040049) (lf 8560289158177139441734) (lf 2040049) (lf 2040049)) (lf 126454307012648)))) (node (node (node (node (lf 1220745) (lf 1278078) (lf 1220745) (lf 1220745)) (node (lf 16040583343) (lf 1026922981836488758) (lf 16040583343) (lf 16040583343)) (node (lf 118211661586583) (lf 1044936278015803404) (lf 118211661586583) (lf 118211661586583)) (lf 3178765)) (node (node (lf 10805715085) (lf 109959619084328) (lf 10805715085) (lf 10805715085)) (node (lf 105015844192414) (lf 8486529204579442917448) (lf 105015844192414) (lf 105015844192414)) (node (lf 1603338648727339044) (lf 7674566195271317061658) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3293511)) (node (node (lf 120409073901723) (lf 981896880496263244) (lf 120409073901723) (lf 120409073901723)) (node (lf 114912455614661) (lf 8855446081551400173658) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117024664621465828) (lf 8781695104366632828964) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3539315)) (node (node (lf 56628540137507) (lf 128656283091016) (lf 56628540137507) (lf 56628540137507)) (node (lf 16040714439) (lf 828753600028393480) (lf 16040714439) (lf 16040714439)) (node (lf 1085498367650955440) (lf 909834889216999492) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 119855223881739))) (node (node (node (lf 40134926082057) (lf 1117019161895043174) (lf 40134926082057) (lf 40134926082057)) (node (lf 3691405331) (lf 8412724203990356328502) (lf 3691405331) (lf 3691405331)) (node (lf 122610245066907) (lf 8560009907512451268628) (lf 122610245066907) (lf 122610245066907)) (lf 3162391)) (node (node (lf 117108525703317) (lf 117656200593448) (lf 117108525703317) (lf 117108525703317)) (node (lf 55531042021443) (lf 8265105227498765598796) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214755541699262988326) (lf 6125057710773940551712) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3391829)) (node (node (lf 2214846487) (lf 1026940573351444570) (lf 2214846487) (lf 2214846487)) (node (lf 99739700883462732043010058) (lf 1035953267077333092) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857656139978) (lf 8191246172719034187814) (lf 130857656139978) (lf 130857656139978)) (lf 3473791)) (node (node (lf 57727112241161) (lf 123159530176596) (lf 57727112241161) (lf 57727112241161)) (node (lf 132505178595533) (lf 12349145096) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121147495) (lf 15570763880) (lf 8121147495) (lf 8121147495)) (lf 100065759117336))) (node (node (node (lf 1207006482650996746) (lf 15033172008) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 105015642841255) (lf 1008918479200059468) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025162959) (lf 111060607123476) (lf 123710025162959) (lf 123710025162959)) (lf 3211559)) (node (node (lf 118209782210711) (lf 1117024657037197352) (lf 118209782210711) (lf 118209782210711)) (node (lf 15369674949) (lf 8265105231896812109908) (lf 15369674949) (lf 15369674949)) (node (lf 9076870068535266164902) (lf 8560172043696106668064) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408225)) (node (node (lf 12819095703) (lf 12483739702) (lf 12819095703) (lf 12819095703)) (node (lf 44535388872717) (lf 8781316786604770230280) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090855) (lf 8560289142783976652842) (lf 132507192090855) (lf 132507192090855)) (lf 14227767307)) (node (node (lf 129205167055019) (lf 125358956118106) (lf 129205167055019) (lf 129205167055019)) (node (lf 8855446076609906933904) (lf 8191291192222633558024) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 206716307161192) (lf 8191291225207982391364) (lf 206716307161192) (lf 206716307161192)) (lf 8043744270026546003992))) (node (node (node (lf 1695889) (lf 116560715481128) (lf 1695889) (lf 1695889)) (node (lf 105015911276715) (lf 125356808847460) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025113761) (lf 7674611229068567592982) (lf 123710025113761) (lf 123710025113761)) (lf 3424567)) (node (node (lf 88520954912905) (lf 918834391085056054) (lf 88520954912905) (lf 88520954912905)) (node (lf 126458200178887) (lf 9150566962934502342742) (lf 126458200178887) (lf 126458200178887)) (node (lf 66527500738633) (lf 8560081973902582349860) (lf 66527500738633) (lf 66527500738633)) (lf 3441003)) (node (node (lf 1008894837821505680) (lf 14362820694) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 6376005711) (lf 6051252706886319079432) (lf 6376005711) (lf 6376005711)) (node (lf 62129856716849) (lf 8191291214212866113584) (lf 62129856716849) (lf 62129856716849)) (lf 100064014286859)) (node (node (lf 7449485359) (lf 15301853284) (lf 7449485359) (lf 7449485359)) (node (lf 186922681647172) (lf 7674521151578461880332) (lf 186922681647172) (lf 186922681647172)) (node (lf 3162371) (lf 122059347443786) (lf 3162371) (lf 3162371)) (lf 12483657884)))) (node (node (node (node (lf 1351821) (lf 136351925371000) (lf 1351821) (lf 1351821)) (node (lf 7583703081) (lf 8855337975369133785142) (lf 7583703081) (lf 7583703081)) (node (lf 1108007568553951382) (lf 8191264172823892541452) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3326221)) (node (node (lf 11879456905) (lf 1026932871938015272) (lf 11879456905) (lf 11879456905)) (node (lf 516145) (lf 9150620998433449492552) (lf 516145) (lf 516145)) (node (lf 127558718603460) (lf 7674638252865355120666) (lf 127558718603460) (lf 127558718603460)) (lf 3490121)) (node (node (lf 119859250970779) (lf 1117004869317623884) (lf 119859250970779) (lf 119859250970779)) (node (lf 114912455614601) (lf 8855464095949909688410) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117024664621449416) (lf 8560081975002093977638) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3424633)) (node (node (lf 88859811120685952419553286) (lf 116561923440716) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 62127843434573) (lf 8191102041038283653128) (lf 62127843434573) (lf 62127843434573)) (node (lf 811091) (lf 1044942878038360132) (lf 811091) (lf 811091)) (lf 125352782102539))) (node (node (node (lf 10268844169) (lf 119858310889512) (lf 10268844169) (lf 10268844169)) (node (lf 30239992635415) (lf 1116992771602710582) (lf 30239992635415) (lf 30239992635415)) (node (lf 122060489244826) (lf 93468420816916) (lf 122060489244826) (lf 122060489244826)) (lf 3326231)) (node (node (lf 1237015) (lf 1026943867054456872) (lf 1237015) (lf 1237015)) (node (lf 55531042086981) (lf 9150548943038434689100) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608413863) (lf 96767761055776) (lf 128108608413863) (lf 128108608413863)) (lf 3359063)) (node (node (lf 4228112411) (lf 119858311184474) (lf 4228112411) (lf 4228112411)) (node (lf 129206509478091) (lf 1080992561886003306) (lf 129206509478091) (lf 129206509478091)) (node (lf 1957999) (lf 127554489745446) (lf 1957999) (lf 1957999)) (lf 1277959)) (node (node (lf 57727649128457) (lf 131955623329876) (lf 57727649128457) (lf 57727649128457)) (node (lf 132505178579145) (lf 104462731952136) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523800663) (lf 1071984267011932264) (lf 8523800663) (lf 8523800663)) (lf 116558433779736))) (node (node (node (lf 95118293082253) (lf 16107044904) (lf 95118293082253) (lf 95118293082253)) (node (lf 7010591510958326464662) (lf 1080980471284629588) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008928926708973774) (lf 127553281785876) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3457321)) (node (node (lf 117659959279767) (lf 13691617356) (lf 117659959279767) (lf 117659959279767)) (node (lf 56630687883331) (lf 8265123246295321624660) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500755045) (lf 122056528871456) (lf 66527500755045) (lf 66527500755045)) (lf 3514795)) (node (node (lf 1318945) (lf 117659958689846) (lf 1318945) (lf 1318945)) (node (lf 1495239061920055308) (lf 7674521149379438624776) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192058031) (lf 936849889374634032) (lf 132507192058031) (lf 132507192058031)) (lf 15435874315)) (node (node (lf 128655344124075) (lf 136354072559706) (lf 128655344124075) (lf 128655344124075)) (node (lf 6107603027) (lf 130851011411976) (lf 6107603027) (lf 6107603027)) (node (lf 16712130745) (lf 130855037943876) (lf 16712130745) (lf 16712130745)) (lf 981868290106933272))) (node (node (node (lf 113261375897744) (lf 125356808634408) (lf 113261375897744) (lf 113261375897744)) (node (lf 104466155454634) (lf 9150503904843137646664) (lf 104466155454634) (lf 104466155454634)) (node (lf 6913040483) (lf 8191147084731138834454) (lf 6913040483) (lf 6913040483)) (lf 3440961)) (node (node (lf 6789122479188201341064) (lf 109963646435400) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 40136939708425) (lf 8855446079352376918102) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642281) (lf 1044936279626416164) (lf 66528037642281) (lf 66528037642281)) (lf 3309935)) (node (node (lf 2885984291) (lf 15436562534) (lf 2885984291) (lf 2885984291)) (node (lf 7449731147) (lf 7674566185375712411656) (lf 7449731147) (lf 7449731147)) (node (lf 1657386792661942320) (lf 127555160834096) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 109959619084299)) (node (node (lf 4228243495) (lf 15436071014) (lf 4228243495) (lf 4228243495)) (node (lf 14295908548) (lf 6493947545257412608012) (lf 14295908548) (lf 14295908548)) (node (lf 3293443) (lf 8560289163674697580624) (lf 3293443) (lf 3293443)) (lf 1523868)))) (node (node (node (node (lf 1613989) (lf 981901277469032532) (lf 1613989) (lf 1613989)) (node (lf 132503030833297) (lf 8043699250522946633782) (lf 132503030833297) (lf 132503030833297)) (node (lf 1794139) (lf 8560289126291302236172) (lf 1794139) (lf 1794139)) (lf 3260687)) (node (node (lf 14027202705) (lf 1026937269984591912) (lf 14027202705) (lf 14027202705)) (node (lf 175926021586976) (lf 1117002667207360584) (lf 175926021586976) (lf 175926021586976)) (node (lf 127558718357668) (lf 7674728324857902694426) (lf 127558718357668) (lf 127558718357668)) (lf 3391821)) (node (node (lf 88521223348365) (lf 1080980470345105492) (lf 88521223348365) (lf 88521223348365)) (node (lf 1044949476249747652) (lf 1117012562812010586) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1630363545429098538) (lf 1044936279760633894) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3539321)) (node (node (lf 15436464295) (lf 125358016593996) (lf 15436464295) (lf 15436464295)) (node (lf 62128917192781) (lf 7010555456314998652936) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023651) (lf 1071965575314260038) (lf 2023651) (lf 2023651)) (lf 10470227992))) (node (node (node (lf 109961364504713) (lf 11543756840) (lf 109961364504713) (lf 109961364504713)) (node (lf 11437512784544503578646) (lf 1008916280176803912) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 12349243412) (lf 1826911) (lf 1826911)) (lf 3195163)) (node (node (lf 84022336846697872777953286) (lf 1035953265466703912) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125907840344261) (lf 9150593979034708475980) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805726941383) (lf 12349341728) (lf 135805726941383) (lf 135805726941383)) (lf 3359067)) (node (node (lf 6375858207) (lf 1117015864433901664) (lf 6375858207) (lf 6375858207)) (node (lf 128656686547147) (lf 7453115184498247565320) (lf 128656686547147) (lf 128656686547147)) (node (lf 62129856897103) (lf 8781695105466144456742) (lf 62129856897103) (lf 62129856897103)) (lf 100059182333963)) (node (node (lf 1400875) (lf 123159664394326) (lf 1400875) (lf 1400875)) (node (lf 132505178579089) (lf 7674728314962298044424) (lf 132505178579089) (lf 132505178579089)) (node (lf 7986667575) (lf 114361960628286) (lf 7986667575) (lf 7986667575)) (lf 125354526933016))) (node (node (node (lf 13758603405) (lf 954863182198259752) (lf 13758603405) (lf 13758603405)) (node (lf 9076653869361651826838) (lf 117660227453014) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 828750302432985110) (lf 1843297) (lf 1843297)) (lf 3244331)) (node (node (lf 18143619768329) (lf 15033794656) (lf 18143619768329) (lf 18143619768329)) (node (lf 98531217821735768159698950) (lf 8634112170965712289876) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243913) (lf 828753601907441700) (lf 62129454243913) (lf 62129454243913)) (lf 3424613)) (node (node (lf 6509830161) (lf 126456051843126) (lf 6509830161) (lf 6509830161)) (node (lf 114912724033677) (lf 6125012661583527231496) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080995317913796782) (lf 7305766433879904206896) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 16643981319)) (node (node (lf 792728653582860428) (lf 128657893703776) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839151123) (lf 7453151215494289850380) (lf 5839151123) (lf 5839151123)) (node (lf 1720444884563640414) (lf 114362497499206) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 100066027552808))) (node (node (node (lf 5435957261) (lf 918844280247222312) (lf 5435957261) (lf 5435957261)) (node (lf 1564735) (lf 8043744296414825070664) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 107762206408726) (lf 7181492323) (lf 7181492323)) (lf 3547567)) (node (node (lf 828750302635278472) (lf 128655344107626) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 57729796874309) (lf 1026938371241181270) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835916005) (lf 108862657576996) (lf 136904835916005) (lf 136904835916005)) (lf 3441009)) (node (node (lf 160531382312994) (lf 1523838) (lf 160531382312994) (lf 160531382312994)) (node (lf 14027448523) (lf 6493992579054663139336) (lf 14027448523) (lf 14027448523)) (node (lf 132507192074417) (lf 882809992917844030) (lf 132507192074417) (lf 132507192074417)) (lf 1080976068271767563)) (node (node (lf 11879702695) (lf 136355548954736) (lf 11879702695) (lf 11879702695)) (node (lf 14295793812) (lf 828755799320117260) (lf 14295793812) (lf 14295793812)) (node (lf 3514795) (lf 130856782774366) (lf 3514795) (lf 3514795)) (lf 14362574934))))) (node (node (node (node (node (lf 548899) (lf 15704752234) (lf 548899) (lf 548899)) (node (lf 16040452267) (lf 963872587053187126) (lf 16040452267) (lf 16040452267)) (node (lf 12618104419007622332438) (lf 909828289194442764) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3227913)) (node (node (lf 5436088337) (lf 1053952271081603112) (lf 5436088337) (lf 5436088337)) (node (lf 105015911309487) (lf 8412724213885960978504) (lf 105015911309487) (lf 105015911309487)) (node (lf 57731139264581) (lf 8191291199919214952470) (lf 57731139264581) (lf 57731139264581)) (lf 3211591)) (node (node (lf 102815008792731) (lf 1008916279237279816) (lf 102815008792731) (lf 102815008792731)) (node (lf 12101532526851584983048) (lf 1117010363788755030) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 136905372803301) (lf 127554355527716) (lf 136905372803301) (lf 136905372803301)) (lf 3359091)) (node (node (lf 1368103) (lf 123158724870216) (lf 1368103) (lf 1368103)) (node (lf 14966972619) (lf 8560027915313891016712) (lf 14966972619) (lf 14966972619)) (node (lf 16175145137) (lf 1044939579503476798) (lf 16175145137) (lf 16175145137)) (lf 1008926169741606923))) (node (node (node (lf 581639) (lf 123155772325984) (lf 581639) (lf 581639)) (node (lf 131953275011216) (lf 954863185017077814) (lf 131953275011216) (lf 131953275011216)) (node (lf 1558297154224209946) (lf 828750302298767380) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227925)) (node (node (lf 1220629) (lf 1008923970718318632) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 8855392030659290234956) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 8560226083593100328986) (lf 61029808136231) (lf 61029808136231)) (lf 3293521)) (node (node (lf 87971467526284) (lf 1080981569856733270) (lf 87971467526284) (lf 87971467526284)) (node (lf 1044949476249731208) (lf 1117015861346893920) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407411962027) (lf 7674728331454972461094) (lf 131407411962027) (lf 131407411962027)) (lf 3383707)) (node (node (lf 57727112241189) (lf 13691240524) (lf 57727112241189) (lf 57727112241189)) (node (lf 101553901350691461298454544) (lf 882806691161735176) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1728691) (lf 13960151120) (lf 1728691) (lf 1728691)) (lf 1035911484024356888))) (node (node (node (lf 1155085) (lf 14227767336) (lf 1155085) (lf 1155085)) (node (lf 105015777091751) (lf 954875283671515212) (lf 105015777091751) (lf 105015777091751)) (node (lf 105784551419033653416149022) (lf 107762072190996) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227941)) (node (node (lf 100615985504407) (lf 1080990361923141672) (lf 100615985504407) (lf 100615985504407)) (node (lf 125908377247941) (lf 1080976069211586636) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394278) (lf 8560145022098342395936) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277151)) (node (node (lf 10671579287) (lf 1080992564973011050) (lf 10671579287) (lf 10671579287)) (node (lf 44535388921925) (lf 7674512142180183867400) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324303) (lf 1044936280029069354) (lf 69826438324303) (lf 69826438324303)) (lf 1523723)) (node (node (lf 102816082665643) (lf 136353804124246) (lf 102816082665643) (lf 102816082665643)) (node (lf 8265082710607389065360) (lf 7674755336560062316552) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16577781943) (lf 7674755369545411149892) (lf 16577781943) (lf 16577781943)) (lf 10201579544))) (node (node (node (lf 81605370723245044590002182) (lf 1035927976698888232) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 136351858475160) (lf 123157785591904) (lf 136351858475160) (lf 136351858475160)) (node (lf 1585320401457250336) (lf 90170020102166) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244337)) (node (node (lf 88520954929289) (lf 16644407416) (lf 88520954929289) (lf 88520954929289)) (node (lf 117661570236615) (lf 8412697199984778100822) (lf 117661570236615) (lf 117661570236615)) (node (lf 66528037642341) (lf 8781397866791225835556) (lf 66528037642341) (lf 66528037642341)) (lf 3457383)) (node (node (lf 123705863938201) (lf 13423296584) (lf 123705863938201) (lf 123705863938201)) (node (lf 114362968211596) (lf 7674539163777948139528) (lf 114362968211596) (lf 114362968211596)) (node (lf 1974385) (lf 108863462883376) (lf 1974385) (lf 1974385)) (lf 963870381587218443)) (node (node (lf 1433647) (lf 128658162139236) (lf 1433647) (lf 1433647)) (node (lf 119861130461395) (lf 6493929530858903093260) (lf 119861130461395) (lf 119861130461395)) (node (lf 2040033) (lf 8781650087062056714310) (lf 2040033) (lf 2040033)) (lf 136349911810088)))) (node (node (node (node (lf 1351817) (lf 1026920781068402742) (lf 1351817) (lf 1351817)) (node (lf 8781505959783715651750) (lf 8412616117599299239990) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609976533143) (lf 7453340366678639755276) (lf 122609976533143) (lf 122609976533143)) (lf 3195149)) (node (node (lf 11879456909) (lf 954875276826345512) (lf 11879456909) (lf 11879456909)) (node (lf 105015844126878) (lf 8855464086054305038408) (lf 105015844126878) (lf 105015844126878)) (node (lf 1603336999258325028) (lf 7674593216869081333786) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342663)) (node (node (lf 102265185861787) (lf 1008918478260535372) (lf 102265185861787) (lf 102265185861787)) (node (lf 128106595147973) (lf 9150593986731289870426) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110461640) (lf 828759099599880230) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3252619)) (node (node (lf 88858040197222780681601030) (lf 131954818023496) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040845519) (lf 7010510420318724866056) (lf 16040845519) (lf 16040845519)) (node (lf 974947) (lf 936856486981271620) (lf 974947) (lf 974947)) (lf 1053965465221333003))) (node (node (node (lf 9740061028098951421958) (lf 1409064) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 12550856883) (lf 8855464076158700388406) (lf 12550856883) (lf 12550856883)) (node (lf 122610245001371) (lf 90169885884436) (lf 122610245001371) (lf 122610245001371)) (lf 3211543)) (node (node (lf 14295441557) (lf 1008926169741606952) (lf 14295441557) (lf 14295441557)) (node (lf 46734412161093) (lf 8412679180088710447180) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118569510) (lf 90170691190816) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3424597)) (node (node (lf 4228128799) (lf 1053962171115716698) (lf 4228128799) (lf 4228128799)) (node (lf 99740291179273090748661770) (lf 9150666049822886068324) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857656139946) (lf 114360350015526) (lf 130857656139946) (lf 130857656139946)) (lf 3506559)) (node (node (lf 26940786647049) (lf 125358553464916) (lf 26940786647049) (lf 26940786647049)) (node (lf 123709085573321) (lf 999900281473581064) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147479) (lf 15973417070) (lf 8121147479) (lf 8121147479)) (lf 12483493912))) (node (node (node (lf 10537279629) (lf 15301640232) (lf 10537279629) (lf 10537279629)) (node (lf 105015642841239) (lf 1080976073238118476) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025162911) (lf 114359142055956) (lf 123710025162911) (lf 123710025162911)) (lf 3227943)) (node (node (lf 100066162573463) (lf 12215222326) (lf 100066162573463) (lf 100066162573463)) (node (lf 1026937276964864197) (lf 8486466160781729382484) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 9076870067985174806694) (lf 8560181050895361425440) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440993)) (node (node (lf 14966579351) (lf 109963377180726) (lf 14966579351) (lf 14966579351)) (node (lf 1495239061920104516) (lf 6051207670890045292552) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192090831) (lf 855785096081817648) (lf 132507192090831) (lf 132507192090831)) (lf 14362001419)) (node (node (lf 102266259734699) (lf 126458467762266) (lf 102266259734699) (lf 102266259734699)) (node (lf 8855446076609772716176) (lf 8560226073697495678984) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 206716307161192) (lf 8560226106682844512324) (lf 206716307161192) (lf 206716307161192)) (lf 8265105198911463276568))) (node (node (node (lf 1433759) (lf 117660227125288) (lf 1433759) (lf 1433759)) (node (lf 105015911276699) (lf 1117019163908309094) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321377) (lf 93468555034646) (lf 15101321377) (lf 15101321377)) (lf 3522871)) (node (node (lf 101715631349909) (lf 954863188104085558) (lf 101715631349909) (lf 101715631349909)) (node (lf 1646665) (lf 8412724221582542372950) (lf 1646665) (lf 1646665)) (node (lf 66527500738601) (lf 855785095276511268) (lf 66527500738601) (lf 66527500738601)) (lf 3457387)) (node (node (lf 1008894837821472912) (lf 14631256154) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 7449747535) (lf 6125039683181291503624) (lf 7449747535) (lf 7449747535)) (node (lf 62129454063665) (lf 8560226095687728234544) (lf 62129454063665) (lf 62129454063665)) (lf 112162668904459)) (node (node (lf 3154468903) (lf 128658296356966) (lf 3154468903) (lf 3154468903)) (node (lf 186922681647124) (lf 8781325796003048243212) (lf 186922681647124) (lf 186922681647124)) (node (lf 3187075) (lf 122059750096976) (lf 3187075) (lf 3187075)) (lf 109962706780232)))) (node (node (node (node (lf 1613965) (lf 1053954473460580428) (lf 1613965) (lf 1613965)) (node (lf 62125695639569) (lf 9150485880549023481910) (lf 62125695639569) (lf 62125695639569)) (node (lf 1108003719927611542) (lf 8781559983183671934988) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162383)) (node (node (lf 14026940553) (lf 1053954470104891432) (lf 14026940553) (lf 14026940553)) (node (lf 516129) (lf 1035937873914544200) (lf 516129) (lf 516129)) (node (lf 127558718603428) (lf 96767358402586) (lf 127558718603428) (lf 127558718603428)) (lf 3195211)) (node (node (lf 88521223397525) (lf 112161729790028) (lf 88521223397525) (lf 88521223397525)) (node (lf 128106595147913) (lf 1026940570264436826) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 855785095410728998) (lf 1925227) (lf 1925227)) (lf 3449251)) (node (node (lf 88859811120685952352403462) (lf 117661435084876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62128917192783) (lf 8560036922513145774088) (lf 62128917192783) (lf 62128917192783)) (node (lf 811059) (lf 936857586492899398) (lf 811059) (lf 811059)) (lf 128651317035019))) (node (node (node (lf 13490069641) (lf 123156845821992) (lf 13490069641) (lf 13490069641)) (node (lf 34638307581975) (lf 918844287629230152) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489179290) (lf 96766955749396) (lf 122060489179290) (lf 122060489179290)) (lf 3424537)) (node (node (lf 47830433718291) (lf 1035951066443415592) (lf 47830433718291) (lf 47830433718291)) (node (lf 11953868503918762827842) (lf 981896877409255500) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 131407143526599) (lf 8560081971703559094304) (lf 131407143526599) (lf 131407143526599)) (lf 3408215)) (node (node (lf 6375596059) (lf 1026943871886327904) (lf 6375596059) (lf 6375596059)) (node (lf 129207314784459) (lf 5534653800828964536328) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856929895) (lf 130853024677926) (lf 62129856929895) (lf 62129856929895)) (lf 1277963)) (node (node (lf 10920940892388331929636) (lf 136353669906516) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 114912724066449) (lf 8191210127429340741640) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523800631) (lf 7674728344649111994430) (lf 8523800631) (lf 8523800631)) (lf 117657945423896))) (node (node (node (lf 112710479126669) (lf 16643981352) (lf 112710479126669) (lf 112710479126669)) (node (lf 9076653869361651925158) (lf 1117009268303659092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008928926708973726) (lf 130851816718356) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3522857)) (node (node (lf 1253401) (lf 14228488276) (lf 1253401) (lf 1253401)) (node (lf 98530627489893313900199942) (lf 8634103163766457532500) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498697) (lf 127554087092256) (lf 57731273498697) (lf 57731273498697)) (lf 3539297)) (node (node (lf 6509830175) (lf 119858981978166) (lf 6509830175) (lf 6509830175)) (node (lf 114912724082885) (lf 82472499068936) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411994831) (lf 12349472816) (lf 131407411994831) (lf 131407411994831)) (lf 15704342535)) (node (node (lf 97318390292645) (lf 14630764634) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933443) (lf 8560289124092278980616) (lf 5704933443) (lf 5704933443)) (node (lf 16712016057) (lf 8560289157077627813956) (lf 16712016057) (lf 16712016057)) (lf 1008889887871205400))) (node (node (node (lf 1140957193) (lf 128655343566888) (lf 1140957193) (lf 1140957193)) (node (lf 104466155454618) (lf 918844283602698312) (lf 104466155454618) (lf 104466155454618)) (node (lf 7181475939) (lf 12349259798) (lf 7181475939) (lf 7181475939)) (lf 3473729)) (node (node (lf 720660063086346376) (lf 112162669690956) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 57729796874311) (lf 9150593984532266614870) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129453998121) (lf 104464611000356) (lf 62129453998121) (lf 62129453998121)) (lf 3342703)) (node (node (lf 2886000675) (lf 15704997994) (lf 2886000675) (lf 2886000675)) (node (lf 6375989319) (lf 87970057289736) (lf 6375989319) (lf 6375989319)) (node (lf 13577312605488242360368) (lf 130853695766576) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 981896874993221643)) (node (node (lf 7449468967) (lf 131957099724906) (lf 7449468967) (lf 7449468967)) (node (lf 14295908500) (lf 7453178237092054122508) (lf 14295908500) (lf 14295908500)) (node (lf 3318163) (lf 8781650092559614853200) (lf 3318163) (lf 3318163)) (lf 13423050824)))) (node (node (node (node (lf 882795696851353736) (lf 981902376980660310) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 97318457409680) (lf 8486421108292781178934) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232909905995) (lf 828744804740546580) (lf 52232909905995) (lf 52232909905995)) (lf 3293455)) (node (node (lf 7674638256168252833928) (lf 1035944469373550632) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4765294659) (lf 8043735291414593568844) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 8560172040397571784730) (lf 1892455) (lf 1892455)) (lf 3457357)) (node (node (lf 720662262378037388) (lf 116559776301140) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 936859236700815496) (lf 8486529217773582450784) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1630363545428901930) (lf 1071957877524906022) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3187075)) (node (node (lf 15436529831) (lf 126457528238156) (lf 15436529831) (lf 15436529831)) (node (lf 62127843418129) (lf 96766150443016) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023635) (lf 936859785516154954) (lf 2023635) (lf 2023635)) (lf 85772108546072))) (node (node (node (lf 106507) (lf 12214255656) (lf 106507) (lf 106507)) (node (lf 11437512780695877238806) (lf 1026930678686318664) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690034775) (lf 1044936278552674324) (lf 53332690034775) (lf 53332690034775)) (lf 3244315)) (node (node (lf 84023517438318590189256710) (lf 1053967664244621352) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13758963909) (lf 8855464088253328293964) (lf 13758963909) (lf 13758963909)) (node (lf 135805726941351) (lf 999900283084193824) (lf 135805726941351) (lf 135805726941351)) (lf 3391835)) (node (node (lf 10805829787) (lf 1080989266438127716) (lf 10805829787) (lf 10805829787)) (node (lf 1053962173398221003) (lf 7674476113383164837896) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 62129856897071) (lf 7305703380186586021930) (lf 62129856897071) (lf 62129856897071)) (lf 1409031)) (node (node (lf 1342097980609806346) (lf 125358687682646) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 132506252353737) (lf 107761266884616) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712130791) (lf 122058542137406) (lf 16712130791) (lf 16712130791)) (lf 126454038577176))) (node (node (node (lf 13758734477) (lf 963870381587218472) (lf 13758734477) (lf 13758734477)) (node (lf 9076653868811560468630) (lf 1117012566838542426) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332689952801) (lf 7674566193072293806102) (lf 53332689952801) (lf 53332689952801)) (lf 3260715)) (node (node (lf 18143619751945) (lf 15302230116) (lf 18143619751945) (lf 18143619751945)) (node (lf 118211393167559) (lf 1035944470984310868) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454243881) (lf 7674593222366639472676) (lf 62129454243881) (lf 62129454243881)) (lf 3457381)) (node (node (lf 10625756950164884619280) (lf 128655075131446) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 114362968260804) (lf 6272586614173472079880) (lf 114362968260804) (lf 114362968260804)) (node (lf 8855513644349823500462) (lf 104465416306736) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 16643981323)) (node (node (lf 96768634470564) (lf 131956428636256) (lf 96768634470564) (lf 96768634470564)) (node (lf 6107586579) (lf 7674512144379207122956) (lf 6107586579) (lf 6107586579)) (node (lf 1720444884563640382) (lf 8781587036667273412678) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 117658213859368))) (node (node (node (lf 2214731785) (lf 954873077803057192) (lf 2214731785) (lf 2214731785)) (node (lf 4228309039) (lf 8265105225299742343240) (lf 4228309039) (lf 4228309039)) (node (lf 15504023779) (lf 8560172038198548529174) (lf 15504023779) (lf 15504023779)) (lf 3178821)) (node (node (lf 828750302635262088) (lf 131953878990960) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 44535120437257) (lf 9150621006130030886998) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608659657) (lf 114360215797796) (lf 128108608659657) (lf 128108608659657)) (lf 3457393)) (node (node (lf 1315106069458231330) (lf 112163608428616) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 14027448519) (lf 828752500516749320) (lf 14027448519) (lf 14027448519)) (node (lf 16175194321) (lf 909831590682116158) (lf 16175194321) (lf 16175194321)) (lf 112158642372619)) (node (node (lf 12819243183) (lf 16107159664) (lf 12819243183) (lf 12819243183)) (node (lf 1761367) (lf 7453250294686092181516) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 130857453863016) (lf 3547567) (lf 3547567)) (lf 14631010394))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16107405424) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 12819226791) (lf 981886985562701878) (lf 12819226791) (lf 12819226791)) (node (lf 122609976631495) (lf 936849886958714892) (lf 122609976631495) (lf 122609976631495)) (lf 3260681)) (node (node (lf 5436219409) (lf 1080973869248479272) (lf 5436219409) (lf 5436219409)) (node (lf 105015911309471) (lf 8486511190180933402696) (lf 105015911309471) (lf 105015911309471)) (node (lf 57731139018789) (lf 122055857782806) (lf 57731139018789) (lf 57731139018789)) (lf 3227975)) (node (node (lf 120407194837147) (lf 1035937877001551944) (lf 120407194837147) (lf 120407194837147)) (node (lf 12101532530700077023240) (lf 8412724223781565628506) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 132506789388489) (lf 130852890460196) (lf 132506789388489) (lf 132506789388489)) (lf 3391859)) (node (node (lf 56627600613411) (lf 125357748158536) (lf 56627600613411) (lf 56627600613411)) (node (lf 16040714443) (lf 8781388844198808289288) (lf 16040714443) (lf 16040714443)) (node (lf 132506789224625) (lf 1071961177267748926) (lf 132506789224625) (lf 132506789224625)) (lf 1026940568519524363))) (node (node (node (lf 1122313) (lf 1035953269090599012) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 9150548930943806783542) (lf 1466419) (lf 1466419)) (node (lf 1558295504352788506) (lf 7674566191972782178324) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3277077)) (node (node (lf 151734215417874) (lf 1026938369496236072) (lf 151734215417874) (lf 151734215417874)) (node (lf 55530236715075) (lf 9150539935839179931724) (lf 55530236715075) (lf 55530236715075)) (node (lf 108203214782563847118798918) (lf 8781587012478017601562) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342673)) (node (node (lf 1302559) (lf 117659287928918) (lf 1302559) (lf 1302559)) (node (lf 1663051) (lf 8855473108646722584676) (lf 1663051) (lf 1663051)) (node (lf 131407411765419) (lf 107763280150566) (lf 131407411765419) (lf 131407411765419)) (lf 3408255)) (node (node (lf 26940786663433) (lf 117661971955796) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912858317001) (lf 891813890416492552) (lf 114912858317001) (lf 114912858317001)) (node (lf 135255098540210) (lf 1044949475108126800) (lf 135255098540210) (lf 135255098540210)) (lf 11543969816))) (node (node (node (lf 147335631970314) (lf 14362001448) (lf 147335631970314) (lf 147335631970314)) (node (lf 105015777091735) (lf 963882482926272588) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025195735) (lf 8560172037099036901396) (lf 123710025195735) (lf 123710025195735)) (lf 3309861)) (node (node (lf 118208171548823) (lf 1117019159478976552) (lf 118208171548823) (lf 118208171548823)) (node (lf 14295867589) (lf 1117004866230616140) (lf 14295867589) (lf 14295867589)) (node (lf 8781695141208057757862) (lf 7305793446681575456800) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3318163)) (node (node (lf 12819095707) (lf 1117021361992040554) (lf 12819095707) (lf 12819095707)) (node (lf 44535388921869) (lf 81372987424776) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438291503) (lf 104465013653546) (lf 69826438291503) (lf 69826438291503)) (lf 13690830855)) (node (node (lf 129204361732267) (lf 14362329174) (lf 129204361732267) (lf 129204361732267)) (node (lf 8855378520966094717072) (lf 8560199052099731406856) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16577650871) (lf 8560199085085080240196) (lf 16577650871) (lf 16577650871)) (lf 8412616101106624823320))) (node (node (node (lf 1302673) (lf 100064014286888) (lf 1302673) (lf 1302673)) (node (lf 136351858475160) (lf 1035953271103864932) (lf 136351858475160) (lf 136351858475160)) (node (lf 193520556703776) (lf 7674593214670058078230) (lf 193520556703776) (lf 193520556703776)) (lf 3309873)) (node (node (lf 101715631349911) (lf 1409150) (lf 101715631349911) (lf 101715631349911)) (node (lf 126457663258823) (lf 8486484176279750525014) (lf 126457663258823) (lf 126457663258823)) (node (lf 62129454227529) (lf 828759099465662500) (lf 62129454227529) (lf 62129454227529)) (lf 3359083)) (node (node (lf 123705863938193) (lf 13691732044) (lf 123705863938193) (lf 123705863938193)) (node (lf 5436465227) (lf 8559982879317617229832) (lf 5436465227) (lf 5436465227)) (node (lf 62129856913489) (lf 7674755358550294872112) (lf 62129856913489) (lf 62129856913489)) (lf 1008906378532012043)) (node (node (lf 3288719403) (lf 131956697071716) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 7231799293808627335180) (lf 1744981) (lf 1744981)) (node (lf 1974497) (lf 8191291228506517274698) (lf 1974497) (lf 1974497)) (lf 10470015016)))) (node (node (node (node (lf 1613961) (lf 1116992773615976502) (lf 1613961) (lf 1613961)) (node (lf 1450033) (lf 8486403093894271664182) (lf 1450033) (lf 1450033)) (node (lf 1108007568553951430) (lf 107761535320076) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3244301)) (node (node (lf 14026940557) (lf 963882476215304232) (lf 14026940557) (lf 14026940557)) (node (lf 105015575691422) (lf 9150611991234194735176) (lf 105015575691422) (lf 105015575691422)) (node (lf 1603338648727093284) (lf 91269800181786) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3424585)) (node (node (lf 119857371906203) (lf 1053954474534322252) (lf 119857371906203) (lf 119857371906203)) (node (lf 110514274869385) (lf 8486529214475047567450) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117020816129425608) (lf 7010555472807673069606) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3375481)) (node (node (lf 88859811084653856798556166) (lf 136352864600136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092566125297862) (lf 7674593206973476683784) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974931) (lf 13154844740) (lf 974931) (lf 974931)) (lf 1080987063388209163))) (node (node (node (lf 9740205143287027277830) (lf 116559775957032) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12483739827) (lf 1026920779055136822) (lf 12483739827) (lf 12483739827)) (node (lf 120410684874907) (lf 7674593213570546450452) (lf 120410684874907) (lf 120410684874907)) (lf 3227927)) (node (node (lf 14295474325) (lf 1026940568519524392) (lf 14295474325) (lf 14295474325)) (node (lf 55530505183301) (lf 8634040108973627719756) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777095) (lf 8560027928508030550048) (lf 131407277777095) (lf 131407277777095)) (lf 3473749)) (node (node (lf 6375612447) (lf 1080983768879988826) (lf 6375612447) (lf 6375612447)) (node (lf 99740291233317385788735498) (lf 1080989263351119972) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130857655943338) (lf 8191291208715307974694) (lf 130857655943338) (lf 130857655943338)) (lf 10200743943)) (node (node (lf 57727649128485) (lf 126458065109076) (lf 57727649128485) (lf 57727649128485)) (node (lf 132505178595529) (lf 1044936277747367944) (lf 132505178595529) (lf 132505178595529)) (node (lf 8121147447) (lf 1044957171689521246) (lf 8121147447) (lf 8121147447)) (lf 109961363914776))) (node (node (node (lf 11611021453) (lf 15435874344) (lf 11611021453) (lf 11611021453)) (node (lf 100617327796375) (lf 1117004870257147980) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245099727) (lf 8191291198819703324692) (lf 122610245099727) (lf 122610245099727)) (lf 3309863)) (node (node (lf 117658348617879) (lf 1523884) (lf 117658348617879) (lf 117658348617879)) (node (lf 1630279) (lf 8634040113371674230868) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 114359947362336) (lf 1908841) (lf 1908841)) (lf 3473761)) (node (node (lf 14966841503) (lf 112162400469046) (lf 14966841503) (lf 14966841503)) (node (lf 1495239061920104460) (lf 6124994647185017716744) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192090799) (lf 882806693846089776) (lf 132507192090799) (lf 132507192090799)) (lf 14630469643)) (node (node (lf 128654538801323) (lf 128657491050586) (lf 128654538801323) (lf 128654538801323)) (node (lf 1728595) (lf 122054918258696) (lf 1728595) (lf 1728595)) (node (lf 25233924214) (lf 122058944790596) (lf 25233924214) (lf 25233924214)) (lf 963853891597418520))) (node (node (node (lf 1695903) (lf 119859250413608) (lf 1695903) (lf 1695903)) (node (lf 105015911211163) (lf 8265060189303468556360) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709957996704) (lf 7674638250666331865110) (lf 123709957996704) (lf 123709957996704)) (lf 3350935)) (node (node (lf 101715094446217) (lf 1008906383632629814) (lf 101715094446217) (lf 101715094446217)) (node (lf 44535120453701) (lf 8486511197877514797142) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731139051561) (lf 12349374500) (lf 57731139051561) (lf 57731139051561)) (lf 3506539)) (node (node (lf 1008894837687255184) (lf 15033909344) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5302214727) (lf 7231844327605877866504) (lf 5302214727) (lf 5302214727)) (node (lf 1657386792662138960) (lf 8781587024572645507120) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 116560715481099)) (node (node (lf 4228243499) (lf 131956831289446) (lf 4228243499) (lf 4228243499)) (node (lf 1531270608053633044) (lf 6125012663782550487052) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227907) (lf 127557308317776) (lf 3227907) (lf 3227907)) (lf 131952939335792)))) (node (node (node (node (lf 1351829) (lf 112160656048204) (lf 1351829) (lf 1351829)) (node (lf 11216124826914795094032) (lf 900819989488533558) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1108007568553853078) (lf 122055186694156) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3211535)) (node (node (lf 11879587985) (lf 1080976068271767592) (lf 11879587985) (lf 11879587985)) (node (lf 4228259873) (lf 9150666034429723279432) (lf 4228259873) (lf 4228259873)) (node (lf 1044961022799544484) (lf 12349292570) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3244363)) (node (node (lf 88521223397517) (lf 963886880033259604) (lf 88521223397517) (lf 88521223397517)) (node (lf 128106595131529) (lf 1035947769519194202) (lf 128106595131529) (lf 128106595131529)) (node (lf 61030076604459) (lf 12349390886) (lf 61030076604459) (lf 61030076604459)) (lf 3473785)) (node (node (lf 127005875364007) (lf 119860458373196) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750395977) (lf 8781397851398063046664) (lf 53331750395977) (lf 53331750395977)) (node (lf 679987) (lf 13289062470) (lf 679987) (lf 679987)) (lf 131949851967499))) (node (node (node (lf 13490135177) (lf 125355869110312) (lf 13490135177) (lf 13490135177)) (node (lf 11437260579116744491030) (lf 963880283903017032) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 120410617757850) (lf 8191147083631627206676) (lf 120410617757850) (lf 120410617757850)) (lf 3490073)) (node (node (lf 47832447000599) (lf 1080987063388209192) (lf 47832447000599) (lf 47832447000599)) (node (lf 11953940561512800755778) (lf 8634085144969901506636) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 131407143526567) (lf 855785095008075808) (lf 131407143526567) (lf 131407143526567)) (lf 3424599)) (node (node (lf 4228112407) (lf 1035951071141085280) (lf 4228112407) (lf 4228112407)) (node (lf 129207314800843) (lf 5682227753418909384712) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826572574827) (lf 8560289140584953397286) (lf 69826572574827) (lf 69826572574827)) (lf 116558702215179)) (node (node (lf 10920940892388331929608) (lf 14228111444) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 132506252353741) (lf 8560145008904202862600) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986798679) (lf 107764890763326) (lf 7986798679) (lf 7986798679)) (lf 119856968712216))) (node (node (node (lf 112711552868493) (lf 1032232) (lf 112711552868493) (lf 112711552868493)) (node (lf 9076653869361651925142) (lf 1008923976758198358) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008928926708908190) (lf 8781695095570539806740) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162411)) (node (node (lf 18143619768341) (lf 14362706006) (lf 18143619768341) (lf 18143619768341)) (node (lf 98531217785703672605851654) (lf 9150611997831264501844) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498665) (lf 8781695102167609573408) (lf 57731273498665) (lf 57731273498665)) (lf 3375461)) (node (node (lf 53328528744465) (lf 123157516910646) (lf 53328528744465) (lf 53328528744465)) (node (lf 114912724082829) (lf 8559964864919107715080) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411994799) (lf 999900284157935664) (lf 131407411994799) (lf 131407411994799)) (lf 15704342539)) (node (node (lf 97318390292621) (lf 125359358771296) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933395) (lf 8781695088973470040072) (lf 5704933395) (lf 5704933395)) (node (lf 136905708339384) (lf 7674755370644922777670) (lf 136905708339384) (lf 136905708339384)) (lf 8486529178191163850776))) (node (node (node (lf 2214731789) (lf 131953878499368) (lf 2214731789) (lf 2214731789)) (node (lf 104466155389082) (lf 8486457146985404858440) (lf 104466155389082) (lf 104466155389082)) (node (lf 6778806339) (lf 7453367393773962166294) (lf 6778806339) (lf 6778806339)) (lf 3506497)) (node (node (lf 828750302635278484) (lf 119859251085402) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 44535120453641) (lf 8486529212276024311894) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500509225) (lf 8191210142822503530532) (lf 66527500509225) (lf 66527500509225)) (lf 3375473)) (node (node (lf 1351717) (lf 16107651184) (lf 1351717) (lf 1351717)) (node (lf 7449731143) (lf 8560009900915381501960) (lf 7449731143) (lf 7449731143)) (node (lf 1657386792259289136) (lf 8560289146082511536176) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 1008918473160097803)) (node (node (lf 7449600047) (lf 136355146301546) (lf 7449600047) (lf 7449600047)) (node (lf 117112082825364) (lf 8781343810401557757964) (lf 117112082825364) (lf 117112082825364)) (node (lf 3449251) (lf 8781695128555888640080) (lf 3449251) (lf 3449251)) (lf 13691486284)))) (node (node (node (node (lf 73735) (lf 1008923974744932438) (lf 73735) (lf 73735)) (node (lf 131953275027628) (lf 8855355989767643299894) (lf 131953275027628) (lf 131953275027628)) (node (lf 52232909840411) (lf 7674521155976508391444) (lf 52232909840411) (lf 52232909840411)) (lf 3326223)) (node (node (lf 1543675923) (lf 1053958868151468072) (lf 1543675923) (lf 1543675923)) (node (lf 5033730115) (lf 8412670172889455689804) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 7674755346455666966554) (lf 61029942616135) (lf 61029942616135)) (lf 3490125)) (node (node (lf 87971467575444) (lf 981902378054402134) (lf 87971467575444) (lf 87971467575444)) (node (lf 8560226109437932765320) (lf 1026943868799320160) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1630361895557480490) (lf 104464745218086) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3219847)) (node (node (lf 126456052433063) (lf 128656551526476) (lf 126456052433063) (lf 126456052433063)) (node (lf 62128917192777) (lf 8191147077034557440008) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023603) (lf 13557497930) (lf 2023603) (lf 2023603)) (lf 94568200863768))) (node (node (node (lf 221195) (lf 1523752) (lf 221195) (lf 221195)) (node (lf 11437512784544503480342) (lf 1053952276450590792) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825498701915) (lf 8560145015501272629268) (lf 69825498701915) (lf 69825498701915)) (lf 3277083)) (node (node (lf 84023517546404981246148614) (lf 1080989262411497512) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 125908377215173) (lf 9150611993433217990732) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143297191) (lf 1044936279357980704) (lf 131407143297191) (lf 131407143297191)) (lf 3440987)) (node (node (lf 10805829783) (lf 125355869323364) (lf 10805829783) (lf 10805829783)) (node (lf 128657491853515) (lf 6272559592575707807752) (lf 128657491853515) (lf 128657491853515)) (node (lf 69826572574799) (lf 855785095679164458) (lf 69826572574799) (lf 69826572574799)) (lf 1409035)) (node (node (lf 10994736874783047434250) (lf 126458199326806) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 123709085524113) (lf 8191237149027105013768) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130775) (lf 127556100358206) (lf 16712130775) (lf 16712130775)) (lf 128653061865496))) (node (node (node (lf 112711552966797) (lf 981884780365135912) (lf 112711552966797) (lf 112711552966797)) (node (lf 136901614297241) (lf 1035951072080609376) (lf 136901614297241) (lf 136901614297241)) (node (lf 193520556818512) (lf 87970996813846) (lf 193520556818512) (lf 193520556818512)) (lf 3309867)) (node (node (lf 1261025489527685140) (lf 15436447846) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 127007486189767) (lf 1053958869493825620) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500755017) (lf 91270471270436) (lf 66527500755017) (lf 66527500755017)) (lf 3506533)) (node (node (lf 88521357631641) (lf 131953610063926) (lf 88521357631641) (lf 88521357631641)) (node (lf 936861435992506508) (lf 6493947543058389352456) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1080995317913600174) (lf 8560145030894435418160) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 1032203)) (node (node (lf 96768634470540) (lf 136354475212896) (lf 96768634470540) (lf 96768634470540)) (node (lf 14430150867) (lf 81373255860236) (lf 14430150867) (lf 14430150867)) (node (lf 1720444884563509310) (lf 122059079008326) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 123155772080168))) (node (node (node (lf 3288473609) (lf 981894675969933352) (lf 3288473609) (lf 3288473609)) (node (lf 8523341879) (lf 963880279876485192) (lf 8523341879) (lf 8523341879)) (node (lf 15772459235) (lf 7674755344256643710998) (lf 15772459235) (lf 15772459235)) (lf 3195205)) (node (node (lf 1269787) (lf 918844286689706056) (lf 1269787) (lf 1269787)) (node (lf 57729259970569) (lf 1035945570495938646) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803303) (lf 8191291207615796346916) (lf 136905372803303) (lf 136905372803303)) (lf 3482023)) (node (node (lf 160535408844834) (lf 116561655005256) (lf 160535408844834) (lf 160535408844834)) (node (lf 14966989007) (lf 7674584199774221926408) (lf 14966989007) (lf 14966989007)) (node (lf 16175194289) (lf 936853188446388286) (lf 16175194289) (lf 16175194289)) (lf 116556688949255)) (node (node (lf 16040468655) (lf 16644030584) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 93467883945996) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 8781695136252470034526) (lf 3383707) (lf 3383707)) (lf 15033663584))))))
set_option maxRecDepth 524288 in
private def p31631 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ac78741bf83da06fa018c01f006100b600f802c805f007c0174101807e04020c6c0230319040e01f810285af009416b4047807a011a196c04306590b5601282d485b7009416d42d9804a0b620c8c023032106560118194831f008c0c741938046064a061c021018502f601080bc817f008405f40c18042030205dc02101750cae021832a809700f402541c38082070a197c043065d070602081c08dc71c5438446db8e2a1b8a35bc7150d6d1a3e38a868e8cd71c5433546358e2a18d2369c7150db51a6e390869a8bdf1c342f746458e1a1912312c70d0c4919ee38e8ef28bd71c742f546798cf619e232ac67b0ca918e633d86388da31b4c36846c38da61b0a35cc6d30d711ac636986b08d3f1b4c34f46938da61a4a376c6ff0dd91b9637f86e48d3b1bfc34e46918dfe1a4236ec6ff0db917c639285f08dcf1c9437346e18e4a1b82337c66f0de91a9e33786a68d8f1b1c37946478d8e191a362c6f10d8919fe38f867e8c871c7c32145998e1616622f8c7050b31001e2f880068bdf17bc00345eb8bd6001a74cc0231d313c5e0948f169d83038c7604f1b84163b1278cc13f01ce033278bc03f0142040275fc07f1d7d3c5609f80cc9e2703541304f1188ae116432ec3e3086d18fe32e863e923f02641e34003826e000a327c441123d17ce00385f30c9d3c3e04f80d701753c260a48f089e1b04fc0394f0b818e105275ac2e10829186e17a8eb48ac708142b140658c360192784c09b1d730dfc03940499d720122783c0a70c4f1bc431343a38ad60e8a782c6830c013c0e31d86849d3307b474c4f018d0a1a5638f86948c2b07e403945ed803e01942f686149dff086c0394eaf80ca3abc05e4efd811a3bee0fd80729df301ac1114ef78c0a196a350c6a107453bd600a835c8c3b1874032461f8c3e0192779c61500c93a6e74d818e8e0f1c8438385989de3161c1114eef803e068c01646658c0a1992752c01f05fe00ba1d2c45d0749000e00f8eef0d8e193c0c680031d493bbe00f860900593bb6317863c8cbf1b1c32f4eeb80e20f2a340c70d0d013ba62bd8e2a8d1b19bc3464eb99d72019230bc61700c93b9e046821c8c1f18143074ee587b210f42114ee3887a2c7a770c1fd05193b7e1e983ea837b01040de4edd836a194c38b465d8de21972309c6a70cde184a76dc65f0d8e184276cc08d03b208722f9c6c70be5194e37f86529d270f4c74945fb8bf61ac276bc1fb03313b561e684609da716a42e64ed18e4e1af639086bc9d9f1184766c3cd0b9d1c4e38a87129d971ae4369872c8d571c843554ec98b6611042ef4291828e0a42763c4d31c391c8e39287231d113b161c080729d870e3422b4ec18296091c06646578e3a195a326c70d0c99190632086058e1a181275fc023034e00b2306c71f0c193ace70786d6837f010401181751d6606fc75ec64b0cb31c7c32c4ebb80463aca75cc6150e3a182a75bc0090016048a324c6490bdb17b430080308c3318640324eb580ca0b5c30c86878e1a1a1a759c175031d198e306871f0cc53ac61bd80728ccf199c032462f8e1a18ba757c62f0e1a1862333c61b0c6202ea2fac5f50ccd18ae38e862a9d2f00b40328e970c013ab6103824503313aae378863e9d433a843244ea98e3a192231dc71f0c751a0e38e86829d3f019431d871f0c2d187674f861c9d4f019c10e4ea5817600b4751c62b1d431c7430046238e3e188a74fc18d0bea193a74ec7270dd31c843744e9b8c9e01942fa861c9d3305d40c64e978e3a185274ac20703351bf639585710bf317e437e4e159c22172a145c5a91c290a26145806d0511394e1cf84f11ca519b615c83f28bfb17f43364e9387da3a4635885cf0bf717ec38c45ff8bfe1c8a747c0c904b13a3602a83649d1716ac26f85ca9d1316a42ef45ff8bfe1c3c2e745b78b6e0b442004e8780e21162742c5a90b9d3a0e23083d10d9a3a0635683ec927b084c49e4e7f8b6a177a73ec6c908c119a639286689cf7117c73cc6ab0e421b2a73bc3d9084539d61ef8e7381560fd2738c3d307d9377629c82d11bb939be05b823a8e131c242cc46ad8e2a1ab231bc5fb0c6d39b635486bb8e4a1aea735c6bb0e4a1c3a734c097043917de2fb866b0475399e20086a90d671c943594e65839e09da731c205039d39862dd8e5f816e100a72ec2030399396e10081ce9cb30b141ae4e578bb615bc72ac7230e4a1bda729c5cb1ca3117c1e6c7130e2a1b321e1c3c300d60f32727c5b504fe08e2726c3d107d5392e13a82791c93080c0e74e4787060d02722c88d154e13b454f4e4397920bd45e14e4180ce01ac22b4e3f85ce170c1724e3d8d1218c637886309c770e0c1724e39870a0d0271bc38d00e538d62cd85a1082538ce2de85d682df10fc231416982de019c0b44e3186fe0f2a717c2231c5b01b40b54e2b812e088a714c1ff0ac1105e1c183388823105c2ce84109c4f0dfc1e5806708ad11561be830b05cd114e22a806f08a538960a1846b06fe115a711c3551c430dec19c4e1f86fa0c4c1724e1d8b9a122c70dc7110db31c8436c4e198b4a16740a2814704ad0efe1948426875b0eb41df80729c2f16a426484cd099e14cc70ac5cd1c271774708c70f1c1f1c943914e0d8b5a173a705c5a10b3a13242618e0984120662703c5af0b9d381621e8e0387b21082700c1890369) (ReplayFast.packedGroup 6 0x18242fa8ca91929197e0168c95034e323a31dc23101aa03b42d2859f01ce104c20a86110546007c2d181410e1a0e2459b8605008a181c2fe863b02821c347968c9f1922329c1478517040e07f4646871f192518ee022860d81da048a303c1410cbd007e03a801f007a05041c48b370e1a168c1fe8131014602f431686310c7618343038103005e106c17685fd166a2d345a7828f03ca07f40328d6706e635ba5a7c0a3026200f45a74b4d814604c401e8b4d169f40846258c3318aa07c42364b4d80ea028c09880bd0c62181c01681a720423ab46174b3580ea11ac79883c488db02041b38eae854711b459a82a2966f080c0394b3581aa0ff4322c0a3203d17f62968e4688db08c42d2859f01ce104c308841501da03c42368207033111b67a1826b04620504302870d01aa11b432f864503fa17f2236c26b0282181438683890b4614b4236464597e22fcc59b8bf717de408c38f460584da0a222fec2310b33050414742a3828216942cf80e70826184420a8389054616645f281fd00e516662cf85a501ce1054209838902823d940fe8c70854708c43088605051108ee00f81a71d7e05d430086571d523aec2dc823b0bfa070c020851508f6391c640851718b2166405082a30bd518160a0870d04da09ac2cf85a501ce1054209838901da03c406a81411e6a07941038b3518da03545a8801316b2196c3028be1169e2d340d0864497c33afc6344b598386406c0ba8c6296a3167c2d2841508260e2428a846d96a211b47884b518712391c19d844700b605aa59acb3517da2f8c5f08ebf02ea180432b81c30a2a145c5f48e470cbf111c091816a8c2305041188069051d07060f38b510382197c308804696a314547238d2716b2145c5a84d279a4e4096301860d008d408e28a85171c8e2fd2757c0211d5d408604f901f8262040477680bc995332a42b58217034e3ab46474d279d7e00bc01682fd035a066466f801b1a4d40762e285a6a037079c0b981c2a0330ddc24f82d68cc7198c10b501780e2066a80ac14501a5404e1c182e6a02309bc72e500f8a36403613d900b837609ca112c6c30e5a1b0437685370a3216342ed421f844a01a410f5009845a09ca803c05f02494016802900710aa13a44f4500789e61394426500593f6214c27689e6a0073ff422086a92003383c2ed4fff88e6122a7fec3d107d93fd61e88ff49ff711047648ff988c23fde368872c9feb3b241f68ff38d5a1ca27f8c4ed0b953fbe2d48e929fdb0f8c2194feb8a6e17727f4c2b907f53f9e1f985a109253f961f0866c9fc7080c1474fe187c20fca7efc38d0ac13f7604783c89fb712247ecc6d30dd53f5e21f84609fab0f841fa4fd3866a3d427e8c6ab0db212242c983ea9f9f0acc1a84fcd87a21aac1f54fcb87c20fe27e4c50709253e1602f8f849f8f017c7e2c10902453f0e2e382569f473e8c28e4fc187be0fda7dfc44108c13ef615f83fa9f7710ec2ed4fb98dda147a7dbc5a11f6b12547d9c01b09253ec61ef83f49f5f10ec7444fad858a12627d5c5c70192095a7d4c1c904f1147629b851c9f4f11fc2954fa5866a10c27d1c6e70d313e8635584411f3f1b2c22f4f9d854a0fca7cdc5c70192104a7ccc10908653e5e21f84249f2b1c642e74e8187a63a0435f4f9384060a327c8c7110b9d3e3e0ac84669f1b0a942444f8b815e0fe27c4c39108bd3e1e1f683eb014a0a947c2c12506ca054c1c884669f070f842184eff84323bfa7c0c16702c201ca7bfc3d908513df60e4852c9ef711fc24a4f79839209ca7bbc69d0d813dd6021803d069d3dce02180411ed13dc62e58f6f8e261baa1a7c39b069d3db67728f6b8d7e1c4c2e74f6988ea147a7b3c3d3084d0a46101826f05213d9604580729e5b02647964f638c1a1a12782c2d71e0a00c275cc14301323ae27b0c02100ee011c378862b0c153d7e03f81b305fe00c27aec4810a553d6e17982d71e0a00ba7acc2f31ac53d5e0ff8581070215727aac44f07c610c27a9c145021910ae215810e8e3f01fc0d381ed02ea1c7a7a8c3e3088e10c27a7c13d022a043238ec1ed02ea1c727a6c07b0696012a30ec03f004607cc099861c9bcf04fc0b64dd9828205b26ebcdd906d60dd46eb4dd99bce0da46ec44bb896a12ec2d34f4b801204727a4cea1031d3d1e1be82e69e8b0f7c1f94f4384620a227a0c6e30d7e1082734c1fd1cd13cfe1e984209d4f01b47534f3d82e23bbc750818c9de3026c7784f3b829601ca79cc1fd0439183e307804a9e6f053c0394f35828201ca799c47f09253cc61a1804a9e5f179c1114f2d88d605aa795c28d1c6f0a3c11682788e17053c71b417d82e6070c385817c9e530f7c3364f27853a0b52792c54d00e53c6e0a58f1a9e470e343134e37841638da320c48109910576320815c9e430e241724f1f80ea1c7278ec6bb0d92117a787c37d05c93bde1be83c48d4319ec350462784161582003c627000d18fe080863f03853bce7508e989db70e2c173464582ea079c0e1865b0c8a05ea74dc29d05ad38be1be82ea8e4b052c066472188e6387238fc1c31dee00b238ec0470e2b3b6c0e1470d84160a3a385c6450cb51c26368845e8e0b02641e2425b84b6033a37fc3d3055a0faa12dc5c704a9094e129859f04b5012601e80488deb008c74d4649804a19221d2c36b07491bce04b8e2e8de3)) (q (ReplayFast.packedGroup 6 0x42962688ffe9cc709fc73f46f180421bc2215c149085514962928e62a14708040e65097802a425a850c47b0a3d19262528648a13f164c213509d821210d284dc109213310cc2d28278a12f00447e5833ea12b0e34849c20500e542461cd845e8bf717ec706508f821241c2846c22d04a9422e369848a8d3f1a7c380508983f6067a843cf6f0b9d42162d184c8a10715dc2c885d080c3023c0304f05870e0814293855c8c933c143245081871a41fe0a78456832b05d40ca507d8566181a63dc3d108092d4e5a98baa981f332463d8f61181d41de2739076a08b171423e84c29c874114721507b8126088a825cbd1208b412c8225079a0ee2a3c2798880a0ef13d427888c0a0eb0acc158887aa0e7123c63c8570a0e30f842194e158b5238542ed506f895e3b6a812c075204a00b2836c385085a115a797c0971e5e05b22adc14b051d15662ac80710ab516560e481dc847314e42ee87290cd61b6c11c8595095141ae77681029e6316ac2398f310b9941a63658466a0cf0f3c1f550658bfe176a1e2c3630789188e3018623014d418e36886769a8736c46d085171a8541861e88f958b5a100435c8f94a0bf171c12e505d8c4a18f2182c5cb0d260c120aec0db02ba00b282dc47d0925416638b85d0a0af05c40c650558a72129a829c53904fe2d0a828c2f71b49413e6e182ff1bc1413617982f91ba1412e17b82f91bdd1bd60ba86f49e7b068c79e50498e3e3b4a59ecbc506922cf2823c1090d013bbe0ae8eeea08b376c1808de0a087172c2f8870ea08311f424a502d8b42166c20a4b95a05a2e52349c6930e31132e289851108fa1262263c4cb0b36131a81fc2f31b1940f62e8903b8bf6393281cc5a90bb540de19a852aa06b017c1b250338da21182818cc5b174d3c160028f049eb709fc6c14de382a603ca6c4c2b70cfe180a69cc4730911316e17b82fd1b11309614e8f5a8ccb06840d18b9c842f199410b4c1d98ca2e0406d8cac96a72d4c06d80dd18392d4e61280d918b52d165a980d7168934ae6f18d371a56127c69c4de3a062378c2508de4a063128c2528dfea003400436447098e12177a817c5db0e131c24396502d83422e82815c109023d40a611a8cc4983f036c06e8c1e99bb075410e4b7f99ba06ac5bf5027834e068c673427d84fa08e25e6c1a31799408e23e84c89f3f35bc7cf50218d661b22294c5270a52130a324c649031d1a5e0e98681845a09d2195c17103ea063a15ac367068a0cac15a86810d2d407e259819aa037155424084c2818704c405180c2832b07b40ca4661826e030a30bc3311ea9085601284a5037f010c28b8175037e070c33086590cde185c10a85489e930e1c291833a9e871bb43604f318e221b642444f2d8b56172a780c3df1d7f171c2d34e2f864238bc1924ebb85623ad623a84889d4b171c2094ea3855e13ac2444e6f82822cda712c43f1c4a164c2c785191d3a176a712c43f044a324a6b7c4e71acf0ac47e843e98b260fa42464d27866a0d8a635c47d18d532a62e3840e994f0ccc1b04c9f8a6e325623a8fdb0a31324e21f8420992314d423d8518991f017c0ef4c8d841e15c2640c177091531e636986fa98df062468d4c6d9e9200c2635c4fd09252fae1cc856e97cf31ac5f5834517cd31ae1a3834918f1319e70785dc98c71ac41f54c598652381262ac5330bb9312e2768e1c9867170c75a4c2f88ea122a5fbc4f30b992fce194851897df0ca42104bed8b7639ba5f2c3290a3d2f8e1f0843697c317e42b745f78bee1ca25ecc7191c0d2da621f84228c1f183c0174b638dc61ca25afc20103352d7617f81b1090e22025adcea51d4602ea446c1fb033521f644d888d055e21f25acc43d16a31af43658460969f116403383c8865f0dbc15082db1e020cba5a6c1f3027618625a5c1a302e205ea5a1c5b10bb92d0604b8f34967f025c59ac14300e51c8e6c782fd1b491c7e391870e8e2b11d470e469587a6108a32fc4e5091e18ee70d85cc8c230f8c7cc460788ea1232302c347068a2f62151c2a304cd16662b885918bf21c5a151c14105450cb67688422854717940b6423f81b231c211bc2370b2208fa00fc231003e098211dc06902d9070609880a30201007e2d1859f0b4a050411880f101da039c2098415071218443868605166e0a8c02286070bfa007c11d8b6316ba2da40f885170382166410381fd16b62d7c0ba80790e2a012a0e0c38906860d1c1a48b6503822d8211dc0d501e203b407385a50b3e104c20a86110462050438686050546011430385a307122cdc2fe801f16aa0ff40a08389166e08c4386823b065a40845a1432da04204c405180bd0c5a1a5432c8b3f169607c428b8373065a00140e1423b87120d0c8108b43068e0d245a28b41038311ac18583c4803f167c2d280e7082a08c40a084130712184459b80ed0c0a0a8c022860701e2035400f823b038231c42fac1fd051d07066368075046217d410381c08beb01d48128be0838316942cf870d0382105211dc2310c220a8c00f81410b4a167c0738413082a03b430280450c0e0a3c11881410e1a0e2459b80e701da089c13d81e5040e07f411d8e2518dd08ee06a823b0bea3cb211dcc1f18d608ec63345f58712059422b401f854601d40a0859f0b4a039c20a84130c2208c4302870d01da035400f863b0b32079410381fd0cbe) (ReplayFast.packedGroup 6 0x17944fb4ff187a63f6602f8fb9a26a1742648c9fd13c227cc4c888570a6a32447f78fb886b33f641ac90f487df3cb44f9435986b23f641f74fb9873e13d42b74f85857640d26bbc3b500e51bbe1e9843f19261afc35e86ad0d96147623083ed02a6029480343efa27207140dd83271f0a35dc3778ff10a3a1ba41f786f9135a26cc4db89b509ca3ee228ec51f08ea27ac28e89e69fe3272c4e989d113aa139428e8fb91fdf1b9c37b46ef864e17948828fef07de147c23a89d72236279a1f7c3d300be0c9c37586ef0d5a1b0c7b380ff024602941f782a5226d3fbe4e589d113aa272428e86e90df23ee427490f69f7314dc64f856f054a0e4481a4e6b8b6a09fc2ee4d7780be0c9c4f289cf136227d44fc8d7713ee16a42728fef01fe39aa6bbc9cf13620f4c4fc89f5064e17944ed843f19261afc36086d30bf244041a0885100d613a410982231aed3e1e0af80729f0b07140dd83270bc63e147c389ad135226dc4da84750a3e1bbc37686c30e563ee42f389aa9f7310fc7cb8e891cc603fc13d869712a13e1e2f385e300be0c9c7f883d31f723e1c87789d708ea147c37786c31ece03fc7f7c123014a3fba7c3c9eb13c211d428f86eb0dde1ab47c34fb993d227fc7dc89de9fe3178c19389cb13a6275423a85a90a3e1bac3898ff110913e164e78f85136144ee2c685caa2730b2489bd03506f60d0289ac7110e321aac7c3c6d11f0d443e04c8120a1df0f4c87886bf0d7a1ab43658f869f0b0c9c2f389f913b643bc878910f054a1af405286cb1f0944ce082807286b30d643f9504388f616ac821511f8d621b7a102c20503a543d60e9852180e20d021accfd903760c9c1ac90f5223e14843fc5105935244144d845218a42201a898c5a922533dac878452190122014405851d0b521bac38986ad0ffa0f4c290880308fa44a2897c4d9219f441c8678728a25b0324208511389b23cb286bc5a10b36103a290c5b10a86148488986ed04f6435a889c3d308f616c429086eb0dde1b8c361822722263d9a895c2bb18d544a62e583eb099e0a942495127828a043a892c27f12b9448e729898aa24302641e5511fa1ea0d640dd8327100a201c405851d0a6e1bb4374872b0df220242d485dd0526200488ec4e50ae1441688289b6a237272c71289ea9f733ee487851198dd61c4c2e851178e22174287ac3591fb243d288ac27b222703fc13a511189f611f487c50f58bca0c9c87a8804a21f3a04878505b89f6416a886c0ff04f61b8c1138274a2171ba4884c6f90add37962218de4a20f16c429c85daa20b26cc71289aaa20742942b881a1095144062679101041e078c0bb8fff091e27b415885031315440626785770ae20e7c29c898b0a0627b287fc5bf081d43f604d8222a1eb1ffc87a880aa1f70a1c12b50f98b7a130a6f2c2d11bc943de4298e25109143d63fe8e25100d2b2621f8441159143ce29b854313dd439e6b88d750bb235721accfd906b2439a878c3d31925412e1f5840105de117a1acc3ab20960d62736c3d31cda3d9a877c9cf13b627e4876c3d3192639b673683eaa097075c1b28e47057a003c2c287f51c87390c825435986b201741b24aef88862bba875cfd10e2143a621f9048a15f42bc3ff435986b24312873cfd90681438e2c183648e471c8c5d550c18d761b22735cf671cd617327f6c6bb1ecd3ee623a8fb90d813f667f690c121c6017c4ba90e503c606ec1938177030225ec4bb8971107e147423a84e91fb143960fc81d2a1c7017c19881091f8e0484870c4330b4a09d45a090df802e078a863c06d02d9430619890c700be074c0fc81e302ee06042f190c0a1bb119c1e685d0a18325d44bd883f12e225e427690c0a18f017c0848121086616948638e6f04e91c7e38f85cea1670b442534feda1663fb2290c47b0a8614827f6cfed0fe5436e26684c50a060b9286cce0f2199435629b828aa0ab006c1b245ff8b5217fc7644fed8866169413a827b1fda06ec19390d520aa1794402880b100e147429b86ed0e5617742d485b31389415613d8327100a202c3ff90550ff61bb43958ec8a1af1cac2ee50d58866169413a827b038a3fb419885e70bc6431c039828710161ffc40487fb0fe23b247088e06a1a70b24868c1810931433e3898ed2a18f015c86350cd8a722d0a865c13d00e543261648364a18f0eec10d8365218b006c0f150b380ba42ca843c5a90a8611ec8438520a16742cc3f950b58e223b4a859d0b5066242cc854809b0302078a861cf6f1e5942ce85987f8a18311d485e4fd99fb2122a859d0b5066206ec19390a9076a0eec85950bf888226f285ec5a91c3942d685a87f2a17707e411150b98e22172a7c8cf910d561ba41f585930a3d42d63fc8365059242d285bcf6f0a3942d61b28331064e42c400d90a903c6086c0dd90b3a166201423a8800a167201428f86eb0da620043fa880709ce3aea858c2bd06c942be0ac879aa15b08040e94a6593f227d44c589ed13820e7c6ee4a5f94be150c53250ab93de150c4fe50a9838a042c03950a7840a157a82ac8070a3a202a10ac13d02d5057603e815c83cf079c10a4f3189a63cc2827c5b120a90ad614f82b498df13846374b4d80462d32801c5b320052d3e1bf8b4e98f716b463d504da09a413a712c5371c492d060fe8b40874b02141d2506d829241b2774c1ff1dd1))) (q (q (ReplayFast.packedGroup 6 0x461e2d08f8a87f3114c1fc90a907e60f3c2d085a50926392c17484cf0af203fc8f489f713a627fc4e29187131e37944f851e987de47a438843ef9da60fba8f4c6bd11c2234c1df88d887f3451c1fc4eef998636ec22e8dbc88db027c021846c8113058c092808901e9347e6618dbd1a3e2ecc0978eeea3cf047c091808b02d947961cd832923ad45268a48362a3c70d8c8f0c08f0795477e0fc81ce8a4b09cc29285a6a3bb114c1658f44a3b70ca471251d989e217428ebc43d1e3a3812817c5b3205d403e23d8543201e2d0a8eac4fb0bad396602d836287f339641b18583092616842d183f91c95474e07f83bea31f463c24951d1888640e28e7c5991da5473629c84d90add472e2678fe6a393132426291c787160b928e2c06d029e39928e1c3d90886089421051c1857e31aa8dfc4430bb546f607f8426a29f0f648a751ad8b8208b413982751cb604148d651bb8bb215ca8dcc4f1210546de35f86b71cc146d61ef90fea35f178c4fb5147a28e46bc19f5147867a312c47091af228d46ce05583faa36340d440251af867a423c4028c4b8bc6312a8a1c43f228546b612e908d04be033a8d5c27f1d91456e21f8e6295eb110c21f8af49897312c19f833d1896451c19e87e922b646a602d82c706c90fe608c83f8a34f0e5c22f51a5845a3c028d1c44315d946862d182728fcf13b43f3519f87c20fcc8bfc0191fa942a623e84f90925312e19e83e118960b2c1f94f718b86169a625cc4b067a423c3f44c4b98960cf4847880898973dc419e83e10866042c84790a91895455e116828504e5312e198880110163bfc23a85a903ba05dc62587d89ee30cf48478f711011425e16083f29ee30cf4847880b0b520cf484783271002425c88a81e103761f647b484ed1ee144561f090ef8036005c1fc50c3887e1afc3948f970ddf4454744433d8dde0cf44d84e9d8a8645fc74e8b42867b178c19e5045845a17042d34f91870e0d0275dce511da5148631d8eb4867b179c19e4359a2fe134c861433d9f221bbc4d489ab1c8e0c9c4db843f06b20cf41a083ab0a410cf67238327067a0dec290c387208a318c4d743598dde26dc4da85a9135a11d487788d50dde14841ac805f03c221140bb8c4a98c745fc74e91288dbf0ac475d8c630dbd39b61598e6ca0fb455c2e5468b8d8e1a2a377c5e30bce3e44377832713f2273c4fb913113b51bbe2f185e71f221bbc83e8e4706820e1c19f83ab208a239c1939138a33b09ec804513991b2236c878843f22621b0c4f8872d2253150c2d885daa0fb1bbc83e90ef9f220cfa83ec5211f2244e27dcc2b31fa11bbe3778f91064e239c46c88db22622392456c4ed11591bbe7dc8f91064e41f429090ef13a61bbc4ef50ef8b523e44193852106b2017c0f08177233a43bc4eb9129109546764e58849225311d4625507d864e44a44f489a320fa274a894d12913ae266483e89c8a25316a48ce84752252265c1598e1b09da21228cec5a92252272a83ec3d320f93ee67c88327101627ac4ea89ff13c20f4c83e89a500be215c2768fb8a0fb0acc1f586af0dba1a74376907d06a23da40bb8045037607828cdc6bb21e1466611382789c6f043c71b8276a32f06ec7b45183a3061b7a8cac4410bb542ce370870e9d8f11cc2d58ec6a09711ec2a190b28d731b4435c86b10b660f44220904a9f233e4472487e8a32716947255191859212628c7c5a31c9546362e28258a3170f8c6545189885e169a724c109213610cc2d28e4904e9461e4ff854313e146162e182e1081d46062758ebaa08b13e4263858b208a3b5a8bfc47b0a8614628b7c3cf07d9457e08484cd0b3a10ca7c8c5e31f22457c8bf516589a63cb27c8cf9122be45942f387fe9f23457c8b288051f22457c8b2916f22d6202440585a90b9e1c3c70791810fe209fc7358ec90a66150c3fd880308fa13e48b85181845a09e4139842f04f63b242ee87fb0a864604401516fa2be4594402915f22ca20248af91651002202c3fb8475056645bc70dc4891c363b4a8c1c6b107e146062e2840ea16b3f4485a4f918bc63e428bfd1650ff13e468af8f9122ca20128bec47d09f2060424a508788fa13e424a4f919f22457c8b281bb064e202c4049087100645ee23e917989f23ed21f4c3e907d545de1bd833aa2eb11047414f918bc63e428b9c2b31c993e46193915f22ca06ec3fc8809100a202c2d487f710020acc7c851718b86130a892d12513f145be27687d8a2db13b4428516b87060cea8b4c5a504e9459e18d800f06454596084833b0bce01ac037805902460484054816c9c6f043c71b5163827a050413b5141845a0a1c1394521a2be45041ac915f22c609dc13c822d0a420a3a8b1d15f021d45861398147021d457e1ac83312132042c77f915d80ba077a8adc35506f60fcc1f08340a2b3455481a51578e221af4702515586f60f2a8a9c4f709be22ea8a5c5c3099942a6854914aa2a30b141f9514f888610828a6c4e509d626328a5c2c700ba45261a0837b06c9451e163805d06820eac1b2514580de0a3a1e6c461079a172a8a1c44115c945060378340a1530f84854913f858e3e2a854c3e1086642a43f9513d8dd61b4c75a5137873e119a854c3312151132e265849aa1530f848548057058e0d941fc809b21bd446e2e485e8a1cb43940f15101840643de0a3828ca1eb) (ReplayFast.packedGroup 6 0x9ec13a80ff1ed51c7e2d4871ea3ff48e408c88e711ae496c8ff832ca4b709ec13a925981fe3db2929d059091548e646c81091c95471619490c29ccb06142664351808a0d42227c1090b4a08b48e28f99086e113c2288e6500d2494c915833a9da310fc5b48ed11cfd046608c88e4a0b31b7482c4f6b9ed61a5242dc4ed10b544f689e924e916b134c27688b48c0f48e43034c67859e130a537c2b3056229ba362cc670ded111603286c508890cb62d983d908860cb42ef525180b60492915c10924a1046608c88daa4170f7411587069ff33fe42ef51ad9d920a5423048f1814a037a11dc58f0845046608c88dd24562384473823b087e23c423a853724b60f4c8d6925724161af43748b690a3603fc0dd925904f2233411385b50e0d482e37c87270ae20a4c2f051ad88ea10fc90587a7119a056411684611c961b2c07f91aca4b748fc46a52598b7e08b412f8e8f1cb609e211dc23b11b12f661098bd8a4af13a4416520b87a610fc2da920b0e4e1af43838b69044e47fa91fc0af1f6146b635e869497b313a42b848f197b203fc2f1823b11ce238c32788d911ae16cc77286c30e5a398c76485db04f614dc8d688f0a41b16cc29b9001a0021182574c43f08822ba25ecd23f04762f64473464f887e193a5ecd20d1bca178c5ec88e0a4ab16cc2da895297b311d446c88cd11c6235c2da8e630a6e0f6439386e90e0e2f6492747cb887e11043e5525382da3922927c4750a35464e879853513e508ee08492530212464c30884511c9608b402d8e6524a208ec09051938212464c9275253a4a618441f1844f067610da929c109232647160848f99086e47148f252518152016c091524f821210dc7cc8331238a1162926c2b11dbd18e631c86d4a49731e42bb4f9f873e3e7a33ac5710cea0a6a924c0910249491e6b79108a48b11ec2dc85351aef062425443a7874e35da921cf6724833d0c28c523f823223725f1c10917c548f6194834ca47704248f851b787b210f48db8ee4a4731aec36b5237854a3f228c7c3990699392608f80110241046608c88e0867b01ac22c41198232042419e85e31c92463c2ea84fb0ab2239c8798dac9c93392408c523587362652709ce130b9d19d62fc86749edb16b47b6508389e6084c8415233a436117a918c02b179148be04c816d00de0f2208cc8e102322362916c5e313a144e62b886f924461bda08cc11911b53c7678e8420823347dc08c91392457178c47152298a6e473a913c3271ecd489619382a506b9488e3748e0f201d44164c989a913620ca48824fa19f423932910c2ad072e487e73d8edea43b1104883521b8da21c02419c2131065486600a81229cc30f6421e8e60a42f0b0c24952158a6e39aa909c25f0bad48467318a189fc709e47f18274a41f0424906c22d1c95125e16184968dc31b8437b518f8592463a41ac21310690cf608c833d1c91482e29b85b50bb539961478e649c9304247248e4b0b4a482621b9203870a0cea8cdc2ad1c991ab621d86108233046446c43f988fa4662003c22b0452001c0534119867a0fe408c88db11c2235435685a311ce466c1528fc92405466e76f88d30d520ca48cd46ad82320cf446a86ad2407238c89cc8e723b6234a356ce4b01fe480c35f86ad1dbe239c46982a5065242a489c46b18b861ac232dce0922e117be170832282e705cc2f7865b037919f62f5867d056d481623e8496a3330b848b84bd983764662358c2e109910fe619e811907f2481435889a3131e26d44e9920b13ed1ac619e811907f2481490688d911a623441e982ad24123b7c19486b117b22572906c11911a948164cc898512ae277c4d592051391482e1e9920aa4130ab41cb9208a4170ab41cb832924130fac1a6869d0d5d48161568e918b5e3a4476f4e519ca2173a1fcc22d067a0fe446d9205134627fc4c789d313ee0ca4156839721e23ddc1a6520591b2481435f88e711c2234c903c32921e1481638986ad1dbe0a942e885cf23da16a42d590a913e5480e5b48f67134a0ca44fc43f98232264c4db897f135226c44d58329087e0e5c8ff83f8a403032482f51ff81fe392a8fec3d3077d47ee1cd85370add407623e901ca2630ca48984b6987a62da28fcc5110925079e6cf8dad06e6079a864c05b219147de02d82c9229108e62da8238867b17a4164833ca1c7138446f433d867a463c02d90e2867b04640848105067a115c836837f06b947961c28458846b31d468b8bab1aaa30ec6c0800383e608d406c807f0005079e6d48dad18ea365c68b8d551a82367c09c81e6946316a42d785ab146139660678252867b0cf472c51dd87360e7c4be4119859604628e1c47b0a6a146a532c5af0b5a254a1fcc45f2182109208ccfe123960fe47a285e30232470c6f291dd14ca14246fc4a6594ca0fca6f2d1f513aa324621e89c694cb0fe408c85e31e8a47742d084930786470c27d855905d229946f291e5073e47dc4ea89a5065232428fbc5371bea47d6220843f137147964be898123ca260a6f2c9c313a227f44c689ef21e6379208cc3fb02320fca1fccf4507f1470e4e489bb1332276c4f089dd0652470a8f9d0d511cd47c68f3827523df050408f422183f2023411051eda3da13c42798840a3db214c27b898ca3d713cc27089ee87f30fe42f441198b4a392c08c914887f30fe428391e98926)) (q (ReplayFast.packedGroup 6 0x152c29642719e7a09c47cbc0af07f53cf61658270928705044a1816c84e309c44724dcf815200726dbcdcf1b6d34d622b906d1a07053c13a427184e23afa52fc5d91a050cee1bf845884e333241388583219109c682f8271067211fc0318a5f002e0cea52fc0630932006419dc1230212233a138c4f9064e133c23f807100d601bc2a683370a5a2d7c473847f0a5a34d4031833b002e0734091827101fe174438886bd0e26297c86188d88677174424c800f00320734092812304e2054c0b680ff04de3cf438c86d10e221af419d864f08c13cf690082631d9b251c4164dcf9b9e17646e94d359a6a3afe08c88ce9baf131c93f8e3a9afb16241b04d4787c63afa580c071160134fe0fc81ff0a5934d623f85851f69347e0a280ce999311fc7da4b0180d60872575c14501992ace5758ab316012d5635d8f9694bf26ac7b389c8948716a47664a37946e2d5406e8c5e946f035c06c8b7494130dc46eb49318406074a494c25904aa244e0a580ce80c7018c00a8013122524662d283f29227461c24c48f988fe4a6219dc9291ece2462031c063002a016419d461d975635540d38d168677179c956811880c7179c031417da3ca10da031c013002a42a402c92af02fa126424d805b11ce168400488f9086210cc026833b1e92045c083807106f60874146819b0c3a29541348f3d01aa018c1408cf51dde347a47cc43b0c3b133c489457987120b9a0f3c25d04c505f6009805b002a126c2c28483002a42a402c92af0932126c95884cf0af2160c004817d0512250c11881e7028205b414680d503ca081c47c8d3483cf004469f90f7023d05f62d185a11412045c19f81d1001233240f38071071e4a8c0cd82e92402098c30e894710c209fc0be8d8683cf0cfc0e882e703ce06746548a371262290a51bca5f0f9a23e451b41e7841a3d940af813f04d2079a504cd3f0336351c6648a089a7f01b469f4d4780de34fe0088113023d28260e885a100120b9c5048a551b7a3cf42ec81f11a8d332621d8912946f28dc6e9417d9afa34fc4a38ced0a2e07c40be4a0991ca297c504828b19521f3451b8cc9052e358a958c05911cd4abe00a92ad88fe004c24c425b84b6094a6deccd31b7a0a5c6b84a098b523b4c7088a08a04f0bc45e14ba79b0229b66d485d91b5929862cf85a5081d292e2288a47820e10ca51bca37055a291c2208a4a949f0414143815f018a054242cc27f10b1251e5278b7d204e336a4a1c06900ce0a3249dc2f506022e9a47dc44120c923e647c854311f5244e473891314be251c2a18942922738544898a6d14c224ea79ec26904c603541188d350bb233d45d98d5d1dde01fc68f4d359a0e35d45e98d351be2021c79e505f8af23e9a498c93b087e24c2527d05f149d4a6694c852ca55737f46df85d91bf1348e6af8bb7034e348a954c2090335384e2d48e12837f07d40df4a6d8bb616c453650658b524192530c72d0da2298294ec159254d36c694e91e68c3b36846d883730c394a9e1cb84669593110457547cd95921f32952cd1719de068c5d54a6188be0e5c4b24a5f9da6385438c86d114be4a942304a5f94be2982952c2952091417e0d681a1171540961318daa9eb72ebc6ac81a71a3516de1ec84430b6d282650485da90c3217c21f88609d1f0494091815f0225360e840845708a6053482f4d57818a03d2504ce6b141210fc5034d1982be0542678c5c71d1d326602f8360975b03241294a39975640946044a379472110c51b4a0584fe2812531c16508dd29763db84430f6929566c08d55052e32ea3e9c05903c51f46109884a8f9b2b2c2218ad28f971f2c3e884430f991f3e3e9843d0f9d293e6869027173118767ad8bad1b06346464c8d5719e201fc81381710c39290e52a8a5d149e298c9108a4295332a641cb8ac4944f16a451352a380d601bc0b652a1828611627c3c1631f0d4a7e0a0828ca133426468681ab17314a760a1811ea4271704909529988fe4a647da529b8312393a94cc18103ba15ec94c528f872e4a3a72cc2691cb14a660f081dd00a64a5e0ff8222a13306a40d98b8a9e5711fc0e4852d252e042484c82770416053c7955297a51211fc94ac1c9252714b4298838706714a464d0839713194a3e1568dc8a51b09fc768528b93f6084c42a528988fe434a943c3d9084d4a1602981dea4d314dc72b52618232179c9305267a4d23faa930c8e124c2499c471528385260a2a940c4e504fe0a2a08dcfe5023549fe2e184c4a4fb11d4751527b8b5216b4581411b85720ec41fd836506ba046c71c846ea4ef06ec93b5279821210da303c607077d49de193851ea4eb09a4129527380d2019c147527193f6139c4c7526f88ea1462559c3291565397e2218e5ea4db02dc63a526b8bce0462934d00d249d499e272926591ce435414992289cbf0f6472f4a73856629ca931c4470c21442636c9108a4c3456c472525f8b663b2c2ed4a278b6616d4513515b8bca0462539c2b114e50ea61dc83a900e53dae7a183be8233046446d444f9c1e456a08cc1191ed6113c11688d911ce233413f843f0e3d49760848274a4b7110c3774f6b9ed6236a45cc4ed117148e62d980b71cc63b2e7658402a3ff0f4c377c7110e1e1af470786ef08453dae91c811923fe3dac73a87a702b2239c2d4843f1d9d3dae91c811911ce16a421f88d50e3e) (q (ReplayFast.packedGroup 6 0x11fc24c4ec583fe3bc22f6c09b1d89000600085eca5eb09d40e952bd897213042d344bd896e12f2762c1ff1d893c9e1778f26a48316041e545278902149c262402d80fe00b2837c2490331030671e80c085b30ffc16c5029893a2d7a750c38b05d50dce0a580d2837f0dcc0df40319d4200c20e0c1c10a91406625c85a6a02f0c542598eeda02e0b9a636c09300e51bd60a680ce8d8f07f40a08f2e8d4b010437a41c18d8e1a92000c00118d9030e0618eed03813d6e186906e9a0b34145de82f71b91341617782f31791336e0d981ad1a09282e13f8a0a9893381c5174c4381963a925eec3d9248118163028c4297b72f6c624834917b92f6e1a5834517b52bf614e90188c1f0b7c95e407580ea183a454cafd09da22a25c5c54b25e92df65be8cf31a36068c5d74b7d971606ac0d28b7c9717336c0d88b8a99b3422498c864a995709e40a38272971342647ad4b87834a06ac5c347998fbe1e625bdcb6d16d732ac0d58b6a96f331848148cb096db06c40d28b6c8fbf05643ef491b92362e2466c8b7912362e2466c8b7a9713246c0d781b1034a2e225bcc1a916f14d7e17d8ddaa6bb024c01d535b87be3dc29accff702dd4d5e0068324a6ab0e6c2334fe7857e3f9a9a9c26904ad4906194924108414d461cd845f0d961aac72682a518d54d3e08e87e8a69b167c2d184c299b306ac0d981b119b142162cf90848c37009403d861aa697078430a81e2a69313ac2d68520a68f13ac31d534583ae07f413c814700e54d0e1b28361054a0c9c64f53418572452299fc0ab200d434616590d0a5f7139c97d533d85663ad2313c3870c4d41a699e89b49adf35bc8344f0d9e1a03e299ec2b313451f5677d84c4817f027c05f419182e2068c0c8418f83d2063a3e7c05703c51f2e3e587cf0fa94cee1718410a673171412e524ba4fe452c17085129aef120429645b98b7235da36ec20f0db942e67e890b8a16b0e642bb4cad871a32b2689d24b091d340e19a909c99d70ab427590b499c70e341c28f5c972b05246814b8587c60ce248dc91b172a2e1248dc91b034e068c675491b99c606b4689482f905e084c48d52b587be4ad299bc43f20713b2e2d98ecb0bbd18ee31d91809f633ec499ac01907e5399e72683d11ccd2fbe1ec8beea313462413c4f3d8b5e2fda325c4811e79190e325817b8c8605ea999c4d10a7216c472b4d898a963d72324c3770c91343614f83491b12339e03a80308c3f04b4042861e8d771aec0d781a51a191aee67381a919b508ee21f8e0f0d7608ec2ed4b31855e1222596c597080919062af86410ac12c9e5938b2d1182232c26888c68b2316442bb4b27964e2cc445f84d911752cc626984e511892c9e27084ed09e62c9a596cb31165a13745944b3189ae13a4598533189de2cb2997c20b0abd4cb65d580db18e94cae5ce80db18e102f605180bca653028c0815327828e09bc086402d835a00b2992c30b1e1d4c8e150836f05ad4c863dc87b508821f1298fc0911bcd4c7604a8319079600241e1837b06c54c6e23e84fb09294c661008198a62f024c0fd8222a3cf479c09f811ea62b02440b6531387060baa988c539219a1374412c2130df91e7641281590f394c3e0ff8ef91c511a2e3458548a61b0de41b6845e847b0084011823ca6170cd421b53098412067a983c0c901f51c862d58720a60b01fc10b8030a60710f423053018bf6393297fc5bf0bad48262d0920908652d8e5b185dea5fb16942cf8412a5f70e641578c798ade31e424452f98a6e148493783450add4bde04c858aa5eb120426252f38dca1caa965d0cd1d66429236ec4750dba1bb4965848aa217442c28c4fdd86ae3f72978c4a5094236622fbc5b50bee39fa977c1cb038a0462976c13d01323ac21d1c08707454bae1008072a5d311fc2965247873e491a256c18909594b9e0ac8460a5cb12047be52e38b6617dc76452e1821245a296cd2d904b94b7e1b6815b0d414b766cb84a31a2d0f6e04f83db08054b6e193852aa5b309ec38f52d787a2100296ac43f23fd4b4e272911d0b2316442e652d181b2035c5bb52cf845a3de2966c6d90dd23ffc965d24f02ee06ec0ee503ba0763a12881c4730e4e1ca439586d90db617e488152c99efa07248d052c7897e4aa2504c43b14114b1602f83628ccf008433352c381323b12656c1ff167d319661d8bab01b231d2616c43f1cfd2fe66568c2d17f23d8463252c1802a006408e52bf80da01bc2af504d8a5a428c2665027a09a2ef48138bd09f8703247cd85a51f854af62a89170a57718f431780c2a2fb04f40b644bd897a169a683c14f051933d62e284c894bf33d452f8d069473060424d427184de0482031c06322fa09c20f3c069218d018e138806303ce28e257ac13d0225079e0f3827100c6060457a4b0d802e049257ac5e703c2078c95d81c50b0a125400c85a323e204940828f2e95932bd45648b0ca577161424d52b99a2a068c5d152b78756329a0f3c27100c6079c51cc18114714ad62e380c9082928e651c849508fe4ab251cc58503c5079e1388063030203540f081e316be161424a849b0b46166c054800f0246049451c826f01ce079a959c27f12954ac60078a3899e308b46784a39975633bc51c81a31a2d4abe6828bd1034634ca956c1e103c608640e9529982823f8a138c5e704e1417e0558fd49e7b) (ReplayFast.packedGroup 6 0x1c44387871903ee201435586b30da2417c4d883d11d9e3ff422f930d080604b404f80851e0e01922a4c97526ee44920bdc17b0bc615244fb5029815a3eae16083f68a93448c3df817b0aca15244e0466f84f63eac11689748a9319cc4ed89f90eaa1d5c74290650e3e1c640fb827b224a1b444ba846108be4c34116861f240219bc13990290a91448e0bd85e30ce6276c0ac8ecf13ed433e5af827282f727044fc867313b627d40bd89e5237627dc9bc84cf219e27b427e9122a6f346ec4fb89f513f24f244f69379219d4f268dd89f70b864f24347c47d20461a3c26153c993ea19cc4ed82e122454f1e11685a6a37727d44fc85bf237639542eb825f10a24494988915d13d9395633989db099e142427d8851131627b4109839f220e14e472a8574a37727d44fc915d13da441c39686d10f7e19cc97389daa2bb4c6c00d905a8d1f08248dd417b93ea05ec184c4e910a105ee4e089f502f627b4428915d1362425c4c5867313b60e7c1ef93c50f7e00ac22f86cd0d1e3e7418453c59cea201284bc3df212d45764fa867313b61a141cd899f27860e348dd90a703fe457447053c38ce6276c4fa89f91f3e262c342839b133e0e449d889f71da6238438893c19fa20a948d853b187220b842818dfd098e0c8c2b5939ba62e35ca342c67313b6117c36785f9042615da0bdc67313b627e426891070a7243d4239933327361c9c39483950db21b6c7ff848909523c9c0b8817b0d0912b62dd82d1095943d629c9103220d19ce33990f4a24f449c13a46738ce627e22ccc5990b9919ce2f389f5275e19ca9d3d1c1136146ee1c6855e8ce725d4339843b209209ec7699125100a08b4339843b04ea04244e7925b0dde27041e993a68ce7179c4fa93a9237627e42f289f70b52179c9e0829b0ce61c4c9d885cca783054c2f289f70bce27d42378391276d46ee40289f912ea09ec892822d04ea03fc2f389f52782267c2f289f70212273c74287110e2e496c35586bd0bf227047d889b107a63b7c7b386ef068a46ea9e0c5e713ea214410985e513f227dc2d48bf712ea4f0c4ae822d09e61c5c2fc857707221c4435e91cf278209ec2ec827501fe23844028c9902120c9c21289cea783179c4fa8851042617944fb84f313f216a45fb87170bf215dc1c8871b0cf24f029e1c5e713ea214410985e513ee13cc4fc85a917ee1c5c2fc857707221c6c33c827f27830a6c9dfc15308dd4ef658681e28ae7177472a8572a7774ebc4fb53b98bf24ea42bb53b7a10621429dac4730b714ece27a8850a76327d49d7c4f310a14eb61c09360a7573a144fc53a9842621429d3cfb113612f0e5e18ddaa74b140c719524187024902321c1a102e2190a9d1c5c30829096e12d80cc9ddb0c4c1be81fb1c3e3bb476b85c316823ae49be8412a74303c401d539f88f6150c254539d88fe018c15d8fc8a73711cc88392f3209d442629b91091d691b16362856e98f314e463c4f7188fa3dc29ccc09702d94e5e1038272a48b137492253958a0a12529c9c2571d2a09629c8c2891b01436686c86d6a71f084c6ac4f6b86523dac28c538d88e64e1a9c5c1771d8d3ec61ef8fb0a65f0a947a251b787c63e9262ac4710b1a315429650c1a6ca131283ac14d08b129c617d8a70a0671bf42f050018416053c090828d0212420480085e71e454006105814f02420a340849081071a04941379001090214c419c83a9200700641b250018416053c090828d021242041c685e7265d39f62d192169c8f3bc40098d269a6f12c49844bbb97760d1c5dc4c7797ce31da43ecd3710fa224a0aec12b02b929c61a5848714e138864c38d3b92fa0acc4bf487d90fa34dc15688809a6f41d443e4d318a6e493a685c5071ef5342628384949a03105c710831c99cb005c009812299c3112c237837d08212f5e09e810e8f3b1e740b48cba979b10fc8004b9788c243042104b51887e2d442114b93887e08ec73e4b8f8f8a258c4f089c7236e2752592cac916492e1e272828a9707391c293864a96ff16cc8ca925f20061cb406b903296db07240f04b6b873615ba0d8c1b11a76342c0d18bd683632e1c5cb81b119c906965e681a516d62db422e8b7e96db33840d58b82834b2db40d881a5172611745c74bcd979a32bc684845d1a012f365e68d31034632c422e8d369a632ddc22e8bd4979b2f3469845299b12192c20b85289dbb13cc5fb82131db943ee062822d21f54e262a592e49e4b153c79253878566122224bc47d09fa125a9c2c5a913a94e0e226841097c30e645f043ed8b1e0fb29c0c2e120452d6e1a08360966b0e1459a4b1987620d92581c43d16052c26573844116112c2e5858ae9163101f603e8b5aa6ff0494088537d8b3a169412b537ba55214b25e9cdf11b7617646f64bb3979e2f4c2ec8bb29787341417e8bc2844b0ca4112842498f313442398c78a6f327b426c89f48d4b07b4352532da65a32ea8a8c3df22a14dde11691e4a4b70f6492d537589f217a29b9c2a5064e4b129b8c2a51f1532366bb81dd0a6632329b7c0630bd14db6152903aa3cb3e6493c8b9523c922e645c8b1ea6d7053c22c5369839214c29b3c3350a614d962d1859b04a94d8e1b5813b0cf54d861058f34a52f15642b083870a6133761998f5c8c1307e466e457b8af64a5a0c8c6470c1100c601881909d370da41778e9a9de3))))) (q (q (q (ReplayFast.packedGroup 6 0x18c2078f9b12ba44946168208881f0f3c2d0923707d50e5633989db02b21efc4028e7513620c24355815513ea02d44fb90a90b86040c03182a505c20fac1e7840e861302d44fb871127550b5605a89f70b56173a108c29921b9055e34280b513ee19cc4ed815707220e6c4cf85d10e2223844f286850c3e4f044d84155816a27dc0aa93b682af02d49db89f682ab19cc4ed880502aa27b434280b513ee187c4d8839b073e267c4c5912b13ca055c0add0eb0ba1055633989db06120e540aa821102b60b52108c0b513ee1a1479687170bf208421cac67313b602d44fb861f13621a141848675133e201479687190da21c5c37285ab072a14ec22f88e106ea017c253859322690c2605a89f70d0a19cc4ed861f13623cb438c86d10e22119c9aa839f133e262c29e82a505763f444f242d58eaa1d5c30c86250d0e0b5415280b513ee1a1433989db1e5a1c5c2fc853d100a19d44cf88e105320c2481a46759e5a1c5c2fc839b0ce90b5605a89f70d0a19cc4ed861f13623cb438b86e50e221aac1f88e4d07d6164c1eb83d50d1e0b5482789f88d1f1c64368839f08ce0564053453d8ce6276c05a89f70d0a3cb438c86d126aa267c233839123622382108c2110a7a15c2342c0b52775187e05a89f7275e187c4e08685278a1efa342c61f138202d44fb867313b605642e887190da24d544cf8f29226e262a30fc0b513ee19cc4ed85ad0b961c5c38c85f90da2187c4cf839b08ce19d614c85768c3f02d44fb85ad100a02d44fb85cb0e321b4433989db0c3e119c470815302b2401c05587be8c3f19cc4ed8391073e3c1c4c54575841e0c261c8857682f711cc8b984d1223e4e1a05ac17b13da25d4402867313b627e42d883091382178c4fa85590a7202d421d843f0c22273a05ac0b51bf50c260bd89ed13f216c433989db088202d42f189f50ab214e46fd417b82f6178c4fa417b92ea201433989db13f20c244d8817b13160e7c33a89cf021215d44cf9209055a3e844e0861107c610ec05a90450c3d15d633989db073e2014470805f0aea04844f281531add19d633988e113b610fc7cf922113ca15d44cf4309900a19cc47089db06120e6c1cf899f1316017c337cfe526810c264fc8675061219cc4ed866f08bd19d64ba88050ce6276c21d843f211e273a184d3b3131619d418489e48cdf4ee4367457593f2178c4fa867313b60e7c34289ed0ab2136c29c85b10cde15d44e08441016a39546ff466f8baa37f22bac5e313ea27e429c866f275215d2337c9f90ce6276c37b87011c1e1b445a18467224a056433787be8d0b11f486946758bc627d40bd93a68c57110438444ad89c612b2310c43b0799187e2da895c8a933b54706453f8b6a0ed621f8708853b13ac6b3911684fb110421f89c10413273c402861112e905ee33989db02f61efc9d2825f13f2257489285b511c2201410489c108823fec7fa870902a602941cd9007133d0826281817b0f7e4e94428821313f2097c4ae85b5224a159433989db05c208244f284e904fa14cc9e191710876168487f427d8ae640cc22e8674841316f48888e09204505ee28185bd0aca09f44e082e125fe05ec4f2868f2222408c208820920dd09f633989db031619cc4ed827d13ca44ac9a8899e84fb19cc4ed80d525ce1b2c3558ffd22e63934052899f054a2384402903500be401c1da917d0245062e22089f882f719cc4ed82e113f205640bd843b087e43fc1f189ce82f7140c2b28851042613a43428d7319aa37e465693b082af0e441528e82825b26c44e083d10b5a19cc4ed87550eae173c76787110e1e1c640ac815b02aa1aac33486b30da23ff4726840308020f6c22f829d014e0da431086830c5617ac33d8e9b0de2062c114827c813b00e4029809c820710ec4fc85a9016b19cc0bd83fd08a6187c4c580b513ea46bc33989db07fa27e470685ff0e321ae44d8880507c2152205ac61f131605ec33989db025a02d472989f6816b262c33989db073e15943df83fd08a6106c4fc87550eae354c22c8067024e050c0a68149257e38c46678c83194237c40ab80b5020614fc2a08e9e9aa7262c33989db073e1efc1c6838906fe37744f6911113ca3e7c4d88fd510a2002c918461f825a19cc0bd83fd08a627e47e389f50c3e27dc6a9919f13613f1e0bd812d0f7e46bc33989db1c1a1c6436892e69e0f0ae4741d03511c1354e1e8867313b61efc6a9845f0d961b3436486ab0d6e383c7fe8401243a465405282cf13da14cc4028503269a48ec4ba4d538ce6276c1cd899f11c220140ac89751d0602947e3412d8ce605ec1fe845313f204b44fa8d5313163c1c4fb861f8ce6276c70687190da2117c33989db1c1a1c3c35990650a8214e429f85ff0eaa1d5c1cd899f1fca26c41e8903b1d9e100430f868d8d1a3a6a783cd53131604b44fa867302f60ff422989db22461c9c39686ab0da2417c1cd8f07133d448e4fc867313b6487476489ed224a097c9d24f078ce6276c78389b11ffa11840528153100a401c470505f8ce6117c4ed4d53825a27d4339817b07fa114c4ed89f9073e394c4fb8d530e5a1ae44d88f07a0be20126a9c9f507fa27e433989db243a3b244ba89ed04f644942de825f211a43ec0cb845910a201ac1bf82130446354a096c0d50ce605ec1fe845313b627e43aa87570bc627dc2ff8e0d20ca) (ReplayFast.packedGroup 6 0xd7a538d05d02010d7e80b8009001a38ec007920506be363c6048dab1b4a29c46774a979bca3b544e448cb824a078c3f4468d801210ae00681e283b7405c006800f240a00cc71988cb1b5500ce00680ef01e200247568c7f0b4a00cc76b93190332076c036807105ca0f8c1398113269d00ce63f85a51d5a00cc00480e901e203bc25f9017001a08c40cb825f08561a343258273255a08742c58f0f06fa0f8c203807326fe0542346c009001a003c80b920511961a32546ce3b1eb910ae63f819704623ab400480e901e203bc092842b0fd1232e465914d20f22a3427b88be91972f4c54b933111952f4e83b907909d22222215c009024a003c1fd85a5097212fc0069017240a078c98b85e70b120d945c2852b25ea10ac3468bf917be303c2438e55130e0bec5e94bdf97be31345388c44970b0e0c5c28e3a98ff31fc98c8d5d84824af263fc009001a03c4077812503c21fa263bc2f126bd30666e88de105de37ba346cc8919aa30647b08c528c671bc4346863285b307ac0fb8d5c818304e41ff80c105b12fd601e804317e9317e279938e97d318b433f82b68c27376c2b58d6487430ca4736436786ce0d1c1d0861300952f9e05683f69787320c22e8c5e970f36b42b58d5496872f9c63b8be9069631fa519c56d0ace35d2390d0fd00e2360a335c5091785148e00b801909310fb635583ec809f1fa43f981c91016148c3f8827f0b6a1c847be85330bba1ca4335804f1956089c519938910064a6c3ec4a338fe61fa40e487211efa2d0c403929714663f44400404f8fe61fa43908f7d1686202c29187f10b6a09fc29985dd0e5219ac5fb81c9051e01cc13982270fb2013c5b68f2d253606042bf8803100228cc4034b438aae153c5a188068e43148c3f487f30392168c240827319562d0c147880704161c82291c7e90fe60724116914104e60a14291859516da02340398bf709022d0c4038f25170e14ba5fbd369070e3df2291c7f30fd20724116827304f6202c2918f7d1ebe14cc40485a90bba1ca43898e29100e2fdc3ec4e298fd21fcc9c4880315fa1f62291c7f30fd207248a084811686201c291852f0a9a3bfc0098f2c8a4712045a188070a461c862f1880310122d0c40387e90fe6072429792e91efa20042d1827319561c843f8828527162e1e0e485951dfe0ccc19b8f4c8e43134c118872102ee165410c828e96871fcc3f481c90aca200c7148b870b4609cc13d87d904263dbc2b886f71c1e2d0c4054f6f8a72202a714c4dd0fb12e1e3f987e926d23df41c385331006201c7e88801170e15c437c86d9214a05dc7148594970f1fcc3f4820f1e5a004c2ca4a338fe61fa4972880b0a662e1c11687f11cd61cac2fc8a3309d21f62519ca330ae12e1e3f987e925ca202c2998481039209cc7b7827b170e20227e8c7e90fe63f1e0c08fbd96da00547784f6f9ebe3df40e4827319561c327afd3690392170411691412312043c7d44f4d9c6e01bc19c41ed82ea07b40e14f2d8392077a794c50925fd1d563aa8f631e9938d671a927e821b051c136810c9e4f07a4982421780fe06cc10b8f5e9e0f019c03783ca9dab278422189ba9d9f468c58f4a7f887e10f453f4ea3868a1462708ce071c2239aa74fd1131ede470a741c43d07b23b94981840301fe054c05981509cbf451c7c1482b90561f9426987e29057135c276882a8af315e471a4e55963e2b64548928f158137fe1f184129bf705040b54ddd9be215a46b44d8381360f2a51cc507058628e26b7c1c925d1359e1599183270d354e2cf85a3098934d602f91489a0b13542398b30995b0cd47ae4c618b6210fc2ef4c4b81ce05a2621c4e7248d305e69f90fc97af0e6c2bb487189ee21c25e1c2bb1e652c6e007931c95fb16ac27085cc950733bc6aa81a11a2d1f9e3f3882895030aec7784a7b84c603da521c44d188528ce10987d8941721144d99311135d27e60e3852e93ef01741b045798af240b24fad14d24e127b67078b4293cb30ac9688c6093b7168c9c949cf941629aa102c5a30b3e42b410284c4938337ac6f68c17179e0d1c03a49b187b2110c20045bb944e16ec519499fa0920a541e6498b888627824bacac91635214604c93ac8c1f16c49cf43758a02183a16cc37505b11efe2d9919487470db41d14757813649023aac3691e4d08860eb82208d1f039498f468783fa4a7a342c37b1fb919d608a8bd68ce7051408942358c3a08d2331c3851a6918961c68d828c3f16f486d46198b66397a0dfc023037d14f628a8c4a8a7713ac8a944a794f62a0c2208a80881f38ec7878360872b14ac298838b212502f609880bc80f301e4331804686130bc457e42d59a0a2f0c6e1427da06236520aac2b3217104b68d386cb0d9a1b64389913b1d45040e44f84ed15a902d605a89f70ce6276c4fc810304fa27e4096867313b6118405a8a4313ed04b609689e5016a27dc8b6830913160b544d8812d13ca20140aa89f5016a27dc0ad82a50566267c1d98e8286130b544d8812d13ca02d414e89f685ab02d44fb867313b605643df88051cea27044fc820988820a5438f412d8ce6276c40281590f7e05544fa80b5025a26c40c5c0ab1f7a018a096c209138219cc4ed80b513ee0f9c0c5812c84130e544f682d50e1e383c33989db02b21efc4028e7513620c24355815513ea02d44fb89f90206)) (q (ReplayFast.packedGroup 6 0x12fc0cb84cf0c364d3412082e300661a9230dc021099e171431283770192186c25f46258b42101c261461ba0324e8a1bbc4bf032e008421d918b0b8a284c2e48269234636b4891871f04f60a0c14082a106ee014412b4377819610346cb8377004a0d0c2b2805b0dc230246d2803d00f60bd435044bf8042171426784c71aa645c489142a182d232ec3cc84ed09ee1f1c542402180420146116913a8043008431284bf0822008431284bf1952284c2a583e31f22154c2a8849d0192032c12882492346448c0398da91b2e36046cf805107762824141828100860a84604861b1b49189601085330b8a133c312825d04f6384c8914625a2da1892352cf87015203ca260c7f509ee1f621abc2871dfe0462010c6a50042093c97e40218d4a133c509802101924cec208803306ae091498384c116824bda1abc0210d4a0324267841100664cec0cb8a1306ae03d474b802101921a9420880330b8a462c509835701ea065c6ff933b0e0a0eec0398e8f14d90d5e00c835690e33a1438c86d102a6432c233827510e228ea747c05b0152293c7474705899e0b341ab80f50e0a3a5e7c3858b012e29b6865837984ea1fca1abc01716ba448a010c6a5032e284c8c585c9099e09a48d18dad1b520de48918e85174e29b438d82510cf24cec63a81391d2e00842c58da5041e0a6c22e9126804300841ab803d18113a5e6cf8043004238d677a8360804331d401085890776355401d807303d62eac0a081b300fe4cb474b46a5899e284c8c585c50b922e2c2638e351aa60b8c06480cb04d2468c6d68da904aa0de43528073051a0eec02890168d4b345c24e84cf00d23f74101803b02da42646aa8d411976020c35251af9dfe1fa25aecdb717662d7452f51a3859a17241348d8f234321f48cac4ed09ee261a8c5c5e71425460e99a83f4a2fb16a421f8e50a2e310ec20692d8a2db16842058cf48c4b12ec654444d889a1144312515380360c7a89dc96509d625c289bc4310866451c87b51358aa20b7c2635127930a13ac4eb49819302449627589bca247264427589eaa23f0c9c7c151178b4a3e2e1608f8aa227111c8c5444b8192133c61982e10b4244b467a844d0896065c03983ad007217ba87fd12704b943ae94f90dd806e03ea86dc5c5079e16842d28cf504ba0b3c05984049fbb17140fe81ff21813eae7ee8274942b02bc50a4a17845a09d468f825c942b0f847d54a138b924012508c5331c25283e0628072941b0b8495a4903887e423c48148e9970e36920abc987132223a40ab896493eb1c3c70781091cc610ec7cc85a524ba3f8c0a08e4882af27d44c68ed30e1e383c735853304fe16bc8298feb11a22624972815691d3283450a8a1312ca285c2d488e9141e4a0c2cc4a0f8a6614e429b8a0f25ca284253ec4a7087e110c53e50bb80be048285cc0b725c5375e98c8dd6a14b14cc925501b9fa602d27eac5370db93dbe2aa855700e538b62aa901b07063d726cecf6f1eb9301e00981de980708b40a48274951713845454b3d80d238b259dcfd515e90d261a4834796760d1c1a28c029677362c1a58c0496732ce459e834506962cea1a4cc071b3a0d246c64af595ea048a849cfd507f641e6520801515e941be19a8be28aeb15d481a506380be3a3a82fc1dd03c241760468222a09b347c8f35031828e47ba80bd14706c13f7668f82569fa310f42a445fb8bf645ca7e1d17708693dbe71d84cc8f8f05643e34f6180be401c81a92c525da048a7afc1bb041e323a7a6c4e51b8d3cd602f92c502460c9c8de4f23890241326eac05f03c11b762fc86dd0ae1285650984e51429220e27684d3110532561948c949b8f3ee488b4c9d9baa371c20f8c9c9ddb4c2c7d2833504de14bc3858ed5877601441b04ead839246849b44ea3a5c249e2736c5a524f12a3e547826f26150e361c68f10951f0cd49b3852f09023c8a53ccfa51a06168419a9367264e10d2539ca7914e62a3a5b5d21b16d5395602c81e119ca005c57acaf5024938a612293188bdb3cb40e493690a5e168c65585ec9bcb451c9564ddb812e42ea5ddc09b1df52ce65dd8b388d4b04bc3524cb19b2e345c2528dac8473062426e8238995f084c88e423f847e30d25bdcb7b195e2ddc0d18cb09aeb09ec92e4c0f89b2303a63fc41b067131160ac8464981f16ac29a859897f30a941c88c7897bf017c0f14bd384fe3fea59fd06305352ca681b85a11f492a4e0d68b90949b11cc26884889483006490c48c783923ea413b85a3045a053c3868f7c91130f8408744d589aa222459484ef1525222627184d7151d135644488c109aa231a2cfc5a30b3e1324704934c946b0c9c70248cb919628d41cd8a4091970e5c1cf8a4c8dc30eac1dd80728d0f38ec7d345fd8576124a1afc5091fcd08be92286e10ae1076e00783fa81ef14d4072cea30add00ce005803303b60d7c34382e301ee08bc04a80e50983065c79a8fc281cb00cc0ed835f01ee0254004800f0d0e039425f82e3045e13046ff84b9263217f41e2422f81ee0394776809505c60034203814308d64bac32592bd03ba05ac0398119032e08ba1e2c5e707891a1e0ed835f006603dc004800d0b12232a07bc2e3097e405c2c581fb1dae03240058687167e03da343c4c1097e405c2c58ed701260b8c0fd807321f6002c0648fc30d0e03da1afc0331c3e) (ReplayFast.packedGroup 6 0xc4c1858bab265a01f46c740c1a3161724204800126d61714060444d859e4af41e7869688130e9401082e10812169412793a28813008417083a50002462c2e284cf089a130c20485c50b9209a412b908107c612f2204c409097919461398eff1cb511361d2844d099e1a2c010444d80420e940cb80010b8a284c2e483c100e6032c0a79352874b00048c585c9074a4dac22c814d24e90ffe2e2907504b90e962678a1300420b8426390850aa6113403983c105c2133c8b340018042171450984cf00020dd61d7855105be44d434584c280030004509837500a2172401085c5099e09a42e7870f0d660ffc2a58b8b074a08b412586a287ff0dd402885c90b9e1c3c3598269000200842678651074a08b412583ff0d472e9c4bd43a5899e0e941ffd2c722cd0e962e284cf14261a2c2d383cf1b4a36a417685650462130c2c582cf07fe09445a08c7519760e94351862f0de230ec353c00b00320c92345c4b922cd19462e4837504d200046d28da91426008417685c5093a159411884cf1a2e1a2c2628553125208b41028d41032a194435383a519764a7c129813f1cb11a2e2e285a326ca244c12c44b7976636dc10b90e6880b00440f141bf850a2482000c02114260f041d9837500a2462c2e485c5099e09a42e7870f0d660004240864b0a962e2c29492eb0986387c1858d8f037e10142d2824b148e2e9c3ce44059756171426784c3059e049c0cb82310b4e0f3c70c8c9707fe094494f8c7519764cb4051807c87ff01442e28257174e02cc2028032837f08b4085828704e90006509837500a2462c2e485cf0e321b441348da900420f041d9839105da17142b287c7037e00040cb90ad00e6350425b8581258e35546cb868b049e092c63a8d8107fe0a5c2338a568d1717241348da90b4e38647e18a96896f133c6d684c322d6367c28b80b480030f041d982ed0b8a127426784c519ea345c2a98581062645ac0398d5517562e246cf812700fe07a41b88000837f12742d191771b3e0dc40df90ad097212dc6a08d971b5a07c428b868b264506fe2e2849d04aa096468b8d1f02963c6c64b8ee11f2636b409a8d55037e35023e3c5c50f8e065c1718921850e01ca3e3c22d04aa09641428f3a86eb284c01082e10f8e435c1ba4871867e0af402e91488f8f21c45098021032e1f1a43ace1312f51f1e17084cf0822032c3e3807290e3008417084cf21ae33d23e3c3c122cd01462d480508d2f3e54150c86d09da2962028c5ad00672bec27688aa804300cc299918b00a20084150461b815a0f1616383fa8543448c8cf83c520c900ce8c580510042284c26780330b4a08b46a9934d048238ec6c4820505420e24236c45308b2052421b42a19f060f146a18a3f09ee21d2019d18b00a200842e28033099e0a84236838906ef121c26142a18b92133c13482a105023c8426142818b4202bc1fa403386ee0a042e2802100a221c48c5846d233e0f1401982491b5100ce037806b099e00cc26185a11ce62f9c056816b0f8d00ce037806b006602b407a909302d511b6267848705ca130a1bbd18b00a200841bb919f07890a0650984cf0b8a186c7169147004201448c5869710e20a041d582c706b90a0650984cf0b8a38b472f83c5228e01bc89185a91d0a1c7c6d48deb0e1e09ec141828104921acc13a8c8708da130c2d08e73021d11b606a806b059e3bdc95e8ded079e00cc0568401179e11b46284871899e1a8626284878b42121a34bc5c904d20ddc150908f0789186e509918b00a200842e284cf05ca130c2d084811cbe0f141bb8487815a0fd21bbc5c904d236a2060c2690dea095a028c0510042284c0608533224641948c583c50a96384c1bb827b0876154c2a8913b228e09d40858ed500e50f168918a7d09ee13ac8a188b286ef448c74287110d5610ec89d914706ee13dc275889b1126466c45343778876448c53e909d09810b8e1168faa8183133c2e280210182462c2298f2109864d342d0913b23ca1302060c02123160b8c06a85c5093a08c4267912306ee09ec38f83c5032e092c128824518ea121c6cb83ff224a0302243ce3b05ca4af4019806b00de03ec14683e5213a05aa1e2c4c7098a38ec2d08431152d0dde50991230042462c1718ba706ee090430d8a13224600848c58ba705c60ddc12085c5099e130c24086a1090e0eac1e24487890e1a5c00d80151bca0d8234bd0350981121e72d8273119d0f1650980212316448c2e284cf098612043508ba705c60ddc1248197077616242438705215a1a5c1e290cb00321f1e00780f48e0b301c0ee43c5877612048a3805d0789121e0cb8a1322461a841dd807307222e9c120818311b6121c00c800f10e2355a243ca5f1b6e2d7424380f11b7a110449046a1859a46846db461ba246133c71d80331e1e0b942c58b011c6a2ecc1668db716ba21f417f81d509da09cc51e437781aa171426784c71aa6131412e8e3b0b4203a4787843106ee0b3425fc015081d0dde5d98db716ba0bfc0098a7d13810b8e0108a130b9209a42f382a122460b8c21d84530e3e09ec823913a85c7133c50980210b9209a48d185e705420b8c8918ba704a231d41bb85c904d236a46cb83ff13010dde71d8f0f1c690b8e2e284c71aa638ec1728f0f04aa01ac2c58c991e7100867d8802108760b8c299906522450b8e26083770192))) (q (q (ReplayFast.packedGroup 6 0x14cc8d7858a810b01840198251048a065c01080010b8a133c0428e2d006e1a92042c0bb006601840cb8a130042021403781f7228e0a32042c0bb1426008400085e700c200cc12281970b8a3e1c04290f71c9102ee0008a13004201840198251048a065c1d783c1037e43aa04ecfcd0e4d021687d809c8067284c00080bb00c2065c2e284cf006602140a88e2d0c96152c0e6858b1dfe040c3f9415180661fcc0198061215a02ec00080211426133c0a8855105be162c580803700b20c7c00d81e082a30004042810300c2284c01080bb032e133c7c3807300720544963832282a3133c2c58efd0221040e0628102822302a409240858066284c01080bb00c2065c2e284cf010a192c2a58529039a162c0eb90b0810b02ec0108a13099e02142a881f70b1621c458040859426008400080bb0bce0694042803300c2065c03e821d00e60544299897b022209045d3411194260084000807d017600cc0d28061032e021410e8073018a1714088825682a301442e787190da21c3c35987110d7a0a8420488b91d06208a088c5e700a2173c38886ab099e04440a880f112f60c9419182a5089a4af483387cc849f39343fc421d80a2179c2e787110d56133c01c821d0a664b1c1508409063e0d5c1528e4c843b162c0468b5a834b00cc03090ad0176284c26781a50aa2162c72a8b00834b0214509803300c242b4010800100fa014405d85e70b9e1c443558197034a087429982a108120d5c7fe844b014a418a10ec4cf0b16395410e41a580aa2d6a042c033010a1fca093c33f03ed021650985e70066021403090ad1ca900ce05d8061032e284c010800100fa17141168033208e049c26784810a96362426192bd085e09d2093c0510b9e1c4435584cf228e09d40fb810b00e600e409392c7063e0a9421883cf026f0fac3fc4127899e19442c54033845a02ec0308a130042000403e85c5099e069401984810a9604dc261403380a2179c2e787110d56451c13a812706ba0a9412783750065093e07f824f06ba0a9481d87f8849f1c4435e881f04962da440c424b84962b920d2ca130042000405d822d00fa01442f385cf0e221af4355827501fe0694019835711723b9455a9173162906965098021099e171429480ff045a000403e80510bce173c38886bd00c2065c1278a4f026e00dc18f82a5034a40ec92d881a834b069440c8b691371093e8a381f70bce043c04ec09d023107de2a882df071d02767c380731dfe0272093d1471932046205dca130042000403e83bd07660ebc0308197078201cc06282310b8a03541c881f701761fcc081c1071a3102ee2678529024e25ec02885c90b9e1c3c35987110d7a1aac204824f152e394405d81031c8a2fbc569424f94ae45f47289143049713b445141f7942600841d78061032e0f04039812707660ef41c8800100fa03542e28231045a293c0fb810b04e907de267852904ea03fc4058051081207dc54b85cf0e1e1acc38886ab0ff202ee7fe83d11c9a0f6c2008403017638f418441f7834a45f440e41a595c62aac5768af107422b2a09bc3e52579018650985c5099e179c03081a5026e09ec0fb824b049d07de010800100fa07da127c24f0b15092e13d84cf03fa25ec50883a483ef09ec0fb41378002008401b80610042133c1918a13099e04dc125857f1aa5092e1258a130042000403e8051099e173c38786b3034a01842e2825504ba039c0718325096e12d415090db0b4d12de2678b8b098a168400a82bd024a45ac7a98438826f284c26785c517160694030858b0aa6074c09b444b91ce236c32790648497284c010800100c201f42f381a5049614cc4bd8409952e4192125c4cf226a17142628d530b164d9412e80e901ce031433983251dfe4b043f441a59426133c2f380610b8a2e2c8a381a504f60a14125909d074a14cc709880a874b2e2c26285a1226d092e0108001099e284c89a81bf007209ec03e80510496131c18f8533054a173c709871100661aac1bace4d06af22842768ad88497092c0108001045a01f41f284ba8497133c50985c51716008489a82870b163bfc1ab87e8834b284c26785c5045a0084000807d226a179c0308051211a097407480e7018a173c191832504961c4438786ab0d6612ec1e790db054a006c1f58acb034a2262125c4cf1716162c1398eff23bd01865098021099e44d41e0806104f606fc125824f8a6621d2125ca13099e17145c58021226a0f0403081bf04f60ecc00085e700fa131426385a122d610c40fbc97b152e1c7a030c02114260f0426791350002171403084c7210a154c507825c80c3008450984cf0b8a2e2c1898061045a354c1028581099e04de38281830183246c41640618042284c1d984cf0b8a2e2c8b5830b06260f0400091350bce095412e80c501c601cc2a984c50b42018477f8431010b239c47088d311b6236489888d480c307942b2820d00c212dc4bd4061a5de07140308183003901f62e284cf05c20324225912d18660f8c3128ec3028600dc6ab80190641000601085c51426133c1ba8001231600842e28a130462133c1d284090182168c1278241049631d422c81430292325c01f80a300fa36948b38241197602141258d81049e31d409b8231258e36b41b681f70cce4cb406b800b187501f66c08c75026e133c03e84c30b02295203eccbb18ea) (ReplayFast.packedGroup 6 0x207629d84c100022074413ca31067b069400085cf0e1e383c19e84e109a620ac431433d867a209a433c00110364e4240ec4cf05c22184705881c90c3133c77f80730aa6218212bc2e1103a169412b4861898e4c643824257818e2e54208414d829a095a42dcea718d920e6584843f15dd20ae73588238a8602d23f1c4d309da20e229dc7e30a75049e45a8126903f01840838fc28fc713043f1881e9043053c0a584108073110401c481f905a13b446e481d8b860b84785481b9036000442c84ed139d206e43c84ed14d51f6e00087db09da203240cc5c305c240b426447ed80021fb42768a2f145228ac81c90f1083e2da23f6c86710c240e23f1c2c321511f762e193808faf000442d8a208f9b0b148e547cb82321fb23e3c47d21a11e9600a83f28f3b24ec5d482f91b291a962d485dc898313048f646a19dbe2742260c6a10b92018c26046a18d421a8e27584ed10811a868ca884c89772d7c25d469780262c32345cf870249137e8f584de8ce70b142494651845a403a25bcf5122d6444a000c0010ca212dc8f5466788fa3ecc8204651800212dc26f446b81923e6c23580f4896f12dc00091ec89bf213c26c8852819f166c2d19393019e01b40a584de897712ec0cd463380d201c41e446258596124a2c0c1970abd15265af937a871f0afc8d943778a9a0ce2000c001071e28e41bb853ba1c620b226fc19b26c912f6161849a897707ec0ee44b7800211361618c6a8897040c1924409a406451a1c7c3770b920e3c00043ff975630ec06e8cba87ef0034007849a87b7003407c438f80c61fd427b84df0fc50dde8bd800086af0f442208ecb1fea3fe405280b31bc50c2621d843f0c22272a000ca130bce000210ec22d07fd00060008357071e08b40d2821d0612049c74281590e321c6c31b86d10cf23f5c1bb84e1161e209c823923b04f6029414d81b301c10dde000821d024e0d5c1848159034a3a1438c86d11fae0e3c45787e1208e09ec2ff871f0d5a095a10ec001034a0d5c1c785c909a613b445a87a502b23a1438787191c1e1b447eb88b11056411c13d871f0d5a08721abc38f045a00040d28357024e0f6c27083f706ee2bdc2ff8e0d04f6411c92d8b0e86ef0e3c0008357024e069411685c701920ddc38f827b07ff433c90043f780020d5c1ed84e1104d0f6e1ab884c874b049c187854904ad0d5e0008356871f00041bcc35710e613845334377887610fc6ff88af06eb1384587435789a60cf6276884e861f0c3c093844104ad0c3e45a8441029907de0fb8e51116907de7288126834b06940fb4127824e22ca184c7a309c21f5a150c4d309da22d40d2917d1161095e45384e115ed093e26f8b2a84973b3c583421d916a0694764814c83ef230c2708b2a834b134c27688c8829b172426988a8824f138458e40e387c6292a062c53b110614ec545888081771684218408580ce0cf2028c015024900e699b824a80670f842d34021914a13b45764001806600845098fb10002014401c814f0176053c0a68084807300840198001099e07dc01080330002014401c8141018a0c3c0568d56818b00cc000805100720a1c0714039824e284c01080010066014401c80c4824f00840198001099e07dc50980210066000402880c50aa20f040df830b01c746cc3f940c5899e038c062814100fa1714093824521b9049e26784c5098e16841858be681c706942e284cf051a01842c5808501c6130c18d832309020ae46368e5f024d06962e284cf032e1a820a6c4cf034a162c2e2814c834b0ef422983e12051014601080330002284c26780510afa087406281a522cd0876509802100660004028857d007315442a984cf00e600e41608324842b22b458341f7806e0b0419041a5a58e4ce42d2902880a3008401984cf00fa000401985c5099e0ddc0108a13000200cc02885e7018a019c189830b015a03d48d98be7042a16941bc4051810a171426780510b1605361bb80e3832e0b7c0568eff1dfa31b40c182c1003902162e284cf098a168481440518b8a133c0308197098a131c6a980510b4209740718084820700241b240f396a61f2a042c30b07ed01f6160832500160fea028c5c5218100ce0198a130042000403e8051029e021405dc551017502165098021010a065c019805104a20914000814f00c2133c03e85c51a0e02ec03582df0bce130c22985a126ee05ac01b831f003203ca028c0330876284c010800100fa1274118814d0a66154405d8c030bce01442e782a120ca040c388870f0e320d5c45c86ab0d661b4423083d11ffa3934201863308bd05460288391077a419472888b8829b284c010800100fa00cc2e284cf029a01ac1d782df070a179c716858b0986114c58085a1086e054408880510b9e1c440d286ab099e00dc18f82a5049d06963ee84ed1041044602c811082a316842678215022e4ddc956800d22a5053601080010066284c03e80bb02860524724803318061fca042c033010a053c2678a13004244d4000807d017502162678a13004244d4019843b000201f40428533017605346019339210a0b3c081d065054241841ab40bb8bce1162042d1351aa6179c1ff4061875e0f040394033810a00cc3f98a130a9612047be87e88067284c01080bb010a1fcc8a381f71426000405d808500c200cc12285c521f6202c13d84cf1c26)) (q (ReplayFast.packedGroup 6 0x1b440ac83cd08ce10ec1a348c992d205544b343478c22451c1a389971fae26921a3c2a5068a0d1c7b48cb900a606ec8b1816c917322b401085af0b961c4436c932f1d6922b645688b58b92099c2f38169215e32ea43ac875134d22b62f380210b5e172c3878e0f0b92099c06888ad24da1ee48d587c4915b1c3c70789bb12d6271c73189f523e915d62ba8bde91530e7c48648a587320d4a451c8e311430a844734209841239ac4fe423387a216bc1194899935a1f6c4bf48838e2a11d4290887782ee0a9438648758dd2008438a84750a423ee40bb82a5132a1c34930896a846711ec82182d1095608cc63d486798a62f4406e8cd490c73f8419f8d9f0f620ca43db482b9fc20cfc6cf8995065226e2413c70d129d207e74f8f5f181d135675f87e882af17240ab40c5818a13522ddc5ad0b7520762d989b08fdb16c43f6412d89d604b21fcc4fd07f11f7627e87dc86e700fc5fa424d849a0dca40dc4e922051fb627490f48063068c018464983ea19223f3c5071cf91f6e23a8eb5185e49f49a382a502ee1c344c947d78f3223723e9c96524c2261a3ccd261119d1c366ea927725890a9e153847709111aee40382a110151ab64f589590542279a31dc9a1129e0a844d2458f8c76163c36f465b80ba00648a441019e060402304cdc91ac615ac6e945639f02047a2a9ced31faa1c5a2a8c27f1b0914ee66a82971b7d137e06c8c88898302dc5968bec86eb059412b402186ea0084260844d09bd10e65198ddc886b1854139441990ee13b453443c181a249b21dec2a51e690ebe02c8fc4874b266c62c89ca86f316bc4d68e911ca21ab44e543758042284a19ec11911f90c4e08c8970861f14dc3df42a18a6e3842132c0b5242a27ca12bca7b202a047a125c5431c21082685580b483d70f8c2239184829b4c64139412785c211f432d87dc806b0e042af4021804207ac29d84c11472053426083bd072200d401082c1222a3d14093414d8b12092a093c1a5024e0a840a682090749092e010853b03c6005400883fa842f051c38641f785720d9201ac035004207ae26084cf00f903ce0cc8d52806b162400080350a760a2401084c12382206c2e4826305da133c0f58d4d0aca1c1498c800d171203ca0f5c001006a14ec14480210982470440d85c904c635342b282ed19da06bc6a6870503c64c6400480f3867a345201ac4c1075e0f041de853b006a162413285890fa500d629d84c1004200042e482630b120ebc1e083bd099e1c1498c81c500c2095c079800d002e44545c4803481e70f043829319075e0ef40f186bb002a00440048fcb006b114c01a879902d203440798cbc806b3c3407e4021806a1304010853b07660af481a4151a286092a01ac53b098228e401a85c9000214ec0a8826303ee083c10c81eb00de0a3c51881a50bce000409385cf0e3619e410b827f107a13b44ac4217861e35fa0f5c03506f200d4010853b02a207dc2f381271dfe041400090890436083c2678a31034a07ac2e7871b0cf2085c13b827b061f0a6c22e871e842f083c2e482630c12075c090812302a6002c14d8b7d042b09fc41e41f78a76133c260858b042e0c4a01ac53b098228e401a410b802e047201ac0350afe042a01ac10b0aa61544299853b02a20084260803503ee106201ac4cf00e6014c0f1803500360c920fbc10500b233940f1410b8a76172400084cf02a2098c01084c10b16086408584cf0a76162c0008eff03ee354c4338cab020a075c40e8b41024107de267858b0a760864000819882a314ec10a858902a107ae0938001146206940fb843f061e038c150837503d50c4e2b1870482a313041de8151024e00041c8853b004228c42e787190da2119c0a986970fa507ae15088ae82a3162429d84c1075e0f0401081eb0a66154c039831301c6207c21d81508833206c43a43138b920004131853b004213040f5831310cd0cf67938ba2862713041e083af0aa601cc29983bd0002133c12b8a9702a1095e1708257083107ae2b280010b92098c0f58867075e0f041de826599ca1a5c38292ef219507ae00084cf03ba4c6426382e103d5008629d84c11472008429d84c10782133c10d858b0a661f9c70887da842b28e42604021898214ec51c84cf098200840008215104d085e26783af000228c40d285cf0e1e383c38886bd0bce162c0938533070e23ec708814d0fae3d543f6421580e2042e0cc91348073042c01c84350b4a2e5201cc10b086d008629d84c1147200842f380010b92099c0b4882b1975008629d84c1147200041328a65067a179c29d87f300423bfc03981c50e09008613287e709821fcc0008a650b92173c3878e0f04c6226410b85330bba40e413d843b0072451c01091d10872085210bc565099e218c2c581eba64a0c4c6d68d551b1e2eac0f58216807340e421d88830071226613287f3000229942e485cf0e1e1acc13180d5099e15fc43182cf114222e4010889913624dac0a388610429228600085c904c6202c44c827b028e052c2ff8c970c8a31d244cc81d02922e9a441d1470873042c8b4843890c3451c21a481d899e3b5c6a9827484cb130429d8a390a761304000881d104e000426782e110c2179c13284198b3e170c5ca8e0b0832052c575827490c74d342639319195509960b480010b92099440d8289196e20ae3cc84ed1001) (q (ReplayFast.packedGroup 6 0x2734424924513a107c605b80071cea16bc01081f111fa0f3431d815505a2275a0f8c0b7000e39d401085c904c608cc0f8834704560e944cd422b8b5e05544b8822b13ad07c601081f1133a092c4d242338b92098c73a8e070e2e1b9438886e90db216bc44c8dab0a020aac4d7860f136d08ae4c382ad072e0de20f8c5af02aa278c12589ea831723242f4401d806e00720b9c7f902aa1fda07bcf7324de3da40f88172800f001c07b85e70d75040613188ac81ef02dc12b8007800e008415080f7020216bc2e687170dca201c3ff8799073e1fd48958803248a1f62080c0f70542062c00385af016e035401084d50202173438b85f90b92098c6d5822b092240d41c890830f32212a115c05f17be15d476b92b082ff26ac49d8798820327744e189b307a23f6207bc2a10b5e00841ba82a102fe0f0c2e4818b000e16bc01085cd0e1e1acc38886ab016e0f342608e4d07a23ff415280a501ee127423e849904c60f6c6d280b3202a31ec2018c971d3604d4050810081ef16bc1e685cd0e221aac2608e4d046603dc8cd898c82ff1354150818b000e16bc01085cd0e221aac05b80d50b92098c1e684c11c9a0a9463585af079a173438886ab09823ff40528e4d0e321b4438b865302fe05dc11589dd12ee27bc42983af1c02274414c9302845716bc2e687170dca188407bc0f708f608aa310c99d248a210a07bc5cd0e2e17e438886e901ee08ae16889d882ff16bc1e685cd0e221aac2608e4d054a0f44241849908e21c1c11582290c52191c0bf8cee84571aac2d783d11ffa1c1c11580a6898326ec4ca82d113850f364d5899305a226ca155c845031226ba150c2ab000e16bc01085cd0e2e1b942e483cd04c636ac27c82a10fe90f36003850700420e3e2e490248613018c1d990c88557001c2e482ab00c508ce2d785cd0e1e1acc38b86e5132626544be823313390aae0038a3909a9062e00380b706121aec2f38007016e062c30d82aa841302ac10442ab8b5e00841558375900e1ffc3fb82d187361e62155c38f0b9213543e382cb07e616848fc42a18ff6200c16887d8831700842608007016e17240c540078c42008405b82a11002035400342a185420aac2f386ac85430aac05b86210b5e00842e687110b9221d41ba80a50bce16bc43182a10b9a1c443558ffd136d0e962d780210b9a1c4437486d9074a49843e9934712d10e9629088830fb63882155c621004202dc06a82ab1002001e2d785cd0e221ba423a85211ee616bc2e687110d561c3c3fc8733000e1fea155c3cd0c4226f44d689d70b5e00842e687110d563ff405283d10d7a0c4c4b883af1fb20e92003c3d105563ff400385f0879b18842d780210b9a1c4405b80d510ea1c540bb8521054a1ba47b984750e1e383c35587d70e1a0f348d589b707a205541558ffd0be21d1c0034621904e188405b85c9100202ac1ba4827816e16bc0108521054a02b41fd479984221642310c021016e13042d785cd0e1e383c31088b9137918862d78521054a46ca260c5af0b9a1c3c70787ff0ff646ac405425782ca17240548256861302ac16583fa860b1c3493042099f9634d426a41278566325205bc0b5016e1eac09380b71199049e09380b70fe1049e05b8021024e082441e41278b922324093426580c60ecc7c24127816e049c11bc83d004208264af82132452258a093c0b70042049c4ac85d10e221ba436c847524a63ad44a88177054a3ee44134127804202dc2e887190da2179c010895712c605642d48fd7129625543108e5e816f0c2435d80b7024e0a843e24127816e0c243e040b7816e228405b82a10f3200842d785cb0e2e17e437288570426491484185710a660e4401085af0b96215c109870f1c1e1c5c329826508fa08242e18127132200ac1cc81b7134a061481a84cd054a0b3c18242098b92099c1e089c6816f0c24471882b11461e6418480210b5e172c38786b30cd2383c38886bd0d5608244d989fd08fa398c708843b0a6602dc4e18127131a08dc4e8926312ed08de1e98e931dbe029415282ad1e6a268205bc27f016e18642608977046e2744167818522bd24ee4d5839f12fd23ee5ef8ddb1ba9049e27e8126914723ec18488a291f700842d785cb06121e6449d898121060e4438b86e5248a0a843878e0f04ca47044c8839911f618ea4c0c799061200842d785cb0e1e383c47187c7041123ee162903490570c2488d47998f320c2435d479986121ab401085af0b961c4418486e91056218c1508799110600842d78309136e055431d48638b961c4437488e311f626ca415c0210b5e172c38886d91d6a0a942e48267130220ac4314981804216bc2e587110dd2220c3cc482b804216bc2e585c904ce1c4436c8eb5054a3d141e0882a92770c2442982a110ad248687281e0922700ec004800b249124361cd89a491fb00842d785cb0e221ba44d989e711f7055444189a0916b142c6d54309861222d2255ce39228d0b4623d818905a212aa464ca3900c50c2618485c90042099c03188ad8a0e36aa1a3c5011b550c261a38801068e00842d785cb0e1e383c45685e713d6275c731830912e122e64f591ab13ad0d1e45a87d7117222b42e482670bce00842d785cb0e221ba444188fb11920d1c1e648fb8f6605543d843cd935605544cc4347804216bc2e587110db21ba44418eb50e32) (ReplayFast.packedGroup 6 0x1c4438786e91c1e201440587f30ca2200a2aec0af15e9088600385c91422088451985e88443157450885c90bce088441e455d947628442ae80071e560a242e4826310f209fc6c04a3b800e0b2c51d8ef1054a26c42d785cb0e221aac46c8edf11a928ee5088ef1119e04245204a3388fe27022aec55d000d1a8635089b285970b2c778455d94661724508822184c63dec2ae8ef11476003c4a388f91bb6088400c81249477098c7bd855d043e2a0a519c5c908fe27045084a2b8126078a514c39923ba2612510ccef175606b46aa4a11800e283e77887e90fe6282600a8b6c940b33b468a81a11a99034e07e80f9027e034a4fac4af082e3e9a4f2c01503c5273e0fe82229383342403149b1899e3dec010499fa57233b24c0c54b0c96362498c8417098d25fe0d58d1092eb014c887495d862e0d9249dc63321f923f674c81ed9d7a07b2464d0131db614ba45cc4811b3922de1998072915b4c4c750852e914714042c548a1a63235da1edc4fd07b522662888f7a912f133c7998020910b2dac9aa4883a6d6295238ac71514e521de60f8b448c0f0acc3034875867214ba431c01116d920e62388f8c905715bc1c880b6904f152c2409198903f44a42a192cd0e4d073e03681cf19551abe5f086ae8fd7120429690a3098918161398cab051d16e63028b3901b22d0a06dc0db0b722d223edcbb7198a037461f47d7a2aa0d8a3e9c14126291e7603891448f3301a403585608e67281452d4649952a2a6c2698a908c8f192432342f5983231dc6e482f51b851c5638a873315ad1d1e1cf8fa08e670ab41588abe8e2b0abc1588aa68d773b8c58a466588a61992356c3850a5d05f60be84328ccb18ec6d4464990722c5c21e8afe8c8f20e4590463b95922c944ba843d160911961cf84648c73476c44244df98a6137c5e84629883e2f1a06dc9e501ba036c610460597b6181462046218c420e5c1cf88968c4322dc1cc88908c1f332c5e080db18f9170e5ce8d6905ee3592067c47d019d0ef61de85c305f60bf45e845c397920bfc6f745b9a5a22d5a2c3c54b1b12375c3254573834619222b5c54b1e45157698c8d3725d113060628daa894f14dc2b944479b4e364c1a58c0a8873365c8288baa832306445a54403a52e14b21edce3b095e3e9a1e6ccd517a2036c64443bd9ba237241808bbc875f0ebc3328b81034e33a21d7cd111526337a1d2cb8119fa0bdc67d423f874a069c11f43a598620364634422b859a08aa1bccb911a520bdc69643759aa2353c1798b98868f07548ef430994fa129c53f8a8884fb0e7c10842378f3a08da115c27d045640fc5d442a1887237f46b9856b1bdd08de5d78da705ee3662119c233046d05ce0b98d8e846f2bcc5918443161508ce5748b03161508ae62d82ef174908469198576841302641e441f183fe15720c5d0211cc105fe6cd8d1d094636ca0b9cbab05e6365a070c4670c720382080c4d108e6359a071d0b30b9902de36c86e91d6a48949374007800e257400382370bce04040718007016e008426a89570fe2252c4a8922b1fe22552080c0b7000e038c08082c504121fc2080c0e3000e00842e887110dd21b644ac84d508ea3ad461782a502ee1c343f840e3800e1fc407185c903161352071c0070fe2001c01080e312b225446e3894e81c702dc73a8007004229944a9895712c611044cf40a782124822003c0b5000e05cc2d7802103e1001e08080a70042017c05b8007046645440b9817f01c6185c915821102ca111c8038a630772005c9a542118b5e25dc4b7881f12e61e64895839f12c905fe2d780210b9a1c443878e0f0d5605fc0b29007014a084411592151ce22752115ce7113a105fe2d785cd0e221af4355817f0456272412bc3d31ce23b7c125c0a5077908ae2d785cd04961c5c3728ff104ae44ac11542579fe21e641cf8982849727747f889d082ff26cc40f89af225605fa119c233020305cc01085af0b9a1c3c70781008467029c0b980210b5e1734119870f1c1e279c90a89ea82e7092c12b87eb014e0a840b94257814e05cc12585c904ca1fca125c173014e092c2e483090fd1092e2e48007014e05cc1848021068e095c3fe8e91054a42a4401824b10150d1e8a887f882e70a6401080b7000e029c1ba81730ff20dd42d785c910024d1c3fa880b0496200c131834682e716bc0b98f4486eb16bc11989710bce39d491589ad13ae3fc44e542338b9a08cc38842d1a2b24b12155c4750a4221dc61742a18b920c2214cc5e709a9095e1f1880b04ae385421d853d0861095e29985431006170c854847d09f2131400a93191dae077a119c6e9110507c62e6870f1c1e239c90a88e2826b11ec2a185b8814f16bc01085cd0e1e383c09a80a70203201c90a880a814f02dc06a8007020204d473a82330b5e00842e6870f1c1e095c93181f10b5e00842e6870f1c1e1c4435e86ab0532485405389d08533029c4ea425792f648544bb42338b5e00842e6870f1c1e08464d99215136d07c64d29215134104d62f3810189aa07c42d78135004217243ff87f705a2201c08082630fea0e5c1088dab1b4a161c6aa413583e2008409a4173854a148440041359c0e1c4437485af0fee2004399847502e6148438a82a505523f843fe8329241603da053c3d31ce247f41948421014204d453880a683e307c42e4818a8457)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f7c647800d2632098c5c48c0b1b0a346c6ac81f300f101ee2ca800702ba012c2e4805b0b0a336464c8335066640d413188b512ca003c11b82e71c7e2e0a02dc2d917bd012e0ae80070b92120c02583b300b6133c1c780c480b71654003815d00960edc2e483b30776233c1c68391074616242be805b04ce00ec5d78d590b92099c241818319e6236c0d6885722fa212202dc3b7071a0eec1d583b30e4a016c03d819d05ce168c11a86631bfa37846fc8d33094a191a1d1c15d0b06012a1c7c4810b0d08d61c685a30cc6435a03dc52f25de3e1c519405b9466057c45b404b800e057402584cf0b2a1f8c24081610b0d012e0ae85e7119e17242ca800702ba120c131804b116a0e3c2878d890666192c977931900f6016c1b28a410032003c1d18aeb046a025c865407b8c9649cc1488e6f1c91012e24185c904c61654003815d119e0e342e887190da20d0c39288b50a1e369c46d845d1b0a016c0548a33033a329c605868b02a6346c01e807b00960794230802326c6182a22ecda70f3a49cc83f8f391b5e162c22e9361197d22d60b085948e4b192c6c48a3325de0ccc7c343a38032494216cc05b20a9070600c900682c3016c858415da23616542e4815d00be292c1338725057a2c620aec5c91496099c10f911b000e1654241872505da0ec40ae816102ce070459388b4838336946aa83430a2a12742408f6f1eba14b46d688e9066639bc16c836d03820e8a392c5c90906144c8a68daa82bb17245258267043e446c22d8483147e36ac28983b102ba00244ae415d830632ec5d58a2102ba29543928c749497446c2ca8165146501561b0852b0a62015484a43f180be23ec6ea8bdf200e071c87e9002871b28442d0838c87d30acc1f483f0947f17242419004947b120451e47eb9e460c443f54a3d9ede22da519c0a924a1284619a9278916f14b429592ef116d0e3619a90371a06042401c838c93f305dc13d8c55091523c608480af14823f2a30bc8f11585052602e8b6c80af0cd41f186170cba3e940a48a1106c2015c0398f2513f128462be89f90dc1283e0e48604941b10ec5944a09864e465a4f6c05d057a349a4d8c53325c924a699b8a3f1925158e19a93691d5a16842b148f983924b942ab860491e3371c56e48278566227a31bcfff13da1b5a2cac04f000d112616083fa856b13cc43940bb8176007440040bb8fee23e400087f3045a013c40280bb0ff616b422485950c6e0ad43ff4637800216543fc85e7100e013c4028475101614dc41c919f0ff902ee47c8001125202ec413880b0b520f7c02788050fe608b400085210b9a28cc1528719141a30cc7e086370f3642bc05988f09253013c40288f900021fd482c927c856b14842e5880b0e1e383c38886e90882496c7648ebb056a09ec8058f689073110c5ee45958b5a0552224c7f30fd223e400082af269240f440282cb0ff102ee3f987e911f2000405d8805101616a429082a505663d143fc42e39e8a20e478040bb845a2db47d48f790b2a0b8c0a3810f17ee112419b80ba91f323e43fb49218a721fba47cc0070fd21fcc2ca81c90596083c3fc82b31e62200c6bb9389101614cc40385a925a522666988fef23f5218e7f089c8904f1fe46e387f68c9326dc6e389a4849f172432484eb049d1fbe26b93b48c57140441345bb87fa16ea1abc5b306ad0cf619e87ee8ac73bb45478a78896f002c0ed432f8b6618aa171c08d26890b2e0e48a0910c63f2c94a85a322c23ea2142c5af1449039629b80e482233414088421d8902319a09bc53917d504468d38397055e49f421f8441069a0cbc18141078566123a00ec01d022211f48688137003a11f40888499020e00544904107803a04dc23e84990032041c83c8284820f007423e81110932087400c90870b920a1447c81c70bd20b2c03781070ac50b2e02c81251e5e078a10ec01d210e11f424c821d1a7e088c04b8051050b04dc3f9421d803a11f408889e5093104de00e847d022212641109087136208b480e8019002a07840f18ddb079e005415281250ba21c4435581368223087414288cf0442007408885c904d20b2c2e2908713620b8c13d836791c247cc4714285803a0884088847d234a233a10ec111043a1fa426a82718156059402883fa843b0b2c088c01d210e26c408888e124ca238a088cef1003a08844d882a50ba21c443558a4b079e407411688ce803b172400e85e9022228e42e4801d0bd200740888d0b09a904462e4801d26de283a067c0591b9d007651e8899141e08842e480cf022209c424c85a30b3612ec00e8269142224a200ec05901520072088c8cf019f226450782211362172410e8a57022209c424c8269019d09c61618a3c82230594088421d941e08841168a3d05da226422d89b10b9212dc527833f043a0b0c24c85a104d2290c25d8d9f26ca0a1402c83ad1812369403d8366843b05940648ce1043a06fc029827103c128f62f389b10b9228f42f385c90996283c0b2805094b3290424c40518152014252bc22d149f239c2e8870f1c1e1c4437488e1201e237a44ccef105862262525c3eb11a92266507847f0b92270444c4a4797d6463c51fc53325b528f62888a3b84d236aa519ced30e221c3c40287f32446200a1bbc47f0a620ddc9744a118976171c4ed9365029624c477081dc941f088450789b10ba2) (ReplayFast.packedGroup 6 0x29fa232c7e1117e22cc45384650d92383c3544465917e22cc45384410b66119484888c11126147418787bf243a22f429988bb1eba0c9c19a88af07b23c742b3907c8a3b230445387290e263832232c8bf1166229c22084652122224a232c8b3114e230c220851d110219bc44d85e3117e0e7c354872d0da2311423287a302a64cfa354c30f0f7e3b2443988bc8cdf147444088c30cde1ae445e872d061e1aa228ec8b5113619bc28e86a98bc622fa337c8c3088219bc3548e0f0f7e3b24439c53304f64b2443948b59fca22d4457466f80be0f447fe8e4d014a0a948038d27258a054c4578327172d1476461844100be22f4337830f11361c9c39683d10d561b4428e4a118b6614dc8df49cf86aa388c8bf82cc812302449d048f99e32104243fcd2d1ad2069c5e4424b87a6383438886ab0d7a3ff41258e4c8faf1104817468786fe3cda31cc7bd02b2276230fc41b08a507460e889c08b870c9c2998fa7016913fe0a78b36885316f48ea43df8a6617647d3832708510efe299888a83e32aac0f84309804242f20e7c021245106b63439110834749cc4e740d381a62cec3f940d38bca13fc2f183df07c216942ce80d304be175c9d284b70fae0fec0d188d1058e0f0c21c8f5b1519068e08c81ce81a713fc2f283df07c216942d080d3035a2a4409e810f23660efc30d83090f3a01c42f18aab03450c262d0859d05be140c26141a38bc60f842f283df096e006c0cc845303462a5c6b841a388a6170c1848985034618e443f41a38526068a2e1c3c308a60ebc3108a971bd90efe7c3861f25de4e5a0d6c0d30b423df41e281ad06f30f842d0850321f2105c7ae41ad8bca178c50884b7078623441ef83e1152e060c10f84531ae220b44548bcb035a33fa069ca1109fe034c224861b0bc60f842d283cf130e263446887f5152223e48d9897d130603fc05a82a5077d034e27f861b09fe0bb406980f107be471c2f285e3093a0f0c72182d509623ba400d8378874b3e1c3f440d387be12dc0694379874a170c0c7837889ff13fc2f2816889ff0fec54d84ff0b4a2b4c5558ddb168209cc8494ad39536003c00d81e309fe140c468882d0f4e238c109802b17392a6e1ef85e5254605a41fd85e3127a2cec091810527322b4c79682c105ca2a6c4684ad3a18a0462508c3fb00364c6a462d06d228d190e0e48e368353348c0d481b30356343a0d4cb9b03522e3218fc6431f92141c23f9177063d190e854901322d611fc7e441a183d2068482b418f82e2190c0d0818e8ad315a425081a9118926060ac88da9173105420883e31c811b4e27485371b811aee10f88790c2a0782294c427099e008400086bb233e012c29446bb815e16741fa4427815e109c2e887110db21aec15283fa8d773ad405a44278c961b4c24086bb0b8a08b42d380af079e07240198d89064e0fec90c80ff0ba21c4435e842711b11b4e35d86d30b8a120445c9117006614ea45cd1830b8a0f841ef80c504691b4e240854b0c9640dc45c80c5214644fc28086d2917312042a59037018a257235dc4810a96362435d864a8da716741ef88b88d774c64025919f082e13342ce91828a77140429485c51301054635d815115f507460c185e703a214ec283869d80363cca1dec3bd1e8e409a0e8c11903a114ee2f1806303050be629d8cb5052a357a178c2f905e20bfc5b843a38746441a234cfa90b464da202ac3351422340c01c85a108d201521dfc475077e3dac35f86c10da61a74244856724792b2e15984e922110b4e1e885b108821efc04e925f0e4e1ca439686ab0d6e1b447fe840108c21bc41698be8959311041e88b7e958713d485a4abf8e221c3c35e8e0f12512ad613681128d77054435d4799a5461e64863856090f301b443c47a984261ea243cc0670445216642c887895172a2c41842f9998e0be45b74aab80e23be20d1ccf7176a068c6904a71824a29c40914a9b9c8600542f28a8f02492a569cc806d1c5508fe26f823f17222a4e0d48b9c95234a6413a4a2b801228ac01d4a8fa54644820e7c1cf021e392a545c21312492a266138b7301b231724edc2e51b2d24f60928911824604f498a48a991520e5c1cc8938915322a4488488b80020a2a41bc93d106d221e53c83f290f7166c4ed46399116221c31c887a950b07846ed81e294ff0afc8f44a7d9eca078a53dcb5f1d2a09ca53cc5a121a129ce21f8e7b1ce129b65368fd694e304f49cc4a6d9cf239c20e0c1c1206929ae05582c507f5100e23f840294d31b841b04a678b623fe2531c44114bf117c52dcff7220d28260ac87ba8cbb042413c8a090cb9295e5ac8ee4949f4df420a4a4b87a62d424aec5c50c96428c5c548b7a06a3264152832721d922d615c9035258a0e441db482ba2124dcc88547e39baa2f7c15281f921fa40d23ebc5e307f6006c00a800f03c607846ed80fc8e4b0abc523460b8426238a2c3c5a5230515ae3eb83c284a7066c129455d8562264a252d0d9149911761638f96813b02743df43b7864e475a1d1ceb3149905f61f0817c86674c843dc90910f6108de7b784c4846b362471d856a83e73dbc296415da1e602d204ac09506c9031602c855c80f714dc4154079858246ca025c0070b2a0574025805f00f23cb410c857f141e168c7be40798b2a012c02f815d0aca1724144807b0766259427585830b12)) (q (ReplayFast.packedGroup 6 0xdb697280b486b3110490640b792be0624429405580aa11fc05b89d1023626cc4ee833d1d090c7e540801c85af015447188070497074c0c0801c83e3042467240b780aa0b5c05b81f100a902de02a8977100e074c907800680ab046c4d989e7016e270c2d68e0d0e221b6435586e922e626840258001100e015418f80b480ab0d644ee88070496279c05b89c3023626cc70687110d5645cc4d0805512ed0d66403824b13ce02dc4e1811b1366383438886ab22e62684025800108b60db41c689768497279c05b89c3023626cc70687110d5645cc4d089d111c6092c40340b793ce0ebc4ee8a13088e26341ef89ef22ca279c1d789dd1426111c4c6811b13660f7c4f784730e221b649c389a113fa0ec435e86ab0e1e16ac1ac89d10d420f4c15285f1044e02dc1ae83271ece03fc4bb8fa911c502de08d89b313ce0ebc4ee8a13088e26341ef89ef08e61b649c389a113fa0ec405a815d016d0d667a88fd3064e0d6405a4447823626cc15885d10e221b643558fb923021a8480d89a087bf284c1d789dd13ce046c4d985c905c200c46e385d113421c4402586ab0d7a444c4e88257100d0ebe22d911a86db046c4d989e70ba21c4437486d91b8e268405a8475185e3ad40bb82a5100e1c34471433d87a62afa171c0b50042148208dc2e313a2046c19e911500390cf617189d107c20cf44af85951c0e1c3c70789fd1cc610ec7cc8976867b279c4fe800105c627441f0833d08e211cc4f785c5006608b44bb433d9f3a386a171c11b083627f419e89e71d0a0db44bb80010e221b6411682e324b6270a1b6c9fd12be001c47189771c22072429988750f3a4b2219ec11b05af00740c088e2823727f488d8fb1100e0cf42e482d7075e2744769870f0d66383c08d836d076246a21d7c3e1227d0db64e1898d0b9247442db89770a6627bc1a3d2e500610cf6403833d13f9046e40389fd023627f4162889722a2201c93d85cb0e1e383c38886bd230e3eb44e1897720de27441ec844323a241241ef80ff19c90cf60108ed30e221ba436c85a9016a046c4f3831f8556238a08dc0211da61c5c32981d3058a461c7d68177063e046c535898d0f82214c015860b03710c7e0e9833c861b074c47142d793f600043e6804b13cd0ade2f187c2853328d43db425b84f609fc12d42838f860a2c940827b04b71eac96787ac845f08bc01085c914750966352851b04f61eb40dd900884930084117c7ad27121e9a0e1c5a51ef21e9a0dbcfd30f5a0e343cd41ab84261e82071c5ab01c612a20c9c05903bd06360068a2a82ff14d4109822e82f30c341744031830600c4416821f0c1633a2018c8e300620376109882c8063087c472900511c600c446b88e7239e48a429c8533016a237c240924b1ae62374471900511ca060c10f80dd0a2500c6416817f11ca16b410f88dd02f200c480288e30b220e442cc853303060a846aa850b01de0ebc06ec4b301b905fe472900511c616b42c883910b3214cc10f8513054105e61348d5481bb20b410980dd0b2216a447340dd905a084c06e82631aa9037641682130b8a037447380271da6473c91487170a6602d432984811cca06da06ec391105a1cf439f831d054a03741348a2081bb17140bc8213093a0bb406a88e71da6473c91487110e2e14cc1b68541016a1b6432984810912133423b8185036e020401786010cae1a0c33d81c305ae0a0c69e8d511c52356a018d00511ca238c46e85990a66164410f80310a160372018c5910b3214cc0c18ce90062098c5c340318b3214cc2c8803101bb0e441504031846212742e687110db216442cc836d05da035406e8031004a05fc61a8b9d18e2027c0408c25005e1224300873f08f211dc2f5417f85da14cc5c38b9d049202042b98d10806308c4176849d173a359404084b30062344206ec3910a660c5c18a86131ac63a6c344863101ba31c40748d5481bb30d45c386f101e232ca03ac17f13e1001645f80050002215400282991a2e22fc3ee800113e212841fb8b8903562ec41618f331eae0c92002c0dd0532345c11883f705da2ebc03a8005181624c46a240dd802612f2002c07507ee2ebc14c87dd097a345c118848305da004c1618c0b1e66364c67383471a1a18043018d591b463aa433f81e90326063400282b706860c7c8b58f0502fd01d612c80cb01920a641fb8b89175e12f41768a7f0fce096c0fe86c7002e018476c8cbf187a302c06e80750586111a53fc4bd03020a641fb821f1711096614c85c71cfa0962498cef319cd0a6622688bf033a0a646d5800110a90a6625e819d117e060414c8dab000227c426e89fa85334aa45af92e9053105fe978817e91832e445498bd0917f12f42f282c31e66060426a47d580d207fc3ea48bd84de24c245dc5e3131920ae23a805f26860e4441548b587c64612459c50700c5224e02f8d27066a40dc29785a1038e4c2c44990c490e704240e48872914f0004824489b871a04623f1c48b091205dc3f144c9898a13241c590a684cb40d4152907283e30b2472341b1836207c448d41d383a606046ea41d383024a248fb8bdf03f2099485d92890212074a449cc991e1210c2132c265030223ea132c5e304c9220669f870490e7231c84d4377a73a0dda3f0d0810cc614ba3d1c58905b11aa60e281de82c30e9c0b0466f874e326228ec0630a0e) (ReplayFast.packedGroup 6 0x212a169c999061e0b4c3ff430f8a6e2782169c2d308ea212c10985710df21b6437484890a320a94194886285a726ac99e82b30dae325437389c912de11e44f042bf84321aa215dc0db048e1f6a15bc7a90f3d0a7e0df843485332aac43c809b21fa18548ab4095801200ec00780948507084c561427d8a7213648e7425ba32615c212ccccd19960bcc5bb422f80c2228a114c9d3045227120c5c18b260508a625489a284233eb400e41ab807212aa05ccc551c39001600287c1013a02e43e1822f0f7606ac0dbc0b9045106b627d847d0c4902e604e8fb10f42027400287c10f8a02e41c881ad0f7617943dc9321073e0e6c3f687af0f621ef428182b9089506b605c809d000a1f041af87af073e0a0a05cc7c50f6a027400287c101721eec1af85e5035a1ee453187bc81731e8404e80050f821f140db80b501721ef43f68c7914ba070e1528fe0836f00143e087a109d21f143da85b3013a14dc23a9269221610ec88f8a5c817302e400287c10f4213a43e287b50b6617943dc93211cae14cc6568f5d076e1eda05cc0b90a061ebc04e87c50bca130205cc0050f821e8427487c50f6a16cc04e85bd0bca4c8472b853324d202d424090f90f723d7471d857f04b21ec403e827b04b619b40e187ea813b02743dd822f0f86179404e87bb0f6602e43d882b3000a1f043e287b9073631e41a3409d85321ebc10887a1036e1f1404e87b9000a1f043d682130f36161413e41b78bca06da14cc249036d08460db80050f820a6427a87a0836f00143e087c3036e13cc3d041b78f4e1f143e180050f8202e43d081b7016a084c91441b78f8600143e087c507f2148205cc229036e02e43e241b784521ecc24287bb036e1ebc14180050f821f146218f9f0a6614dc21d843f016a2ca43db41b7800a1f0424287bb04521f143d084e9053e17943dc8213036e1edc21f87ed04221ef41c8850309021ac49cd85ee853f1f1400287c1016a1e9c223879a85331ebc124c509117d08a63e1822f090a1eea002c5e3000902e62f2809c800b02e43e285e7013a0014114879a81731f1405c80050bc61f0c11787bb0bce141c8e082bf26423ccc3de8897049108a63e18063045e1eea05cc2b70f761e6c2f18062800b178c3e1822f0f76141c66487c3045e1eec0038269000902763d99321013a02e42f187b50f8608bc3dd850704521ef481d82a5112e3ccc124c8231c2908a63e1822f0f761ed49b690a8817302743d987b50f721ebc35c87190bc61f0c7458ed304921ef204ec7b50b664c843dc87c1013a1eec05c87af073e394c52f87c3035a1ef205cc09d0f761f042428332813b1f0499087b30f7208bc7cf87c30f5e02743d085030fda1ef204ec7c106661ecc3da85b326421ee404e822f0f861e843f687bd01721ad439392d70f7e0c3c1678533016a120487c40b98fda1ef427486bd017202d41148533195a0a647ae4229904a1efa05cc4e90a6e0c3c3d386dd0e5502761a182ed07a216cc398872f0f7644ac15d85fd0f7a3ccc2388539243a02d404e82d324be1c9c63180b90e0e0a7c114867c86671ecc3da93210f721ec4199839b0d96297c3eb86ab0f7a14dc8b98e4d016a1eec15284fd1e65161621d843f0c221eda2bfc7b909060e6c7d8932126660d1e3de83470f5913063dc87b1072e0adc3e084e71f624c8412c829304f90ade11782b6835b179426087b50f7215fc3d887af072e1f143eb85330a6e06b405a457f88fa13ec3d787b50ce6124c3d982a50bca1ee42f187c10e8e1f12141c5e50f71096619787b4845f172412c822f0f8909663e285c90f4e0a0c3d6422f8f8615fc3de80b508ea001c01085a91da60b8c388870f0dd2383c12c85370f8208bc28087af05621ecc294879a8aff02d423a87c3000e4594388870f0dd2383c3e2854304b10a0e3e1825b0afe1ec414187bd09a63cc47639049056605dc21d87b30176423c2c2428383921f0c9c48d770f8214cc27282828b0b1f0c2698f3120920a941598a5d1e8a1eca2bfc04b0ac6000444588a70f6e3b4c299843f0e1e4b943dc8e0f0f7a179c86687c08a431f0c12d828a868f0d1c29087c0868f1e843dd84e904260d1c05a8537245215c43e186f90dee179436c8e0f0f723ad499e830f0afd0d1e3d087bb09d2084c2b2858517ae15c43dc85330bca0d1a2c2c6f90df61bdc36c87131c1e3b4c3e185e50f721e9c0e4825b18aa3b249c384890aff1ed499787b28ae734fc82e45218a421ebc15b87bb055e0d0c2d48ceb05c61ecc9c485290a83060c05d45218a0208bc15b44c18bc61f020d5c1ab0f5e0afc44387a687f306ac3d783f90f8912a65f780b487f314cc29c87bd09fa11f41fc8fe709261ed49b687b28357476438b85f90f620e6427881ab0aed12163cd81d30f4d114620884af1e8d10b628288b2826b150c09a92f31cd50eee11690fe81e7018c40440758b8e01d201cc5e70072226c3f4407584aa4804134403980720cc4242842d066a178c1dd857f04323bfc2c2814f172a1144340827701e6098c98c8007262601d468b43bb890a10b42f184a10302006c02e870506ca07141d9858307761b842be8687172a1a0407982630981128602e81e2890b158c8a3803980ba00e41b08d7d0d521b8223cc1090a6e34c493781bb064e39b413c4477838a0582223c53710550f7e2f8848507d5))) (q (q (ReplayFast.packedGroup 6 0x5c402583d709da015444785950096234c27284d3000e08f40e4887307aa383438886ab07a21c3c2d683df044e09e44cb9259026d0f565509389154908f602584ed10d1015627284ed09a6015411e85fb10d508f64368055847a0acc1ea80070b2a21cc2fd82b300aa21747488ae687ab4c04418423d800e26ac1f48e0d0e1e383c44e805507aa247202ac0072712015411e43e9959a2b449c4891687af05c419543d591da46ac48b432b8096001c2ca81370af20cac4b3899510e6265c7b68485067b03fc1938468865729942e6870f1c1e371c4d38951235626da0b8c007067a151c0d281710c5608f41958ed30e1e383c6e3805511aa25a41fc895086570cf42a38007034a05c43158a3e847b27f47a689b6834b3cc415989b7135645943878e0f000e16544a8827f185a23544d4887312d105c62a3833d02e20acc4d741718096120c0b881a50c2d05c60b88a231b8e13b443241718ea628c44d78dc709da3a1470887110e1e1b64355866907d20fac2cb83d707aa393c11e832b02e217ca2a3d23f0b290cf62ca923f026e0bb4025833d134a1654025857f000e04cc5508a1909a609fc824843f153a21cc52241338096001c2ca8e850e221c3c38c86bd1c1e1b442c28a1d0ec21d8c2c38a1b087e4cdc5b4917d1fae3184897854702664b7a2c3c87314011616742870f1c1e1654025800704fe30b44cb887312cd15fe48a88eb04fe1c7c21d843f12160f8c7cc88f4867b012c46980070c5604dc02589a5147e1204769870f1c1e15fc21f833d242115fe4a7827f1cfe39ac21d8533116a4b9452444a989523f2a2bcc8d51b8e234a04dc09b0ad515d643b8a888adf1654404452184fe3bba28ec1d30fe5146e00d800d0639146651385bb160914265e58d2f034e35aa283c0691dd502de05b89ee89c30f8c08744d985d2390a232c4651185064627289f0805b0644016440388fe220420144c1816a008461742a3848e0a8a256c21317ad05fe26e817e8957084c0e7446d866a11b47d242f1888246b212cc2f104b112a6084921888132a1409241ab835610220e7c515039d12162d6907c889712042bc43b7a72a27021bcc231009504c6098932886a30b5c4fd4347828e2ad2184c55519b90b4e85c8597247109960008ed284b711ec5f94137909604dc4eb8309016a096c4ee826509d20b4a09bc30904b6277405a89e1026e276423e884b0426073c4ef84fb242e04dc4ec825b13ba0c2405a884b042627840e789df09f616f423e853704ca26644c28a29078613d46b68df710f22aac3ea855e86131ffc4b7826513320c244d5834713ae0acc09b89d90902236c12d89dd1efa4da42998327109613a4109857120e61be40bb869b06a22db21a3c34711b50c2646d8309068e275a184c8db04b62774132899906f2261451484e7055e0edc1848d1302ee2db44b743b791b6014c132899906f22614157825b13ba139c09b89d909020edc4b78bf7086b06fc96743b793c2099412d83c313ba266451488db026e27644ab85b504fe1b1429992e5051200546da437986f2096c2f4437984ca01e409b89d90902096c4ee85bd0a0627842eb884b04c213a410983b7247e161c2d3803306f22a5c299903284cb099442543f9a42a39ac1f7c9b10169095e35586bd04ad0996132825b13ba04dc4ec84f509d2261489589d6861f1bf4735426593c2096c4ee88db04ca02d43ff81d3088e275a184c25b0fa22772132c13713b20c24299855704b6277446d87ff12de074c02f83f10392275c42581df02ee084c87e8264861304dc4ec88db25ca25ba12dc8db026e276412d938912dd0bbe240917884b702d412d89850bc6277c01082ef1356163c3ff806313ad0bbe2f182ef13ae14743ff42ef8bc6277c09b89d90a521ffa12dc0b504b6275c23a88db026e27644f085e313be16a40108ed306120b8c3888177054a1b6437482ef13321c343ff42ef86864e1c05d85291355096e51c88da826f04dc12d89df109613742f189dc84b713844254137893a278409b89df07de1c3c707825b12ae39ac7318533087625bc46d8007039235bc9648f7d13ae1e742d0859500963e6443a425b893a04dc4ef83ef0e221ba44f0825b016a0edc445853312de236c0e48d6f13ae3b1c0bb81e100b21ffa12dc47b0a86146c14581bb233a25ba09bc9e1093a178c4ee813720a643344ab896f076e08b405a900f0dd21be4149825a826f04dc39585f90bc6277424e82ef016a1f4412d42ef93c20edc18741378e5617e417789ab0bc627744f088db12ae0fe44eb8435130a04dc4cc81d30ffd10d64f085e313ba0bbc4d5895707f2275c28482c31e66212c09a80b487f309fc39585f90e4e1b6446d92cb149a4e340bb82a50ffe15d44cc42ef93c2178c4ee83f912ae414c39486db05de26141af89d71242212a177c72b0bf21ca436d853905de04dc4eb899922a226ec256884a87f3178c4ee89e111b60fe44eb835f130a10d439585f9026e26641628886886b0fe44eb835f130a178c4ee89e10b62441c866843b12de0edc11680b508f6403c37586db209e412c16791b513750fe64f085e313ba14e42d8884b04264c4440d857112de0edc37c822d016a1ba480742ef88e614e439387290e561b6436d85f9149a413c177856e876f236c13d92cf12dd0d1e795896e866700042e8430fa622) (ReplayFast.packedGroup 6 0x1c846d241a58e4235ca0b8c171034e06cc699417192fe35ca099cc8f0f46375204dc5e7023210b466440439e862f92020c4dd227100fe12b88b70d963e2201ec09b007a1c44199803f0e7600f43888e07013500fe01e87110136381c01f809b007a1c443b58769047a38343b2403f813600f438884f31e7a3b4c3b5403d8e8a00f401f874b0136165439f86bd060500fe099809b04ca1d7a01ec03f0e7e1a6c020804302e2069443981810e9200f439c41a582e21a6c0d28771007a1db20d2c03f03021cfa0b8c2a70e7d010e35e83e7034900fe1f3873f007e0a9c119403f808600fc35e8f670e7e1a6c020809b01760b0401e82da82671cfc3a281330e1e383c35e80410136089409b8735247e21cc3a681710e9d089602081c9013617247d885e70e9a0d443af85ad044a09ec13f92cf0e850c0e020803f008648fc439874d250e1d3a099c1330e7e1af43a482a703490b6e3ba88730ed90a9e02085630e8904ce099873f008600fc35e874b1ece0d0c15382c18082026c00e80bb0f0e21cc3b842a783021d42099c69b007a1af43b781a500821d0443987368083010404d8021016a44647b94041816a026c01091190136001c02081330ebd010602087530eb245ec3a8404180860104850423d81362bf43a98ed3047a18ac010423d813616a4132809b0b9a2bf42678021071e1d4a01ec043007a3f3a119c6bd034b00fc02181a4844b177486685331aee1d4a0e2c1c9080506963a58f670e9d04ce04d8043008242dc132409b8e6a1d742f2873f0e8a0b0402c81330136178c0d2803f007a0104037810517e207241a0409b80b20b04099803f007a010404d8bf10246072432d409b80b200f4020809b04de2ffa04dc059058204cc2f181a5013601a49778dd5191e006c0ff82d1259221c204dc059058204cc2f1809b206a0b6400c8408813705842f181a506aa3d8404d801717bd06960e98043007a0104962836117fa0dcc15285ed038a041445e80350cde303460a8e27182617643cb87950ee61e4c7b9847509ce3f6a099c059008600f416d83030266097c602413380b200f4021830300822ff40e48373117a303408282c1026610ec2f1845708a608941bf923f034a3044153839b04fe1da2099c303008600f402c8c1300822ff40e48373117a303408282db0582178c195813301521d7c09285d9182a0e2c47c8c0482670b04119823d026609fc3b3430385820c0c0e4833e86070b6c160805906060cf43ce8338860700f4020825f17f50b6e18182db05820ce402c8330867b0cfc9648f4925290c0e02c82db06060cc695181248607016401e804306e601045fe826f181a04140e482c10bc60caa16dc2c100b2010c01e804105b62ff41b9826f0392041460685e306060cae01e804300822ff48538457182a304c2ec823d0f2d0c0e02c83730bc60b0433a8aab27790b6e1608059067e005c5b642c180b21d140848fc510e6048405492a302120dcc01f8041007a2fc40e282db02120dcc90182c085b704240908fc506620b040a18eb900e6006474642c1821204848708fc482fb0484838814302f908f601f80430f221e2c3be823d1eea48fc34c8fed0f0104ce02181330eea38943bc4133807e010c01e834f02661a645aa8788854f00fc021803d0f2e1e2c3c0834f1eee1a52112c03f0eee1e343c78791044a1e1211ec03f008600f43cb878b0f060d3c7bb8ee4834b010c3bd877d0ef238943ba81090ed904ce021803d00823e8c1a7412d89624aa2088c00d09bd01560ac8fd6808f1654003804b00aa011c0d28111018a0fcc1528f31047a2594275812d072e174438887190d361b441a98467008a054c0928133015618e2096c0070222011c2ca804b018a0fcc11e896e822306942ca804700aa012c08888ef120a16bc27582af0b9a3cc438b89370bf214a449c88a9106a15da088c1a5008e01544668595090616bc088812d02ae2424294827f120e134c824411188761654088896512062422088c4eb0b9a1c4438b87190db21a6c34886d10222239a0d2c04b034a234a11ec01500362db210bc1c91d5a11a410b852e834b1654003804b008e056e06291828267011c2ca85c9026503162d083e1252a0312099c5290bd1011e025804713560154537800709063cc40ad890502ae2a1c9c48964808f015402381330d46371a099c04700aa012c0038483034a055c53a896511fe4e2409941a5853a011a03bc96711a621cc4cb40478096264c03b84eb008d01de02a80070906055c4b28901034a4e2453b4047825a0abc1cb85d11e620cac38887170e320ff436c869b0d221b44153834d06a60c0c953837100ee011c7b182da82b713ac0ad41719eda0cf4702405582e208f44a9823d0b2a015450a81370b2a01e44aa8fd102b2001211ec1370b2a015411e82c1078205c402589950b2a03fc1e08055142a012c7b68996878316540038055047a28540b883c107ae01e40e483d501fe38343878e0f23562e3a1ebc3c11c1a1c3c70791ab0b2a015411e8a15058203fc7b68932858302bc7c582c10b4a46cc8f843d5a22e09e21e0c5af047a01540b883c107aa2494272839b151616421eac5950a52248c49388f109a609fc32790488783165411e8171000e21cc2d785cf0e1e26e422789c6847b05c44b5894b0b2a01540b885c900f2099c1e087ac80ab)) (q (ReplayFast.packedGroup 6 0x126c25389d125f2265a253c44f0169126e4e989d50b520fa4227800706661c4437486d900421ff415580b487d32754227892f13a624b401083e92451113e24d89d11396129c1f489d3089e13949c285cd13aa1c3c707821310be39ac82985330979129e4e989cb09ca113c4e584a7006112f643792e51161129e4e989d504fa4e142cc8533094e4b944e644a793a6011c9c285cd0e3619e43878e0f0b220e44503827f1cc60a6c21d93be889f113c4e5849b8ffa236424ccf2b12d9113e2418031089e27444ea89d3010e05dc19987170bf200044e68c8d090b07244b6444f8906274c19987170bf2194c38886d900021ff4018844f139a21244e885c50902084c6578577036a14cc2478391030a14ac26682a5206a105a227cec713a5111602c80c521de2db2216c1852149100e23f929283a311fc0e843ff845a06fc1398275039644ca132c5330a7209921fcc39902ad0fbe158815687d320cc49743e7817605dc19987110db200042a088011d8e30bc401938910090f7e118859487b7111c93043d78022437a09cc09f02710c1e00083330d260c1a0c8c4d103210f0621c8156860b025c0b54239945e14e45164233838e34fc0ef404380862da20abc1570bca26141198990807f10fc01f423391a20c1411c898707b60f040ab8983087e25943fa82330bc612047be81c900b24b3c0ef898d0a66210413d820f09d240ca119c7f502ae178c05a83db1306234411c8987131a476c4be8233088d08e611c83d713110f6e0ab83db22ba0c121edc98710820f040ab8991026e1fd42f1898d09d22594116810904f206ec4688873016a111c44c897c87af45740ab43ab887e0eaa1e0c991108225342da827f060a055c46889650fea0f044c388bb07ab0fe4274872b0bf23f541f78bd88783055c2f181d31e56263415380b50426129a182c98904730f0411c88d1132226341828840847325341e0898d047226421e0c5e302ad0eae1e98b62860b14e4988821304f62594967822d008202d211cc27f04722102119c4e9108106f632c81bc82af263c0ab83330e1e383c38886d911a226443fa8233131e25940e48f2b130e055c967805904f62db462a81770002122a0abc7f5046623444b28f2b131e0eac0ab423393221fd44c783c1000e0ccc38886e90db2008405a84751d6a30bc152817712ca0c144c789650782001c199870f1c1e1c4437480b5045a403c4c486d900423ad42d487170bf225f411992f9084e26321e0c7f5131e0f041ea824b130d0a9e153813687ab1f2c47943c1931e02d42f3898d108212ac4c843b78a6e0eda1ddc1c902650ede375872924cd0eae4c383978bce011a1c7c5111f690e2e0008fd886ff25c400089691b8e259a1bbc62110810dd600d89e486e74d6463041d183a20dda1b8c1a9108d0d9e1ff800481e70604079413982720cfa079c18909360b2400e84bd0bc603ca1a0c22d14f506260c0818883db00e43319146831313e428281ed03a60d9c1a08fbd000e12ec1318d1703121f921b4c70f1c1e1c4437488031016403c402436786d212641a081ed1f7a06ac1b380390b3613e425d81d3077606fc1d5835c86d30b240f6436784361f3a1a0c51d03d906264f88189101d07b6282801d085a20220cac1ed0329068639585f917b1043e7e3810f03421fe4053818114b1068608781090ff1043e1168181034232ac13c81e100b2043a0d0c1a108e2060400e8fc70ff20edc88285e5136906860dd8fc70dd2264c05a8be51351038e2ea8bd0810f14e4268847304620ccc071912f04fa3b1c445871703421b942fc864d209e47341b48087068105c60b888c086ab464400e43038bce00c212ac5c9013a095401c803084ab027446e88d511ae17ec4694211a2f6446a07cc5c90606095204ec09d238211f404e821106661c3c35987170ca600048bd83550f8e239c10f82c505ae05dc46b88d1105a03e4109881d1eb206e21aac35522f60b5c46988d10732420c41643558f8e027207cd11511b10276333809d0b924dd204ec47d0b8a0ccc38886ab000217242f3837104f6199c27e809d06aa0f6c1a980f9048a0c0a1aac2d7016a43541aa409d8bce0dc416b827b000202740e99289016a4354405409d86e209ec2f38667013a11f42e2800106ce0f6c07cce1711cd02761b882450bce199c27e85c908fa0c0c12282510bce148c04e800d00124c5c0f1409d81f2319404e437186a6239c1a983710fd2411c46743718bce0b5c199870f1c1e1c4435e88d911ae110c8e88a110b86380a1aac9c7136e2694726919b054a31ac4c8435388fa0d321a7c5c900610d360c090d30039033e02880ce807b00f42224341807a2d3219fc03d1d5d019601e8064867b232c4b7432b89fa485a12ac5c5045a095413d800108fa087c19584fd1ab213141df8330865708b48c6901d08fa17141959023098a45b48e3432b91a2171410f822d04aa09ec23e918d203a0cac00e84cb001e251c19e840b097d0cf6429821f1c2e0cc46a88b9905ee46e2195c8d10b8a087c116825504f6463480e847d09220cac70b8331001a0dd2198c949042620ea195c49108163c3c006872286072344181851311ca007416484ca860712cc006801b02e50b6e2e28cf50b02130a160d32b19650a9e8ee929084cb35dc4f8423d8f3a4daa119cd3b044b0abc2ae41a79aaa) (q (ReplayFast.packedGroup 6 0x1ec02583330e220d8405c825708ba26da1b0c5c9066a017c1b085e90afa224a03dc04b06661c4436c84c102ee1ba405a834b08ea000475a82a50e1a01ec16b8553101501ee03d804b06661c4436c84c102ee1ba405a834b08ea000475a82a50e1a0d8c01c87f286c704dc19980b90fe608b40f6880b25aa10fc3fc86ef06c60f3c3d2407b80960ccc38886d9098205dc37480b5069611d40008eb5054a1c3438b85c900f6179c1a8407b8bf201ec4054469869607248ab91410ac6190a20bc3330e1e383c000888b1d1243a42998416886310c405c4439a0e202e20e6c1cd25250e363e48a1f24da2ac21a5c34b09060de62e4830286970d2c47387e911aa233c02388db09aa0004199822d1b8e4b5405c838d11a50d2e8cf80b911ce0de421c8ed30fd20de421c84830b921c4436c834b054a34e446f8427006110e627284198bce238a1bcc7e9119e011c46d8001066608b421f87110dde1b641e7859326e212221a5c8cf1e8a235c48c925a856b3cf43898379056a1724018834b08710ad620c84e5056910e611885c904c60a242a8897a869708c42e486fb000e133c285834b06a210e498c8c8c887308c4131828912f60d4441f827f191a28144cf81c720f50d2e2d782310b92098c14486fb02ee25c44bd835112ce20fc32f827f042615dc1a580131801108e0a08b4114f9105e50680b8881f184405c43dfa05602e21ebc1ed05550f1e0e493690a5e064c240930e877f231c2348fa9082e298218ed15720bd0b561168a7920390b162f183c28573084c4a242b196c2107c5dc42ad85aa0c740ab40e58dd21b6423a80e51d690a761ef880c850b0f3c21141f7850a07dc3f44285815e3fa2138c275119d093e210832706c507de15c81f71fca3fa41d9865b07e6168460b83d683ef07dc7f441bf837e39720fbc01103ed089696781c9086a1c2c3564221801a01da0b2c2ad231d0556207837d23c1046e76982850b9901de1108045834e055c2e4811b008a012c16680770562093a03bc11b12a217240ab81a7008a01dc08d804b059a099c023827f044a264c6bd879d24e6179c16b83c707323632022c11b034e16540ab80a9008901de0d3804b0236055c03b829d144901de0ab84eb0b5e26940aa89b6808b011c2ca816509d6001c1629007024a01141df85af0b9a1c44355843904e2493403b4439808e179c27585af0b9a1c4434d8225132622944d943bf853a2542162c8cd0b5e012c46988d504e313ac0aa411b834e011c2ca82710236055c0d384eb058a3b4c38786b300961654003923f129e00144ca861900ed046e0ab81a709d60b1476987110db21c5c2fc869b008e0abc5988471000e179c523811a858b069c025815709d6467c2e887110e2e1a6c2fc804709d6001c4bd88e70bce129c4d2811b0b461c92127c2671b1d069e46e880112b2069c0038157058a13c44b88873077e093c9c48b2e877f09fc91f871f02a2179c08d42c5834e48fc5328007058a09fc4f542c58b9a1c3c7078971137a21cc4f580b9088639fa0d3c1570b92001c4d6856f11ba25c443981a701721c4412b86ab0dfe266a0d3ce851891069670488a0823b016479640b993aa069c0ab80b9077e272c2f189d1023a255413f884904264c4427a89cd0bca13ec09b839f034a37ba0d3c3bf1396092405c411d8172178c08e83bf139602e40d3905b139904764e883bf1396212410980b90ffa0a9408e835f058a055c4cb8ac30e021b442f2835f02ae0b1409b83c3253a001412f92131cea13ec0bc800f087104761df89cb017204741248156823b04744e889d50a6e0efc4e581a7139a11f405c89a91092084c27a85710df21aac4b690672089069e4e8811d1092069c4ea82130a6a01044b641a7845a25b208ec9d1016a12140ab80b9023a179409b839f04be212410981a6823b274405a848502ae0efc4e5847f0ffa001408e8ef1092605dc2678849042600ac0dc86550e0623640e98ac3132d047605a84850032003c0028157109200ac4e88213077e272c23f87fd173a087c43c8d3f20ba3cbc7e38113023912161df89cb08fe02e43359293090a23621dfc0b9245a21241df895513aa1ff427484bd17b21be437b86d91c1e25b425f81370f7e26e424c88d9098b0724967805913f2078224cc9d50ffa02d408c84471d6a48fc24c8996897f179405c44bd93aa14dc05a8539139a14cc46c92e512d90efe1df88d8894f072413986050f3a082c43a449b8a6e02d21dfc3bf13a221244ea827f262206842998537139a0db44b64499856626a20d0c1a11cd50fa67648ff322e50efe2f180b8826b135c09a439789b6055a0e8c05916d902e64ea81d1072e274c05c80070ffa12644e541d1872e274c05c800707d21ff40e8892a872f274c05c839707d102e64b683e9077e03cc05c42ab80be0afc1168d7d14d2323c082828725e902e611689d306661c3c70787110dd202e480782ab1399113e14a8fbe8557272c05c89d306661c4437486d9000216a41f487fd0a520aac4d4933d132d0efe05c851507d21ff493588f6817302e446c424b84f60efa05cc24b139625b405a87fd13a60ccc3878e0f000216a40e48059259e078413d817701710fa61f4844f0497274c12587fc889f113c4e989d509362c4c58884ab115d126e4e989d50b52113c00383330e2e17e438886e90042) (ReplayFast.packedGroup 6 0xd54009800d002e0d941c881070b4a290c1d48197059e11ac0ab81b700560c1a083c1070b8a12042d381850235065e2408557032e452a0c2c3b90b8a1204065840b075207cc7b781cb1e45046e1dc8309089a046c99c819709664e0c1d4411b837e4ba43858450820f12047da404b8b92098c023810702ae13dc003804b034a01dc2408dab092208843918c170c39041e0038481065501de17780068097125c03b4007820e001c02580f309a9041e88d8007820e046c003804b03a6202a08dc04b003a0604083c00711cd00861de8156800f001c08387e8800f041c3f980070096041c0108ed3045a0d4c1b4410f85aa043a083c04b020e00740c0811b020e1064025801d02ee011c0f085e70b52001c15c8edd04fa06144a087dd0139078620c84ab008d046e0838419008e12ac0ab80211da61c5c2fc80470506243a083c1070096074c02384ab11c1041e02585e70619012e025809a81cb35d405c404b800227ac023804b05ae12ac05a404b8bce012a068c00111b9012e00380e5009603440838333045a1c3c70781cf023602e4823810904f63ebc43041cf800227aa08dc713000210fc92d90c323fe046c91f8aad06522be208dcad506522a7a083c007045a0f5a072c0010625034600089d681370004400404b800225c2023c82d008e03cc1d7804a810f46dc05c404b8fb20004426884b0bce214c416883f1e56012c199870f1c1e215c05a85a91fd60a4c0e7407b813617a2025c82d000e011c3ec8f2b107d011e42680018696012c04380e50b420f8402380d1020e000419987110db2012c02380bb02ee01ea023c11b02ee0d2c023815b80b20782023c1bb008e041c199808701ca0f8405c834b0096031438886e902b611d405a415b97ca02d208dc0e5010e0d2c02580c5020e0ccc38886d90981041e04380e500960d2c00380c50b290396043848301ca01147c5859481ef07742b981e081cb021c1fa80e5009602ec057808681cb0ccc38886d90002021c0bb8f9d091d034694a87f2808f0aa4025804701a2001c199822d0e2603dc05a80d18096021c7d88047132a0d2c043804b0b5a03440ad859481a30d2c04381c9009608b48a08fa9088a021c02580bb111205dc7ce865e808f011c02589a480f30f848f240478552034402580871f62011c03c8ed30e321b440838ab11572113c0724107800e3b4c3878e0f0e221ba4025808709063ec408d824b114e041c21d86511f060f9c21386468497012c0438fb1000e046c1168ed30e1e383c38886e90d7a1b6413d868104e603fc0dd824b185e194492781770bb202ec2138109137e39dc05c424b955e2adc77280b917c6205208dc11b04f62314340411b914e10ec8a34107955e17fc55b404780f2021c1a58047259e09ec14585331efa16848c140e5956217fc55c4047808e03462f382d680f3012c04384830b923ec40008045008e16542f3807904ce03441c64087810e011c2f38a3f010e011c2f382d701ca012c4d2810701ca021c00385950696012c76987110d7a046c439821701720c9c79f8f67088603fc1df899482370394043804b1402021c072804b008e179c24182b510d1041e07280870696011c00385e7009628645528aa9250214e42998aa125ca2912072c0870b2a0d2c00380470bce012c0728873094e168c7be8533020e092c08d87170e1e17e470789b3223a26dc14986a4820f021c0838dc681cb021c02385e7090603945018a53056a21aa125c087020f011c2f38a3e81cb021c02385e71e9a25da043c001010e371c0728087020e092c154c04b12cd092e1a583330e1e383c38886bd0db20004025822d259e07247d4827b01fe222c62a85330a5e0c9c7b380b910e6320405d410781ca041c1a5808706661c4435e804b14a208b47d480ff102e21cc1e392270171039602581070666021c072871312ce08b405a82d701ef26942d483b681cb0ccc38886d900024e1c2c682b305c5021e072804b020e2a945228aa9010e2a842d483330e260d2c11683b715464b3c12592e481cb041c4d981070ff225a41b080e5017202d419987110dd211e44db40e5820e1fe44b48361045a0ccc38886e90d7a1b64000836301ca1dfc56f84751d6a0ca45f282a9037603dc13c83dd23a5039619987170bf21c4400080e501690d8e08387f912d20d8411683330e2e17e438886d90002120c2e48c2f09163ffc56d8adf08e2163492d8acf113e32bc2168edc86c308b41a583330e221af436c80011f52074443980ff078e05dc05c8327213e122a083c00106661c4436c836302ee012c1c5810700020ccc38886d90e1e383c1a5848306fe1fdc1b084c509810e2e00083330e221b641b18177185e0d2c3878e0f0096120c1bf87f906c2131405a43638bce0d2c02580bb06661c4c000848306fe08b40e88361026e02d41b18dc70716471405c438b845a0ccc38886e9208e197413d85ff134d0d8e38c86d10e1e383c38886e913264b5417880b90cba26521b0c0010c91095e116915719560ea437085e88467072418e407b985e201202bc10508ee323a025c05700f6012c23487f280af01ec02583330e221b64000834b00be015c2f383f102ee1f8c2478471054a08cc00b8f6080af0d2c03d805f00960ccc38885c9026e0d8420b85e904f64adc967845d12d20e2c12b83cf0172015c23643618696))))) (q (q (q (ReplayFast.packedGroup 6 0x3e41668d8e80c3179c0a0809902d6059c0b9868f02fa018437086871d623bdc84e8411026505ce0a085e7013205ac0b9817d8406064a0b9c1410bce02640b5816701e6214403086e11d6205cc00881c90a5d05ce04c8ef702ae0b340b9416782ce050414682070b062e24019416782823e4c00681dc80f30114008d23f0022019c01c8453228e0b1c962401180ce01d403c923f01e6000405a847500f606140b38109095200440be4167816a02e406883d906523d04113816680f3019c07980b5000211d40d2923f045a01e40688167817202d40b3804700ea1b0436185b306521bb439685df201a147a0d2d23f00f5000600089e8832f00041324185800214620b3c0010451054600089f082670004332411b8002204a083c00120d103e6000871481a3000431d40bb80022aca054c0012515027600088e4813700043ad407b8002271203bc001154d01d600089a280d3000455d4067800225e2031c00112c1017600089b4809b00045634047800227fa022c001101100ce0008854805300044ff849b06a100761379100800f0f8405c40018052000402e80068003000400e89708053233c00ec033000e00a400e831f008a11fc0f88ce5020a011c20181cb0d2e0b0c1d6800d02ce146c6808394808f0ec486440458b9200cc003801d1e5601ea00ec0d1008a00cc00381c9003a047410c860510e60eec2d19294803b172400e8b270002142c022819d008e098c4f18c6f047228b46d9930f18bd0116019801d000e01142f3804d10e607240e8805922ae019c796404d8b920c0c022c00700020074019802906661c4435e80d1045a21cc0e481d100b23ea405c915722823cb407f80671dfe15345fb852f0b423e2c1938f67084a2b64018c43f135500a6019801d000e011c00085c902ae13dc031850f008a0ccc11687170ca600c443981c903a20164967915702ee3cb4464820f036a06e401480670bce04cc3f0804d252a16846544067a61e2aac87e82d910e9013628a87e102a2352c38e8c1a8063018c022822d0b920074287804702ae13dc0c1804d0b3629ec018936500ea097450b80e9255d00c60318045045a00740198a7b0b92060c287804700ee019c003804d0b4200cc03180450b9200c42f383330e221af4116801d000214bc4648279064e03fc084906d195202e40a8842480cf01342cd85a100c6011411685330a4a09ec034404d8066001c03180450b9200c4116801d14f6026c299854f0a9a01a41ff827b00ce013403a8e5901521a2a04dc063008a08b400e803314f6001c2e480310bce060c19987110d7a143c02380010a5614b4193901300ee497413a80750172198c0a880ff1a563dfc57b4077a022392475b8e69123501a6000888b127d018e019801d000e172423f8063071d00ce00380330135017623f834c806711fc1a687e8803b007402e837900ba00740008033034e001c034862b069d01a602e801d0306007400080690066069c00380bb00ee192c2a5853b0a024c645c58d530b3a47944b8407780ba03e2034c001003a25c400380690612017400e80010066069c02385c90306098c018864b0a9614041d993190b16216c5be4069890201a403681cb03e501760038033013a4b942ab805d003a00040a4801b002e3d8414e405d800e02742408001003a4a544398800809712040e38d3f0aae0832019c033045a0272019c01d00ba0d3c08d805d0096007400385e70b8a12042d38d89064e0f3c19987110d7a0004083803300ed041e2e284810b4e0f3c1998107030a140412a8234830b09544ae411b830a012c00384810b8a169c1e783330e221af400e80010236152c6c48cad064e01de03b80b8830b179c08dc05d01f300741a7405d803a001c02e8185023603e20c2c0070902171404e8bf726d2061419c409d800200744b8405d80ba027409b4185a6d207248c4409d8096007400090bf003a073a02ec00700ba007419984810b8a169c1e7804b0002041c04e842f1f5225c204ec7190da21c3c70780010139041e38c86d10e1e383c38886bd000202e40a88421064e02766c48f5d0a6640e458f8ac121222cba03bc15108410176003804b090217142d383cf06661c4435e801d00ee00cc05c82c7013a0174127409d803a00040a84077890217142d3807700be0f9418483351a4e27b46c489f71b060dd203bc001090217142d383cf066601dc2b1881080ef01dc05c404b800e012c04e811b061212046a380b926b617142d383cf06661c44355801d0002041c0c28067086a01dc02f8af5014a04dc7388abf15b10616003804b013a046c08383090902351c05c85c50b4e0f3c199801d00e606140e4811300ee25d45208e8c80ef1c3c70787110d7a000403b4185800e172432585e882371204034806d038e07ca083c0070096027400e80f9861200042e4897110024b9496781c900b23e04800825708dd02760038481003a351c2e285a7079e172404e8303000224d204ec007090202e4199801d00022afc49f404b80960074068404b800e12046a3935b009501de4148929026d012e0038481252a0dfc00ec0070902172403b804b013a17142268107003a046c2d38d47003606047db89f5032e005c00681cd01f209a489680c919c60ab448f80f48237012c0038481045a0d344674107809602740038211089a120402382c9069a) (ReplayFast.packedGroup 6 0x6de2d885b3137d058e42981b5092621f40b18dcc82a301d403b884c815302a44f78077109d04ce8f183c28227044c0a881b7037201ec0998b648373371420f8c9a836f02e404582b082a3054405c808b177d05465e5807b1b95044e0898c9d017605420dac07907f222420d6c04304e906ae4e189fd0216257a0d3c1ad000106961f686ca822b04540b441978bc600020c8c0010a0620620c4c0b11851061621e8cd282fb00041af82c482f7002c01041738bca00020b6c16b166902b6056844881e72eac6c780f31b2d05ae0368e8682cf3edc08e414f829e019a043c43b087e021a0b2ce3b06ba05560aa83c282c701dc03a8464823b0474023415b807a3dc20abc04300b905466528df3083e37a20a4c1370a421fc209dc14300cd04ce5e2841f1795049e20382ac823b480c02e40f9870e31fa04ed16900b90006000809c80630ca407c803118c5046e01e843082272f543148b668217110413f82d282130294083c00707e902a61cb80a910a500be176802e81e70bcc0ab40d185ee055a05dc2fd02ad02e61808156805700ac0ab40a989c6055a04dc4ef02ad022e17d815680f70bfc0ab4079873e055a03bc4f502ad01d6273815680cf106c22b40638836044a02ec4330171011e21b80b8808b0cd405c4043821202e201ec3e3017100ce116829e805301b43ea401181ce0a8a000c00106a2019c00880bb00cd0006033803d00ea00cc05c856500c6000403c80bb00ba02d40149005024d00f6023856500c6000403380bb008602d2019c03300ea00f42b18066807b019c05a803d006601d4023856500c6000402283db09ce01dc0ab805d011601ec2d983d10151022e0f585e8807b00cc03a804700c600040a88191007a02d42238044807b0cd42b1811b258a2fe464c403388360d0c01e803300cd00f6033804702a214e40318001032201d404d80790176017408380b502f631e41d184a5227a0e6c1c9839d027607bc01e407980ea011c2b28063000202ec05a802908ea022c0ab909700f620e4034d19f017100ce03a80330386011c03180010aca01e40458157212e01ec2d980bb016a40140344033808e018c000807500ba02ec05a856500f2022c0ab80d103d604dc1cd8acb0065034602e807b0b660f4402280a988ea11e437586ed0dc61cac1138d751fd501e629992e50051018e023807900ea019c0798351015211f405d80b50052042c031822d05aa017406880b91a8e06047da849700f6133c0ab86af233503460198329089a03440ab8beb0d3e0592085c47d1f6a16d41a88075099e13f40ab839904fe1b12054c15100ce011c2b281c5016a00cc29c8565015205fc020822d00c503e623d85b104b60ca41e986eb2486443474e40eb88fa17149e340d1899e1374333815080f3074c0224043808a40141ed4011808a011c00885e7026e01e402e81ab1d4602e4021827704e603fc116928d00c5010e00881ab1d4602e42f3807900ba04dc05a80f3000211d402381bb25de010c03185b504fe0eac768822701fe4bd2021c01103563a8c05c85e700f2017409b80b501e6000423a80470d020aac07f804300e902ee0e480bb06a200440228ead259209dc1c381051dfe4a1479240bb808a159406880bb064e0f1a068c0470df23cac00081c9032e2f6401940bb817602e42b281c90d7a011c8a7807b247e01747b380ff1f520efc2d18c8f0292305c16c40bb90e60112053c43b087e103a045c4e70732011c5f586f71c1e0abc88480b5011609ec7358067259e018a045c4e707324bec2c686c480ef07dc0ab87cd20ed01a623a8489193e1b5c1938e0f1f763e0a030c8ab04fe2172026c25902ad00e618d82f502ad008626c8156802738bc01040118022004c2f38078802700447d885e7009a192c0a88061050e08b413c8fc701fe000423980131e5a2db410d8eff111a05dc1128f250a5e22b41938337017203442128d2b0d7e133c8454013802200e402c801280c3179c00880390f3a08f4030801310e60ce410b401380260b2a030c0110f3a013401c82bf0c0a168c136853120e20ce201cc3bb00890046022804d02b600e402685e704f60044030818919910186023864b02a200040bb8473020e04dc24680450dae21cc7078c610171004602281f1007205dc05a80f3000202e400880ff00ba01d41e98606802301140088059021500e601c804d0bce004402290bb191e0d1c2c48132809b09bc008806102420112008c141009a17d42f38141009a086410d806700e608b4107815304f60c1407980690002011c09b80b500220a6c0b3805d0ce20aac7fd86bd0dd201d403d865d240e02e2034c1c91e4a0744297800d06f6006c1c182ac809b019c0268269009a01840ef826f0c1a0112030c05900890136033804502fa01842f38141009a05b4951808b08463cb40ef826b24e604cc03a80691c8202140538d4680d3451c00d8348809b04742f380610282058c0798f870f3a08b409980eb04f602d4008816702d6427405c80f902e603446d08329017601dc0348357009905ce16e912c81f300040ab80f9059a36346c58ba51b220c0420e83290dbe01da0b5c00108761c2c1c4858b099e05ac115815682d708bc0a8881f008d059e59a853c81d701842f38141262a3e1c3ce822d01d604ce1dd81ed193103ae0a085e7262a03cc07581db006e)) (q (ReplayFast.packedGroup 6 0x36020dec441026d06960138dab00e24c3c6aa812d030a069442981bd03972a2c2208834837b08c468b85590a2a23f46a081c9107d0696096930f033f18740068a82830b04b4987885706621a3430e417985121ccc6c04071887601c465881751d2a2e9a0bacb5f11ce22343824071804e36ac989817905d6363c6cf8aab06fa23a46d2835d068a2ae455884411589009e03880271b5a127c1758d96804f133c013806b26123a8496e4071899e009c03580711556067c6aa8d170ad2128c6d68ea11b2d04ce1be90130265053e03388b91c6210420a6c16b1fbd05266c780bb175503460688baa8277019c20a8411027600f20a3cbab01a20b9c6cb4131a56625ea095c85310fa06d46b08d25031e33e2094cded179e03446ef4127887a262a086c159030901ee1c4812705c9008e6d281eb189a008c0058bc91bde01ec00c8dc881eb3ec41754023989a002c01140e393021e9a011c023179100068ae800081c3456c00040df81c6000206cc2490001034e069800081af10a400040cd86be0002061cf29000102fe9d28000817b4c6c00040b3a5fe0002051d0450001028671980008107097c00040738ba60002035c5c10001019e2df800080cb16f4000403b8a060002013c5d70001008e6268019004e008c1924011802236ec00081cf003e178c0008da504be001422d8159199e2a541498d68805b08b413a80ff16d2010a00fc011003e00b403280670d9e17e4000827f2566085401d85e312be084c03b8576807700042f182490076257c4ac895b0a722f62033c00100ca16fc0e7801f08be10ec21f803d0825019692a81cf005a073413f895308820f4422f86cb0d9a1aac35b83eb25ae0b3c00082a51b4a175401c403b8002064417085030b3e0532016c0111b75008e00085d51b49007e6d28f19003e004401681cf1b4a36ec0e68f1308b6008c6dd92b307be369400280e91bda487c30f840d054a0ab2011c43b087e0f7c9598eee803f00440e7801f0fe216d413f8708803f10ec22d8da518960522008c02d039e369400f82470296156c2fa82070076004457580e910fe1f62008cda5048e49cc00882890ab6082c10381e50f3a052c59b85f5016609ec011806700ca10ec7f182270bee1fc2033c24d04f1019601e805c8047116c21f8067194633446278d6b1a5e35246fa812901063c5c050802302ea18fc755854500c900ee6d2801f048e49cc008855b040e1e740a585f5051209ec01681cf019a03a401d811f08b603fc021843f1da2019c284883c8077369400f824702960334074855b040e17d443f8844803f00b40e7801f014602f401d804312d100ee00081cf08b600b400f80a3017a09ec6d280bf04be001419789a702b20914039837300d64a8c4d78575032200ea05fc00101fe09ec22d82890f3a2544021843f029e30b41968727134e1af42df8285082502f60008147003a03fc13d845b1b4a0cbc05e80d504be0a243ce828f00860794103843f029e3b446278c851a5e352405f8175037a18b205ec45b000a02f4951894300e6010a05ec005199e078464140a3803e09ec01681cf08b60cbc0518169215e333a051c001021a051c22d8da501aa097c939828f0bea37ec0f2820b0ff616fc27080f51ad2320c6678c4d1be2169c01b80830256027c225833f0a8a02d200fc27b039e007c051832f0002116c6d2825f24e637ec144879d01aa09ec3f88ca10c8a2f0c2fb8c85044e13fc13c40a3803e09ec0e7845b02d20cbc0f8845b046242bc64580c318b9007e13d802d039e116c00f8005065e028c03980bd1b62017205ec45b0b4a00f48f8896a80e7116c21f814f00e5028e9518f4b0ae901ce6278c8501ae036466887d31795007e000827b005a073c22d8da501aa097c3ce801f087e053c6428ca3065e191200fc00104be0a2422d90310246047c7f185a50396007c02c88cc805b000406f8da501c2001412f879d24e603b40778ec104f602940e7832f03da320c5e48ccf0256028c650814700e6005c2fa820719fa35a40168d2c814702f4051906a81c3073c06f827b08b60cbc05280e1134e3e3c53986cb04061aac8b781ca81c3073c0528131034a21140ac802b01c106960e780df04f602945398203007a017421d845f034a1c22098c0011b4a037c06a8261048a08c40e7827b065e3b0405285e30322320c5058a730406328495d813083af00042f189b301aa09844228249042626b427488d512d24b3c3408577016a03fc02186f70a6e08ea06fc1d701aa02940e7845b03e6037c539815912d21a0408a8cce81bf075c0f9820301aa08c405281cf08b636ec650820d02a64a8c23386cd0c6a037c05181310c7a18bc33083fd08824a846f6420d81aa3924058420381aa073c22d811502b2333a0f9c1d701aa07c61308da483db29cc4a881cd0a7d075e00080a5039e3694002825f01da07b46dd81cd14e6333c22d827f052e35a43f8804304ee048497781d71dcd07be768804283db00046d2825f256636ea0f5c5d50001025e04b8de6800736ec6b48d2d189a2f24641887f0005078606b8c4c839f05cc09b409d808602720e6c27f12a1072e02e8047070a4daa057c9e107863ec40e5861f015d072e0e58fb11bda324405741cb80f22a62057c80b015e041a0e3cfb105d1070e1e182a7199d06fe0158b46837300f421d843f02ad) (ReplayFast.packedGroup 6 0x87c473802f088235c2017c02f06d62e746388c35010204e2017cb9f18e630dc040809f0c4600ba036c011043e0cc46b44035832e05cc04c803500da2cf43198091119d029e170813a812328f408c40358116024c01a82df074900d60cb8065033200d2045c09302e6065c04591210a0e0e041be8199098d022e0cb800d043e024405580a702e602bc42980b3011602e40d78bbd00362e02059c00d01be02ec66d801b1ba102be03c8834814f087c0558def179206cc4164093801a05cc0cb8083043e05a401380a7151e02ac15b8093105902ae5ce8d69017235ca053c00d02e6020c0b480272546029c17085ef027602646f340a7801a05cc0418169004e065c053832306420af491740a7801a05cc0418169014e00340b98083254605a401381e7064a02646ec90cb001a31ac0b98083004e02ac2d28270815700340c18197043e357406040a7801a020c002800d010605cc00c904d0616009c0cb821f105a08fc96382a10143065c4714093801a020c0b98197152a00ac5e88b9d0136199c41b408f87f60fd490c811701a50236166885310fa182203fc00d01062a3c54a8943067a000a038c39b12cd01be006808301c50146130800c802b05cc46d87e91f62116c73980070c3e02ac8d981db08ba02b400a8051015e0f0c069843f038e04a2007c00f188d0186021811c809309d40d680ff14ad00ee98c803a806b131c32085550069009e004800b12790076405827f0fe10036099800d003a4c64013803b9dae1c12013c197043e3554012c0dd11c500760068027003a02fc0cd401d803a009c0cd800c803b0074012800d016605cc0cb84b10076369458d83c3029e03cc0648019151e49443f4403b843e01fa00ec027001a02cc0cb819b0076007483d868c803b065c012801d001a01245558bbb0781012601280f31f62003400d84bb01ae12841664027801a07ec1008705001a08048ab88ce804b00340598025025a009c128840d174d009e059800d09662d7c74a825303f61c1400680b3096621ec2a4808c803b0034059806d203e009c00e80671042293a013c06d0332003200ec06d001a032c0cc400d8166065c0b9800d00da01bc43c804900c22c6c00e80bf0ac223a200ec0b300c2003c0cb81731636012400e8103004d01860248197001a21e4059817300e200ec7838da500c20522038c01d001a01bc0cb806d0ac2023c04980a104a601c40a1813d25fa09d442c8d86814305cc063813f028a001472487df1981024e02480250a72213a047c141029601c699680fb000901260cb8853003b065c0068879033d0036059800d003a0c646d28317062a0ff40048d8f1b2e1d54604401d803a187400680bf109e065c4298049001a030c00e80b3099e05cc0128539109a02840388177052618da038c1dd0a723ec4050883f0fb207245ef80710db24b345268827112901c639382932199012600680c3003a024a006c01d032e05cc038800d0292369404780490127060c766408f829236940b9819701e60df41e59121011e078c00b80fd06cd012606b804901e50036038801d001210ac0068fb1032e05cc0598b1b00120d940468ef10a1a1274541812a811b05cc26a4071801e05cc00e801b128e065c4298061004e36941ad81e31059018605980d11b2e3d6c5c3401d82e6065c7d88aab003a1c846d280610292051c00d80d7059a01c40cb821f011a23ec028408d82e6065c379801901f901c60cb8173003a1c846d2806102922a5400c836680c32aac030401d832e02fc68b8093016e25dc0498197043e2aac0b9806700e242340198a95100e392400e808d161a0c72049c093032e02fc98780250a7236b2050c5390ae21bdc707883f0fb2212c05391068127065c05f89ef1a2e065c05f8973261e087c0128dad0a6e057496481c90bea3504118819480e32eb46788ee0804b04cc0128071032e21e455580931b4a2eec05f930f01660c4465889f2812701c40cb8025017e4c3c6d6821f10ae024c2b38dab02ea345c0fa89f30a6a32c40c38315254a2eac0ea81d91a823c7c6044093832e27f2038c025032e05cc39089e11b4a01e44fe402590ae3554109812f014200ec0b980251f62035c0cb8857165e2b8403883ef0126363a097c12f16be1c14473412f825e002400681e311cd04ce0b98024825f187442b404988aa04ca013c1b507863692012c027032e028401d80250092355403f8da51e0e0f0c58d8155067603cc6d4835b0126214c42b90c50395024e00d8a2080ff028401d8197170e214c03880d10c3a12cc6cb4071801200340f188e28093009c050803b032e2aac3908da500920186049800d00121aea024c0d113b5009601380a1007612bc6cb80251d8a15ec6d2809301a1009601380a1095e365c01284b11a2e00ec06b8197093a35540f48061175603cc068807f1b4a0e0478383c32242273c19d834306b632ec6cf8da9181204bc1b7804880c300340c78cee804f065c0138da9010a05ac0a682231b5a0184474885302da35040bc80711b3e14bc28b8b3282f3009c6d4808502d6088c0a68dad00c223a4429807102ba14bc0b6cb5f033d01c6042838502da220a030c08502d6088c3438eb914a9009e01389bf026e11044f94027804e36ac038812d261e067c0d280271b5601c49878d550ab2061442981cb037a05e403082170c4e))) (q (q (ReplayFast.packedGroup 6 0x2692000c00100ee00ac06a818d00fd000600380d500a208b442b8845009a002c13d8273259e06ec05a8537001e0004426400f87de44f2005c007108a03540288069109a0fbc01c802f0032002c0074019800601f400c860e80d30354028800308fa124c1fb801900f901363338150807f001c4b4401581aa00540b9813702b200b401a803f008b20fc06c84e912e100fe0038c5319aa02c40018a951e9e4a8c3cc807b054225d41e44017804e2f4200ac0d5005a011441f802b00ee005c00a817300162a545bb402d92ee001c06a8051136627f401a822d005a00fc0b9813702b23fd453689c3008f00840c4404582b2073a01fc007005a0354028822d006a26cc4fe8153000627bc2d880890bba1c9c3558ffd100e270c0b9813714da0082016c27b000e035402889fd1366201c01681ce806b238c003803511ba235492b8173026e239c3f488cf09aa00fc365872700aa4b9c17881b911ad00fe46787e90d563ee47fe8e7111a6235c021803d008a011a01ccdb9003230fa01ac8e301b2087c00a882c8043010c00d8fa9004100b611681ad1d0200b2010c03d00c1006e06a803f00be010c009807b23e1005610980170016005200bc0d5042601dc0df935d187100560158b9c8027010c0904007800e01440568007005200e40cb8fb100a20054009848700764722009c0131f6200a4010817b03b5004e0cb800700a205cc30d83c2800f00a40b981971f62016400381f7012a004c0018a8f0041004e00b8059000e07dc04a802902e6065c7d8801b07e60594009806f0099006e1638006802f0f140034013832e05cc00381f700b2025401480391f62168400c801302ca130c15680170eae1012003c173032e3ec401a801b000e21e4555845900d1001e01a801b096e001a01ac035032e3ec44e140078122001c034c069012205cc0868136800f065c01a885300b200a40b98fb10c3e001c87786f505820f340d78c1c806b01640148173032e3ec40478091003600d40b5861f010a0264083800b04461bd4160856d079900d60478093006a110c0344035811e006c0488035005205cc6fc8cd309d20564425401b80b205cc951801a813305cc0cb8fb1169e187c0848022812700d442b84e9005205cc0cb8213134a04dc1cd8def127635ca048c0590009023e02c8fb1138e00147d8803502e604dc423899502b213a4109839b095a1c0c38087fb12d619e4368822d053605bc0724035806a3ec44de89eb0b6601640b98137141211041ac8ff912e202d413d92cf11b900d601481731f6203341fb817d034e008200dc02902e6065c7d88003254208240b480f5006a0024191801a8117056459f8f8e8107072404192c8811300a40cb80890a86332405a40898a72214c04584d70111022e29c89e6811305cc29c808912be04dc02c8539011614cc00288e302b20234533827b259225da046c06b0876110421f89c3007a4aac0178412811712740ae40898a8614e42998231016a02840cb804f12ee4b240e48f7d0b46283c0fe81928107068c382408181aa0142006c1d7001901fe06f800c80fb0aec006407381d20032032c0ef0019018e078800c80b3020c006405784820032025c243001900e6039800c805f091c006402983d6003200dc173024e04a2001c00d03d6000a004c00900162442001c00d02e601f4031802f032e00ec00186f301e205c43ec4003801a00bc032819700fa03b407380630112057c0018aab034638ac77d81f9005207fc02585a308fa09cc0988273032e02d44bd8971107e1b4c4bb4003805e0164006807d02be019407380ed011200bc0cb806303be4c6403f84c908fa003403e8063005e077c98c81e302be065c07881730036000c01c8321098e141c9614003801a019401781e300fa006c0b9806303be4c640cb80e701da02240af807f099211c42d08123052203c40a9800318660c9416f83910412015c09b8081011611040b8885681171ccc1b8408188c61b2c4b88977107e1b6427487e28007003401781e300fa006c03181df2632065c07380ed0112048c14880f102e60b442b5800302e20dda03fc065090208da03ec00d00c6098203dc01711f5018e006802f02e6065c0418a9502d2079c031807b11f6017c02d8017024604f41d3407b801a018c0b9808302d2009c0cb802f245e0c9400d801900b21022031c02f00c6060405e4063801a00bc0418173032e2a540b48a8f00b601f401382cd0072018c25c84b502e20232031c00d00fa05cc0cb8083151e00bc54a816900b600141668039004e4a8c0f3807f00f62e14172811b0816044c08a813d022e018c0f18f2d0abe04442dc82a1011a026c55e407f801a01940b98083032e2a3c03e802f152a05a402d82cd0072009c95180a30b4e1c146ae8243040a149c0408ea502863c447a7807e810305c40b1407d801a05cc04192a302d2065c54a802f00fa2a3c02d81970502460c7d880c505ca0b6a03ec00d032e05cc04181f7245e01f2017c173032e00bc00a8169011607dc91786a7011d00d60838115087100be0b9808b005e4a8c0498f15014e00d40a988e7119a2f4c46b406d81fe292c021403582e6236a017c17311b600d40cb806d001a065c0b980f1011600d42f78323059e0c94152808105be4a8407680e701aa00bc0f283a481030cc454585b30882399c417402f832e) (ReplayFast.packedGroup 6 0x25c2008c007009e0054109800500020164274801107e205cc09b81d10512259c098839b1abe24ec00f4011800e13a40278213000a000402c88cd043e09fc9888d5f11be49cc3ce800302e628cc46d88d307920e6c008401791ba233c3f48f7b01c1005600287d9105a20fc00a884d1ef6074c0b980b5108604dc8ed804302cd0056000883f105a001402c8215107a006c0b98137002a005a00dc089001a213a00bc5b5105a1f64362830f07220e6c107805b1085005600087d9105a01d4268884f0027000c01b80ce801b14cc29b836c8017000417080370642459c48d82bd1275002613f895a800b001400589fd0002215c4f584e911ce01640b981370426202c004927303461e745ef89a507920e6c6b64009800a27f40008857001627ac2748009016a01644b1817f13e6000c17c8ed71b7e0a545bd807316f10016000885713fa002405a805912c605fc4f98173001627ac2748137000605dc61786d910161be400284ad1349002e000885713fa002405a805912c605fc4f990410302239a004ccc912f627f4000885713d6239c02c8963010607242998bd90df61b6c40587ef13e6000c24085570e0a4da407b8c1720ba0b6407c8012800b28cc000c00501aa01440b9813702b2001c0b98015026e002413d8001136626dc4b4822d04e609d49778105001600341cd81611325002e0038001108a00540b980d5002d000600e883f12ee0084000800b000633540228076801702d429b85591bfa13744b94001803a20fc4bb800b00ae012c010801b02e604dc00080a501aa008c4b98003032201dc0e1809501b5002e00e801b02e604dc00a806700020294010800b007a169c24089730047137404488850046021c4b3402394b61182005c173026e0f4c21f8fd716a21b2407f8e0f220e002c08f402192f600760b98137002a002413d822d04e609d4036801d0392239a00ec015001209ec11681ad003605cc09b827500da215c4fe821301fe000405280d500ce02d400e89f30682156426e825d0a6a35e404b8cd6803b05cc08c80b50006199c80389eb0742269200ac01b02e604dc004827b01aa202c40390af02d21f643f487f30d0208b47bc80ff016a084c29b80411726200c0ad80148037002413d800101aa05cc09b801b003a202c40390af0fd21fcc1168f790ff60d6405a401d800200240b9801b026e09ec00e8023007e05640104023801205cc09b80010036007413d8159004225ec0b9813702b20f440008009003601ac2208ac90b664b9c299808912ee1b344b983590d6e02d410e8400804308b4024401d800e09ec4e389a702b225ac0368680803704dc13d80a5003a04c400781ab0042006c13f89c6803704dc06a81590036062c95192a1013900864b1895302b20d6403680b504ee0724466401b82b2042c0c583df12f5002606a8173026e0024403885302b2006c00bc02b002e009c054800316e9006e004800102e604dc0ac80d5100e0204013801b0006330c0178a36803700240008173026e27f404080d913ce0354403802702b2214c05289ef09ae299c046879910cd00260b9813701aa002485781690fb2084c045807901b2005640084e919a90026004882d002a05cc00488e7026e00940ac931105363fec33b86d100aa118421d88d711be00f48c24009800205cc09b80a501aa002442b821301160e441cd89a500be29c402d4009800e00040b98137014a0354004802100360ed43848011007a10ec02e84310d0a04940f392ec803705cc010813701aa0e4403c80d9004e17bc1928019054a129400d843b087e103c4b94021826e035401183910042070454a805a80470cbc0458213108d00861cd899502b23fea004c00102e604dc05285b3001206dc42380030426401c91a808a801316c400d85b102e604dc06a843b087e00f408d81570042000c54a81e7128600240cd81a9109d0086003800102e604dc0529007024a1a140388010803705cc09b8159026e118436486d51c1e19e42f085330a6e02d414d8213107e4b944274015843e03540158077122600945d0400f800e07344db400b800625ca000c173000e005406a8051045a002c000802d006a04dc00792cf038a3ea4119827b02ee006450592cb0c7201b44014019909a4c444f1400f800e04dc00a80d500a208b40058001006a05740078845109e2b240ac85b10fb22f340108846801f001c000800b02ba04dc00a80d500a208b401a800f135e18e45648a6d137e0084401400f805a02d4000800b02ba005406a8051045a084c020400b800e000401a8015005a035442b800b00a227cc4f584dd0426071405a85590a6a315c6bc80b1053205cc0e98023121a04da005c007039e116c42b802d09d2000401a80d513e626dc0ac82130202002c4d28a9502d201ec61c4001800e00d400a8173000603540288137045a05640008857108a45d44238a6d008d00060038035005a00540008173026e056406a8051045a000c109800b09d2003c89589ad13d6006c400400f800e00b40018035002a05cc09b81590426002c27480d500a200cc0078019073602c40118299184500ce0038993135a4d5408786ca80330564116800f26aa0e6c365808b0d5609ec73881ac801f266c7db80ea8017001c06a8051006a00540168c2b196a02c45558879053200cc01181c100a60e6c009899314da)) (q (ReplayFast.packedGroup 4 0xc00381830d3a1352003c0030302000402c800702620a2441f801312e213a46df4007800a004c0008059000e0854007801101fe010c5b4843f0d821b0c2fc872d220e002400685db0b6a199c5ec8958802333940014007800e0014009800300020164008883d12a24c444ad800d19ca03fc0218b69087e1b0c39685e08023001c0098003000a33940088181135a21141ea8a0a8027001c0018005000201644af89b304fe201c4bb8173026e3394008c0ff03dd002e0c080038022238c40380030016074c4f3400b800e000c008880711c625dc0e8800513ce02d44d080bd092a05cc4f7815d0b4200c403040038022201c471897703a20004429800500b2257c05a813513de000c51980070022201c00088e312ee074405a800510a601644af813513de05cc4ee827f136626841f489c30076002c15383c3003d004600380050002016400a8011016a14dc00984e917b2068446686f90fe2254436c8447267a253a009c011016a0054002800100b2005c0098971026202f49888972802f20043f880bd02fe200a009c017000a004405a8537002a084c0008059002602f40e9849502e606740d885a3026e018c032804107be476c4ce40138002005c0028011016a14dc00a821300b2256413f830f0032004c03b40119ef6013c008801703a2) (q (ReplayFast.packedGroup 1 0x16400387e90fe61f643f885b500124c44401800d0bba1c9c36c800b100213a4362848f072201e415293568013000400380590fe209fc002400788b6) (ReplayFast.packedGroup 0 0x65c01481cf0026000c0bb80050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31631 : (runProg 6 (evenMask 217) (s31631,get4 s31631 0) p31631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h44 h64 h66 h84 h90 h96 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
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
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s31631 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4946 u14 14) u26 26) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1167 71),(R Z5420 u29 29),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2210 u44 44),(R Z6992 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3351⟩,⟨⟨(R u7 Z341 7),(R Z5132 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u32 Z1562 32),Z5680,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 Z2544 121),(R (R Z7279 u44 44) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3635⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5248 u22 22),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1837,Z5812,Z1837,Z1837⟩,⟨Z2698,Z7559,Z2698,Z2698⟩,Z3831⟩,⟨⟨(R u66 Z909 66),(R (R Z5354 u26 26) u90 90),(R u66 Z909 66),(R u66 Z909 66)⟩,⟨(R u71 Z2013 71),(R (R Z6802 u44 44) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2914,(R (R (R Z7737 u28 28) u44 44) u108 108),Z2914,Z2914⟩,(R Z4587 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5023 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1231 u84 84),Z5467,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7051,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3412⟩,⟨⟨(R u1 Z392 1),(R (R Z5156 u84 84) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1672 1),Z5712,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,(R (R Z7388 u44 44) u108 108),Z2620,Z2620⟩,Z3689⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5279 u22 22),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1868 u108 108),(R Z5846 u127 127),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2745 u61 61),Z7602,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3875⟩,⟨⟨Z971,(R (R Z5370 u26 26) u90 90),Z971,Z971⟩,⟨Z2052,Z6837,Z2052,Z2052⟩,⟨(R u121 Z2961 121),(R Z7756 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4752 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1369,(R Z5529 u29 29),Z1369,Z1369⟩,⟨Z2407,Z7146,Z2407,Z2407⟩,Z3471⟩,⟨⟨Z518,(R Z5181 u84 84),Z518,Z518⟩,⟨(R u66 Z1753 66),(R Z5742 u127 127),(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨Z2659,(R Z7452 u28 28),Z2659,Z2659⟩,Z3738⟩,⟨⟨(R u71 Z739 71),(R Z5303 u22 22),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6740,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2834,(R (R (R Z7648 u28 28) u44 44) u108 108),Z2834,Z2834⟩,(R Z4215 u22 22)⟩,⟨⟨(R (R Z1047 u22 22) u29 29),(R (R Z5386 u26 26) u90 90),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2075,Z6861,Z2075,Z2075⟩,⟨(R u121 Z3048 121),Z7796,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4796 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z5095 u84 84),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5568 u29 29),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7200,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3525⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R (R Z5204 u22 22) u26 26) u90 90),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1799,(R Z5787 u127 127),Z1799,Z1799⟩,⟨Z2675,Z7498,Z2675,Z2675⟩,Z3784⟩,⟨⟨Z788,(R (R Z5325 u26 26) u90 90),Z788,Z788⟩,⟨(R (R Z1974 u110 110) u118 118),Z6771,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2876 u127 127),Z7707,(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4325⟩,⟨⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5402 u26 26) u90 90) u127 127),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2115 121),Z6904,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7828 u44 44) u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R (R Z4915 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R (R (R Z4950 u14 14) u26 26) u90 90),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u71 Z1174 71),(R Z5424 u29 29),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2228,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2228,Z2228⟩,Z3357⟩,⟨⟨(R u71 Z361 71),(R Z5136 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5692 u127 127),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7288 u44 44) u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3647⟩,⟨⟨Z635,(R (R Z5257 u22 22) u127 127),Z635,Z635⟩,⟨(R Z1844 u44 44),Z5818,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2706,Z7564,Z2706,Z2706⟩,Z3837⟩,⟨⟨Z926,(R (R Z5358 u26 26) u90 90),Z926,Z926⟩,⟨(R u71 Z2021 71),Z6807,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u128 Z2924 128),(R Z7741 u28 28),(R u128 Z2924 128),(R u128 Z2924 128)⟩,Z4635⟩⟩,⟨⟨⟨Z160,(R (R Z5046 u14 14) u127 127),Z160,Z160⟩,⟨(R u57 Z1250 57),Z5482,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2321 u61 61),(R (R Z7078 u44 44) u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3418⟩,⟨⟨(R u66 Z477 66),(R Z5160 u84 84),(R u66 Z477 66),(R u66 Z477 66)⟩,⟨Z1718,(R Z5716 u127 127),Z1718,Z1718⟩,⟨Z2635,(R (R Z7394 u44 44) u108 108),Z2635,Z2635⟩,Z3707⟩,⟨⟨(R u7 Z707 7),(R Z5285 u22 22),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1879,Z5855,Z1879,Z1879⟩,⟨Z2764,(R (R Z7614 u44 44) u108 108),Z2764,Z2764⟩,Z3883⟩,⟨⟨Z977,(R (R Z5374 u26 26) u90 90),Z977,Z977⟩,⟨Z2058,(R Z6843 u28 28),Z2058,Z2058⟩,⟨(R u57 Z3019 57),(R (R (R Z7763 u28 28) u44 44) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4781 u22 22)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u22 22),(R (R (R Z5080 u26 26) u84 84) u90 90),(R (R Z270 u2 2) u22 22),(R (R Z270 u2 2) u22 22)⟩,⟨Z1375,(R Z5534 u29 29),Z1375,Z1375⟩,⟨Z2429,Z7158,Z2429,Z2429⟩,Z3498⟩,⟨⟨Z529,(R (R Z5186 u84 84) u127 127),Z529,Z529⟩,⟨(R u66 Z1757 66),Z5753,(R u66 Z1757 66),(R u66 Z1757 66)⟩,⟨Z2663,(R (R Z7464 u44 44) u108 108),Z2663,Z2663⟩,Z3758⟩,⟨⟨(R u71 Z746 71),(R (R Z5311 u22 22) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1931,Z6746,Z1931,Z1931⟩,⟨Z2848,Z7679,Z2848,Z2848⟩,(R (R Z4271 u26 26) u90 90)⟩,⟨⟨Z1058,(R (R Z5390 u26 26) u90 90),Z1058,Z1058⟩,⟨Z2080,(R (R Z6874 u44 44) u108 108),Z2080,Z2080⟩,⟨Z3071,(R (R Z7808 u44 44) u108 108),Z3071,Z3071⟩,Z4856⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5104 u29 29) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5574 u29 29),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u128 Z2488 128),(R (R Z7223 u44 44) u108 108),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3572⟩,⟨⟨Z580,(R Z5210 u22 22),Z580,Z580⟩,⟨(R (R Z1815 u67 67) u97 97),Z5793,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2679,(R (R Z7518 u44 44) u108 108),Z2679,Z2679⟩,Z3803⟩,⟨⟨(R Z807 u96 96),(R (R (R Z5330 u26 26) u29 29) u90 90),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u7 Z1984 7),Z6778,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2885,(R (R Z7723 u44 44) u108 108),Z2885,Z2885⟩,Z4359⟩,⟨⟨(R u7 Z1135 7),(R (R Z5406 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2145,Z6911,Z2145,Z2145⟩,⟨(R u128 (R (R Z3315 u96 96) u127 127) 128),Z7835,(R u128 (R (R Z3315 u96 96) u127 127) 128),(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩,(R (R (R (R Z4921 u14 14) u22 22) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R (R Z4973 u14 14) u29 29),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R u32 Z1191 32),Z5450,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2237 u108 108),Z7022,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3378⟩,⟨⟨(R u71 Z365 71),(R Z5141 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1605 u127 127),(R Z5697 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2602,Z7338,Z2602,Z2602⟩,Z3656⟩,⟨⟨(R (R Z650 u69 69) u73 73),(R Z5265 u22 22),(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨Z1850,Z5824,Z1850,Z1850⟩,⟨(R Z2717 u84 84),(R (R Z7584 u44 44) u108 108),(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3859⟩,⟨⟨Z941,(R (R (R Z5362 u26 26) u90 90) u127 127),Z941,Z941⟩,⟨Z2030,(R (R Z6814 u44 44) u108 108),Z2030,Z2030⟩,⟨(R u57 Z2941 57),(R Z7745 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4671 u127 127)⟩⟩,⟨⟨⟨(R Z164 u2 2),(R (R Z5064 u22 22) u84 84),(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z1341,(R Z5502 u127 127),Z1341,Z1341⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7103 u44 44) u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3427⟩,⟨⟨(R (R Z489 u73 73) u90 90),(R Z5167 u84 84),(R (R Z489 u73 73) u90 90),(R (R Z489 u73 73) u90 90)⟩,⟨Z1726,Z5722,Z1726,Z1726⟩,⟨Z2646,Z7421,Z2646,Z2646⟩,Z3713⟩,⟨⟨(R u7 Z716 7),(R Z5290 u22 22),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1899,Z5866,Z1899,Z1899⟩,⟨(R (R Z2770 u118 118) u125 125),Z7625,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R Z3987 u26 26) u90 90)⟩,⟨⟨Z986,(R (R Z5378 u26 26) u90 90),Z986,Z986⟩,⟨Z2067,(R Z6847 u28 28),Z2067,Z2067⟩,⟨(R u57 Z3029 57),(R Z7767 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4788 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u66 Z286 66),(R (R (R Z5084 u26 26) u84 84) u90 90),(R u66 Z286 66),(R u66 Z286 66)⟩,⟨Z1384,(R (R Z5541 u29 29) u127 127),Z1384,Z1384⟩,⟨Z2440,(R (R Z7167 u44 44) u108 108),Z2440,Z2440⟩,Z3506⟩,⟨⟨(R (R Z543 u67 67) u73 73),(R (R (R Z5196 u22 22) u26 26) u90 90),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨Z1773,Z5758,Z1773,Z1773⟩,⟨Z2667,Z7480,Z2667,Z2667⟩,Z3762⟩,⟨⟨Z754,(R (R Z5317 u26 26) u90 90),Z754,Z754⟩,⟨(R (R Z1949 u46 46) u54 54),Z6758,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2857,(R Z7690 u28 28),Z2857,Z2857⟩,(R (R Z4291 u26 26) u90 90)⟩,⟨⟨(R (R Z1074 u69 69) u81 81),(R (R Z5394 u26 26) u90 90),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u57 Z2086 57),(R (R Z6879 u44 44) u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7813 u44 44) u108 108),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,Z4876⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5108 u29 29) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1490,Z5657,Z1490,Z1490⟩,⟨Z2507,(R (R Z7244 u44 44) u108 108),Z2507,Z2507⟩,Z3615⟩,⟨⟨Z589,(R Z5218 u22 22),Z589,Z589⟩,⟨Z1821,Z5798,Z1821,Z1821⟩,⟨Z2683,(R Z7528 u28 28),Z2683,Z2683⟩,Z3823⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5334 u26 26) u29 29) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1992 7),Z6786,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7727 u44 44) u108 108),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4399 u29 29)⟩,⟨⟨(R u7 Z1145 7),(R (R Z5410 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6920,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3323,(R (R Z7845 u44 44) u108 108),Z3323,Z3323⟩,(R (R (R Z4937 u14 14) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R Z5012 u14 14),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z1212,Z5454,Z1212,Z1212⟩,⟨Z2241,(R (R Z7032 u44 44) u108 108),Z2241,Z2241⟩,Z3385⟩,⟨⟨(R u71 Z369 71),(R Z5148 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5706 u127 127),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7359 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3671⟩,⟨⟨Z683,(R Z5270 u22 22),Z683,Z683⟩,⟨Z1863,(R Z5836 u127 127),Z1863,Z1863⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7594 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3863⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u84 84),(R (R Z5366 u26 26) u90 90),(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,⟨Z2042,(R Z6829 u28 28),Z2042,Z2042⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7752 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4733 u14 14) u84 84)⟩⟩,⟨⟨⟨Z185,(R (R Z5068 u22 22) u84 84),Z185,Z185⟩,⟨(R Z1363 u28 28),(R Z5524 u29 29),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2347 u125 125),Z7126,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3439⟩,⟨⟨Z509,(R (R Z5177 u84 84) u127 127),Z509,Z509⟩,⟨Z1749,Z5735,Z1749,Z1749⟩,⟨Z2655,(R Z7447 u28 28),Z2655,Z2655⟩,Z3722⟩,⟨⟨(R u7 Z723 7),(R Z5295 u22 22),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6723,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2830,Z7631,Z2830,Z2830⟩,(R Z4099 u14 14)⟩,⟨⟨(R Z996 u28 28),(R (R Z5382 u26 26) u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2071,Z6857,Z2071,Z2071⟩,⟨(R u57 Z3033 57),Z7774,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4792 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u66 Z290 66),(R (R Z5088 u29 29) u84 84),(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1391,(R Z5553 u29 29),Z1391,Z1391⟩,⟨(R Z2452 u127 127),Z7187,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3519⟩,⟨⟨Z548,(R (R (R Z5200 u22 22) u26 26) u90 90),Z548,Z548⟩,⟨Z1790,(R Z5778 u127 127),Z1790,Z1790⟩,⟨Z2671,Z7490,Z2671,Z2671⟩,Z3776⟩,⟨⟨(R u32 Z777 32),(R (R Z5321 u26 26) u90 90),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1957,Z6763,Z1957,Z1957⟩,⟨(R Z2872 u127 127),(R Z7695 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R (R Z4303 u26 26) u90 90)⟩,⟨⟨Z1114,(R (R Z5398 u26 26) u90 90),Z1114,Z1114⟩,⟨(R u57 Z2095 57),Z6893,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3231,Z7820,Z3231,Z3231⟩,(R (R (R (R Z4905 u14 14) u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R (R Z5114 u29 29) u84 84) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5670,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2516 57),Z7267,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3619⟩,⟨⟨(R Z596 u108 108),(R (R Z5230 u22 22) u29 29),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1828,Z5803,Z1828,Z1828⟩,⟨Z2693,Z7541,Z2693,Z2693⟩,Z3827⟩,⟨⟨Z868,(R (R (R Z5338 u26 26) u29 29) u90 90),Z868,Z868⟩,⟨(R u7 Z1997 7),Z6793,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u128 Z2909 128),Z7732,(R u128 Z2909 128),(R u128 Z2909 128)⟩,Z4539⟩,⟨⟨(R u71 Z1158 71),(R (R (R Z5414 u26 26) u90 90) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z6955 u44 44) u108 108),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3335,(R (R Z7849 u44 44) u108 108),Z3335,Z3335⟩,(R (R (R Z4942 u14 14) u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4947 u14 14) u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1169 71),(R Z5421 u29 29),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2212 u44 44),(R Z6993 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3352⟩,⟨⟨(R u7 Z342 7),(R Z5133 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u32 Z1563 32),(R Z5686 u127 127),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2560,(R (R Z7283 u44 44) u108 108),Z2560,Z2560⟩,Z3642⟩,⟨⟨(R Z625 u29 29),(R Z5250 u22 22),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1839 u44 44),(R Z5815 u127 127),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2700,(R (R Z7561 u44 44) u108 108),Z2700,Z2700⟩,Z3832⟩,⟨⟨(R (R (R Z912 u81 81) u84 84) u90 90),(R (R Z5355 u26 26) u90 90),(R (R (R Z912 u81 81) u84 84) u90 90),(R (R (R Z912 u81 81) u84 84) u90 90)⟩,⟨(R u71 Z2016 71),Z6803,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u128 Z2921 128),(R Z7738 u28 28),(R u128 Z2921 128),(R u128 Z2921 128)⟩,(R Z4619 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5035 u14 14) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5468,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7071,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3413⟩,⟨⟨(R u1 Z398 1),(R Z5157 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1677 1),Z5713,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2623,Z7389,Z2623,Z2623⟩,Z3691⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5280 u22 22),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1869 u108 108),(R Z5851 u127 127),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2757,Z7603,Z2757,Z2757⟩,Z3880⟩,⟨⟨Z973,(R (R Z5371 u26 26) u90 90),Z973,Z973⟩,⟨Z2053,(R Z6839 u28 28),Z2053,Z2053⟩,⟨(R u121 Z2962 121),(R Z7757 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4762 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1370,(R Z5530 u29 29),Z1370,Z1370⟩,⟨Z2413,Z7147,Z2413,Z2413⟩,Z3489⟩,⟨⟨Z519,(R (R Z5182 u84 84) u127 127),Z519,Z519⟩,⟨(R u66 Z1754 66),(R Z5746 u127 127),(R u66 Z1754 66),(R u66 Z1754 66)⟩,⟨Z2660,(R (R Z7457 u44 44) u108 108),Z2660,Z2660⟩,Z3739⟩,⟨⟨(R u71 Z740 71),(R Z5305 u22 22),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1924,Z6742,Z1924,Z1924⟩,⟨Z2836,(R Z7649 u28 28),Z2836,Z2836⟩,(R (R Z4255 u26 26) u90 90)⟩,⟨⟨(R Z1049 u29 29),(R (R Z5387 u26 26) u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2077,(R (R Z6865 u44 44) u108 108),Z2077,Z2077⟩,⟨(R u121 Z3058 121),(R (R Z7799 u44 44) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4797 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5096 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5570 u29 29),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7202,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3546⟩,⟨⟨Z575,(R (R (R Z5205 u22 22) u26 26) u90 90),Z575,Z575⟩,⟨Z1808,Z5789,Z1808,Z1808⟩,⟨Z2676,Z7499,Z2676,Z2676⟩,Z3787⟩,⟨⟨Z795,(R (R (R Z5326 u26 26) u90 90) u127 127),Z795,Z795⟩,⟨(R (R Z1975 u110 110) u118 118),Z6773,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R Z2877 u127 127),(R (R Z7708 u44 44) u108 108),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4327⟩,⟨⟨(R (R Z1128 u94 94) u118 118),(R (R Z5403 u26 26) u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2121 121),Z6905,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7830,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩,(R (R Z4916 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R (R (R (R Z4951 u14 14) u26 26) u90 90) u127 127),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u71 Z1175 71),(R Z5425 u29 29),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2230,(R Z6999 u28 28),Z2230,Z2230⟩,Z3372⟩,⟨⟨(R u71 Z362 71),(R (R Z5137 u84 84) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5693,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7302,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3649⟩,⟨⟨Z641,(R Z5260 u22 22),Z641,Z641⟩,⟨Z1845,Z5820,Z1845,Z1845⟩,⟨(R Z2714 u84 84),Z7566,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3841⟩,⟨⟨Z932,(R (R Z5359 u26 26) u90 90),Z932,Z932⟩,⟨(R u71 Z2022 71),(R Z6808 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2927 u118 118),(R Z7742 u28 28),(R Z2927 u118 118),(R Z2927 u118 118)⟩,(R Z4647 u127 127)⟩⟩,⟨⟨⟨Z161,(R Z5049 u14 14),Z161,Z161⟩,⟨(R u57 Z1251 57),Z5488,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2334,Z7080,Z2334,Z2334⟩,Z3422⟩,⟨⟨Z479,(R (R Z5164 u84 84) u127 127),Z479,Z479⟩,⟨Z1720,Z5718,Z1720,Z1720⟩,⟨Z2637,Z7398,Z2637,Z2637⟩,Z3708⟩,⟨⟨(R u7 Z710 7),(R Z5286 u22 22),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1893,(R Z5856 u127 127),Z1893,Z1893⟩,⟨(R (R Z2766 u118 118) u125 125),Z7615,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3884⟩,⟨⟨Z980,(R (R Z5375 u26 26) u90 90),Z980,Z980⟩,⟨Z2059,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2059,Z2059⟩,⟨(R u57 Z3020 57),(R (R (R Z7764 u28 28) u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4784 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u22 22),(R (R (R Z5081 u26 26) u84 84) u90 90),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1378,(R Z5535 u29 29),Z1378,Z1378⟩,⟨Z2432,(R (R Z7159 u44 44) u108 108),Z2432,Z2432⟩,Z3500⟩,⟨⟨Z538,(R Z5190 u84 84),Z538,Z538⟩,⟨(R u66 Z1758 66),Z5754,(R u66 Z1758 66),(R u66 Z1758 66)⟩,⟨Z2664,Z7466,Z2664,Z2664⟩,Z3759⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5313 u26 26) u29 29) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1937,Z6747,Z1937,Z1937⟩,⟨Z2852,Z7685,Z2852,Z2852⟩,(R (R Z4275 u26 26) u90 90)⟩,⟨⟨Z1064,(R (R Z5391 u26 26) u90 90),Z1064,Z1064⟩,⟨Z2081,Z6875,Z2081,Z2081⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7809,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,Z4868⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5105 u29 29) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1484,(R (R Z5576 u29 29) u127 127),Z1484,Z1484⟩,⟨Z2489,Z7233,Z2489,Z2489⟩,Z3575⟩,⟨⟨Z583,(R Z5211 u22 22),Z583,Z583⟩,⟨(R (R Z1817 u67 67) u97 97),Z5794,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2680,Z7520,Z2680,Z2680⟩,Z3805⟩,⟨⟨(R Z808 u96 96),(R (R (R Z5331 u26 26) u29 29) u90 90),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u7 Z1986 7),Z6779,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2888,Z7724,Z2888,Z2888⟩,(R Z4367 u127 127)⟩,⟨⟨(R u7 Z1139 7),(R (R (R Z5407 u26 26) u90 90) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6912,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3317,(R (R Z7837 u44 44) u108 108),Z3317,Z3317⟩,(R (R (R Z4923 u14 14) u22 22) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R (R Z4977 u14 14) u29 29),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨(R u32 Z1200 32),Z5451,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2238 u108 108),Z7024,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3380⟩,⟨⟨(R u71 Z366 71),(R Z5142 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5700,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7348,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3658⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R Z5266 u22 22),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨Z1851,Z5825,Z1851,Z1851⟩,⟨(R Z2718 u84 84),Z7586,(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3860⟩,⟨⟨Z942,(R (R Z5363 u26 26) u90 90),Z942,Z942⟩,⟨Z2033,Z6815,Z2033,Z2033⟩,⟨(R u57 Z2945 57),(R Z7746 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R u66 Z178 66),(R (R Z5065 u22 22) u84 84),(R u66 Z178 66),(R u66 Z178 66)⟩,⟨Z1355,(R Z5508 u127 127),Z1355,Z1355⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7114 u44 44) u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3430⟩,⟨⟨Z493,(R Z5172 u84 84),Z493,Z493⟩,⟨Z1729,Z5723,Z1729,Z1729⟩,⟨Z2649,(R (R Z7440 u44 44) u108 108),Z2649,Z2649⟩,Z3716⟩,⟨⟨(R u7 Z719 7),(R (R Z5291 u22 22) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1900,(R Z5870 u127 127),Z1900,Z1900⟩,⟨Z2825,(R (R Z7628 u44 44) u108 108),Z2825,Z2825⟩,(R (R (R Z4057 u14 14) u26 26) u90 90)⟩,⟨⟨Z989,(R (R Z5379 u26 26) u90 90),Z989,Z989⟩,⟨Z2068,(R (R Z6852 u44 44) u108 108),Z2068,Z2068⟩,⟨(R u57 Z3030 57),(R Z7768 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4789 u26 26) u90 90)⟩⟩,⟨⟨⟨Z287,(R (R (R Z5085 u26 26) u84 84) u90 90),Z287,Z287⟩,⟨Z1388,(R Z5548 u29 29),Z1388,Z1388⟩,⟨(R Z2448 u127 127),(R (R Z7168 u44 44) u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3512⟩,⟨⟨(R (R Z545 u67 67) u73 73),(R (R (R Z5197 u22 22) u26 26) u90 90),(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨Z1779,Z5761,Z1779,Z1779⟩,⟨Z2668,(R (R Z7483 u44 44) u108 108),Z2668,Z2668⟩,Z3763⟩,⟨⟨Z758,(R (R Z5318 u26 26) u90 90),Z758,Z758⟩,⟨(R (R Z1950 u46 46) u54 54),Z6759,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2858,(R Z7692 u28 28),Z2858,Z2858⟩,(R (R Z4295 u26 26) u90 90)⟩,⟨⟨(R (R Z1075 u69 69) u81 81),(R (R Z5395 u26 26) u90 90),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R u57 Z2089 57),(R (R Z6880 u44 44) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 Z3104 128),(R (R Z7814 u44 44) u108 108),(R u128 Z3104 128),(R u128 Z3104 128)⟩,(R Z4882 u127 127)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5109 u29 29) u84 84),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5661,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2509 57),Z7245,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3616⟩,⟨⟨Z593,(R (R Z5223 u22 22) u29 29),Z593,Z593⟩,⟨Z1822,Z5799,Z1822,Z1822⟩,⟨Z2684,(R Z7529 u28 28),Z2684,Z2684⟩,Z3824⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5335 u26 26) u29 29) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1993 7),Z6788,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7728 u44 44) u108 108),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4511 u127 127)⟩,⟨⟨(R u7 Z1146 7),(R (R (R Z5411 u26 26) u90 90) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z6921,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3325,Z7846,Z3325,Z3325⟩,(R (R (R (R Z4938 u14 14) u26 26) u29 29) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R Z5013 u14 14),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨Z1224,Z5456,Z1224,Z1224⟩,⟨Z2295,Z7034,Z2295,Z2295⟩,Z3386⟩,⟨⟨(R u71 Z370 71),(R Z5151 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z5707 u127 127),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7372,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3672⟩,⟨⟨Z689,(R Z5274 u22 22),Z689,Z689⟩,⟨(R Z1865 u108 108),(R Z5837 u127 127),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7595 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3864⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R (R Z5367 u26 26) u90 90),(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨Z2044,Z6830,Z2044,Z2044⟩,⟨(R u121 Z2955 121),(R Z7753 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4735 u14 14) u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R (R (R Z5072 u22 22) u84 84) u127 127),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R Z1364 u28 28),(R Z5525 u29 29),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,(R (R (R Z7133 u28 28) u44 44) u108 108),Z2401,Z2401⟩,Z3443⟩,⟨⟨Z514,(R Z5178 u84 84),Z514,Z514⟩,⟨Z1750,Z5736,Z1750,Z1750⟩,⟨Z2656,(R (R (R Z7449 u28 28) u44 44) u108 108),Z2656,Z2656⟩,Z3733⟩,⟨⟨(R u7 Z725 7),(R Z5296 u22 22),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1920 u69 69) u97 97),Z6725,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2831,Z7632,Z2831,Z2831⟩,(R Z4131 u84 84)⟩,⟨⟨Z1023,(R (R Z5383 u26 26) u90 90),Z1023,Z1023⟩,⟨Z2072,Z6858,Z2072,Z2072⟩,⟨(R u57 Z3034 57),(R (R Z7787 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4793 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u66 Z291 66),(R Z5092 u84 84),(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1392,(R (R Z5558 u29 29) u127 127),Z1392,Z1392⟩,⟨Z2454,(R Z7192 u28 28),Z2454,Z2454⟩,Z3521⟩,⟨⟨Z551,(R (R (R Z5201 u22 22) u26 26) u90 90),Z551,Z551⟩,⟨Z1791,Z5779,Z1791,Z1791⟩,⟨Z2672,(R Z7491 u28 28),Z2672,Z2672⟩,Z3778⟩,⟨⟨(R u32 Z778 32),(R (R Z5322 u26 26) u90 90),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1963,Z6766,Z1963,Z1963⟩,⟨(R Z2873 u127 127),Z7698,(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R (R Z4305 u26 26) u90 90)⟩,⟨⟨(R Z1123 u94 94),(R (R Z5399 u26 26) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2099 57),Z6895,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7823 u44 44) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R (R Z4906 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5127 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1553,Z5672,Z1553,Z1553⟩,⟨(R u57 Z2518 57),(R (R Z7268 u44 44) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3620⟩,⟨⟨(R Z597 u108 108),(R (R Z5231 u22 22) u29 29),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1830,(R Z5806 u127 127),Z1830,Z1830⟩,⟨Z2694,(R (R Z7548 u44 44) u108 108),Z2694,Z2694⟩,Z3828⟩,⟨⟨(R (R (R Z885 u2 2) u22 22) u26 26),(R (R (R (R Z5339 u26 26) u29 29) u90 90) u127 127),(R (R (R Z885 u2 2) u22 22) u26 26),(R (R (R Z885 u2 2) u22 22) u26 26)⟩,⟨(R u71 Z2007 71),Z6795,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2911,(R Z7733 u28 28),Z2911,Z2911⟩,Z4543⟩,⟨⟨(R u71 Z1161 71),(R (R Z5415 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z6972 u28 28),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3337,(R (R Z7850 u44 44) u108 108),Z3337,Z3337⟩,(R (R (R Z4943 u14 14) u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4948 u14 14) u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1171 71),(R Z5422 u29 29),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2213 u44 44),(R Z6995 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3353⟩,⟨⟨(R u7 Z343 7),(R Z5134 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1590,Z5687,Z1590,Z1590⟩,⟨Z2563,Z7284,Z2563,Z2563⟩,Z3644⟩,⟨⟨Z628,(R Z5251 u22 22),Z628,Z628⟩,⟨(R Z1842 u44 44),(R Z5816 u127 127),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2703,(R (R Z7562 u44 44) u108 108),Z2703,Z2703⟩,Z3833⟩,⟨⟨Z917,(R (R Z5356 u26 26) u90 90),Z917,Z917⟩,⟨(R u71 Z2018 71),Z6804,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u128 Z2922 128),(R Z7739 u28 28),(R u128 Z2922 128),(R u128 Z2922 128)⟩,Z4623⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5041 u14 14) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5472 u127 127),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7072 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3415⟩,⟨⟨Z440,(R Z5158 u84 84),Z440,Z440⟩,⟨Z1712,Z5714,Z1712,Z1712⟩,⟨Z2632,Z7390,Z2632,Z2632⟩,Z3694⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5282 u22 22),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1870 u108 108),(R Z5852 u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2758,Z7607,Z2758,Z2758⟩,Z3881⟩,⟨⟨Z974,(R (R (R Z5372 u26 26) u90 90) u127 127),Z974,Z974⟩,⟨Z2055,(R Z6840 u28 28),Z2055,Z2055⟩,⟨(R u121 Z2963 121),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4763 u84 84)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5078 u26 26) u84 84) u90 90),Z247,Z247⟩,⟨Z1372,(R Z5532 u29 29),Z1372,Z1372⟩,⟨Z2423,(R (R Z7148 u44 44) u108 108),Z2423,Z2423⟩,Z3491⟩,⟨⟨Z525,(R Z5184 u84 84),Z525,Z525⟩,⟨Z1755,(R Z5751 u127 127),Z1755,Z1755⟩,⟨Z2661,Z7459,Z2661,Z2661⟩,Z3754⟩,⟨⟨(R u71 Z742 71),(R Z5307 u22 22),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1925,Z6743,Z1925,Z1925⟩,⟨Z2839,(R Z7650 u28 28),Z2839,Z2839⟩,(R (R (R Z4259 u26 26) u29 29) u90 90)⟩,⟨⟨Z1051,(R (R Z5388 u26 26) u90 90),Z1051,Z1051⟩,⟨Z2078,Z6869,Z2078,Z2078⟩,⟨(R u121 Z3059 121),Z7803,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R (R Z4798 u26 26) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5097 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5571 u29 29) u127 127),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z7211 u44 44) u108 108),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3547⟩,⟨⟨Z577,(R (R (R Z5206 u22 22) u26 26) u90 90),Z577,Z577⟩,⟨(R (R Z1813 u67 67) u97 97),Z5790,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2677,Z7500,Z2677,Z2677⟩,Z3789⟩,⟨⟨Z797,(R (R (R Z5328 u26 26) u29 29) u90 90),Z797,Z797⟩,⟨(R (R Z1976 u110 110) u118 118),Z6774,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2878,(R (R Z7714 u44 44) u108 108),Z2878,Z2878⟩,Z4335⟩,⟨⟨Z1129,(R (R Z5404 u26 26) u90 90),Z1129,Z1129⟩,⟨(R (R Z2131 u73 73) u97 97),Z6906,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7831,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩,(R (R Z4919 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R Z4960 u14 14),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1177,Z5448,Z1177,Z1177⟩,⟨Z2233,Z7003,Z2233,Z2233⟩,Z3373⟩,⟨⟨(R u71 Z363 71),(R Z5138 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5695,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7327,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3651⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R Z5261 u22 22),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨Z1847,Z5821,Z1847,Z1847⟩,⟨(R Z2715 u84 84),(R Z7578 u28 28),(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3854⟩,⟨⟨Z938,(R (R Z5360 u26 26) u90 90),Z938,Z938⟩,⟨(R u71 Z2023 71),Z6809,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2939 57),(R Z7743 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4659⟩⟩,⟨⟨⟨(R Z162 u2 2),(R (R (R (R Z5057 u22 22) u26 26) u84 84) u90 90),(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R u121 Z1274 121),Z5496,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2336,(R (R Z7091 u44 44) u108 108),Z2336,Z2336⟩,Z3424⟩,⟨⟨(R u66 Z481 66),(R Z5165 u84 84),(R u66 Z481 66),(R u66 Z481 66)⟩,⟨Z1723,Z5719,Z1723,Z1723⟩,⟨Z2638,(R (R Z7407 u44 44) u108 108),Z2638,Z2638⟩,Z3710⟩,⟨⟨(R u7 Z713 7),(R Z5288 u22 22),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1894,Z5860,Z1894,Z1894⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z7623 u44 44) u108 108),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3885⟩,⟨⟨Z982,(R (R Z5376 u26 26) u90 90),Z982,Z982⟩,⟨Z2061,(R Z6845 u28 28),Z2061,Z2061⟩,⟨(R u57 Z3021 57),(R (R (R Z7765 u28 28) u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R (R Z4785 u26 26) u29 29) u90 90)⟩⟩,⟨⟨⟨(R u66 Z284 66),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u66 Z284 66),(R u66 Z284 66)⟩,⟨Z1379,(R Z5539 u29 29),Z1379,Z1379⟩,⟨Z2434,(R (R Z7163 u44 44) u108 108),Z2434,Z2434⟩,Z3501⟩,⟨⟨(R (R Z540 u67 67) u73 73),(R (R (R Z5193 u22 22) u26 26) u90 90),(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨(R Z1759 u97 97),Z5756,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2665,Z7472,Z2665,Z2665⟩,Z3760⟩,⟨⟨(R u71 Z749 71),(R (R Z5315 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6750,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2854,(R Z7688 u28 28),Z2854,Z2854⟩,(R (R Z4279 u26 26) u90 90)⟩,⟨⟨(R (R Z1070 u69 69) u81 81),(R (R Z5392 u26 26) u90 90),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z2082,Z6876,Z2082,Z2082⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7810,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4869⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5106 u29 29) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1485,(R Z5579 u29 29),Z1485,Z1485⟩,⟨(R u128 Z2490 128),(R (R Z7234 u44 44) u108 108),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3579⟩,⟨⟨Z584,(R Z5212 u22 22),Z584,Z584⟩,⟨Z1818,Z5796,Z1818,Z1818⟩,⟨Z2681,(R Z7522 u28 28),Z2681,Z2681⟩,Z3806⟩,⟨⟨(R Z809 u96 96),(R (R (R Z5332 u26 26) u29 29) u90 90),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u7 Z1987 7),Z6780,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2897,Z7725,Z2897,Z2897⟩,(R Z4379 u29 29)⟩,⟨⟨(R u7 Z1141 7),(R (R Z5408 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6916,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3318,(R (R Z7843 u44 44) u108 108),Z3318,Z3318⟩,(R (R Z4925 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R Z5008 u14 14),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1201,Z5452,Z1201,Z1201⟩,⟨(R Z2239 u108 108),Z7026,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3382⟩,⟨⟨(R u71 Z367 71),(R Z5144 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z5701 u127 127),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z7349 u44 44) u108 108),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3663⟩,⟨⟨Z679,(R (R Z5267 u22 22) u127 127),Z679,Z679⟩,⟨Z1854,(R Z5827 u127 127),Z1854,Z1854⟩,⟨Z2719,(R Z7588 u28 28),Z2719,Z2719⟩,Z3861⟩,⟨⟨Z943,(R (R Z5364 u26 26) u90 90),Z943,Z943⟩,⟨Z2038,Z6816,Z2038,Z2038⟩,⟨(R u57 Z2946 57),(R Z7749 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4719 u127 127)⟩⟩,⟨⟨⟨(R u66 Z180 66),(R (R Z5066 u22 22) u84 84),(R u66 Z180 66),(R u66 Z180 66)⟩,⟨Z1358,(R Z5521 u29 29),Z1358,Z1358⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7124 u44 44) u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3434⟩,⟨⟨Z497,(R Z5173 u84 84),Z497,Z497⟩,⟨(R Z1734 u2 2),(R Z5731 u127 127),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2651,Z7442,Z2651,Z2651⟩,Z3718⟩,⟨⟨(R u7 Z720 7),(R Z5292 u22 22),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1905,Z6714,Z1905,Z1905⟩,⟨Z2826,(R (R Z7629 u44 44) u108 108),Z2826,Z2826⟩,(R (R (R Z4059 u14 14) u26 26) u90 90)⟩,⟨⟨(R Z992 u28 28),(R (R Z5380 u26 26) u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2069,Z6853,Z2069,Z2069⟩,⟨(R u57 Z3031 57),Z7771,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4790 u26 26) u90 90)⟩⟩,⟨⟨⟨Z288,(R (R (R Z5086 u26 26) u84 84) u90 90),Z288,Z288⟩,⟨Z1389,(R Z5549 u29 29),Z1389,Z1389⟩,⟨(R Z2450 u127 127),(R (R Z7169 u44 44) u108 108),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3515⟩,⟨⟨Z546,(R (R (R Z5198 u22 22) u26 26) u90 90),Z546,Z546⟩,⟨Z1787,Z5775,Z1787,Z1787⟩,⟨Z2669,(R (R Z7484 u44 44) u108 108),Z2669,Z2669⟩,Z3764⟩,⟨⟨(R u32 Z768 32),(R (R Z5319 u26 26) u90 90),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1951,(R (R Z6760 u44 44) u108 108),Z1951,Z1951⟩,⟨Z2863,(R (R (R Z7693 u28 28) u44 44) u108 108),Z2863,Z2863⟩,(R (R Z4297 u26 26) u90 90)⟩,⟨⟨Z1103,(R (R (R Z5396 u26 26) u90 90) u127 127),Z1103,Z1103⟩,⟨(R u57 Z2091 57),Z6881,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u128 Z3115 128),Z7815,(R u128 Z3115 128),(R u128 Z3115 128)⟩,(R Z4888 u127 127)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5111 u29 29) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5662 u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2512 57),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3617⟩,⟨⟨(R Z594 u108 108),(R (R Z5224 u22 22) u29 29),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1824,Z5800,Z1824,Z1824⟩,⟨Z2685,(R (R Z7535 u44 44) u108 108),Z2685,Z2685⟩,Z3825⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5336 u26 26) u29 29) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1995 7),(R (R Z6789 u44 44) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2903 u64 64),(R (R Z7729 u44 44) u108 108),(R Z2903 u64 64),(R Z2903 u64 64)⟩,Z4523⟩,⟨⟨(R u7 Z1148 7),(R (R Z5412 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z6926,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3326,Z7847,Z3326,Z3326⟩,(R (R (R Z4940 u14 14) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),(R Z5021 u14 14),(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5459,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2306,(R Z7043 u28 28),Z2306,Z2306⟩,Z3388⟩,⟨⟨Z386,(R Z5152 u84 84),Z386,Z386⟩,⟨(R u1 Z1663 1),Z5709,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z7375,Z2613,Z2613⟩,Z3675⟩,⟨⟨(R Z699 u94 94),(R (R Z5276 u22 22) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1866 u108 108),Z5838,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7596 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3866⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R (R Z5368 u26 26) u90 90),(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,⟨Z2046,(R (R Z6835 u44 44) u108 108),Z2046,Z2046⟩,⟨(R u121 Z2956 121),(R Z7754 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4750 u14 14) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1365 u28 28),(R Z5526 u29 29),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2402,(R Z7135 u28 28),Z2402,Z2402⟩,Z3445⟩,⟨⟨Z515,(R Z5179 u84 84),Z515,Z515⟩,⟨(R u66 Z1751 66),Z5740,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨Z2657,(R Z7450 u28 28),Z2657,Z2657⟩,Z3735⟩,⟨⟨(R u71 Z733 71),(R Z5300 u22 22),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1921 u69 69),Z6726,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2832,Z7636,Z2832,Z2832⟩,(R (R (R Z4189 u22 22) u26 26) u90 90)⟩,⟨⟨(R (R Z1044 u22 22) u29 29),(R (R Z5384 u26 26) u90 90),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2073,(R (R Z6859 u44 44) u108 108),Z2073,Z2073⟩,⟨(R u121 Z3046 121),(R (R Z7791 u44 44) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4794 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u66 Z292 66),(R Z5093 u84 84),(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1393,(R Z5564 u29 29),Z1393,Z1393⟩,⟨Z2463,Z7197,Z2463,Z2463⟩,Z3522⟩,⟨⟨Z557,(R (R (R Z5202 u22 22) u26 26) u90 90),Z557,Z557⟩,⟨Z1796,(R Z5782 u127 127),Z1796,Z1796⟩,⟨Z2673,Z7496,Z2673,Z2673⟩,Z3780⟩,⟨⟨(R Z780 u14 14),(R (R Z5323 u26 26) u90 90),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6767,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2874,(R (R Z7701 u44 44) u108 108),Z2874,Z2874⟩,(R (R Z4307 u26 26) u90 90)⟩,⟨⟨(R (R Z1124 u94 94) u118 118),(R (R Z5400 u26 26) u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2102 57),Z6896,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7826,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R Z4912 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z5128 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u32 Z1558 32),Z5673,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u121 Z2535 121),Z7270,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3632⟩,⟨⟨(R Z598 u108 108),(R (R Z5232 u22 22) u29 29),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1831,Z5809,Z1831,Z1831⟩,⟨Z2695,(R (R Z7557 u44 44) u108 108),Z2695,Z2695⟩,Z3829⟩,⟨⟨(R (R Z887 u2 2) u22 22),(R (R Z5352 u26 26) u90 90),(R (R Z887 u2 2) u22 22),(R (R Z887 u2 2) u22 22)⟩,⟨(R u71 Z2010 71),(R Z6796 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u128 Z2912 128),(R Z7735 u28 28),(R u128 Z2912 128),(R u128 Z2912 128)⟩,(R Z4551 u127 127)⟩,⟨⟨(R u71 Z1163 71),(R (R (R Z5416 u26 26) u90 90) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2189,Z6976,Z2189,Z2189⟩,⟨Z3339,(R (R Z7851 u44 44) u108 108),Z3339,Z3339⟩,(R (R (R Z4944 u14 14) u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R Z4949 u14 14) u26 26) u90 90),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u71 Z1172 71),(R Z5423 u29 29),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2226,(R Z6996 u28 28),Z2226,Z2226⟩,Z3355⟩,⟨⟨(R u7 Z344 7),(R Z5135 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1591,Z5688,Z1591,Z1591⟩,⟨Z2576,(R (R Z7287 u44 44) u108 108),Z2576,Z2576⟩,Z3645⟩,⟨⟨Z629,(R Z5253 u22 22),Z629,Z629⟩,⟨(R Z1843 u44 44),Z5817,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2704,(R (R Z7563 u44 44) u108 108),Z2704,Z2704⟩,Z3835⟩,⟨⟨Z921,(R (R Z5357 u26 26) u90 90),Z921,Z921⟩,⟨(R u71 Z2019 71),Z6805,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2923,(R Z7740 u28 28),Z2923,Z2923⟩,Z4627⟩⟩,⟨⟨⟨Z141,(R Z5042 u14 14),Z141,Z141⟩,⟨Z1235,Z5479,Z1235,Z1235⟩,⟨(R (R Z2320 u46 46) u61 61),Z7077,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3417⟩,⟨⟨(R (R (R Z461 u2 2) u14 14) u26 26),(R Z5159 u84 84),(R (R (R Z461 u2 2) u14 14) u26 26),(R (R (R Z461 u2 2) u14 14) u26 26)⟩,⟨Z1715,Z5715,Z1715,Z1715⟩,⟨Z2634,Z7391,Z2634,Z2634⟩,Z3696⟩,⟨⟨Z705,(R (R Z5284 u22 22) u127 127),Z705,Z705⟩,⟨Z1871,Z5854,Z1871,Z1871⟩,⟨Z2761,(R (R Z7608 u44 44) u108 108),Z2761,Z2761⟩,Z3882⟩,⟨⟨Z976,(R (R Z5373 u26 26) u90 90),Z976,Z976⟩,⟨Z2057,(R Z6841 u28 28),Z2057,Z2057⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7761 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R (R Z4768 u22 22) u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u14 14) u22 22),(R (R (R Z5079 u26 26) u84 84) u90 90),(R (R (R Z268 u2 2) u14 14) u22 22),(R (R (R Z268 u2 2) u14 14) u22 22)⟩,⟨Z1373,(R Z5533 u29 29),Z1373,Z1373⟩,⟨Z2428,Z7150,Z2428,Z2428⟩,Z3495⟩,⟨⟨Z526,(R Z5185 u84 84),Z526,Z526⟩,⟨(R u66 Z1756 66),(R Z5752 u127 127),(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨Z2662,Z7461,Z2662,Z2662⟩,Z3756⟩,⟨⟨(R u71 Z745 71),(R Z5308 u22 22),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1928,(R (R Z6744 u44 44) u108 108),Z1928,Z1928⟩,⟨Z2843,(R (R Z7656 u44 44) u108 108),Z2843,Z2843⟩,(R (R Z4269 u26 26) u90 90)⟩,⟨⟨Z1053,(R (R (R Z5389 u26 26) u90 90) u127 127),Z1053,Z1053⟩,⟨Z2079,Z6872,Z2079,Z2079⟩,⟨(R u121 Z3060 121),Z7806,(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4843⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5101 u84 84) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5572 u29 29),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7222,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3550⟩,⟨⟨Z578,(R (R (R (R Z5207 u22 22) u26 26) u90 90) u127 127),Z578,Z578⟩,⟨(R (R Z1814 u67 67) u97 97),Z5791,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2678,(R Z7512 u28 28),Z2678,Z2678⟩,Z3801⟩,⟨⟨Z799,(R (R (R Z5329 u26 26) u29 29) u90 90),Z799,Z799⟩,⟨(R u7 Z1981 7),Z6777,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2884,Z7718,Z2884,Z2884⟩,Z4343⟩,⟨⟨(R u7 Z1132 7),(R (R Z5405 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,Z6909,Z2136,Z2136⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7834,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩,(R (R (R Z4920 u14 14) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R Z4964 u14 14),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1182,Z5449,Z1182,Z1182⟩,⟨(R Z2236 u108 108),(R (R Z7012 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3375⟩,⟨⟨(R u71 Z364 71),(R Z5139 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5696,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z7328 u44 44) u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3654⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R Z5264 u22 22),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨Z1848,Z5823,Z1848,Z1848⟩,⟨(R Z2716 u84 84),Z7579,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3858⟩,⟨⟨Z940,(R (R Z5361 u26 26) u90 90),Z940,Z940⟩,⟨Z2024,Z6813,Z2024,Z2024⟩,⟨(R u57 Z2940 57),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4663⟩⟩,⟨⟨⟨(R Z163 u2 2),(R (R Z5063 u22 22) u84 84),(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u90 90),(R Z5498 u127 127),(R (R (R Z1282 u73 73) u81 81) u90 90),(R (R (R Z1282 u73 73) u81 81) u90 90)⟩,⟨Z2339,Z7102,Z2339,Z2339⟩,Z3425⟩,⟨⟨(R u66 Z484 66),(R Z5166 u84 84),(R u66 Z484 66),(R u66 Z484 66)⟩,⟨Z1724,Z5721,Z1724,Z1724⟩,⟨Z2645,Z7409,Z2645,Z2645⟩,Z3712⟩,⟨⟨(R u7 Z714 7),(R Z5289 u22 22),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1897,(R Z5861 u127 127),Z1897,Z1897⟩,⟨(R (R Z2769 u118 118) u125 125),Z7624,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R Z3985 u26 26) u90 90)⟩,⟨⟨Z983,(R (R Z5377 u26 26) u90 90),Z983,Z983⟩,⟨Z2062,(R Z6846 u28 28),Z2062,Z2062⟩,⟨(R u57 Z3022 57),(R Z7766 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4787 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u66 Z285 66),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u66 Z285 66),(R u66 Z285 66)⟩,⟨Z1381,(R Z5540 u29 29),Z1381,Z1381⟩,⟨Z2438,Z7164,Z2438,Z2438⟩,Z3505⟩,⟨⟨(R (R Z541 u67 67) u73 73),(R (R (R (R Z5194 u22 22) u26 26) u29 29) u90 90),(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨Z1765,Z5757,Z1765,Z1765⟩,⟨Z2666,(R (R Z7479 u44 44) u108 108),Z2666,Z2666⟩,Z3761⟩,⟨⟨(R u71 Z751 71),(R (R Z5316 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6751,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2855,(R Z7689 u28 28),Z2855,Z2855⟩,(R (R Z4283 u26 26) u90 90)⟩,⟨⟨(R (R Z1072 u69 69) u81 81),(R (R Z5393 u26 26) u90 90),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z2083,(R (R Z6878 u44 44) u108 108),Z2083,Z2083⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7812 u44 44) u108 108),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4875 u127 127)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5107 u29 29) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1487,Z5656,Z1487,Z1487⟩,⟨(R (R Z2502 u108 108) u110 110),Z7243,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3613⟩,⟨⟨Z586,(R Z5215 u22 22),Z586,Z586⟩,⟨Z1819,Z5797,Z1819,Z1819⟩,⟨Z2682,(R (R (R Z7527 u28 28) u44 44) u108 108),Z2682,Z2682⟩,Z3808⟩,⟨⟨(R Z810 u96 96),(R (R (R Z5333 u26 26) u29 29) u90 90),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u7 Z1990 7),Z6785,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7726,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4383 u29 29)⟩,⟨⟨(R u7 Z1143 7),(R (R Z5409 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6919,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3321,(R (R Z7844 u44 44) u108 108),Z3321,Z3321⟩,(R (R Z4934 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R (R Z5011 u14 14) u127 127),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R Z1205 u22 22),(R Z5453 u127 127),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2240 u108 108),(R (R Z7031 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3384⟩,⟨⟨(R u71 Z368 71),(R Z5145 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u32 Z1614 32),Z5705,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2610 u122 122),(R (R (R Z7358 u28 28) u44 44) u108 108),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3665⟩,⟨⟨Z680,(R Z5268 u22 22),Z680,Z680⟩,⟨Z1860,(R Z5831 u127 127),Z1860,Z1860⟩,⟨Z2735,(R (R (R Z7593 u28 28) u44 44) u108 108),Z2735,Z2735⟩,Z3862⟩,⟨⟨Z961,(R (R Z5365 u26 26) u90 90),Z961,Z961⟩,⟨Z2041,Z6817,Z2041,Z2041⟩,⟨(R u57 Z2947 57),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4727 u127 127)⟩⟩,⟨⟨⟨(R u66 Z182 66),(R (R Z5067 u22 22) u84 84),(R u66 Z182 66),(R u66 Z182 66)⟩,⟨(R Z1362 u28 28),(R Z5523 u29 29),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7125,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3437⟩,⟨⟨Z503,(R Z5175 u84 84),Z503,Z503⟩,⟨(R Z1735 u2 2),Z5734,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨Z2652,(R Z7444 u28 28),Z2652,Z2652⟩,Z3719⟩,⟨⟨(R u7 Z722 7),(R Z5293 u22 22),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1911,Z6715,Z1911,Z1911⟩,⟨Z2827,Z7630,Z2827,Z2827⟩,(R Z4083 u14 14)⟩,⟨⟨(R Z995 u28 28),(R (R (R Z5381 u26 26) u90 90) u127 127),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2070,Z6854,Z2070,Z2070⟩,⟨(R u57 Z3032 57),(R (R Z7772 u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4791 u26 26) u90 90)⟩⟩,⟨⟨⟨Z289,(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),Z289,Z289⟩,⟨Z1390,(R Z5552 u29 29),Z1390,Z1390⟩,⟨(R Z2451 u127 127),Z7172,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3517⟩,⟨⟨Z547,(R (R (R Z5199 u22 22) u26 26) u90 90),Z547,Z547⟩,⟨Z1788,Z5777,Z1788,Z1788⟩,⟨Z2670,Z7488,Z2670,Z2670⟩,Z3775⟩,⟨⟨Z776,(R (R Z5320 u26 26) u90 90),Z776,Z776⟩,⟨Z1954,Z6762,Z1954,Z1954⟩,⟨Z2864,(R Z7694 u28 28),Z2864,Z2864⟩,(R (R Z4299 u26 26) u90 90)⟩,⟨⟨Z1105,(R (R Z5397 u26 26) u90 90),Z1105,Z1105⟩,⟨(R u57 Z2093 57),Z6883,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7818,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩,Z4889⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5112 u29 29) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5667,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2515 57),Z7266,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3618⟩,⟨⟨(R Z595 u108 108),(R (R Z5227 u22 22) u29 29),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1825,Z5802,Z1825,Z1825⟩,⟨Z2686,Z7536,Z2686,Z2686⟩,Z3826⟩,⟨⟨Z864,(R (R (R Z5337 u26 26) u29 29) u90 90),Z864,Z864⟩,⟨(R u7 Z1996 7),Z6791,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7730,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,Z4527⟩,⟨⟨(R u7 Z1149 7),(R (R Z5413 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6931,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3333,Z7848,Z3333,Z3333⟩,(R (R (R Z4941 u14 14) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5022 u14 14),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5461,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2310,Z7048,Z2310,Z2310⟩,Z3390⟩,⟨⟨(R u1 Z389 1),(R Z5153 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1666 1),Z5711,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,Z7383,Z2619,Z2619⟩,Z3677⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5277 u22 22),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1867,(R Z5842 u127 127),Z1867,Z1867⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7601 u44 44) u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3868⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5369 u26 26) u90 90),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z2047,Z6836,Z2047,Z2047⟩,⟨(R u121 Z2957 121),(R (R (R Z7755 u28 28) u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4751 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R (R Z5074 u26 26) u29 29) u84 84) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1366 u28 28),(R Z5528 u29 29),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2404,Z7143,Z2404,Z2404⟩,Z3446⟩,⟨⟨Z517,(R Z5180 u84 84),Z517,Z517⟩,⟨Z1752,Z5741,Z1752,Z1752⟩,⟨Z2658,(R Z7451 u28 28),Z2658,Z2658⟩,Z3737⟩,⟨⟨(R u71 Z736 71),(R (R Z5302 u22 22) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1922 u69 69) u97 97),Z6736,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2833,(R Z7643 u28 28),Z2833,Z2833⟩,(R (R (R Z4191 u22 22) u26 26) u90 90)⟩,⟨⟨(R Z1046 u22 22),(R (R Z5385 u26 26) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2074,Z6860,Z2074,Z2074⟩,⟨(R u121 Z3047 121),(R (R Z7792 u44 44) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4795 u26 26) u90 90)⟩⟩,⟨⟨⟨Z293,(R Z5094 u84 84),Z293,Z293⟩,⟨Z1430,(R Z5567 u29 29),Z1430,Z1430⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z7198 u44 44) u108 108),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3524⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R Z5203 u22 22) u26 26) u90 90),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1797,(R Z5785 u127 127),Z1797,Z1797⟩,⟨Z2674,(R (R Z7497 u44 44) u108 108),Z2674,Z2674⟩,Z3782⟩,⟨⟨Z785,(R (R Z5324 u26 26) u90 90),Z785,Z785⟩,⟨(R Z1973 u118 118),Z6768,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2875 u127 127),Z7703,(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R (R (R Z4311 u26 26) u90 90) u127 127)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R (R Z5401 u26 26) u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2112 121),(R (R Z6897 u44 44) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7827 u44 44) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R Z4914 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5130 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u32 Z1560 32),(R Z5679 u127 127),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 Z2538 121),Z7278,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3633⟩,⟨⟨Z599,(R Z5247 u22 22),Z599,Z599⟩,⟨Z1834,(R Z5810 u127 127),Z1834,Z1834⟩,⟨Z2697,Z7558,Z2697,Z2697⟩,Z3830⟩,⟨⟨(R (R (R Z889 u2 2) u22 22) u26 26),(R (R Z5353 u26 26) u90 90),(R (R (R Z889 u2 2) u22 22) u26 26),(R (R (R Z889 u2 2) u22 22) u26 26)⟩,⟨(R u71 Z2012 71),Z6801,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u128 Z2913 128),(R Z7736 u28 28),(R u128 Z2913 128),(R u128 Z2913 128)⟩,(R Z4585 u127 127)⟩,⟨⟨(R u71 Z1165 71),(R (R (R Z5417 u26 26) u90 90) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,(R (R Z6978 u44 44) u108 108),Z2207,Z2207⟩,⟨Z3341,Z7852,Z3341,Z3341⟩,(R (R (R Z4945 u14 14) u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31631 ok31631)
