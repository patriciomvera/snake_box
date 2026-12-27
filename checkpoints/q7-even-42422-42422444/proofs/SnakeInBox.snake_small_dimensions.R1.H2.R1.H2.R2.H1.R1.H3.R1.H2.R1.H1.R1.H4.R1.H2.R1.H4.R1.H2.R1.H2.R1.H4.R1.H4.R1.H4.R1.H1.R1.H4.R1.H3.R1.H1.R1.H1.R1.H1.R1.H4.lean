import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s31233 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490125) (lf 90117) (lf 90117)) (node (lf 125906229436549) (lf 1008900880973791256) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291233317385855918090) (lf 1035927977370370102) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66527500738633) (lf 792708305905909768) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13490004101) (lf 3219847) (lf 13490004101) (lf 13490004101)) (node (lf 8707709976289488486564) (lf 123152819290136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192783) (lf 9150539935839179931724) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913457) (lf 1044912086343680012) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403094675) (lf 1026919680147488820) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322647) (lf 1116978477951549468) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101255881) (lf 1008926170815397978) (lf 15101255881) (lf 15101255881)) (node (lf 69826438225983) (lf 1044917583901933590) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 156132597514252) (lf 1035944471588290644) (lf 156132597514252) (lf 156132597514252)) (node (lf 55531042021443) (lf 8043744285419708792884) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101305041) (lf 134701583368234) (lf 15101305041) (lf 15101305041)) (node (lf 3522845) (lf 936845484885475376) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (node (lf 11208532105) (lf 1026920777309929496) (lf 11208532105) (lf 11208532105)) (node (lf 1679437) (lf 8265123235300205346880) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 936823494653034504) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017453136196747268) (lf 117656804573208) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1369129474381414416) (lf 774704905331245084) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 123709085524113) (lf 112158642667596) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007267) (lf 738671706507608084) (lf 2007267) (lf 2007267))) (node (node (lf 83418980840614172431630340) (lf 1008906381149601846) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524816023577) (lf 8265123224305089069100) (lf 66524816023577) (lf 66524816023577)) (node (lf 1558297154224275530) (lf 1035951067114553440) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3252619) (lf 747687701855387684) (lf 3252619) (lf 3252619))) (node (node (lf 4228112411) (lf 117656200593419) (lf 4228112411) (lf 4228112411)) (node (lf 125908377215173) (lf 9150620987438333214772) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 1103496271069052996) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 111055641034808) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630585349) (lf 3359079) (lf 4630585349) (lf 4630585349)) (node (lf 1342096881098178570) (lf 1026930672914726936) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 130305886871693) (lf 105561572900928) (lf 130305886871693) (lf 130305886871693)) (node (lf 129207851638955) (lf 7010429357724455305228) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187975) (lf 900805696441352220) (lf 1187975) (lf 1187975)) (node (lf 12148170915) (lf 7896026204447548293148) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 1026937271729553492) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 8781532965983954173972) (lf 8121147495) (lf 8121147495))) (node (node (lf 30238650343447) (lf 954873081225707592) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953559197) (lf 8043600170231632674868) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 9150639029324633423974) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 8781559996377811468324) (lf 3195149) (lf 3195149))) (node (node (lf 2885984291) (lf 1117018059967332363) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 864791192469504054) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074083391570215076) (lf 7674476113383164837896) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178809) (lf 1044942872669372484) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510458380) (lf 1117009263874179096) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6376005711) (lf 1008916276150272072) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574823) (lf 738667308461096972) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9731940489) (lf 1053936877918584843) (lf 9731940489) (lf 9731940489)) (node (lf 1098981675319574676) (lf 954848891365916700) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1761367) (lf 1008923971792142422) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 882787994900561942) (lf 2039929) (lf 2039929))) (node (node (lf 1261038683667218452) (lf 1117002667811340360) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362543153) (lf 8043681235024925491252) (lf 4362543153) (lf 4362543153)) (node (lf 123710025195735) (lf 134699570102284) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211543) (lf 936839987327451174) (lf 3211543) (lf 3211543))) (node (node (lf 55528894341157) (lf 136348502573176) (lf 55528894341157) (lf 55528894341157)) (node (lf 12101532530700077006856) (lf 8412679167994082541622) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 131407143526567) (lf 8781325793804024987656) (lf 131407143526567) (lf 131407143526567)) (lf 3211591)))) (node (node (node (node (lf 548871) (lf 3244369) (lf 548871) (lf 548871)) (node (lf 1324087979878400006) (lf 900818886352863256) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 129206509478091) (lf 1116992771199991862) (lf 129206509478091) (lf 129206509478091)) (node (lf 13282196226605860044872) (lf 74771488768008) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 221195) (lf 100064618266635) (lf 221195) (lf 221195)) (node (lf 8707709976289488437388) (lf 1117018059967332376) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192777) (lf 9150566957436944203852) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584161873) (lf 936825693676290060) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013723795) (lf 98963563118603) (lf 12013723795) (lf 12013723795)) (node (lf 1107986125593821334) (lf 8486322023603420708908) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711950549) (lf 8634112174264247173210) (lf 16711950549) (lf 16711950549)) (node (lf 1040449) (lf 8191291199919214952470) (lf 1040449) (lf 1040449))) (node (node (lf 10537361549) (lf 1117009263874179083) (lf 10537361549) (lf 10537361549)) (node (lf 55531042086981) (lf 8265123228703135580212) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 134701986021424) (lf 7181475939) (lf 7181475939)) (node (lf 3162407) (lf 936845484885590064) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597575) (lf 3473755) (lf 1597575) (lf 1597575)) (node (lf 15637733513) (lf 900825483422728216) (lf 15637733513) (lf 15637733513)) (node (lf 44535388872717) (lf 8634085138372831739968) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630363545428901930) (lf 7674755336560062316552) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112711552966797) (lf 123151744958475) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124835161333661712) (lf 7379508363183486566428) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1008921229322190992) (lf 9150548947436481200212) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023635) (lf 855765297222058004) (lf 2023635) (lf 2023635))) (node (node (lf 99516339626117) (lf 100064618741814) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819259547) (lf 9150593961442522431532) (lf 12819259547) (lf 12819259547)) (node (lf 122610245066955) (lf 1117015860944175200) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 8560054952304818077732) (lf 3318163) (lf 3318163))) (node (node (lf 6375858207) (lf 1026943869403299936) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289221) (lf 1116991671688364084) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603336999258325028) (lf 134706147213382) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211569) (lf 130849266253880) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483200005) (lf 3211625) (lf 2483200005) (lf 2483200005)) (node (lf 129204227498147) (lf 954875276826345496) (lf 129204227498147) (lf 129204227498147)) (node (lf 130306155323533) (lf 918844283602698312) (lf 130306155323533) (lf 130306155323533)) (node (lf 1071985919098699946) (lf 7674512144379207122956) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695883) (lf 963856091224653852) (lf 1695883) (lf 1695883)) (node (lf 12282388627) (lf 819740901605031964) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 116556689178708) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 693636809745448982) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517438318590189256710) (lf 1008916276754251848) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 819754095744565300) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 1117019159881777254) (lf 14832738461) (lf 14832738461)) (node (lf 3326221) (lf 882796790993584166) (lf 3326221) (lf 3326221))) (node (node (lf 11476967587) (lf 126451354222603) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 900819988549009462) (lf 1646665) (lf 1646665)) (node (lf 61029942616103) (lf 7010429355525432049672) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211583) (lf 999913472794427462) (lf 3211583) (lf 3211583)))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (node (lf 103915728511147) (lf 1026938369496236056) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731147) (lf 1026930674659786824) (lf 7449731147) (lf 7449731147)) (node (lf 13503584177088541573198) (lf 7231889365801174908940) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1187977) (lf 819754097288069172) (lf 1187977) (lf 1187977)) (node (lf 31339772796967) (lf 8265123215508996046876) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104422856248672326) (lf 1026938370301657174) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130793) (lf 1044917583901818902) (lf 16712130793) (lf 16712130793))) (node (node (lf 85232590831888008332066826) (lf 954875276826345483) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115624304816) (lf 7896125296833490157620) (lf 106115624304816) (lf 106115624304816)) (node (lf 1008928926708973774) (lf 134700106973204) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3326231) (lf 792726996664057898) (lf 3326231) (lf 3326231))) (node (node (lf 11611185315) (lf 819740897712504856) (lf 11611185315) (lf 11611185315)) (node (lf 15638012101) (lf 8265123229802647207990) (lf 15638012101) (lf 15638012101)) (node (lf 1108013067185963174) (lf 7010501413119470108680) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3342663)))) (node (node (node (node (lf 286739) (lf 3391829) (lf 286739) (lf 286739)) (node (lf 11745419427) (lf 1035926877187244056) (lf 11745419427) (lf 11745419427)) (node (lf 129206509461699) (lf 900825486107148352) (lf 129206509461699) (lf 129206509461699)) (node (lf 136904835915977) (lf 1044909887320424456) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1269899) (lf 94560952975371) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 128650377510936) (lf 16040468655) (lf 16040468655)) (node (lf 101553901350691461298454544) (lf 8486529206778466173004) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488242360368) (lf 6124994653782087483412) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7748434236364146507923) (lf 864791193073483830) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813337) (lf 864785693971841068) (lf 31339772813337) (lf 31339772813337)) (node (lf 123159665344712) (lf 1053962168028708954) (lf 123159665344712) (lf 123159665344712)) (node (lf 925793) (lf 7453223280784909303834) (lf 925793) (lf 925793))) (node (node (lf 121506572230797) (lf 1008923973335646294) (lf 121506572230797) (lf 121506572230797)) (node (lf 97926681079912863791333380) (lf 1008905280094470196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789635) (lf 134702925594680) (lf 15369789635) (lf 15369789635)) (node (lf 3309863) (lf 999903577189630008) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 15637815433) (lf 1008911876090232856) (lf 15637815433) (lf 15637815433)) (node (lf 1495237412451287052) (lf 1026926275673751616) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407546245323) (lf 8560289124092278980616) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 7527046286980976582794) (lf 9060614168) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751766673) (lf 8412526031313100505116) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167571) (lf 9150566961834990714964) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 936830091722686484) (lf 1728691) (lf 1728691))) (node (node (lf 810733704834072708) (lf 963875882433953856) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 104466222497946) (lf 9150620983040286703660) (lf 104466222497946) (lf 104466222497946)) (node (lf 999920078253801626) (lf 1035953266137808996) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3514795) (lf 882795691481956388) (lf 3514795) (lf 3514795))) (node (node (lf 15101075601) (lf 123154362925152) (lf 15101075601) (lf 15101075601)) (node (lf 8412634141899923931268) (lf 7527136373262611120182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 125909316706469) (lf 1103512764549021776) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375413) (lf 1044949469739221048) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000343173) (lf 3359083) (lf 10000343173) (lf 10000343173)) (node (lf 15771984035) (lf 1117004865827602456) (lf 15771984035) (lf 15771984035)) (node (lf 8117504253868195217548) (lf 963880278936961096) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 7231799293808627335180) (lf 15906676941) (lf 15906676941))) (node (node (lf 927837190414745734) (lf 85769423388683) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 31339638579237) (lf 8486403079600620503068) (lf 31339638579237) (lf 31339638579237)) (node (lf 1531270608053633044) (lf 8486484176279750525014) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986667575) (lf 7231862349700968775702) (lf 7986667575) (lf 7986667575))) (node (node (lf 100065692762246) (lf 1026930675532202056) (lf 100065692762246) (lf 100065692762246)) (node (lf 11732696719620923899934) (lf 7896071253637961613364) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 69825498701911) (lf 136347898544240) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260687) (lf 999890383050047526) (lf 3260687) (lf 3260687))) (node (node (lf 12013854883) (lf 1117021358502264843) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874311) (lf 918834387058524214) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029808136231) (lf 8191020976244990836744) (lf 61029808136231) (lf 61029808136231)) (node (lf 3326271) (lf 8191291228506517274698) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1368199) (lf 3473779) (lf 1368199) (lf 1368199)) (node (lf 130303739125925) (lf 1026940568519524376) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448523) (lf 1035937873914544200) (lf 14027448523) (lf 14027448523)) (node (lf 131407411994799) (lf 8191120057635816423436) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1712273) (lf 918833285130780683) (lf 1712273) (lf 1712273)) (node (lf 34638307581975) (lf 1026906484464451612) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577716439) (lf 1053959968065929302) (lf 16577716439) (lf 16577716439)) (node (lf 2007229) (lf 8560145016600784257046) (lf 2007229) (lf 2007229))) (node (node (lf 120407060603027) (lf 1053954470104891403) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033746499) (lf 7896161325630509187124) (lf 5033746499) (lf 5033746499)) (node (lf 122610177982670) (lf 134700509626394) (lf 122610177982670) (lf 122610177982670)) (node (lf 3195163) (lf 936842186350592042) (lf 3195163) (lf 3195163))) (node (node (lf 125906229436579) (lf 981870486713761816) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399305) (lf 8486511180285328752694) (lf 14027399305) (lf 14027399305)) (node (lf 62129454243941) (lf 747672309632122888) (lf 62129454243941) (lf 62129454243941)) (lf 3162443)))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 900819985864507416) (lf 15503581351) (lf 15503581351)) (node (lf 8634004080183119200394) (lf 954868682575216704) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712016101) (lf 7674728314962298044424) (lf 16712016101) (lf 16712016101))) (node (node (lf 42334217805837) (lf 109960223064088) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 6641602571436743295004) (lf 12819226791) (lf 12819226791)) (node (lf 123709085573321) (lf 1035940072937799756) (lf 123709085573321) (lf 123709085573321)) (node (lf 811059) (lf 675621312663830548) (lf 811059) (lf 811059))) (node (node (lf 46732801155093) (lf 954863182198259723) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279136281) (lf 918828890439909420) (lf 66524279136281) (lf 66524279136281)) (node (lf 136354475966664) (lf 8486529217773582450784) (lf 136354475966664) (lf 136354475966664)) (node (lf 3187075) (lf 84667093418010) (lf 3187075) (lf 3187075))) (node (node (lf 12684861581) (lf 117656804786262) (lf 12684861581) (lf 12684861581)) (node (lf 125907571876035) (lf 1026919678603984948) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 134704133701688) (lf 15504007331) (lf 15504007331)) (node (lf 3244331) (lf 936856480001851448) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3424613) (lf 1089541) (lf 1089541)) (node (lf 127555161342088) (lf 105561572507672) (lf 127555161342088) (lf 127555161342088)) (node (lf 114912724082829) (lf 1035933475868033088) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307900137643) (lf 6124985642184786214924) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 647185) (lf 774704900767711243) (lf 647185) (lf 647185)) (node (lf 3691421747) (lf 810733703289798684) (lf 3691421747) (lf 3691421747)) (node (lf 14295916739) (lf 1008922873220038740) (lf 14295916739) (lf 14295916739)) (node (lf 2007253) (lf 855765297758978068) (lf 2007253) (lf 2007253))) (node (node (lf 7822230220957683957892) (lf 105562176995392) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548461) (lf 7084369478396991160372) (lf 1548461) (lf 1548461)) (node (lf 14832853205) (lf 1053967665586847844) (lf 14832853205) (lf 14832853205)) (node (lf 3260681) (lf 855774093852000292) (lf 3260681) (lf 3260681))) (node (node (lf 123158188490896) (lf 123154363039840) (lf 123158188490896) (lf 123158188490896)) (node (lf 47833655337027) (lf 8265006136212335362102) (lf 47833655337027) (lf 47833655337027)) (node (lf 130307497435301) (lf 630578718380752904) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506485) (lf 1071984262045827128) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074117765) (lf 3539307) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 1008922871206674456) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898083468) (lf 981894677446475848) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 6272586616372495335436) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 918828887084204043) (lf 5435957261) (lf 5435957261)) (node (lf 1387137825643986964) (lf 8412670146501176623132) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832804037) (lf 981902374967394390) (lf 14832804037) (lf 14832804037)) (node (lf 16577781975) (lf 7674593214670058078230) (lf 16577781975) (lf 16577781975))) (node (node (lf 13745439023113) (lf 1053952271081603083) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292335) (lf 8486367063997741006900) (lf 12819292335) (lf 12819292335)) (node (lf 69825364451415) (lf 1103496267042521096) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195157) (lf 8191210143922015158310) (lf 3195157) (lf 3195157))) (node (node (lf 8338730055520019054755) (lf 136348770959472) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120437257) (lf 8486457137089800208438) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407277777123) (lf 7231799291609604079624) (lf 131407277777123) (lf 131407277777123)) (lf 3195205))) (node (node (node (lf 79791760533807327459983364) (lf 3408249) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130304007577741) (lf 119855223881752) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 109959619412040) (lf 16040714443) (lf 16040714443)) (node (lf 131407344681134) (lf 882782497342423052) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1812111379) (lf 963869285364187188) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841239) (lf 1035913684658733084) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108007568553951382) (lf 1117010363788755030) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 134156258083004) (lf 8191237156723686408214) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1286173) (lf 963886874261880843) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 8486457135990288580660) (lf 14161633475) (lf 14161633475)) (node (lf 1843423) (lf 1103509463061299236) (lf 1843423) (lf 1843423)) (node (lf 3326235) (lf 8560199070791429079082) (lf 3326235) (lf 3326235))) (node (node (lf 12148056197) (lf 1116978477548142616) (lf 12148056197) (lf 12148056197)) (node (lf 1663051) (lf 8486529194683838267446) (lf 1663051) (lf 1663051)) (node (lf 62129454243913) (lf 7453250292487068925960) (lf 62129454243913) (lf 62129454243913)) (lf 3342667))))) (node (node (node (node (node (lf 155653) (lf 3539277) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 94565516541976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291233317385788735498) (lf 1035927978309894198) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642313) (lf 7674638242969750470664) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13490069641) (lf 3416479) (lf 13490069641) (lf 13490069641)) (node (lf 8707655931444491223180) (lf 123153758814232) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395977) (lf 8412679180088710447180) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211025) (lf 1071933684510556172) (lf 7584211025) (lf 7584211025))) (node (node (lf 12013707411) (lf 1026919677798285323) (lf 12013707411) (lf 12013707411)) (node (lf 855784546461073558) (lf 7822230229749414133804) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711950551) (lf 9150593986731289870426) (lf 16711950551) (lf 16711950551)) (node (lf 1040505) (lf 1071939182068809750) (lf 1040505) (lf 1040505))) (node (node (lf 1279038238836817932) (lf 1053958868151468043) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 46734412161093) (lf 8412679166894570913844) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843409) (lf 134701583482922) (lf 1843409) (lf 1843409)) (node (lf 3195173) (lf 1044931877552980016) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 15637733541) (lf 1035927976698888216) (lf 15637733541) (lf 15637733541)) (node (lf 44535388921925) (lf 981890279399964736) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076604459) (lf 999873890375745544) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293082253) (lf 117653515730955) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369155863667154988) (lf 774704906270769180) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1008921229322191048) (lf 1117004866230616140) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007251) (lf 747678905762365460) (lf 2007251) (lf 2007251))) (node (node (lf 99516339626131) (lf 1008906378532012043) (lf 99516339626131) (lf 99516339626131)) (node (lf 11511056563710617616408) (lf 8412724198492798189612) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1558297154224275482) (lf 1035951068054077536) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260675) (lf 7010510435711887654948) (lf 3260675) (lf 3260675))) (node (node (lf 6375596059) (lf 1008926172358901850) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853765) (lf 1035926878798266420) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139018789) (lf 1103509465208782916) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506477) (lf 114354578571320) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1409392645) (lf 3408231) (lf 1409392645) (lf 1409392645)) (node (lf 10994736873683535806474) (lf 109958679560216) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 121510062301381) (lf 1116998269160849472) (lf 121510062301381) (lf 121510062301381)) (node (lf 1071986469458690250) (lf 7231790286609372577804) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1433745) (lf 900805692213133323) (lf 1433745) (lf 1433745)) (node (lf 12148170899) (lf 8264961085922410414108) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 1035944470044786772) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 1044916484390305812) (lf 8121147479) (lf 8121147479))) (node (node (lf 47830836387863) (lf 954873077803057163) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058221) (lf 8264961099116549947444) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 1053968765098475622) (lf 15101304989) (lf 15101304989)) (node (lf 3244301) (lf 765703199876530214) (lf 3244301) (lf 3244301))) (node (node (lf 3422855203) (lf 125353386295396) (lf 3422855203) (lf 3422855203)) (node (lf 98531217821732469624815622) (lf 8043681236124437119030) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041038983332) (lf 5534689829625983565832) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211577) (lf 8191291225207982391364) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1105927) (lf 3309935) (lf 1105927) (lf 1105927)) (node (lf 1351104630041640972) (lf 116556688949272) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449747535) (lf 8486529204579442917448) (lf 7449747535) (lf 7449747535)) (node (lf 69826438324327) (lf 8560027917512914272268) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187981) (lf 94565516541963) (lf 1187981) (lf 1187981)) (node (lf 9002857884217955877012) (lf 8412679153700431380508) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232641470535) (lf 9150593984532266614870) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147497) (lf 82468070162454) (lf 8121147497) (lf 8121147497))) (node (node (lf 1261038683667202056) (lf 1117002666804314123) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12953575613) (lf 900818889037381684) (lf 12953575613) (lf 12953575613)) (node (lf 123710025195727) (lf 1103496267310956556) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227927) (lf 999890383050162214) (lf 3227927) (lf 3227927))) (node (node (lf 10773132750418740527108) (lf 136347898544139) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14027399365) (lf 8486466144289054965814) (lf 14027399365) (lf 14027399365)) (node (lf 135805726941351) (lf 693629113164054536) (lf 135805726941351) (lf 135805726941351)) (lf 3227975)))) (node (node (node (node (lf 155659) (lf 3293521) (lf 155659) (lf 155659)) (node (lf 1324114368157466630) (lf 963869282075574296) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 120410282221763) (lf 100064014762038) (lf 120410282221763) (lf 120410282221763)) (node (lf 136904835916005) (lf 909801896486043656) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 352267) (lf 109960223064075) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 125352782102552) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192721) (lf 8634085144969901506636) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584161841) (lf 8191264172823892541452) (lf 7584161841) (lf 7584161841))) (node (node (lf 14161207443) (lf 1116991672695062580) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220062870) (lf 819749697698054188) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711852233) (lf 1035947768579670106) (lf 16711852233) (lf 16711852233)) (node (lf 991345) (lf 8781587010278994346006) (lf 991345) (lf 991345))) (node (node (lf 14832345243) (lf 116557293273172) (lf 14832345243) (lf 14832345243)) (node (lf 46734412128261) (lf 981883682330198068) (lf 46734412128261) (lf 46734412128261)) (node (lf 7181492323) (lf 134701986136112) (lf 7181492323) (lf 7181492323)) (node (lf 3211559) (lf 8191291214212866113584) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204363) (lf 3539291) (lf 1204363) (lf 1204363)) (node (lf 11879620745) (lf 918839882200645656) (lf 11879620745) (lf 11879620745)) (node (lf 1495239061920104516) (lf 1008911877164236864) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1630361895557480490) (lf 8191291192222633558024) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 6346382602072256233604) (lf 125353386082328) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751783085) (lf 7527082315773431414812) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229322158224) (lf 8265123246295321624660) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023603) (lf 882786895388934164) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670533) (lf 100063074762763) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819194011) (lf 1008900882987483180) (lf 12819194011) (lf 12819194011)) (node (lf 122610245001371) (lf 123153758945376) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326211) (lf 792723698129174564) (lf 3326211) (lf 3326211))) (node (node (lf 12953297041) (lf 1026943867054456843) (lf 12953297041) (lf 12953297041)) (node (lf 125907840311429) (lf 98964503134260) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603338648727093284) (lf 1103496271471706186) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3244337) (lf 936859778536783928) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630683653) (lf 3228009) (lf 4630683653) (lf 4630683653)) (node (lf 15772000427) (lf 1008918473160097816) (lf 15772000427) (lf 15772000427)) (node (lf 121509793800333) (lf 8265096218100487585864) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726117) (lf 8191020978444014092300) (lf 15906726117) (lf 15906726117))) (node (node (lf 1433735) (lf 963856087935844363) (lf 1433735) (lf 1433735)) (node (lf 1466531) (lf 819740902544556060) (lf 1466531) (lf 1466531)) (node (lf 46734814781461) (lf 1117009264277127252) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800631) (lf 6125057705276382412822) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517546404981246148614) (lf 1008916274136809483) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 69823350956087) (lf 819754096684089396) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826911) (lf 1117021358502314090) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 91264163184678) (lf 3162383) (lf 3162383))) (node (node (lf 12013838499) (lf 126452897923174) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 9150485880549023481910) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273252903) (lf 7231790284410349322248) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244351) (lf 1044949469739221062) (lf 3244351) (lf 3244351)))) (node (node (node (lf 581639) (lf 3359091) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 117655261069336) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 8634112164368642523208) (lf 6375989319) (lf 6375989319)) (node (lf 13503584177088541540430) (lf 765688907164893196) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 11879456905) (lf 819754091852234763) (lf 11879456905) (lf 11879456905)) (node (lf 34638441930791) (lf 1008892085954936860) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104422856248672278) (lf 1026938371241181270) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905708437736) (lf 1071939182068695062) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10404368998033204142090) (lf 963882476215304203) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1597507) (lf 8265060178308352278580) (lf 1597507) (lf 1597507)) (node (lf 123160269373654) (lf 134700107087892) (lf 123160269373654) (lf 123160269373654)) (node (lf 3408153) (lf 7453277332776530870314) (lf 3408153) (lf 3408153))) (node (node (lf 12148056227) (lf 864776894657298456) (lf 12148056227) (lf 12148056227)) (node (lf 13490495625) (lf 981884781841825846) (lf 13490495625) (lf 13490495625)) (node (lf 1108016365787996326) (lf 747672308692598792) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3408201)))) (node (node (node (node (lf 548883) (lf 3424597) (lf 548883) (lf 548883)) (node (lf 12282290339) (lf 98963563118616) (lf 12282290339) (lf 12282290339)) (node (lf 129207314800843) (lf 900825487046672448) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712016103) (lf 1071931485487300616) (lf 16712016103) (lf 16712016103))) (node (node (lf 1400971) (lf 98965106622488) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 136347495825432) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461164236816) (lf 1026932872743518284) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974931) (lf 675621311724306452) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 900819990092513334) (lf 1220629) (lf 1220629)) (node (lf 66524279136309) (lf 900814491930394668) (lf 66524279136309) (lf 66524279136309)) (node (lf 136354475983060) (lf 1117012562409291866) (lf 136354475983060) (lf 136354475983060)) (node (lf 925761) (lf 747682204297248794) (lf 925761) (lf 925761))) (node (node (lf 10537312397) (lf 1008923970718318603) (lf 10537312397) (lf 10537312397)) (node (lf 97926681115941660810297348) (lf 9150593965840568942644) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369789603) (lf 134703328297016) (lf 15369789603) (lf 15369789603)) (node (lf 3326247) (lf 1044939574134423608) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 96768164659336) (lf 1026926274868150296) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912724082885) (lf 1026926276613275712) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407546245291) (lf 5534689831825006821388) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 7527046286980775231620) (lf 7516389387) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953460881) (lf 8486313007608072929308) (lf 12953460881) (lf 12953460881)) (node (lf 6107603027) (lf 981901275455766612) (lf 6107603027) (lf 6107603027)) (node (lf 1108019663920054450) (lf 999880487445397524) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 954848892909928580) (lf 105562176880704) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103366039781530) (lf 1116987273641852972) (lf 103366039781530) (lf 103366039781530)) (node (lf 990912328639266970) (lf 9150621013826612281444) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178761) (lf 90164651556900) (lf 3178761) (lf 3178761))) (node (node (lf 12886179984) (lf 123152819290123) (lf 12886179984) (lf 12886179984)) (node (lf 8412670170696942895236) (lf 7822284278442500816950) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307766132933) (lf 1103512766159634536) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391797) (lf 1071971067906097208) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074084997) (lf 3441003) (lf 11074084997) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 112158642372632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707800064226900869260) (lf 963880279876485192) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676909) (lf 7453160222693544607756) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 85770362912779) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 8412634117704157593628) (lf 31339638464533) (lf 31339638464533)) (node (lf 186922681532436) (lf 8634058128869695373398) (lf 186922681532436) (lf 186922681532436)) (node (lf 16712130791) (lf 747680005273993238) (lf 16712130791) (lf 16712130791))) (node (node (lf 117657878806662) (lf 1035937874518523976) (lf 117657878806662) (lf 117657878806662)) (node (lf 1432213954964668446) (lf 8043645206227906461748) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 53332690001951) (lf 1103472077786349576) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293455) (lf 1044926379994841126) (lf 3293455) (lf 3293455))) (node (node (lf 15235080355) (lf 128651317035019) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 918834387998048310) (lf 44535120453641) (lf 44535120453641)) (node (lf 65427854647335) (lf 6124994647185017716744) (lf 65427854647335) (lf 65427854647335)) (node (lf 3350935) (lf 8560289163674697580624) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3506547) (lf 1122313) (lf 1122313)) (node (lf 130303739125901) (lf 1035947767908483096) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966989007) (lf 1053952271484534856) (lf 14966989007) (lf 14966989007)) (node (lf 131407344877774) (lf 8560054939110678544396) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 14027202705) (lf 918833289358835764) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855654) (lf 1026906485403975708) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967038103) (lf 1053959969005453398) (lf 14967038103) (lf 14967038103)) (node (lf 1941725) (lf 882787995034877974) (lf 1941725) (lf 1941725))) (node (node (lf 14698127515) (lf 112157702848523) (lf 14698127515) (lf 14698127515)) (node (lf 13624713411) (lf 8043735278220454035508) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 134701180715044) (lf 1843297) (lf 1843297)) (node (lf 3244315) (lf 1044928579018096682) (lf 3244315) (lf 3244315))) (node (node (lf 12148121765) (lf 1026906483658555416) (lf 12148121765) (lf 12148121765)) (node (lf 128107132035209) (lf 8634085132875273601078) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500755045) (lf 7674593206973476683784) (lf 66527500755045) (lf 66527500755045)) (lf 3195211)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 15503646887) (lf 918834384642424856) (lf 15503646887) (lf 15503646887)) (node (lf 8634058124478226456714) (lf 8265105220901695832128) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15638241481) (lf 8191237149027105013768) (lf 15638241481) (lf 15638241481))) (node (node (lf 80999653353768227677749252) (lf 112155286503435) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 7822194192156302082076) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556937) (lf 1053954470507790412) (lf 123709085556937) (lf 123709085556937)) (node (lf 679987) (lf 7674521155976508391444) (lf 679987) (lf 679987))) (node (node (lf 46732801187861) (lf 963870384875814966) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953542169) (lf 8265096202707324796972) (lf 35737953542169) (lf 35737953542169)) (node (lf 1794139) (lf 1026943867859796064) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 936833390257569818) (lf 3195139) (lf 3195139))) (node (node (lf 14832345229) (lf 117655261069323) (lf 14832345229) (lf 14832345229)) (node (lf 117111747289283) (lf 9150611980239078457396) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772442819) (lf 134705073340472) (lf 15772442819) (lf 15772442819)) (node (lf 3309867) (lf 999906875724562488) (lf 3309867) (lf 3309867)))) (node (node (node (lf 872488965) (lf 3457381) (lf 872488965) (lf 872488965)) (node (lf 127555161325704) (lf 918844280247222296) (lf 127555161325704) (lf 127555161325704)) (node (lf 121509793849541) (lf 1053947873438023744) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407411962059) (lf 6272559594774731063308) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647199) (lf 810733698323546123) (lf 647199) (lf 647199)) (node (lf 3557187619) (lf 7084369465202851627036) (lf 3557187619) (lf 3557187619)) (node (lf 14295916691) (lf 8486529211176512684116) (lf 14295916691) (lf 14295916691)) (node (lf 2007221) (lf 882786895523250196) (lf 2007221) (lf 2007221))) (node (node (lf 954862087519248516) (lf 105561572507659) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1548445) (lf 7379517383576880857140) (lf 1548445) (lf 1548445)) (node (lf 14832853197) (lf 1117018059967430756) (lf 14832853197) (lf 14832853197)) (node (lf 3293449) (lf 7453340379872779288612) (lf 3293449) (lf 3293449))) (node (node (lf 15033958544) (lf 123153758814219) (lf 15033958544) (lf 15033958544)) (node (lf 56629748359235) (lf 8412580088802280210486) (lf 56629748359235) (lf 56629748359235)) (node (lf 9003074085041039229124) (lf 7231754255613330292744) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522869) (lf 1044939574134489150) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221601413) (lf 3162479) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 1026937269984591896) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 981894678385999944) (lf 1695823) (lf 1695823)) (node (lf 62129856929895) (lf 693631313126834188) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473609) (lf 954857684640038923) (lf 3288473609) (lf 3288473609)) (node (lf 1387139475112755220) (lf 8486457122796149047324) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14832803989) (lf 8412724221582542372950) (lf 14832803989) (lf 14832803989)) (node (lf 16577781943) (lf 8191102048734865047574) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759301653) (lf 109960223391816) (lf 31337759301653) (lf 31337759301653)) (node (lf 105565935550638) (lf 864790092018352180) (lf 105565935550638) (lf 105565935550638)) (node (lf 69825364418639) (lf 1103509461182251016) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227925) (lf 8560145025396877279270) (lf 3227925) (lf 3227925))) (node (node (lf 1351717) (lf 9060728944) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 954863184077553718) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608643239) (lf 675614715594063880) (lf 128108608643239) (lf 128108608643239)) (lf 3227973))) (node (node (node (lf 9740205138888510980100) (lf 3449251) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915460010125) (lf 1026943867054456856) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 1117002667207360584) (lf 16040845519) (lf 16040845519)) (node (lf 131407076245678) (lf 76970512023564) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812127763) (lf 963869282075574283) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 1053928082228723740) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101255893) (lf 8412724223781565628506) (lf 15101255893) (lf 15101255893)) (node (lf 8523735135) (lf 8781532967083465801750) (lf 8523735135) (lf 8523735135))) (node (node (lf 15944730714125) (lf 981901273039798283) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 954862084565925940) (lf 15235375299) (lf 15235375299)) (node (lf 15101321425) (lf 134701314932774) (lf 15101321425) (lf 15101321425)) (node (lf 3440925) (lf 8191291210914331230250) (lf 3440925) (lf 3440925))) (node (node (lf 15369412773) (lf 85770362912792) (lf 15369412773) (lf 15369412773)) (node (lf 58829979623499) (lf 1026920778115612726) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500755017) (lf 7674611221371986198536) (lf 66527500755017) (lf 66527500755017)) (lf 3375437))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 94566456066072) (lf 1368103) (lf 1368103)) (node (lf 113813212455107) (lf 1053942375879884854) (lf 113813212455107) (lf 113813212455107)) (node (lf 13282160193960349040712) (lf 855758700152291336) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 900799099506311300) (lf 3383707) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488486540) (lf 1035953265466703896) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418185) (lf 9150548943038434689100) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584210993) (lf 7453340366678639755276) (lf 7584210993) (lf 7584210993))) (node (node (lf 14161191059) (lf 1035926879402246196) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220161190) (lf 810742498443296812) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711868617) (lf 1008926171754922074) (lf 16711868617) (lf 16711868617)) (node (lf 1040497) (lf 7674755344256643710998) (lf 1040497) (lf 1040497))) (node (node (lf 156132597465100) (lf 116557293158484) (lf 156132597465100) (lf 156132597465100)) (node (lf 55530505183301) (lf 963869283820683316) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 1103496269324222506) (lf 1859683) (lf 1859683)) (node (lf 3227941) (lf 1071953475719856176) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 11879637129) (lf 100063074762776) (lf 11879637129) (lf 11879637129)) (node (lf 44535388921869) (lf 9150566950839874437184) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630363545429098570) (lf 1044909887320539144) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112710479126669) (lf 119852807421963) (lf 112710479126669) (lf 112710479126669)) (node (lf 1369155862660481040) (lf 6715425576528734748700) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 8265082710607389065360) (lf 8043744303011894837332) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007219) (lf 792714902036152340) (lf 2007219) (lf 2007219))) (node (node (lf 117108525670547) (lf 1026920779659116598) (lf 117108525670547) (lf 117108525670547)) (node (lf 11511308769138242404404) (lf 8634085127377715462188) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1558297154224209946) (lf 1053965465624068192) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3285391) (lf 765702100364902436) (lf 3285391) (lf 3285391))) (node (node (lf 4228112407) (lf 1008926169741606923) (lf 4228112407) (lf 4228112407)) (node (lf 125907571875973) (lf 1053941276368257076) (lf 125907571875973) (lf 125907571875973)) (node (lf 1603338648727339076) (lf 134704133701702) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3522861) (lf 122052099489848) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483134469) (lf 3457383) (lf 2483134469) (lf 2483134469)) (node (lf 1342130965958639626) (lf 1117002666804314136) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 130306155323589) (lf 8486421118188385828936) (lf 130306155323589) (lf 130306155323589)) (node (lf 1071986469458690218) (lf 666609715362562060) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1695889) (lf 918820090991050763) (lf 1695889) (lf 1695889)) (node (lf 1499315) (lf 8412535038512355262492) (lf 1499315) (lf 1499315)) (node (lf 14698569875) (lf 9150621005030519259220) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 8191291198819703324692) (lf 8121147447) (lf 8121147447))) (node (node (lf 47832447000599) (lf 963880280480464968) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058205) (lf 8412535051706494795828) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 1117019159479058534) (lf 14832804045) (lf 14832804045)) (node (lf 3260685) (lf 792724797640802342) (lf 3260685) (lf 3260685))) (node (node (lf 2886000675) (lf 125352782102539) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768226848774) (lf 8412616117599299239990) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892455) (lf 6124985639985762959368) (lf 1892455) (lf 1892455)) (node (lf 3277113) (lf 8560226106682844512324) (lf 3277113) (lf 3277113)))) (node (node (node (lf 73735) (lf 3342703) (lf 73735) (lf 73735)) (node (lf 1351106279510409228) (lf 981902372551442456) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5302214727) (lf 1026930673720262728) (lf 5302214727) (lf 5302214727)) (node (lf 110621361578709332567834702) (lf 747674507715854348) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 11879456909) (lf 1116987273641295883) (lf 11879456909) (lf 11879456909)) (node (lf 1098981675319459988) (lf 963856089681149980) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 52232641470487) (lf 1008923972731666518) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121032761) (lf 936831191234314262) (lf 8121032761) (lf 8121032761))) (node (node (lf 1269787) (lf 109960223506504) (lf 1269787) (lf 1269787)) (node (lf 12953575601) (lf 900818889976905780) (lf 12953575601) (lf 12953575601)) (node (lf 123710025162959) (lf 1103509461450686476) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277079) (lf 8560289140584953397286) (lf 3277079) (lf 3277079))) (node (node (lf 10773348923200854310916) (lf 136348771008632) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128107132035269) (lf 963870383332311094) (lf 128107132035269) (lf 128107132035269)) (node (lf 1108016365787996386) (lf 7453178234893030866952) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3260743)))) (node (node (node (node (lf 286731) (lf 3342673) (lf 286731) (lf 286731)) (node (lf 1324114369164140550) (lf 981883680853491736) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 129206375243971) (lf 1116992771602710582) (lf 129206375243971) (lf 129206375243971)) (node (lf 128108608659657) (lf 936823494652919816) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 614411) (lf 112159246352395) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 126451354222616) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 1008918474234003532) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129454063665) (lf 8781559983183671934988) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013756563) (lf 98965107228724) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 7379562415175108132908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950537) (lf 1035947769519194202) (lf 16711950537) (lf 16711950537)) (node (lf 991329) (lf 8560289131788860375062) (lf 991329) (lf 991329))) (node (node (lf 86322065875085) (lf 116556688949259) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042021381) (lf 981883683269722164) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504023779) (lf 1103496269726875696) (lf 15504023779) (lf 15504023779)) (node (lf 3227943) (lf 882809985133166648) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 3211615) (lf 1335435) (lf 1335435)) (node (lf 15637815461) (lf 954868679756480536) (lf 15637815461) (lf 15637815461)) (node (lf 12248998395249496195084) (lf 9150593972437638709312) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13355938164155175485482) (lf 8560226073697495678984) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7526974222789667537028) (lf 125351036649483) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12953460911) (lf 7896017197248293535772) (lf 12953460911) (lf 12953460911)) (node (lf 1008921229187940496) (lf 8634058127770183745620) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1859795) (lf 81368558534676) (lf 1859795) (lf 1859795))) (node (node (lf 117110136348821) (lf 1116992772206690358) (lf 117110136348821) (lf 117110136348821)) (node (lf 104466222563498) (lf 1026915280557473836) (lf 104466222563498) (lf 104466222563498)) (node (lf 999920078253867210) (lf 1117015861346893920) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3350935) (lf 8560081973902582349860) (lf 3350935) (lf 3350935))) (node (node (lf 15100780689) (lf 1035951068658057312) (lf 15100780689) (lf 15100780689)) (node (lf 8412670172896167502018) (lf 1116991672091082804) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108474425541) (lf 1103509465611436106) (lf 128108474425541) (lf 128108474425541)) (node (lf 3309873) (lf 1044946171204288568) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630814725) (lf 3309929) (lf 4630814725) (lf 4630814725)) (node (lf 11745452195) (lf 1026932871938015256) (lf 11745452195) (lf 11745452195)) (node (lf 130305886822541) (lf 954873079682203720) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726093) (lf 8559955859918876213260) (lf 15906726093) (lf 15906726093))) (node (node (lf 1695879) (lf 981870486713761803) (lf 1695879) (lf 1695879)) (node (lf 1466515) (lf 7822284264148849655836) (lf 1466515) (lf 1466515)) (node (lf 186922681647172) (lf 8265123247394833252438) (lf 186922681647172) (lf 186922681647172)) (node (lf 7986798679) (lf 738672806019235862) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546408279781031942) (lf 1026930675263766600) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1432179870104207390) (lf 7379562419573154644020) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 53332690034775) (lf 128651317084266) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211535) (lf 909818389160460326) (lf 3211535) (lf 3211535))) (node (node (lf 15235063971) (lf 126452293746699) (lf 15235063971) (lf 15235063971)) (node (lf 57729259987013) (lf 900819989488533558) (lf 57729259987013) (lf 57729259987013)) (node (lf 56631493189671) (lf 666607516339306504) (lf 56631493189671) (lf 56631493189671)) (node (lf 3277119) (lf 1044957166320730182) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122439) (lf 3391859) (lf 1122439) (lf 1122439)) (node (lf 130304007577771) (lf 117656200593432) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731143) (lf 1035937872975020104) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538450182222) (lf 7453250294686092181516) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14026940553) (lf 900818890580885556) (lf 14026940553) (lf 14026940553)) (node (lf 34638441930775) (lf 1008892086894460956) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104419007622332438) (lf 1035945569556414550) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007277) (lf 855766397270605846) (lf 2007277) (lf 2007277))) (node (node (lf 10404368998033136959498) (lf 981896874993221643) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4765294659) (lf 8412634130898297126964) (lf 4765294659) (lf 4765294659)) (node (lf 123160269373646) (lf 1103496267847827476) (lf 123160269373646) (lf 123160269373646)) (node (lf 3490073) (lf 8560081977201117233194) (lf 3490073) (lf 3490073))) (node (node (lf 15369281699) (lf 900805692213133336) (lf 15369281699) (lf 15369281699)) (node (lf 128106595131529) (lf 981884782781349942) (lf 128106595131529) (lf 128106595131529)) (node (lf 1108016365720846502) (lf 7010510420318724866056) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457353)))) (node (node (node (node (lf 548899) (lf 3473749) (lf 548899) (lf 548899)) (node (lf 15503515811) (lf 1116991671687872536) (lf 15503515811) (lf 15503515811)) (node (lf 129207314768067) (lf 918839885556187200) (lf 129207314768067) (lf 129207314768067)) (node (lf 15638257865) (lf 882780298453483528) (lf 15638257865) (lf 15638257865))) (node (node (lf 1663115) (lf 100064618266648) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 8456634392) (lf 12819226795) (lf 12819226795)) (node (lf 114912858317001) (lf 1026932873683042380) (lf 114912858317001) (lf 114912858317001)) (node (lf 974899) (lf 7010438369321756573716) (lf 974899) (lf 974899))) (node (node (lf 29139004497941) (lf 900819985864507403) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558553) (lf 8265060173910305767468) (lf 35737953558553) (lf 35737953558553)) (node (lf 136353804878024) (lf 119855224062042) (lf 136353804878024) (lf 136353804878024)) (node (lf 794689) (lf 7453250302382673575962) (lf 794689) (lf 794689))) (node (node (lf 12684861589) (lf 1026938369496236043) (lf 12684861589) (lf 12684861589)) (node (lf 97926681115943860034904068) (lf 1008905281033994292) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15772475619) (lf 16442245176) (lf 15772475619) (lf 15772475619)) (node (lf 3162411) (lf 107756837699640) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (node (lf 127555161342116) (lf 1035933474257109016) (lf 127555161342116) (lf 127555161342116)) (node (lf 121510062301387) (lf 8634112159970596012096) (lf 121510062301387) (lf 121510062301387)) (node (lf 130307900334283) (lf 5682263784414951669772) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 139275) (lf 136348502523928) (lf 139275) (lf 139275)) (node (lf 864788446912544912) (lf 810733702350274588) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107619411) (lf 8634085149367948017748) (lf 6107619411) (lf 6107619411)) (node (lf 2040053) (lf 1044916484390191124) (lf 2040053) (lf 2040053))) (node (node (lf 954862087519248530) (lf 105560632983563) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1581245) (lf 94566456623148) (lf 1581245) (lf 1581245)) (node (lf 999919527894007962) (lf 1035953267077333092) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211529) (lf 936838887815708708) (lf 3211529) (lf 3211529))) (node (node (lf 15033663632) (lf 1117015861950873696) (lf 15033663632) (lf 15033663632)) (node (lf 8412670172895966150788) (lf 7896071254737473241142) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307766132901) (lf 5460866824533992112136) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424565) (lf 1044957166320730168) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221568645) (lf 3457387) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 963886874261880856) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 8265123239698251857992) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906480301) (lf 7674521151578461880332) (lf 15906480301) (lf 15906480301))) (node (node (lf 1140957193) (lf 900814492534374444) (lf 1140957193) (lf 1140957193)) (node (lf 1387139475112869924) (lf 918820093407363100) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14295916741) (lf 981902374027870294) (lf 14295916741) (lf 14295916741)) (node (lf 16712130775) (lf 7231871356900223533078) (lf 16712130775) (lf 16712130775))) (node (node (lf 963870385950048390) (lf 1035937874786959432) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953575607) (lf 8265006135112823734324) (lf 12953575607) (lf 12953575607)) (node (lf 69825498701855) (lf 1103478674856214536) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326223) (lf 1071947978161717286) (lf 3326223) (lf 3326223))) (node (node (lf 12013887651) (lf 136348502524016) (lf 12013887651) (lf 12013887651)) (node (lf 57729259986953) (lf 8043735279319965663286) (lf 57729259986953) (lf 57729259986953)) (node (lf 108203214782563847118798918) (lf 675614714654539784) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3547567) (lf 8781695136252470034526) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852209157) (lf 3539315) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318390243469) (lf 119854284357656) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 1053952272424058952) (lf 16040730831) (lf 16040730831)) (node (lf 131407344877742) (lf 792710503989641228) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1204243) (lf 954862086109429812) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 1035913683719208988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976631447) (lf 1117010363386036310) (lf 122609976631447) (lf 122609976631447)) (node (lf 1941693) (lf 7453367393773962166294) (lf 1941693) (lf 1941693))) (node (node (lf 14698111123) (lf 1117004865827602443) (lf 14698111123) (lf 14698111123)) (node (lf 14161584323) (lf 8265096207105371308084) (lf 14161584323) (lf 14161584323)) (node (lf 6510338129) (lf 134701180829732) (lf 6510338129) (lf 6510338129)) (node (lf 3277083) (lf 7674728333653995716650) (lf 3277083) (lf 3277083))) (node (node (lf 11611185285) (lf 1035913683047514136) (lf 11611185285) (lf 11611185285)) (node (lf 15638012041) (lf 1008906379606097974) (lf 15638012041) (lf 15638012041)) (node (lf 57731273498697) (lf 8191102041038283653128) (lf 57731273498697) (lf 57731273498697)) (lf 3244363)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 954863182198259736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058123378647646346) (lf 963875880890449984) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712016073) (lf 8560172030501967134728) (lf 16712016073) (lf 16712016073))) (node (node (lf 81000833945388945089052676) (lf 116557292929048) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 7895981168451274506268) (lf 16040583343) (lf 16040583343)) (node (lf 114912724066449) (lf 1053954471447314508) (lf 114912724066449) (lf 114912724066449)) (node (lf 1666396739890462770) (lf 8559964871516177481748) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 83417800140907063963435012) (lf 963870381587218443) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524816023605) (lf 963864885774172204) (lf 66524816023605) (lf 66524816023605)) (node (lf 52232909840411) (lf 9150612004428334268512) (lf 52232909840411) (lf 52232909840411)) (node (lf 3219847) (lf 999883785980280858) (lf 3219847) (lf 3219847))) (node (node (lf 8117414155484147122316) (lf 1117010364392734806) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377182403) (lf 1026919679543509044) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442787) (lf 134705744511032) (lf 15772442787) (lf 15772442787)) (node (lf 3375405) (lf 1044942872669356088) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1409359877) (lf 3506533) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 954873077803057176) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 1053947874377547840) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407411962027) (lf 6493920523659648335884) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 9961593097067841011718) (lf 810733704162213916) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 12282405043) (lf 7379517370382741323804) (lf 12282405043) (lf 12282405043)) (node (lf 14698602707) (lf 1026937270790029396) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 7674728321559367811092) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 918844284206678088) (lf 1237015) (lf 1237015)) (node (lf 12953559221) (lf 7822239241346715402292) (lf 12953559221) (lf 12953559221)) (node (lf 14832853149) (lf 125352782200932) (lf 14832853149) (lf 14832853149)) (node (lf 3326217) (lf 882795691616272420) (lf 3326217) (lf 3326217))) (node (node (lf 1335331) (lf 125353386180708) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 8486367065097252634678) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074085041039229092) (lf 630578719320277000) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359031) (lf 936856480001867844) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 3244399) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 1035944469373550616) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 8412724213885960978504) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574827) (lf 7453178237092054122508) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5435957257) (lf 963864884028997643) (lf 5435957257) (lf 5435957257)) (node (lf 99517816152213) (lf 954848890426392604) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295802005) (lf 8486511197877514797142) (lf 14295802005) (lf 14295802005)) (node (lf 16577650871) (lf 8560036930209727168534) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759301641) (lf 109958679560203) (lf 31337759301641) (lf 31337759301641)) (node (lf 1581121) (lf 864790092957876276) (lf 1581121) (lf 1581121)) (node (lf 105784551419033653416149022) (lf 1103512759717183496) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293461) (lf 882796791127900198) (lf 3293461) (lf 3293461))) (node (node (lf 29140078338083) (lf 8456634379) (lf 29140078338083) (lf 29140078338083)) (node (lf 57729796874249) (lf 954863185017077814) (lf 57729796874249) (lf 57729796874249)) (node (lf 135805726957799) (lf 7674521149379438624776) (lf 135805726957799) (lf 135805726957799)) (lf 3342661))) (node (node (node (lf 9740205143286557491204) (lf 3539321) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130303739076749) (lf 1035951066443415576) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978771065200842) (lf 8265096220299510841420) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 7584211049) (lf 909804095509299212) (lf 7584211049) (lf 7584211049))) (node (node (lf 82814444134824463330082835) (lf 981883680853491723) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105015642742935) (lf 1116978477548830748) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430150857) (lf 8486511200076538052698) (lf 14430150857) (lf 14430150857)) (node (lf 8523735103) (lf 936831191234428950) (lf 8523735103) (lf 8523735103))) (node (node (lf 1279038238836817932) (lf 1008922873824018516) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1017928978064244931) (lf 9150539922645040398388) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15101305041) (lf 134701315047462) (lf 15101305041) (lf 15101305041)) (node (lf 3473693) (lf 882802288551723056) (lf 3473693) (lf 3473693))) (node (node (lf 15369281669) (lf 810742494416699416) (lf 15369281669) (lf 15369281669)) (node (lf 99739700883462732043010058) (lf 1026920779055136822) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642341) (lf 792708304966385672) (lf 66528037642341) (lf 66528037642341)) (lf 3440973))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 548869) (lf 548869)) (node (lf 56628540137507) (lf 819754091852234776) (lf 56628540137507) (lf 56628540137507)) (node (lf 120410416455883) (lf 9150639002936354357302) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282196222757368004680) (lf 882780298319167496) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 106507) (lf 9059893259) (lf 106507) (lf 106507)) (node (lf 8707709974640019669132) (lf 125351842578456) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192781) (lf 8265123241897275113548) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 7674728317161321299980) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403111059) (lf 98965107114036) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974220161174) (lf 8264961094718503436332) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101239497) (lf 1026940570264436826) (lf 15101239497) (lf 15101239497)) (node (lf 1040481) (lf 8191264178321450680342) (lf 1040481) (lf 1040481))) (node (node (lf 10537361557) (lf 116555749425163) (lf 10537361557) (lf 10537361557)) (node (lf 55531042054213) (lf 963869284760207412) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 1103509463463952426) (lf 6913040483) (lf 6913040483)) (node (lf 3309861) (lf 7674728336952530599984) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335431) (lf 3440987) (lf 1335431) (lf 1335431)) (node (lf 15637815463) (lf 100064014286872) (lf 15637815463) (lf 15637815463)) (node (lf 42336231399437) (lf 981890280339488832) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630363545429098538) (lf 1071931485487415304) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112710479093893) (lf 123154362794008) (lf 112710479093893) (lf 112710479093893)) (node (lf 1369155863667154960) (lf 7084360458003596869660) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 941365585509941392) (lf 963886876006727764) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023651) (lf 7231916391796985692180) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283283) (lf 1035927978913873974) (lf 117110136283283) (lf 117110136283283)) (node (lf 11511308769138242387992) (lf 1008900882047959084) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1558295504352788506) (lf 1053965466563592288) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293443) (lf 7453250307880231714852) (lf 3293443) (lf 3293443))) (node (node (lf 6375596055) (lf 119854284357643) (lf 6375596055) (lf 6375596055)) (node (lf 125908377247941) (lf 1053941277307781172) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603338648727339044) (lf 134705744511046) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3178801) (lf 127550328717368) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630618117) (lf 3178857) (lf 4630618117) (lf 4630618117)) (node (lf 11745468587) (lf 109959619084312) (lf 11745468587) (lf 11745468587)) (node (lf 114912724033677) (lf 918844282663174216) (lf 114912724033677) (lf 114912724033677)) (node (lf 1062978719843958954) (lf 7453151215494289850380) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433739) (lf 954848888546885643) (lf 1433739) (lf 1433739)) (node (lf 12282388643) (lf 8486322014807327686684) (lf 12282388643) (lf 12282388643)) (node (lf 8043744303020015894674) (lf 1117009263874408532) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523800679) (lf 8781695095570539806740) (lf 8523800679) (lf 8523800679))) (node (node (lf 84022336846697872777953286) (lf 981894675969933323) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12684992669) (lf 8486322028001467220020) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 126452293828710) (lf 14832803997) (lf 14832803997)) (node (lf 3293453) (lf 855775192826708006) (lf 3293453) (lf 3293453))) (node (node (lf 11208532131) (lf 126452897808486) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 8633977046484216512566) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616135) (lf 666607515399782408) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162431) (lf 8560289157077627813956) (lf 3162431) (lf 3162431)))) (node (node (node (lf 188423) (lf 3408241) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 1008923970718318616) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 9150611991234194735176) (lf 6375989323) (lf 6375989323)) (node (lf 13503521126143666995278) (lf 765688906225369100) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 14026940557) (lf 94566456066059) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 9150548916650155622428) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 8486529212276024311894) (lf 52232641372183) (lf 52232641372183)) (node (lf 1693419988264484920) (lf 999881586957025302) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 10404098780955983101962) (lf 109960491941960) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953559217) (lf 7822338320538517733428) (lf 12953559217) (lf 12953559217)) (node (lf 122610245099727) (lf 1103478675661520916) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293463) (lf 8781650069469870669862) (lf 3293463) (lf 3293463))) (node (node (lf 10773348927598900822020) (lf 774704900767711256) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912455598217) (lf 963870384271835190) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071984270166999206) (lf 738665109437841416) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3293511)))) (node (node (node (node (lf 548875) (lf 3375445) (lf 548875) (lf 548875)) (node (lf 10847144912192639614982) (lf 1026919677798285336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129207314784459) (lf 8043681241621995257920) (lf 129207314784459) (lf 129207314784459)) (node (lf 15638257893) (lf 999873890375630856) (lf 15638257893) (lf 15638257893))) (node (node (lf 1155211) (lf 85763786211339) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 126452293746712) (lf 12819243183) (lf 12819243183)) (node (lf 101553901283135817486237712) (lf 1008918475173527628) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7583965233) (lf 8191291194421656813580) (lf 7583965233) (lf 7583965233))) (node (node (lf 14161240211) (lf 98964502642699) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558581) (lf 8043645201829859950636) (lf 35737953558581) (lf 35737953558581)) (node (lf 1117015867253227720) (lf 1053962167089184858) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 991297) (lf 6272631660065350516762) (lf 991297) (lf 991297))) (node (node (lf 121506572230805) (lf 981902372551442443) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926090784102505085681668) (lf 8634085131775761973300) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772459235) (lf 1103509463866605616) (lf 15772459235) (lf 15772459235)) (node (lf 3260711) (lf 104458302767160) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597579) (lf 3277151) (lf 1597579) (lf 1597579)) (node (lf 15637717129) (lf 981890277923356696) (lf 15637717129) (lf 15637717129)) (node (lf 1495239061920104460) (lf 1008911878103760960) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407546245347) (lf 8781587002582412951560) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 7527046280383705464964) (lf 126452897726488) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460909) (lf 8043591149838238384156) (lf 12953460909) (lf 12953460909)) (node (lf 1728595) (lf 981901274516242516) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 909808493555810324) (lf 1859763) (lf 1859763))) (node (node (lf 117110136283269) (lf 100064618856502) (lf 117110136283269) (lf 117110136283269)) (node (lf 104466222563482) (lf 9150611975841031946284) (lf 104466222563482) (lf 104466222563482)) (node (lf 999920078253867162) (lf 8634112179761805312100) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3416479) (lf 855774093315080228) (lf 3416479) (lf 3416479))) (node (node (lf 15101075613) (lf 1053965465221333003) (lf 15101075613) (lf 15101075613)) (node (lf 7822338331541218279556) (lf 7379562420672666271798) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307497681093) (lf 1103509466014089296) (lf 130307497681093) (lf 130307497681093)) (node (lf 3326257) (lf 999913472794427448) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9463472261) (lf 3342697) (lf 9463472261) (lf 9463472261)) (node (lf 15772016811) (lf 112157702848536) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898132676) (lf 954873080621727816) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726061) (lf 8781316788803793485836) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695919) (lf 1008892084880637963) (lf 1695919) (lf 1695919)) (node (lf 1482805) (lf 7822320292945868685340) (lf 1482805) (lf 1482805)) (node (lf 186922681647124) (lf 8412697199984778100822) (lf 186922681647124) (lf 186922681647124)) (node (lf 7986798647) (lf 7010501420816051503126) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782145171) (lf 1026930672914726923) (lf 118209782145171) (lf 118209782145171)) (node (lf 1432213955031851038) (lf 7822284277342989189172) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 69825498701915) (lf 1117021358905032810) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244303) (lf 936839987327336486) (lf 3244303) (lf 3244303))) (node (node (lf 11476983971) (lf 128650377510923) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 8265060179407863906358) (lf 40136939708425) (lf 40136939708425)) (node (lf 65428391780423) (lf 7674512142180183867400) (lf 65428391780423) (lf 65428391780423)) (node (lf 3309887) (lf 1071978764487606342) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1237127) (lf 3424627) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 1008926169741606936) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 9150620998433449492552) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994831) (lf 7674611223571009454092) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1450129) (lf 900818886352863243) (lf 1450129) (lf 1450129)) (node (lf 31339772698647) (lf 8486529180390187106332) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134423) (lf 1035945570495938646) (lf 14430134423) (lf 14430134423)) (node (lf 2007261) (lf 8191210135125922136086) (lf 2007261) (lf 2007261))) (node (node (lf 10537361555) (lf 1008918473160097803) (lf 10537361555) (lf 10537361555)) (node (lf 5033730115) (lf 918833287546896436) (lf 5033730115) (lf 5033730115)) (node (lf 123160269340878) (lf 134700241190934) (lf 123160269340878) (lf 123160269340878)) (node (lf 3162395) (lf 93463186440234) (lf 3162395) (lf 3162395))) (node (node (lf 125905692565667) (lf 963856087935844376) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638077641) (lf 8412724203990356328502) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 7231871349203642138632) (lf 1908841) (lf 1908841)) (lf 3490121)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282355879) (lf 98964502642712) (lf 12282355879) (lf 12282355879)) (node (lf 8043708269824413548682) (lf 954868681635692608) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835899593) (lf 7453367386077380771848) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1155085) (lf 105562176487448) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 136347898544152) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573325) (lf 1035940071998275660) (lf 123709085573325) (lf 123709085573325)) (node (lf 811091) (lf 7231799298206673846292) (lf 811091) (lf 811091))) (node (node (lf 46731190542357) (lf 954863185621057590) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023607) (lf 918828889500385324) (lf 66524816023607) (lf 66524816023607)) (node (lf 136354475983048) (lf 1117012562812010586) (lf 136354475983048) (lf 136354475983048)) (node (lf 3162371) (lf 882790193923817498) (lf 3162371) (lf 3162371))) (node (node (lf 14832345237) (lf 1035945571099918422) (lf 14832345237) (lf 14832345237)) (node (lf 117111478853827) (lf 8486529193584326639668) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007363) (lf 134703730999352) (lf 15504007363) (lf 15504007363)) (node (lf 3195179) (lf 909834881834975288) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127554490237064) (lf 105560632983576) (lf 127554490237064) (lf 127554490237064)) (node (lf 130306155323595) (lf 1035933474928508992) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307900334251) (lf 6051198665889813790732) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 253969) (lf 9060728856) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 9150395794262824747036) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 1008922872280514644) (lf 14698586323) (lf 14698586323)) (node (lf 2007269) (lf 1071938082557067284) (lf 2007269) (lf 2007269))) (node (node (lf 954862087049461892) (lf 1116998269764829248) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548469) (lf 1116987274044571692) (lf 1548469) (lf 1548469)) (node (lf 15101305051) (lf 1053967664647323748) (lf 15101305051) (lf 15101305051)) (node (lf 3227913) (lf 1071946878650089508) (lf 3227913) (lf 3227913))) (node (node (lf 15033958556) (lf 1117015860944044043) (lf 15033958556) (lf 15033958556)) (node (lf 8412670172896167501956) (lf 8043645207327418089526) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108474179749) (lf 6124949611188743929864) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473717) (lf 1071978764487606328) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10000375941) (lf 3506539) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 981901273039798296) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854107422429315212) (lf 8634058121173113978952) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1067481769849749676) (lf 6125012663782550487052) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3288473613) (lf 900814488306286603) (lf 3288473613) (lf 3288473613)) (node (lf 1387139475112869908) (lf 8043735265026314502172) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14295916693) (lf 9150566962934502342742) (lf 14295916693) (lf 14295916693)) (node (lf 16712130743) (lf 747680006213517334) (lf 16712130743) (lf 16712130743))) (node (node (lf 117659959222406) (lf 1053952273028038728) (lf 117659959222406) (lf 117659959222406)) (node (lf 12953575599) (lf 8412580087702768582708) (lf 12953575599) (lf 12953575599)) (node (lf 52232909938767) (lf 134699301666824) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522835) (lf 855775193363628070) (lf 3522835) (lf 3522835))) (node (node (lf 15235113123) (lf 136347495825419) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874309) (lf 8265096208204882935862) (lf 57729796874309) (lf 57729796874309)) (node (lf 108203214782563847118798886) (lf 7010438362724686807048) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178821))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 103915728511117) (lf 1117012562409111576) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972619) (lf 1117002666804641864) (lf 14966972619) (lf 14966972619)) (node (lf 1076488969238724782) (lf 8560081960708442816524) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1543675923) (lf 954862082686615563) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841255) (lf 9150620974244193681436) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804653068439) (lf 117656200806486) (lf 135804653068439) (lf 135804653068439)) (node (lf 1810621) (lf 7674728322658879438870) (lf 1810621) (lf 1810621))) (node (node (lf 981870491076804746) (lf 112158642372619) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15235326147) (lf 8412670159695316156468) (lf 15235326147) (lf 15235326147)) (node (lf 15101321425) (lf 1103496268921569316) (lf 15101321425) (lf 15101321425)) (node (lf 3293467) (lf 936842186350706730) (lf 3293467) (lf 3293467))) (node (node (lf 15369347237) (lf 85769423388696) (lf 15369347237) (lf 15369347237)) (node (lf 1044949476249731208) (lf 1008906380545622070) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 66528037642343) (lf 765686707202113544) (lf 66528037642343) (lf 66528037642343)) (lf 3260747)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 11879637157) (lf 981884780365135896) (lf 11879637157) (lf 11879637157)) (node (lf 8634058124478159274122) (lf 963875881829974080) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117020816129425608) (lf 8781532959386884407304) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 81000834017446539126980612) (lf 116553869885451) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 8486276978811053899804) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 1117004865827897420) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023669) (lf 8781325800401094754324) (lf 2023669) (lf 2023669))) (node (node (lf 83418980732527781374738436) (lf 981884780365135883) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524279119897) (lf 9150548925446248644652) (lf 66524279119897) (lf 66524279119897)) (node (lf 50033349713947) (lf 1026943868799320160) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227907) (lf 8191291202118238208026) (lf 3227907) (lf 3227907))) (node (node (lf 2080595991) (lf 117656804900950) (lf 2080595991) (lf 2080595991)) (node (lf 125907840344261) (lf 1035926877858742324) (lf 125907840344261) (lf 125907840344261)) (node (lf 8634112179769926238370) (lf 134706147213368) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3440941) (lf 1071964470836232248) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483101701) (lf 3539301) (lf 2483101701) (lf 2483101701)) (node (lf 58826892337187) (lf 1008916274136809496) (lf 58826892337187) (lf 58826892337187)) (node (lf 112713566560397) (lf 1116998268758130752) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411765419) (lf 666609714423037964) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187979) (lf 819740897712504843) (lf 1187979) (lf 1187979)) (node (lf 1482931) (lf 7822239228152575868956) (lf 1482931) (lf 1482931)) (node (lf 14430134467) (lf 9150611997831264501844) (lf 14430134467) (lf 14430134467)) (node (lf 8523817079) (lf 8191237155624174780436) (lf 8523817079) (lf 8523817079))) (node (node (lf 30238247673875) (lf 918844280247222283) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953559213) (lf 7896026217641687826484) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 1117018060370149476) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 8191237164420267802660) (lf 3178765) (lf 3178765))) (node (node (lf 2617548835) (lf 125351842578443) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 864791191529979958) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003056068993060733092) (lf 7453115184498247565320) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408183) (lf 999906875724578884) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221666949) (lf 3260783) (lf 13221666949) (lf 13221666949)) (node (lf 1351106279510458404) (lf 116555749425176) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465223) (lf 1008916275210747976) (lf 5436465223) (lf 5436465223)) (node (lf 62129856929871) (lf 8781343810401557757964) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5436219409) (lf 1008900880973791243) (lf 5436219409) (lf 5436219409)) (node (lf 1098981675319574692) (lf 9150539909450900865052) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9003002017000365523092) (lf 8634085150467459645526) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1117028512710705334) (lf 855766396733685782) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 31337759285257) (lf 109960491827272) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738356228145) (lf 7822320306140008218676) (lf 35738356228145) (lf 35738356228145)) (node (lf 105785658228184424664121374) (lf 1103463281961631756) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162391) (lf 7674728331454972461094) (lf 3162391) (lf 3162391))) (node (node (lf 55528894275619) (lf 9329164400) (lf 55528894275619) (lf 55528894275619)) (node (lf 12101532530700077023300) (lf 8265105215404137693238) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 131407277777063) (lf 8191029983444245594120) (lf 131407277777063) (lf 131407277777063)) (lf 3162439))) (node (node (node (lf 9740205143287027277830) (lf 3187075) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 6936768500368374268044) (lf 1053965465221333016) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 8486457149184428113996) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 936825693676175372) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10134659219) (lf 1008905281637974068) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 85770363600924) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711868629) (lf 8634085152666482901082) (lf 16711868629) (lf 16711868629)) (node (lf 8523604031) (lf 999881586957139990) (lf 8523604031) (lf 8523604031))) (node (node (lf 156132597514260) (lf 1008922871206674443) (lf 156132597514260) (lf 156132597514260)) (node (lf 1613893) (lf 954862085505450036) (lf 1613893) (lf 1613893)) (node (lf 1843421) (lf 1103496269055787046) (lf 1843421) (lf 1843421)) (node (lf 3490077) (lf 96761721323568) (lf 3490077) (lf 3490077))) (node (node (lf 125905692565637) (lf 954857684640038936) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291179273090748661770) (lf 8634112154473037873206) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454227529) (lf 7231916385199915925512) (lf 62129454227529) (lf 62129454227529)) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p31233 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f860488fe082ef02440bb500d8d7640327ffc0551ffd3f760388fdca26b09ec37c47958f2a090a899c59b006d44c607f8150a25f193437c512d8f6e1e8643487a0a13f036c84f5083889216020a8c06f02a11e5e8418796a2570d740d948838caa113a2abc5590aae220c1a9512987924362893c5790369448e1ae9122a24b160c0db51238af206da890c56d0ade447e25e8532a23b03c425347cf90621f3a837c0db02ba41ba80dc6f706d11f2e177906e8f1b1e3443b87ca8ff31f4c3fc476f90fe1dba3c8c01720361e4288dc033076944660489112984334143848c20a15742ac12243e780aa0f9a105c0690415445e03691168ea3160c0da40bd8ea202f288bc501010944563858d14a22703cc888c47301a1435e00b90d70e85443e15680d0a21b0f4c885c687091d442604590a2a20f1f7c399510580ca023439490e0a20705e40d9510187de316a87fc575092143f63888d14a1f70dc48685079a0f202f287cc7e10fe722043f950f781260a2c068441b812a106a877c0ef01a141ee07781b48fc715cc0da474f817a41ec0a4474b817a1d2c3a7887f10ee1ccc3f190ef077d107e04a841ea1eb01c414680d0a1e70f6424650f180ca43be003807aa1db11cc2b850eb85e241ba874c2f12145439e01d809ea1cb1cdc3cc50cd81b6119486650e188ba01941b890e0a1c70194870c3d30781437e402848ea1bb038c06850db852e19e286cc58309551d563aa80bca1af21dc38f50d58e020d4a869c0bd0e9621fc399807aa1a3188c20150cf8e6e2022866c3d50e43019439050c78e9602f2830d0610415220e86380bc90db220c436869ca10f019484350cb8e6e1eaa03fc06500fd421e01f8076a0df019484388310f220824008800520dd421e032873b0ece421a83cd079041943263808350a18f1d443e6c8610f99431683e87728e3b005c05e871d0e351e6e418879aa18701bc27981528fb721dc3ed47e98fa61fa284bd09701791d363a680bc8e4b02f43928166a1831c0c69e50bf80ca035404d8079217b1cdc3a150bb896a153429142418116090285cc80d0fa61d223a3c79b10621d1a85bc7051879406e41887268ea71d4c05e4811910620423d4c7a905411e563ca901b054142d638487131a9942ce3858d4ca0af038c82b50b188ea19e2857c47501a142b623d856c953f038454f50ab817a1c743cb50a990fe1e52853c1c50ba2083a852c8770f191cde43b8736a13f01a484f50a380ce02f483d814ca1430144809509f807a01da3a0c8810e81416e82d82a4a13b169c833c69d20ce20d284dc8810f2d41e683c878ca11f01a48475099817a027484bc74b10fe1cfa83ac58309492a7e047804f01551e2654f8ab303c22bba396c04f00a20672394c7e9017a1cb43aa47198f121e4438c87290e661f9c83a50958e9e02f2390c0bd0e961d3c38c87210e661f8c83ad07500f5424e43b87e2a1231e4441887e6a11f0714105508d86e2139c1e3508b81e2160c0dd50898d0e2a3454a866315211d8e03380db02ba02f43a5874f0e321c843998763210f01dc0018146a10b026c1508741210722043d45081812a41fe23880d0a0ef41dc05e507d90ee1d8a83dc76320f321dc3a750778ea2403c0a347ad8e521eb283ac0070781415e047819320ad1d7e43f875ea0b301dc05e90590e651dd64308774a0d741ac3c45073833e051a838c87f0f111dc644087708fbf21fc3ef47258ee21c76440874c801305a43b887750e3a1c943a687f7017a00241fe5065817a41943a947658eca21843c7506f828e01dc836c75f20d721fc399475991021d62834c04f200d419e442886aa017025480550658412418e3948790a0c31e4405e87290ea5417e0e28208a0bb0a8482dc0bd0f4e416643f874aa0af015c0555055a0a64136381904ca0a72cdc3828b32a0a328143828a02a09f07ec810504d8e162cd20e9c1d103a61aca3d9c8830f65412635d9048a0971b341de84e8a0930af41705047819e15ba822c1cd006d1ef644287bca08712cc2675041828a0bd2437c86f0d3920963bd881390f6204a3b6c1450e5f148c412872f103a13aa398c7310ed940fe4078823910a208a81ec80f1037221440d503b865e0cc41658252a0730b5c81bc7b90e62205c267503585ae40ce3bd87b590f61ed2818c4b50a4540be368814509d53fa63508fe8a05b0d0437c44ad8526094a251c4a3018a12b2815c4b1099940a600e8033075d072e0e581c90665409e1978333204b024c0e4829504a5408e29f81b4a0431aec19e82dea03f03fc098501d8f12406e43f87a6a0330ce419947c790fe1f1a80bc33f0df1405606281b4a02701b40748084a0231f94807c8610ec9403619b82bf05bd07360e581cd0d65402e23b841ea0131b542b5500780da03c41f88084a00b11ec06850038a821152800c0e903693ffe074806d07d602127fec0ff02653fee2a084589ff303040dc4ff78af63fd623984aa9fe712343ef887f10093fc6148867a8b03160437c4fed812a0dcc7f64fef8af611cc2b643e780da03b41f380849fdb10cc238841683e308040f880369fd715241a386f89fd30d047f3c5490df13f961fd8628906f220c41b4fe38a821be2250c3fb0a4d126624c84a101a13f8608781769fbf12e425d80369fbb073c149821c9fb7153425a85209fb3120c7ebc3bd07bd) (ReplayFast.packedGroup 6 0x171c1e0522b8d0e0a9a914c10702a9489e15e834505c1489627d8501075d488e13c922181ca02ba90fc1970df148761aa82c5065942762c385a6908312c426745d78bae20d642088348277161c84e41358276007409a521b852a0d6a1dbc5a51072214a1d6c3ad00420eda90cc0e7015d485e02d843f06e60eba90ac6a70b7927363dd82d49393273438289c8a427103c8d95211857e0cca34bc811106e169434b84cca41f12dc26f520d8dba13e2905c6dd060d482619e81fb05c9481e19e86f8a40b0cf4170520384964062900c65d0c5147fe29e91fd82e614ba8fdc54f0a4947e6044808d23ae12cc8fbc8271026133a8fac7d9100d04ae09584dea3e7164c2c88036a3e312dc29651ef86721be28f6c1ad01a147ae08d8182a3d31e9413151e783f60b7a8f2c58f0b79478e0e48252a3c3023404391daa3bf023404591d8a3bb0abc1b451db890e10ba8ecc5890c55475e2598526a3ab01a43f3909320c64254006820aa3a702342348832a1bb023c86e51d18a7614ca8e7c05b015947363a087e0a3970dc41ea91c98782471e883807aa22303c488851c580ce139c43790110299470e2ca8642a38301041e783c1220e01e28dfc04f015946f60838150a377159c25e852ca37319fc2e38666a36f0bb40a351b5834a0bc40a351b3897a14dc2b0852ca36303640238429013d46ae399807aa0cb03bc8d84581811201a40d0906484ef46ac82b819300ae09e413b8275036e45e435c8580a363064c8d581b2a35f0d940dd5133807e01ea2cec59d2265461e8529186a35b167c35951ab86ce03bc82b819300ae09e413a80ad22f2151435c919ea353151c37c51a7856a09dc37c51a58fd20efa392c08b0e49468e1a282dea157022c85547278f0e1c9a8d0c5830945467e1b386f8a33b0144803519b88e60fc42555199904e14828cbc0ef036546568358208a3270af416f519180760f642148079231f42f404e518d85220ad28c5c64d0c8d46262c785baa2fb0d6c19d917ca30f0bc482f518580de03428c1c5870b51460606a803b00ed45fe0d08166a2fb0b14199517b851e444a8bcc1330276040c16f517786da0efa8bac4e102a545ce12a82b4a2e31f4c3c9516f81fe0552839c2ef20e545b61058015078145ae23d915ca2d30b9c10642f986020be43595005853a40128a2d14520bd459e214809ca0070ecc32890028e4705248078722a107038c8415165806a0ec28b1c6b50df14586273814ca1bf20cc86f515f824607ac01b515d853a19ea8adc8310cd145662798156a29f07148a751578a8a1be28aac1cd0405454e39b807aa2a316dc11c514fa15209128a6c72b0f61452e2e59079211d45261b683c0a28f193c14051458f1e1f141915143863a284a141c33b033909fe14186f504fd09ee02c80e304f606640555141853a0d6a89fc03102120b841014fe9873e19447f485baa27b0a74068513b8b6e0eca410c82110d544d639b807ea21b1cdc03b479584b2022c83080050f2944163278284a1f7022c12b81c10f2943ce152871305414396872807aa1cf06640cd86f8a1a3434437c50e386ee0dd435950d180b209f422680aea19b09f489a50c7834620ca85fc7bd0f61429e3828350a11b1ccc3b78166a10712ac84184a6a10b054c185c6dd06090c0e18186ab061541e684883c0801302340045061810e4212811c06920c1221603490789103037c886487f811a433243dc46522091c66035871890ef03748794875811a4342439c08d21f521c603590a690df119c8464869810e42fa432c5472045218e22f90e290c3021c873407b80ca01ea03bc06500ed01f6032807c80f3019403c41678112059a104c0690411027e043809e8143021c05042438116090a0b4c08902d105b6044816c878701ac1e143c180d60f0204dc08701350ffe04683fe877f01ac1df43c780d60f1a1e2c06b078905ae044816a841f01a4107420d80d208320a6c0670299052603381488297019c0a5414780ce051a1fec08d07f910060468400813b021c04e424581160912201c08d0805216e43d886e903f21ec40f483990f620e238fc8770e3d212e43b884a8f0b21dc3c2475b90ee1d6a419c87f218d1c5e43f87168fe321fc42d47d590fe1fc207ec7d501f91eee3ea87ba8f4b1f543d247818faa1e02410c8331041205e4198816900320cc40047ef90661fba3bfc8330efd21564348854908b21a442247ff90d21ffa3f6c8690fd920ee434883a8e5722143954851910a2142420c88510811f4e3e98864909f1f4c427480d8fa620323eec7d30fb920c64188862909b20c4426478790621e1a417c861105d1f1643087c48e37220438d47d991021f623c1c8810f051a7643a869c90d721cc34e475790e21a72395c86b0d3903f63ab80fc802f1cac00b47278e4e005a391c723002d1c7e38f80168e371c6c00b47178e2e005a89cc1a10699417e034905ea0e703ec0339072895b024c256513781e23fda20bc095082d02ce04780b2815f023c05745bd8d6e16f2171c6bb05c5106604a8418883b025420e421d80e20872129c09304a5055e0378156810b01b404240ad811e02b2055c08f015502c604780b082ab01bc0aa415380de054a2ddc6b70b75170e35b85c28b7f1adc2df45c18d6e170226fc6b909bd0b8635d82e085cb1aec17242df8d760b7a375c6b50dd5)) (q (ReplayFast.packedGroup 6 0x37547038141027e0e026f0c0cb00de01b41778ddf1bb649ac2e88de09df31224037806d130a24a44de838d870e381c1778dd887030e341c0871c9dab13ac94884f109d636dc30c8029003214141d992ef07a60f647ca802900324b740ae80cb00de3be477983d30c26254c93585d11df536de27584f10d6a01c40378029004a00646fa84e10a0a36dc7da92f102be05747488ed5026e04cc1d78e311fcd4bc6038802900324b747a44fb581ba0304038806f07b201047da8ed31e96056422f836d1d460efc0da81930fc205e4732874122cd3ed602083d901ba01c4037815d1dae01ec22f836d1ecf1ccc3ef83be9b6f01c4036806f004a00646f88deb1ba6117c0ad8dc5026e04cc0c98179032e36dc88f80d91c6237bc1e5836d008e10a41df8f0da39a0272718c029003216cc1d94df5a52213aa4cbc80d091a2606388848e89d713c423f806d25da4bc4282850b07ee0dfc03786eb0d7a1b4c7848eff1bea38c427585cb1e1a05747da44eb924e26044cb84b1028a13aa718c06f00da383c6ef8e3105de3d9a978d2f109e201b43758f091dfe0f4c1e88e309dff01bc0368fa51c46057477f52f180e201bc48992f10dd61b4c78489531db63bfc2e58f0ca5ef194c37c52f1828a251436a86eaa5cf046426952e5914e122445852e38dae4b9a8e0c36d238149268a682d4a46f273484e4f65a1960a92784c0cd0daa15ba278d2e31eca13c47844f0b804a00640998345026d3b661078765029913c6066856d0a3615bc27f84f1018201bc0148025003206d40bc92d90dd64bdc97881370326061c973861907664b9476c8fa31dca39fc78d8f990076035407d819f079e05a44a08775249248da76cc0cd019601c4037815d1db23bdc77e83cf1226184c33d8f0aa5cb01b49728e0ca5ef01bc03692f51c1a056c6ee52f582be056477252f180de01b47588dcf02ba3a6a784cf6525c64b647844fd581823f360dd834103693c267d7806f00da3c227b3c5cb124d3d9697180cd0a0a15bc97a8f631eb24bc26fac07100de01b46fa8edb02ba3d427b1c0cd019601c42e2867b1f9a3d947b185c71ecd3f367ea8fcd0b923f3a7eac5cb0ba23f5297ac06f00da0fbc7d78f099e12057471552f3933e1c1c4c852f193961c1c4d652ef92ca1c1c4a452ed8dae1baa975c019004e194432a8202a5d31ecc16b4fe7868a3f9a275c4eb207a1332973c07100de0af418452e5805200641d9807100de01b46ee8df31c320bbc4898917070e2492971c8b10e22229a970c07125bf16342f452dd8c320eca96dc6cd1042412a785c06f00da00a400c82ef1bba3bf478585d10c320ecc77b83cf0c26254a96cc0cd018212aa96bc4b125aa40f481752d5823221020f3c1bf0fc21f9c3c19063109a079c10783130c0d4b4e39c87e507a60efc00380788f9705743e547198e32082a968c339065d4b3e0df820aa2a712348a98808a59b013c0708084a59703140dd52c98cde16542f252c7887e4b161b98416a58715e40dc477781ae42523a3c2590eee059c00180110e8d1dde3bb87750f361d14120800501354b061af82a6a57f0cec7f352bd8a3a05b286ac1a921a94aee0cf80fb02994ae603381a70ea54ade071818901554ad602f84dd07694ace0d2814ca37714ec20391baa43b11e431d837b08312b6619a921c95632ac495989f302322b62959c1150236296a558ca0f1562045c5bb52b180de054c01580d0a55f0cd437c52ad8dba1aca955c3870d2b16242d246938d261a5481c52a9870a18042d252a7870e1a5a1dbc589076e1892952c65b0b1618921d2c3470caa02a4142439987320e9401b511b803a446a951c05b01654a866f58f49079e3d2a94fcf431e9a188c7aa529d8b12169c4e6c9cd107d4a6e36986110dd53c8e1768f22a533057c7705003812a023c017801b20061142324c0c9018e025404986a70da6192294bc11710814a560cb919e9cab4a5472a84231ca14a5621284271ded3d6636986ea9ddf3e4477782ef1eb14a4e30e86eaa5231874288528f8e061c2c4ef528d90d64a2e40b84cca513152422a46498cf61922943c5a7250b20ec3db52838572045416b528185720b5a93fc5890b4d49f61fd8624a0831b44820527b8f72205c420527987f618aa93bc4b324eb046481c527385ae49c63dd88188bb317643595207907616928e5c4652395447e35d9206a17f0254048911e85eb42fc17a526f80b602ba0eac1d503ae1aca936c08b0ea549ae23d867aa43348641a380aca1f311941b883c721f2100a934c5790add499e07984a8a4cb01a40df8716a4c711a41b885d1078d498604684671065497e0d4909483c706fc0f1525d81ca09ac057525b80a6021292bc70324ad496630085fd18d9495e3858d46a4ab17dc2fd85f318c9494e38592518e0631e2927d24d249e1c143848c3ea49f35443898c42a49b1c2c381870f1881492e25e91fc8b5316242d4524987120e0c4a652478e26344a922c70b1845490e07880e31c913c0e7808f030b923b5a8e3c45f07a6471c1e252418076109404e523f8a3a0ff23a3c2590e8d48f602e8136a4771cfc04d474781361d1c120523981860d6a91bc745013944368868742a46b024c14a80d08e9f019c3a750c5833e059c8628148a467018401b5231818a030c33c479785421e5c120522f8382095c121522d88da) (ReplayFast.packedGroup 6 0x1bc77280f700e23d3c6cc803d019603041168f35037e1d74226919f234d1d76060802900320ec405792190b4209543ae878703c92226014801908964c9a090c99d007a01dc28783d507a6267401e83c9019a032c060807100de018c01387330e6a1f543a081211dfe3d4c7748fb10b0603dc25284210866111c7d68e8108ca0dc41ff809f2646188412a82531ee50486399875f0e6a143c1e9899d00de38c49828ee501ee048444485791e663eba444c99d0a1e0f4c0378ee501ee0f2496e87590e8200f401480191bea0ebc1d884c909b216cc444811e9beb108421e843b087e37d473f4121933a143c1e9806f1dca03dc0388f4f0e6a1d64399803d0792018c01480191f5602341b8926526463cd47b88e9f0b6e132426c83b1023e04840bc82cf264a4bac22a4f33834e139c0a44e318a1e0f4c1e78f990b06143c1e783d31c623e62287c3c9019a030496c850f071a43647d1450fa5b226740378ee302b2365401e83c9019a03042878fa707ba3e8c97c8583094a108422184471cf6035403b87350e8237d604e888982f24abc7fc450f933a01bc77192d902b200f41e493031f46037498892d9133a01bc771815901ee0f249818fa301ba143c2bc8fa5034e118444480631be9143e96c83c9133a01bc771815926063e8c06e80f700e23d2c03193291f4a069c23088890a1e3dfc84f87331beb20cc04580891ede0cac78c450fa5b226740378ee302b203dc1e493031f4603749948fa5034e11844448d9501820d9499581b902f23ccc0a484e1067637d40148019076618642874f33a5b20f244ce803d00de3b8c0ac93031f46037407b8761201e1d6439c811f210e132474f8f32911301bc77180711e96018c1818f8f05e2222483b5329a5b226740378ee302b20f249818fa30a96372c4535219818200a400c80ad075e05e49945083a5ba033406080192106111c90c4fbd9f7a0f641ed8fca9f7b3ef41ee8fc0a657032c060802900320ad432a865307614ca6264811ea64f13641d753258182006413780aaa647022c0e2871aa5e300a400c853f25e14c8631c8252a133036484c531f8b764c7635684dea63747541e39319801e3bee00a9022933b033498c80c1079212ac77d899d00da382470383cb1c194c6677d899d00da382470383cb0b06383298bc6d90bd14c56037806d1bb24c4e1e58ddca2770f4489d4efb9df60f644ce83c926063be2988c73300ed4c3e12e809e9df73bec4ce8f94a53316342dd4efb933a0f4c94c83d3133a0f2477d530d85ce2212985c1bf04114c2633085d49fab13747ea530790321eec16d499d933a4c161e49303819a030486c499d80da267426e8dc723934724756499d879226747ea8eb0933b26741e4806d07a63f546e3499d87922672980c7030e16276a4cecfd51d5924c6498870f13394bfe2108860a5fb071481152fb83c20b6c94285aaa5f303340608445094d4bc62a083aea5cb1eb415052dd8052006435c86b7076538a671484271b814b660368e08a533160c77c5291805200641d98651075d3f56014801907660ebc3288fd4a4d705044dac9b50e1626c28e4c3d31d6144ee1e68e189fcf16342de4fd5804a006409b8fb582661aec7f34f638a5615b2784c70713c117ae7ea86f88bcf17ac35385e69dff3bfc1ed83cf1f4d3bfe7ca83d51f393bee96c8ef99f463b561e78f989d3f00a400c913a9c630f2496c4df589b21be26f0d10d0139377e32a80a908b1372e24481411b9537461b883fc9b9b07842d54dcb8e1a2752446c06d010e02344468db9087e382a443c8870e9d271e1c68e08937b00a400c83c9076601c40378985137a271c4cc8387077a3bcc1778f5c9b6f01b470483d11c21255e00a8005239105060a0893d818206ea0a0c13f02821bac3698f091ec622ba278c3910fb21cd20a0c4f1027e0502445c5870b4913ae258904a871b0f4c1ec8f94828318749728898827f13c435a80cd018201c4037806d004a006427586e9027e4b8c18486b1028204dc1c6850509f215b497781b51faa14f437c8e310916222c46a83cb1c12056c6ed48d580de01b4703815b1bb1222e1ec81592531122e24583d307b23aea245c06d1b9a0f2c6e5438d828237d2103c71113b5050627880cd09fe142c2b792ef1dfe01bc03683d30796383c6ef8e1b02b613746e8413f89e201bc09f8141040e0f4c1ec838d02be057474c84dd1de50e360378ee31f2a056426e8eac840f050409f850b09fe13ac27886b5019a01bc4a48913128a051430c894d040e3b9c2b48539071a0d0437c848b111624f4243895a911723b403792eb0caa3b340f088d489170e34240c12d07010e3606081b487030afc17042079226252406680cb018201bc0af83110c2623b44a9895b090e24f42a2911f0c9a19dc4ab865b1d3e04b40da4141827e142c27880c100e201bc03681411be237ac6e9815b1b8a13740da8def025a0f2c47683111225050609f850b09fe13ac037806d0282244c4a281451baa184c6f08952828304fc27f84eb09e2050424489991252051427f80cd00de01b42b78dde828301bc0368921132205146ed83bd0c2626b209fc4eb00de01b401480191b6e186476a861d076604fc490894912fa0e344d4413f8c3a00a400c84f10c320ecc037806d00c6184c77c888b122625044a68953040e256c24584811bc2))) (q (q (ReplayFast.packedGroup 6 0x98a3fec08d010e236c4a78485070610bc3fe881309a6046445648db8a1a236a46cc2610c22023404385070a12236432588db0c9e23844728485070a10bc3fe883911bd2396385896291c317fc2fe896291bf16ac0f0917291b71c2c4e048d98e16274246bc6110de60234043808b135e193c32588df13560784131879f0f3a1e8c3da8823100210c41bf8385071225fc46c84df11ae044c4db88a9063e0b6a46cc089011a12bc25b852713491a160b98dfc84c31844130808d01161a148ef920111ce194c4e246858c2202340438857100210bc24284310e164784130868511b2258c4e089b70712141c4c448d9811a021c42b8801085e121421891e111af21644d5894b0712142c4bf48598a1a14244a7838912851a1632988d711be14344724261811a021c04586850c52216442b87a5100246fc1304685810e022c46c868504c1236604680870f462004341842e8c23184432889730e0a25da308c611137e1c144e24611810e022c30888d912e619344e788e323be07848f4885891b319544b9461192de184446c864f0caa25c449f91df10a6204c46d870b12e9236e282896b0a1625a496a889a8c2325bc043808b03c2098c3ce885123be23842c389c90e16236c36986eb0c2224fc326895891c3022c04381e104c61e7442891df0f3e20e42d385ef0be217f44e48f5911b72744326897491b325bc46b88d90c9a23848ef88531026236c8b9c70b11c9260e162830491b7142c46d850511ba4b54448496f930625bc327864d11b125be4c185ff0e161c448b9865512e225bc4ba91df10a620e4955850912d145ce47088e511be477c42988392556142446d49838bfe021c04581e104c61e7c3ce883910a216ac8ef83870e161c448b9864d13a2260c28489aea2e725a44b7850912e924268b98908a37f1a3c21751a78e2224228b9c705121d440e19b832ca1af20cc00783bea1a3255c10750998d5e17a2841c58f0c9616f283ac0db0e313fe635883089f5b0afc19b832e9efb11e414b863f0ced1c664ab87189ee707141074f7180ba04e27b7c3890b513d8e5438a4f0712297a699c5ff0bf2180c6994eff87a63ef277ccc6b18e2196c63a4c6b8cc219746354c678be217fc2fe8c6e98c7319c92a8c629d3f01b407090049c6303848df4dfd896e14ba6fbca27142e0c4c54b4df586de108c1fe4dcb86b60cd419943f381da0fcc04244ad839e12b26dbc15f00ed267602683d70b460e42498c4771ec519d60e3821c8ce719cc067867491ab092c14045d78b0e427433085d69193016c05543ed80aa0fb4042488da02e06ca444c5d104151e163a1878503c9221e0379315079e0f4c77b47a98d721ad428c475d8a8a137a2f5c3cb1c55143e0c480ac887712cc266427b8aee146c2b4413f84821e6c936412191f20ef44824063933a0484036850f079201bc0318dd507a64c0c97a4063933a048428783c9018201b40ac827b00c613842738e0f0af206ec09f851684f701b44ce81210a1e0f2446a83cb26063832031c43b00da04844ce81591aae143c1e480c100e24c0c706845f1b6e09ec2f5893d03664bc42bc8e0f034e1d74210888d00c61be4995823280c705e40368063033242646dc475da5e201b46ab802900320ec42d9833b0df117ae038806d024226740ac8deb07924c0c706827b1bce06fc6db843b005200643d4875d075e0ec426c85b30bd51ea60368121133a05641e48d572606383413d92f1035e4abc08986f525220b9427d88c9022a23e23aec121133a0564210888d01ee143c060806d00c606d40bc85490bd6113421e8db91c16036404e837121ad09ee090899d02b20f246db8e9f04f624f427d8509126109ee00c83c9005204844ce81591b6e16dc1d884211d3e1364036827b1b720364287845f087603dc065802706ba221c32a864d087a094c705822d1bee0dc43ae8dfd04b21ea2443c06d024226740ac8d570032009c80b911f040517ae0368121133a05646ab85ea84f701b4090899d02b2355c1e480c104f510ee0368121133a05646ab83c90182010c02580491b72381c6f3827b911209ec86841218a1e2674037806d0242375407b93051c1a117c6db8dcb034e139c4438dfd1bea3bfc2108ef900da04841e4899d00de375407b93051c1a143c22f83cb1c0e372c0d384e7110e37f471887610eb21d046db80711bd6355c06580c100c63dbc9488e9f1bce06fc38d83711c1610ec21f919f1b7203648b9809e9edf01b40378dd501ee0304264811f02f206d427d88a09dff01b409083c9133a01bc6ea80f7260a3834287845f0796381c6e581a709ce221c6fe8e310ec21d646db8d57018200a400c83af0762132426c85b30b6e467c6f380492206047a77cce310ec21d64090806d0a1e4c1470683cb1c0e26740378dd501ee0f240438001111a36e42109218910f01b40378dd501be221a6e5c12100da4c146e58e0c9c630484036850f260a38344ce806f1baa03dc7998dcb9c1e15e46e5926a9beb01241168de68ebb021c038806d1bd6032c03180270fe61d0438d932307fe06fc6fb86211bce094c12a8267013e035c6fe41218a1e0f2406680c107a60f5409080d50eba3bfc7d88e81088e41d23aec12101b6035428783d3079e0f243ae8f811efa420c73a475d8792033406090d90792143c1e98ef90242035473f8889133a) (ReplayFast.packedGroup 6 0x46c8fc4ccf8aa2333a095c545075204aa85bc33f22c5332e66587050e06331a665ccc90e16332a85ad0b50e0a1c1c65b50b599921c4465c50b3a00642ae81f870520c31c0c694503fa00634ac3858d2ca0071c1c388870d1aa127064e08d4d8e0e1c446a64fcf985e3de65c88705172930be383871117551bee37d8c2d8e1a1c3c3818c2e8df71bec38487151a591bee62187071859148637d85209eef00cc010813698771c3c61d449d893a03427bac0291ee912fe25f80369eeb033420f4f6b89a23d0640b883c9e770c1c793c10702ed3c5643c87b310220b5c34d84ce9e233f6c81f88409e1f03c42554eff8e0a2eb274fc1f70b853a3630592989d170abc0fb82889cdb15647364e858c163d62738c54d25ad39b61de8fce9cd73adc3438eb098db19743318c6c9cbf19743318d209cbb046c08c89fa9cb713043594e578966475c6fdd03f099933762ac8cdc9bf313040a7920c93d7046c08c89ea9a4b037c86f4c198d3e1be260bcd2518321c1460b4d258e121c4c6644c4196fe1c145bd4c2b877a1752316c58b0cc618b24e2cc2b0e261c544e24c2b98821c1c3828c2a988331043888c2e9837307c3838c1a96ab07242e049af935e2e543848b5498e70e1c8154c3da16a30f2635cc6b18e530f685b8c3a985330a438a87131a4930a66148707187937d6189928083ff0eac0ff85c09bbf377c38287031a95377e8598d4e93c3377c382870b13c1377e4ed870313a936de6db87050e262d726dbcbab0e122d6a4e9c7030e162eaa4e8c9ab0e0a1c2c5d649cf9a3e1c1468d49c59a561c2461549c19a4e1c1469249bfa60e134a4d9c5ff255526be38a870716b926ae5d587031751269e08081389337215495249898be248da4c3c0dd22a525fe0fc915e8e4b06843924977834242aa4bac0ff227d25ce06b90608baf17c42eb49718d8e4c224b7c0dd25a51dde043877692c7037c915495d80d2497a4acc4730add253e06e91c69297069c8e2493f88da46e23cac0d70f292206231888090f7037443d493b88fe3bfa495c08f1d3d239e01e8db691ab193c46a48e381de46ba46fc045261d235e1ea913a91a3150480148ad83464af20f1c03f03c521d62f9925890e703648b3486f851e43ba434c0fb218921860d291b690b303648c8485788d221d2400c46510e51e76035886e8efb00ec43446ff8a7a215a342c5390d0918a622e8df48c2315246ef45858be242722bac53d2495149e06a88608a4b0afc88142619eee3dd41e78dfa8303216447280ae816b022404680870116098405a8527030239b472e863306563a342ba8e848303149c05a82610c9626fc4848611010e0234045864f11c6078413187a3100210c41c2895d0712261c3ce88230c42108404485851e2a3c9c0c080590a9602cc2928173134d161629380b504c2192c4df8909011a193c47181e1011218cc12881d71e823c441958f3b0aeb1bf44ee4527816a098432589bf12121844043808d0116193c47181e104c61e8c4008431070a25741c48987085e1e744118621011218e42938e590aea152c2958525134d15d6043808b0a0e39c42ba88d68a4f02d431c82610c9626fc4848611010e0234045864f11c6078413187a3100210c41c2895d0712261c3ce88230c421bd404481810a9614944d3852b1e1e072c0ebc0590405060604680870c22022c47182630f462004217879d0efe208c044850711ae060446f89a70aea14920c0c089010e060446840b584c202240468087011618a405a81d71d1639b472e832b1d0a1bfc4ee41d7816a24241308629139e184421086f301120234043808b115a238c32b85850efa20a447388d103ae237c4d3841b083a149c8eb8e6b08e20dcc25a89871cde39a44cd83cb09fa2572473c089010e06023fdc41b083212dc1b984de83af022404384ad11ce033c23c8253006a075c20e81730a5e395c72f8e5b0d521fea473c41b08320de48fe48e5803e0084470c253019e10623d2c5d10e3102d648482610c521e9407189cf016a184421086f30112023493780b1015e015c47186570b0a20a442b89a70a4e475c25784df130d215e0b98530816b184437986ed016a000404680870116095432990cd04f209cc4df8f271ed6477c42b82a510021eac2188737070a168c03d895d1ef20fd46fc47a59212098431489cf0c22108447080c50836106401087a510b2237c05948e18c22108445680b1015e007c010841d0832033c12988df8dea1bcc46cc1730a5e1ac419948ad939e1e963d2861090b3030c0628253006a1062314c261139e24241308628900711ec14b80d08ff717442f689c88c5318443d284210c52195a2c2c08d010e022c3d087ff10aa098c218862b03b60dfc2c2858b0b7e183c4e44629811a022c3fe89d710061fec42886290c5619642c2858b13921b4c30585e490071ff44eb854b011a021c218842f1006261c1c1895d0c2e1414459899b25ae4bb449548038a1614244ae848313651ff638189dc8f4b02340438653137e477c42b880108620e241c2898712ba141c28589b30e1a275a130c9090f4a098438289d28f4b192c32789090ffa200c3d2870511591ff648486110c96021c046843104c2478446b842f090a23643fe88590e16262246cc61104c2478446c88d691b71c14389893a8ffb0e243fe48ad810e022c47389c503c2)) (q (ReplayFast.packedGroup 6 0x59442a91d90665063e15f86b506760b7c1708657204e063c37c44a183c226fa0ead30f066600c401a84c703a904ae7a085aa814b42cc09590b520723c440b98165014a2c1c25049af935e321a250cfcf138239c499684a1096604648fb50399e222714052812b267a40e2788cf11160e04ac19d8619265e4cc2788c9c524d60294583812b0a0a185c788816502e640e47e789c1216a4cb4250882710264cdc96a831117bd1286738932909421c14646533782321ed440982d725aa0ae45ef532d95024b663828a82a07305cc0b28b0706760afc17086eb02261b4c4e090b51ce212cc2678815101e215441193290e0a4cb2788c61706764cda738cd050e0a3402614c2bf267d26be5f48b8914de0c444d74c15857212cc81c49af97d22e245378c55057204641c188e48857015c09b40a5825642d499c8b07014a42cc4d78c150855306e08c89be88571c443838ca11a2a35342158c78982b49ac28287110e0e30bc67b8a951a2a39c460549af8e2a1c1c4d78c2925b230541fd842b1826141460d8f11023228e299cc12b216a1c4438687071aa24ce415f87110e0e2c1c095833b138a4cf499d82e10a0a044c6508cf71a2a35341fd8f10a6730cec15f8173267d3c1e062856e814b04ac05290b3067605cc783853d0d6e4d1c36a84bd0ace1acc29982cd26714d1e29e8173025615bc23b85330d521bac30b8510a68b11ec2b4534382160552991d3231fb54d06031895aa67f409c16f533d86760afc16f82e1204e16d40c7911ea6771bac36a8510a673106401081371fa14cde78386eb0d56409c98783330b7e073c1f58236a66b12d42a6902ea667152c27c53319e0e4c3c813801f006a0ebc2df532f8d561baa90dc33324360cba91bc119246d4cb66808c8d1a420fec470532b8cb6348a994cc8f09423412993c47708314b6e1c1902a814b05cc29e80a50a614b5e08c9042a497072449650618b1a16fa266c8790dcd10ae259838309060fec266842b207f1ffc40a4fd1833a038c05744a1896612827bac01f006a0eba0fec1fd0b851e36647838318c10d363c6834c9e0f1abc2c9930e9d0b11dc2b74e6d80c62262694c06311d9008e048802314610936165832c83b3009c0ec824d01a12ee62a892d6805b0244016930e96ab054c181412b867612040958fce94630cbc19880930595266e048809306610b2e16582cd006d2586048808f033924b614582528d0b1a145fa871317711a161878311146118ae53f831117e51076315823d066104ae2a3812b096e1a140b9853308ee15bc27f903f025612dc2a381730a661a1423b856f09fe107245ac961125a22d4188806288370dcc20c412b8256106c81f812b08361076382870720c1106e27f856a825704ac58389c1138a107481f926b207e13fc28584a313361c4468a8ca119ee31e41fd854d0835266e6478d0517ee2a0c1fd83111a56323c63084a3090a3eaa20ecb070e0a1c1c3818d011a5232341fd926b17ea13fc6708a810ab205140ab8f068837120c7e8412b825611dc2b6412b87f2151c4e089c5160e04ac20d841d08f20de41b984df0226266c80187070e2213fc742850b1a2a302c67b8d4725b631e24cdcb551a562fdc541903f05720c4474282d71a46266c3db4b558e0a1c0c6808d2909fe3a142858ce11cbe34847368c5e960f1adc32892be82572b64095841b160e1072095c3a70ca23dd48dc8ad902de2d5406180cf049a107c1bc837b025616ec1f784aa861b1b5c162833b065a0cbc256816f061923663098f5883032a7c1fb40a58a7a23640c0865101493cf656c835524953b4679e84e71da14c961b9841ca647207c4134df5822a37d298ad28521394b6e2a684b50b160ae496d4ccf8a9e333a186c15306194c4634c82d8831b15642a78ce28257151404a812b006e0dcc22c818d09bd4c3e199832f052a094a984c313063e2882983ca9f08b14c162ac8cdaa06b0ae408a8311206a060a0f6c59303da16f2981c37f0226137a97cc06100ba137a97ac6b5058a1b5c3594b5596aa094a945d28b0d294bc61c392ab25174a2c41e52eb8962335a96ec3891cad4b666828715184d4b4e08c84ce96ab164c5aa52bd80c20eca8dbc3890d2d2c8e10d91b6960f033c01a82528a431c1c5908b07164612cc15c86cb0b121d5c42d8855104e148431252a581c602aa94cc117142d49ce34f86a10bc9476611e91d8a4db21343f3526b858a2b641aa86d7095a0c128afd15f1079497e36b8304a4b30ae4367872aa4ab162c3318c2a9283018c4a0513f85720b521d5d28505b5029619d853b227e101c0b988d90a5e1ab43589027065e170414a83ab04a602940139234a38b1b6c18451738db645ca4f6c11913d9029605291c4a49712b44c15237a4e64b52915c6e50b4d486635a92aea4030ae418781e105a947f641c91e10b4d47a602c80b291b314f419d88d896532cdc3838b28a3c317bc37548e591ca0b5a8e3c1650a5d23968af87b891c3162c3318624830323844728181067605cc8e2c137033946fe69f87071a3946e619a82c506aa0cba8dbc6db130546be354852e91c300c401988e0a3234a1416c5167907a20fc3dd881722ce0b628b9c21b0bd10a060fb8280a2cf1a6c268515f902e134a8a9c11b0712134a5c9cbad0e0e2e4a89fc4c502ea14ba89dc3892055440e36c85e4a18b) (ReplayFast.packedGroup 6 0x2e565ca87130e122a525caca37171f1c1451c4b89886e1be25c0ca4316eb1c145234b6b98a21c146294027814a06bc0134b619dee37641e98ef296a714244e84b438b124aa235fc6bf0d8633da593c6bf0d8a302a592c5f30bfa2e7a590cb5d0642285a58dc70b18752c460b98532961f061c90d4027804e0294284924e961b30fc18d8a92943f162431249cd8472496c11a43598bea3512089c52105bd009e0138359014a140c05281af187a02940d78112926f1c1458945a98e0a2d92089c0a5058a0afc15b8c17161e16a4259850d161a273449b81130e122cd24e6c4b303c227341c38113136731e43848c108b5326cc28685a9141e24da2d4c1e116220e1c42985a9023220fc3dd8a1f240228ba588cc5b0e12303a4d9c50d13652c3e358857923fd2c362598589161a2e145b18b490da24caa586c71323322d3250fcbc3143e0e1c08c8852936716245c08b8b16822d8425886d120ce26ca53fcb530e262e2a4dfc65b1855009e01389bf06b1296659981e11751275663d870518ed27365b5843a937f140c0524937961e2c449a38b0c8d2f24dc38989d4804f029401389cd0bab06bc927452384460c22013c02706b30c349274027804e0c360d780a483b3312c5b241d5896a0762013cc3d004e029460b84b303aa1b4c2868113061a1c2460889bf186d0c3663c89bf1a8d075660b84b30a36029419d86b503aa05942868113061a1c2460e8c110ab20e1c6fd8522861b31e41c391e12515044e38987052332304a013c0a5061a009c08986bd0da614341ac8c5719a634446568d0f1a120e1c2ff83bd0b0e198434b88430ba90d661ac8a7f0e0a33646868a5918b529fe66a8d0b18b212c44df4a59896217c49784113a4d602940898d110e0a343a4e7c0c50ae1044e19d8359139e2fac66a8a750962044c6258b8a939f1c1466c84b12332143462d4359995e1c14659411385c21bac089850d0bde47641c38c58804f0cec0b9832f06ae009a186c9cf061a0d64013802c939f273c016c02d141f1c2437fc7131a2900b661387051845009e19d802d014a05cc98781ad004e034420385630dfd273e19d817324352736052833b0a86195c8b149c1a48e30924dfc3870bea4a2a4d7c4b3096a32a224fc49f092e034242dd309168a0c64507485383c246442d448218b3208542f4476d98860c6c54b462b847a49e2290c1eb03f200da052c0a52156029480144a1a172123220ec7d50e7d0766368876c831f07644e740a5831e02944e7818f014a076638387111a79063e0c784ff138a063c240841d24d60cec5ca902f0ad6076466f8b8f17e629fc3158cff1a4e05142ac8ee683b3063c5ca89c524d6120420e85891f9e4cb473884a103c2148425a81d90aeb2fdc3828bf483b30ae418881d9249114864108ce489432cac3828b2683b31b2c3688ce4831f10744e2926b267207645a1818f164a32d46458b8f17e629fc3158cff03c212cc1c482b902320b5493884d0831f02944e2818f267207645a1841d24d60cec28284a1137e15d4259852110a62f3a290c3fb16ea07842908b2a90a70ae4525831124e915d663e8b1b17ae29640f08311057227345c444a1935e32aa0ecc9c1138a063c99c841d24d616240ec84a1216a3f3c99684b3023215d43828b2717ea078436582b9229a0b622bacd2b2332141463044a189422c820ecc33b0a9227140b98575217e46ec0d5854b028203441ab833105160da20c7c41d138a49ac0ec818f16863de44e090b51ce2162425988530e0a32346708bf507f6216a429c58919ca2cac5fb8c8f0da2078415c90671edd063e0c781d9883a271493589c1216a16240ec8e7109664ce47e7932d1a9a206440b87bb10a61c145938f1117e9214e6728bf70da20ae443541d98676270420e89c502e64cc461481ab0d521ab4358802d204e0ccc987823d095a076420386ff08f617b472f862710a6204c6a6cfcf216a4cb499f92d510431c14670441d883a13fc4e2841d090249ac5ca87110e0e3f3c6a68cf718162a5468a85890da2153425a82b910412e564e28b43096e4cc220ec9c524d62e5499c841d0e221c1c7e78cc918162a5481c8d14883b271499c86d50e221c1c19d81730a7a2d0c2ba90bf237606ac8908fcf1a9a276c59a83f90b1203440f091fd06ae214c20e4b95938a49ac99c8b9498ab32cc53c8c4b85720c4491b4b958e221c1c7e78d4d19ee332460582b90b121b44258872b101e4b5454a472f896a1cba5c4cf6f17112dd61c48f6f16ea20f242dc55910b52dd640b843a96d73d042d4418f814a063a240c33b09012d0e35a80a50a7a195c95749bf8b122dac5ba8b9516860e2425986cb251a0adc4df4b898b520e1462544a18a0a2e245f48a6f18aa12846555347896646662ff92f090b7216c8cc533f997233945ca92d515054cae1c3928c9cbf397c9958d2aa67b0ae4188811905ad216e15c86d110b51fbe3f7883ca6730cec15f8c29030e0b82817d22902aa00c4166930e9043208481753378a9e154466a512d8a9e154453246278b12189a131c1e104c644b416d533182e647448ff84070add4ca61878a20a53b078494e52778f661daa8fbc01f006204da24ec495093947662688f410d2940e615c831124ed3c461888c8783c244fa250c38702320c4425043e1907a1fbc1f049bf87f60e2421d8e57102a)))) (q (q (q (ReplayFast.packedGroup 6 0x49ae23b92c4a4cb146c0bb524984b20a82865d0cb0541491e23884a6a46f0dc423283c0a43f00ec03c441b88e2106a90aca970e0a2a4a8fec01d23f948363858a94a4030c4c5094e598116022472c47978382095c3cb50fb9c7a38dc87d8e3aa3fb00cc1d8505d8116095c82e4ecb9d9a0bac7654f579eae3d2c1788f8e9eaf0bbc1768f5695eb1f743a44ad195a217fc57a51e7820e054a8f2c051026d478607481baa3bb17249678793109e18120f3c5cb03ce0f028ead1d526320f021bdc37b0a6614bc2df91d986e64c9a4dac64b1369434e2c690d28cdb11bc33651bb867e47728d7c11925d1149619a8c0f0a4a43dc1b44f6581b63d9403d51ab85720c4c91b519188ba123a8b0c061040544860fd932f05be1bd4890514d822e134a58acb190e0e2c521bdc6ad0a5e14cc1bd9326905b11dc20b455d8aba05a43b8882ca25b19348b1455b8ab602f2890d2150dd5436e19e9192a1a7183c2de50bf867a07ec8c94415882a14b2575c70515d542ae46c92ed1fba08d2842c0df08c2417283fc0610fa141e62e885c91f4d41de19d832f0d4a0cc404992bf0c9a195481d506f812203c483f502f81be442a80cc06521a53f5606f82a5091e3c9640687ae9a1305a468480789e17108c4ce4f0985de417a781c0930526034276dc46506e20efa748c3630df137f60d391609b8b18fc86d49b98c96186c8f249b58b1e1912488c5391bf9225e44b83110636244244bc895061e225a4d8d27b250126b606d807a93531874976420785d21c3410348878fb60e42103d2f305d2221c1748551040d268e19d832e932311b40df8f2492fb18fc20c4949a38e05fa490c4b109d123fe1e78fc4914f151c816488782823c22422c2ed05d63b6a174c2e913691b2e35786a70611139601f926523550ba627286cb00e201bc17481410a9614144c888a70a1601b46e9861d004a0064769815f13723a442ac8133032e1bac4d18187235d1b2e272861d25da221c49044e585d205042a5807100de01b401280191292018c36584e513221b5427f84f912fa12bc35888a702b605746e284cf026e3c2c09988152346479c37588d91076076c4d485ef213a26b2365c2e900e201bc0368dd31dae0f543658edc89cb252403182e9028201c403684e71be2057445342e98282152c038806f05d223fc49086d725da0c244d885ef0c26186430e86b1056e26b44d48949241a161c4c886cd077a13943ab884512e226e247fc2e905de018c4a488878a0a26440a288a685d3229c06680c100de01b4174861d129212ac03186cb1dfa376c1ec815f1de63f5474c46cb819a030430e84ab1292184c4d686190052006444383bd076613fc4c842e982820334065807100de01b49768921203223fc11b81db03f626e44d486cb205e0ba437588d90daa26b44d8867b1322161c2c28f0309c6419a817c06f1dd23b8c2e58f5913594066167902f2032018c2858948a03323fc012801912fa04dc08c9018a05f0c449768920a03301bc74e8e990b9623644d6460b8b1a01c430550038ca64c742e04791837e1e449854e8b867e3a2a2ebc6c70bad25be22f896e86a706841a94ff185de41ba588c53d1621235619c88d491bf035c46f42b18a7a0ac20f7c65303dd0e0619b83809f1303fc0a949bd937a018a7c3c06720ed114e1a0921e88a3114c37984509ef30bac9854f6f8ea61eb49604f698ba2498c848820c9e4b174483c88889e230f6402080789def01440424e71868607cc16f4e678b7607b41cc4e5f86861be272dc05f075d37ee07890ae9bb30a448774d4d829e0c22693c4670a3a3742687c6a90d560442011c33b0122024c063917d0045038607080ae9a1716441ce85ba8e8f035c3a34d098ee21cd22f1c5e30d6507be2c981ef0b79340e06181ba975b017c09b418d831a2eb46814201806e05bc51841f1840207c20c8c33b032121f63dd887d0dcd33fe2b684f899bf0244049833299af3da4792825d1ccd1f4604a87d099a7310c65a42b182e20ac265ac4bd255914c6890853090e70a2c14886448fa7011c43947d186e600da334c6690fa61f42658c0f702910de61bc8416995b054c18441f1868a07c2655ce850a6532a615e92ac991742141814c7d9c063e1c1e78f88935f26bc9758cb083e307c4628812305c131ee01e807898b30c2408586b298af1b7472d4c53824600da628c2c1058600da621c2c7059200da61dc47309492eb62a88cd6964304b41724a39896a156482540a981524a223b6ca3916421db45d64a399472310c18f8b5c96430c745904c2b890a3f5a614d12d14de15645334c2594f2308e2a68a6c97e71b5c1d24b0782060414359460d8c9e1be2305c60b0da617a21d2c2c906090ac6262852e81470d1c2c7864f0496191405182b102e60cc414e917c85632c1c2c7864f049619143238479082e0dcc0fb85c083ff193c1a381918a861be2051c64f1846064435b8bf30496163c32786470c8a11e405182b10d5602541a380a90a9207fc1d2840d050e0b2c7f892e10c1a16dc255845898471adc155c53d255d0646125858f0c9e191c3228479012a1adc20b802904960d1c32780a3181e0cc406882ab050a064437c4c0f86ae03425f9c64f0a86405a158c095068e4064196817306ae03440148b07082d028e1a380a305620a125ebca630e0a297a5e1c70518e9) (ReplayFast.packedGroup 6 0xfce1188e3d01d20fb4721836d0ad20fcc49f8e488ad303a41f68e430ad2014c71b92b1153617443f39063259d15a607484e10ad238cc9c583ed06da390a2b4c4e70ad2392c11884731c7a4e6c724538b82a600741f9938b1c914e961b884651db60f042c08e4f0ba24ac61148e388b0313849d285690b0238ca2b4c4e101d2139c7258fff07ea15e489385690a22151c907458181d2054c8f381572562007471a82e705220a7414b829b07e638f47208e3b1c72392406f81c50b014e96270847b1c96139c71983f502a647d600e90129e170db44b1845f005e4e7c0f385a31c7a037c34693950b9638e414d93a508f2391c77791f51e154e96074806d01a14e8e06e807aa72b4e541e041e79ffe390c1b6896308be08ac71b937b009a38fc0f393a1844a38e29cfcfff1c860db4727884b0cfe38f41159396a73b037c3468490a7373ffc721836d109624fc726496387a60f2c9c48db4927f4e2c4b146679efa393a152c2570549154e1e9846d10c643841e2893f1c8e154c3338e4aa733088423884751c8a391c72782251c7a4e641148e4ca7330dc434083e7272f171c721937b079a48b49cad26d0c09408e034875520461fe400a8402a5fb022c97e5393879202129c8c01511114e3e4258e4d24d64c661178db4a4d7037c1e987a4883710cc20d51718866390a805c1a90342392c2958e348ccf117c333885d0fe2424c40283c1205e0dac00a836d084245c472146678d0e037c22f86670c42402c1e09093101240bc24884210ae64c9c49880331c6a06840cf8e411c660bf40a8500b9abe0dac1b693272016390c29d843d0a5638d40d0819f1c8238cc14c8e9105fa0d6a8b8c477012a1a1c22f926b264e14ac3108e350342067c7208e33263238e42e8866722e2082a98cc06f1096393414c80d101d2258e98c8db4927f0db47218007001e117c06f8fff203236d2425c93f12c61a1c06f85c707a2117c425880910ba1244383866a90971a1c2e383d110961c3c304493f8b8e0f4434380df08be1eac3d387af21261fc4406922d078a24fc335902f09220dac1b885510c42108472393271c954e3671e868708be037c1e993191c9a4e3487887ad054a09549c782a6a1e31f9c39d90f124594e3e3d28e391c7e071c2e3884d0c0a18242d083212382390c1c09160a71b38f498c8e4d0b8e0f4c343845f01be38dc01f807b0e761cf4426880d0c121c34248531981be0f4c3d28e390d0e117c1118e37007e01ec39d873d0f5a203498c82a6a71708a41178e391c6e26441e593899ffe390a9c3c151020e055c71a938583464e0e2798e4aa69f46f471a4b03838a22247224a9b8ba20db423683c68bbb15e427c45d98bba176254cc2df2092017409949ff8cea08ea4fecab914c5279e4f389fd1536046454c49fd822a045c58149e793fe279c08d89fca53301841da50b980b61adc35c90b8a323017c09c50b986e64d3a777c4232321397685c848e95b7004c1df4845908a3bba559c9f515b604645594ab99cba4a6455c45318ada14c40684e1d87a60f2c70e5381803e00d41d9527d8b1649f24efc12d13bd40de81b82d8a6ff086c11c49df868a151c4b0402f805e1c2c017870313bd3a2e3298e8a8a63032404a80910a614dd619a8cde886310bc1eb84309fd719547f542f58d561abc2f2402fa6fe00bc9ba40c78da2051417a402f8bde031c011c02f0036008a7dec5ef07aa3ef29bac5ef018e02fc0d940c7818e024c04892ed0dd64dd43558dcaa2e717bc2c69172a6ff276438289e4a6fb1abc2df50998d5642629bdce370b46390a9bcc56f26ef14dc29953758126024419a8330a423024c048833724214dce32885baa6e3101c2b1852c91ab092c19c88d5050e0394056536f9ab62e5c6d74a558d6a1ae435d8ba914aa331a6bac0e924b528761e98d74940f281c50e811b13d14db635a86b90a294dae3818baaa6d31c0c54a53678be62a325cbc3d31b4d2c965928b970bee2e629b2c1af0a254d8e0bc8f0ca6c314ac2b4535f81ba036c6c6535d837e083a9adc47708f6190a9acc69905a932de3828cb6a48f01f4883d1071db5039e21c80e7248d285e5098705142d4d5e2c39067a0ce1692576c70b14252bae5758aeca6ab1ad48595353a20e01f29a8c7df0fad3fce22f8ff31db54d3e21f83b4a4b3161c92c4f0d81b23b6c2128f0ca69b06946584f1181ba3c42662c425130d2b7e2fb8a86956f2b7c08c8ab6997f32fc66385f119893e4e0a88031043932ee2fb85fd197530a665e85f319852bde57b85f115f9295608c8a929417282c4f7811b14a930966148c2515050d36178834d04193ba67a98ee905e23e4a9a5c6b9068e46a28b2c01f22c94d260fb86530b79376623d8dd8a68f12f41bc49bf8bf226fa99fc6b721ce1134329926ea6730ed428383b0a663036c34682a6a65f432c843532b8d7214e437c531d8a6e150c0bb42858de61bdc14240e1809e038298cc715092143ce12e80d7214a1eac87953098ca2170a979c54709bd4bc6175820ca5d7024c14b8dfaa5d33e3c2e58f46a5c3172c8ea5091a122423a3d2c46d0f4913c6020836f084e13c4956c0d500f51e161c285a4808b011412e878511bd4aa60188130a51b00bc1d8409b8076026a906c70324194a26381870b15fd052607d8148a4f71c144fb527988ee14ac96252758a36)) (q (ReplayFast.packedGroup 6 0xc4727910101a64ec40688e4908e611c47228e4b1c8e1744380851d0abe217c3fb866d1002188429a8e3a8abf4ec472484731c9611c4723851d01721dd441781690abe05e42b99014a203393c0838e350342053c71c806901124bac84a90932202138472285d11df73bec1e352d18ba23912880d2eb1c8a055c0a78e390ba2041c71a808903424c3229ad2d104a5053e9c2821b1c8a4e1417e8e41029e041c71a810b004a00ac9e680d327620344724847108ea11cc72385351c9e392c28e870119b234342e383bd220239329e6ce4500d6041c71a938505fa39040d08e3f05ce02249e68e4908be1d4c3e7913906be38f410f822512c638dc6da803f20314f360838e35270a0b9c17e8e411c8a4f347278dfb804a00ac6fd53cd80d606840448025005611b43a980bd0f9e20bc39093cd279f490c06853cd9c9211b40d0847108e6391c725851d0e020d4438a855e8e4311b40f38db5271a0f4c11387210b8e39329c2ce451abe042c0848031043a178472785c5020e38d49e680111b6a4e1423680f52762036c7248e3d08e211cc1138e471c9639341b883d507821f843b888aca70b00449c28db4a79b357c0858109006208742f08e4f004a00ac06893cd1b6a079c0768e48a79b00ac01280d101a6042c0848031043a041c71a93859abe1784727846d0b8a02240ab86d90d66176c72683d5270a1c829e5cdfd029a392c27092688bc705348088eda8bc317842f153a789ce17449d353c99c6e088c72653c5844e393401793c5278f03bc87a53c58cd639129e1c5c510c639129e0c2271c994efe2e893b6a15f0a4485753bd8f2641c43f487330782001c03e53bb846208942f353b99c9a19ac71b497792ee4ede1138e3892ef08c46da85c508be4ec403585d11c9e11ec148867722d6188472093b721ee034471d8091038a25dc71a53b780de38cc0d287cb8f9638fa9dad0631ee54ece406848ca76303749cb53af879645da9d6c22d1c6d4e7e21984a6a733036c9cbc0111b694e2606d9086a6f7088c71b52eb88da39128eec3ef21b143fe3d682a6a1a30bb471f50a78d020a9a785c5c707aa4d4c1e24bc581ba40623f8c3d50b9643423e6c0ef230919ae22f803f07ba4e8c39e880d0e661fc43ef80dd0f9a393c33f85c70922253c8708e4708ee392c2a8866a8f9b117c01f83dd27461cf440680dd08f6392c34490fe8b030a6c11482270446177c6da8e371c8a154c14d867a87e711741b783fe8547089c71e41e7844a08a471e884b1c99004607482a31c9a00448538e411c8a088471f8e371e1639240f38fff1c864dec1e693990b060fc480384a5003a4c240a88bc505da38ca0f3cfff0022085c72282a31c9a088471b8f0b1c92089471e802f00da390c1b687cc802339142c08e4b1ffe390c1f98e390546393401780e900da172c1e6836d08d60f043f3909320c620248478e3b052e004471991851bf611e47248e4703ce38f406f87298d1a3bba008ce39054639342e58fff1c860f341b685811c9611ac1e087e720c61f948078011041f0bbc71f4011841e00446fe43f39ffe393c3948e430546393471c91dd07e60f3472251dd8546393402990071c924e7c72247299c860a8c7268e390b921a0471e822b1c6e4b3c3c987e90b02392c2378e45079a0db439443f39c6e4dec8ee42a39c8a0fcc7208229054638e21f9c3f31c9e429c71c822f046238dc71e83f5275a11d49148e48a14f429c14c80e900da08841148e371c9a00bc0688e4525d611d47248f0b9e164e22975d39f200e3922936d26d0c11429e14c806d0036014c02a8e371c8608941148e3d1c9a39141b68f0b1c921f366fd8e4f0d024e5a151c22f1c6e38fc7bc90a50f561e3c3e682311c7a0d7c17583f31c9e0a8c71d8297012603a403692eb1c9248a406842a3845e38dc12b82a3054202dc85353ad81d201b472283f31c9e0a74068801b01094eae2e58e449db3069403382f11db2425485190a50022083a76cc00b001a3b6280ec68701be0a6414a8e391c764e3c71b908f203a0a929d4c28d051e38e472081c505e24e9e1078765257534963438d24a74b38cc17e8e40a74341ac03d534f82a238ca120c257048115a627084e70ad137e60d381a3269d315e14c8d5f006204346fc86b318ae1b6410e4df980620a642f0821d22d637e29cdc06d01d603429c5c3d30aee3922919c08b2129466e23a85770add452e87192328e530f042e593a08b0301b40748fff0af2390c8cd8e451c920db422f83cb0b020fd4726802f273e11ec0688297053638ec8a58e388b033ffc72185791c8a03a48cd8e490796117c1b6806b00da404c92d801b003a38dc8618f0b1c6639341f982310452393c71e8e3f1c7240142c080df05de390418183bf122a06943945229837e037c23d84791c96391c046845f00d6258c91487e72126418c84a8209034e068c173934fa69e38ca914c371274a0f042e58e4c8aa7258c0358e3d01be00fc03d87330fbe41c42a98e39037e49ac1048e4f05ce11ec23c8e4b1c8e498476d81a70346138471992291c69154e4b18e3d01be00fc03d873d101a1ccc3ef845b0aa617149c68e4f08f611e47258e47011a3b6c27084e71c663e4c8f382fd1c6a39040d090188aa7116c06f90e11c8e11e472786870aa61242958c0e9248636d44b1893f807e4e8a2b4c1551c65) (ReplayFast.packedGroup 6 0x5b60b6939685eb174498d416da73205b213dc4790c7e05d420f416d829e38cc0d387ca817b39140a78e3300ce02240cf80bd1c7209ec71e85e5273217140b68e4b09ce11ac3aa87e91df505b6015827b1c7a14d401293990f1e0344722816d0597117c921416d805609ec71e8535004a4e643c780d1029e38cc0cf808902ca019c07a8033003a1d343b882cb02da044428d82f484f709ec72780bd1c72053c719819f00560a443fb878f27361f2c6da478f84f6393c0a78e33033e0224722806708b611e423d84750eaa391c7258e490fd20dc42738963077d17960a78e330bca02f4107c20f1c71179671e85351c8a0094015882f1c7a1794720939904f6393c0a78e33033e022472280f52146139c3c5d16b1c95179629a939910be3914012802b105d14d69cc827b1c9e02f471c814f1c66067c72280f5053a0a5c7208e3b05e214d442f816d08d6117c28d8e4b1c9215dc856427b817a38e40a78e33033e39142e8846d0f2e09ec71e93990bca0bc43c78e4084f71e5c0678e45017a38e42e8814f1c66067c07a828b051e38ec72081c527520bc49d384e110e21794725878b27621dc4724827b02d91e5e72280bd1c7217440a78e330f2e222610782a28f2f053c71980bd1c72083c2f2ce4508da053c719819f011202f471c85d111090a8e722814f1c6603d4012802b01a64ec40688e4908e611c4725894b1c8d02f6722814f1c6603d4012802b00620a8c05e80d327624e647248e3d051a43d48579113043a11c47278e4b05ce089c7238e4d0b8e252a05ec16505461e5c0a78e33017a0a6472090d110bd02f62f28e4f0112053c719819f00ce05941518797017a403c72280f50062087417382c90e42428c6fe81111c92138472584c521d91796044814f1c66067c033816505461e5c05e900f1c8a03d4018829b043a0b9c2f247979c8a053c012802b0062116c236846b1c9e392c14d821d01a20b2408884c505eb13044e742a382ca0a8c14c8889029e38cc0cf80891c8a019c3cb8e4f05ea004423682231b6a20cc71f8e370e66057484347978f2e392415182991bf51e5e10d87971c7a059415182991112053c719819f01123914033845f0e421d4c72787ad0bbe393434682a706ba45023cbc7971c92087c1128e37278a36d23cbc165029e009401580f3215e1e5a444c14f27321fdc71e8797844e0bd2151c7971c9a22249cc82a2911339043cb8e4d0bbe393c2b88e4508da217e722814f1c6602240cf80f52146139c72580670ea61f3c3a6877122fe44e40bc91228f2f39040b28e45029e009401585ef05ea0a6c3cb882f88b6117c9e74797829e05942f782f505361fdc719819f0112391403380f5017a403c2b885e59bfa392c23d93ca85eb343c17a85e50d5a04423c7c28f052a38f471d939925f91dce0a78e33004a00ac8bd80f31c8243d41788e388ecb0cac71d463d8c7a01ea33cc9ad0c7b0014104463b8eca3dca2b8c14f21a238ca29ad1870ee513de1788208829f39140a785351c9e0a6c71c84f7052e38ec14e8e4120be0bac71f44f7829e14d4727829b1c7201a40838e35052e38ec0e282911c7a4e6427b80cf011203d4019878b214a426c3b89095048a05b423286210c7514d631e878b029e15c471e828d1c720a2c29a463d820e38d40a785711c7a0a2c71d828d1c72071427b80cf01ea00cc84d8771048a05b431086230c77146c20f8e468ae339142b88e39002236d403281071c6a053c14c8e41052638ec9cc84f70186022407a846d0ea61c943d6817922564e643cb90a7279115c69cc85711c9611bc27b8069020e38d4044909521261d4c8318e450ba22224442801505ce0f1c27081568ae34bac9cc84f7020e38d40448e450ba218f229acb031c7513de0a780cf0186041c71a810b004a00ac05b81a30342392c7209005002221bc14c8e4f1b6a38f471c8e450f4a49ac1e483cf271639247218c3b09e610cc8e88570829f391427b8e4f0056009429a80d1029e38e406980112486157e4b187a51b6913de29a867b1abe041c084810b09ee390433c855f1c8e17143c78e448abf18ec31f855f0d6519e629a86788f1f00ac012853501a2034c0a78e3908ca004492189630e3236d231ec88505ce45622afc3011b9514d629a84f71c824ec472480111b6a036c71e8365211514d622d814f1c72041c71a85350346392c23d84730022393c7228e491b6a17444b187188a6b116c0a78e3900d2041c71a8089003a02f43a990950eea418c84985351c9e18f42388e451c9217449c8845b018a0f04431855e8c7b041c71a808908b6053c71c8069017a1dd429a8e4f212a424c06280f5003a391c4568e4b08e6391472485d106e243841e0855fa72636d229ac0f50a6913de0838e3501ea157c3c7877509ee14d623d84791c9622b472344f78f1e1dd42af87f7020e38d40d08349029e38e4044810b021200c46af882f0b8a391431e8e3b0a6a13dc310863f1c96391c235851d204518f60d080f50066071497e908f02da11943c5851b1c8e426c20f8621048913de29a863d0c7e1acc36c937909ee15c2417c67b0abd1e3e084855f020e38d40d08089029e38e403487f7017a116c3c78349006239142328e470cf617148478e3b0c7e14d23fbc0250056034c9d880d108ea39222afc1071c6a06841a4814f1c72042407a80250056))) (q (q (ReplayFast.packedGroup 6 0xfc13d8e390b8a17441e989771c9e4e8c725918d0e660a1c3ef90f71efa01bc7238e3309ce3b6a3c3c27b1c72079c151466b837e00fc9d181e50f0e1cea151c55f25a2393a13dd3c103cf00446da802f03ce09ec71c8071278e087c71b8e450b8e393c08682a284f74eac0f3c1e7002236d413d806f1c6638fc0ae88ae84f7079c038806f0bde42648e2827a852b4d7401f93a084f7079c03880111b6a38e40378e331c7e0574177889483cf1fc42f7827b0bce09ec01780111b6a02f487a8e450436087c71b866b02a2079a13dc02f04f638e49e3828d043e38dc14a866b1c890a560088db503ce38fc7c982fd052a3902335c0111b6a00fc8e58e4708e20a8e3358e4884f71fc4727802f002236d413d80d105463914236888884f700446da80cf08b609ec722888987aa1c6213dc0111b6a02f40f3827b0fce418c8b481508fe300bc0088db5021a0a4472480d12762116c23c847b1c8a391c72590e1011a1f9c8499063239600fc71b821f1c7200446da895d0fe23904173887186ca0d6a42fc70d0c1120c60a98e32905f117c1e885cb273a202484990a522d9200623c829127351fde05e81528c7b117c1e591488aa7391471c863d1c6e154c727926b272d18f603593b108b602f49c78e4f08f211ec7238e4b011a0dc44b187f723aa1d4c41990950b96418c39990931c9a0efc2b482e70c7a4c623fbc0bd034e38cc00884691b6a3b6c3f387e920c61cf43c7863c8aa70a7c06792290aa636d209fce4f08f6392c0de806b2762116c0e381cf1c6e38ec12b813f0f9737e43cbc1a703524e923c7c2e702a11dce2c785c08e4300fc9cc87a500f638e43998071215248bc3d28e3b1e0638e2336cf7d011a391a31dce3b065638d22f0c0f108ea47722afce4d07de11fc921847521b111a605e917483cf11a49d88e4921164e6471e8e4501720d947208e3f0abe079c71c455f87aa172c9de92f088d338cc20fc15d1c7d0a8e6da93991c7a4ec472480d3019e0a44146828b1c9e38e471d85c9211e1e4c3f48e4502da0dc41b68e471c8610cc2c183e309490a566da81e71c7200bc9cc8e3d27623924069806f215e393c2e492f10f261fa413d82ad211509ee06993b11c9200bc9cc8e3d215e393c0688e4508e205b41b88e4683cf00bc9cc8e3d276239240698071051a089487a90af222636d42388e4f1c96391472387010b8e0dc40b687e7106219b431086231c76073c12982af211505c61af90a6829f0dc423487df078201ac04693bf1c7a4e640a7883282db0f54916414f817a06940d48e33021f430c725410d81e642ba05ece45017a38d4086846b08ca117c7258e471c9215dc498410d804a00ac0b68e4b021e05c4727847b01a2490c722810d1c72258c015802502e2393c0b68e4b1bb238f40088db520ea17140a78e3300ce18ec08782a304f61d2c0d2916b1c8105c6087816d1c96009405e8e3502e238f488c8e491c8a043471c82a30022157a0b8ce45021a38e40b68e4b021e00940158011222236d49358e48821f18ec0868e391c8a053c719810f03ce05c472785d11db2390414782951c7a38ec80e908f1c921e4c3f492631536391c7f68e4283cf033c31d810d1c7205b47258e45029e38cc07a80b727624e647248e3d0ee60a44145814d1c9e38ec3b385d1276905c631d810d1c72053c71980f5053a0a5c7208e3b034a0bc4884410f8c76043471c816d1c9602f471a814f1c6603d42958e47011a043c0b88e4f053a39040d290e882e3043c05e8e3502da392c2958e470a3618ec0868e391c8a053c71985d11db243e47208623052a38ea087c0cf0c7605b4725814f1c6603d405b93b12732392471e877305220a2c0a68e4f1c761d843f980bd1c6a391428d852b1002391a086c0111b6a0434146829b1c9e030c0b68e4b017a38d47229127271a05c47f78e48821b05b472580bd1c6a043c086814f1c6603d4012802b0062357c151863b03ce393c2f0827b08f6087406882e7214606947208c5702ea273a0f3c41f03ce36d4722802500564e3410f8227277243ba0f3c1e71c8918ee270816d1c9602f471a857902ea15aa2f2c47b24d115c623b93608a6b15cc246441f82da392c012802b22223922151c0250056034c9d880d108e639220b6c0bd1c6a043c0868e45029e38cc0188d5f09ce05b471c841f05320a8c173821d0bc2393c29a93991c7a087c11382251c7e38dc7268db5007e05747854535817a38d420f82a305ce00c40b68e39053208746af810f021a17841958e3b0116393c2e2814f1c66069c7228067004a1d5439087e91c921e748378e46854705b471c841f0532053c71981a71c8a139c05e8e3501ea0a8c851808b0ec90a8e72293990fee0a8c71e85351c9d107e0b68e391c8a00940158e410ae2107c06993b12732392471e90af051a393c15185358b8e4f0220fce411c8a03d40a78e330ae237f43b487e920fa05b471c81a709ce02f471a810d00ce00c48519233001e38ec1e382930b8a09ec10e8e4f24161c044d0416d82da38f4722841f1c9e174429a8e45029e38cc07a828b051e38ec72082f10c7637f229ac14f1c662224722841f1c9e17440a78e33034e139c98d441f82da38f40a78e33034e391427380bd1c6a03d414887f704f6428c1788e4106ca03bc0b781b284f702f471a80330116023471d827b1c8d) (ReplayFast.packedGroup 6 0x33605e80cd017604fa066c0bd019a0b9c9a780cd01fa083a066c14f021e39240088db5019a4e6407e8e3902da22242af8e4f0e320f3c7218e4d02e2050c7b48e4708e20a520a1c0bd09c2050c418417181fa38e40878e4902da00446da80cd041a41c439987930fd2053c9cc8719079202f403b8007078e13840a98e33034e44dc725414f817a04fe09f9175029d05b62e8816c829f04fc037817108ca11ac723814f1c9505c60878e49019a03f471c939926360bd40b6c5cb0abe393a0a7c10f1c9211cc0088db52102053c1e483cf271645c4252414f821e392406680fd1c7200446da93990f4a393c2af82970b9638ec847879320e21fa439983c3000e26b209fc0cd01fa38e40088db51c663fc471f410f819a03f471c80111b6a4e64935855307a6117c72787190b8a043c71d8093052e03440378e33027e19b4002c0651066425480c874b0e664294002807f028a082209fc1a502da3902087c0fd1c7200446da80cd08be4e641e987190b8a49ac7278553017a04fc720829d029e05b47199185012238d40d1810e82db069c3c5414f81fa38e40e2808b08be00446da83d3019a4e6403280bd106642543a58733214a138403f8209028a20c209fc0fd1c720714045845f002236d41e980cd2732019405e813f212a1d2c85284e104120bc4418413f88be00446da83d3019a03f471c80bd034a38cc09f82090f2641c439989ad000e054c27091a4827f069471982e7270d03f6066829f002236d407e829b1c9e04fc724938d1c8904fe07e80cd027e0f241498e3b01160a64720829b1c9e4e640088db502da1a0472683e51c8a390c236836d008201ec80c8733035206843ef814f1c9638d41df8e470af613842b8416d8536393c1498e3b053239040b680cf273205c40f187a7054e0d7484541e381164e640088db500ca42a43ea8833035206847258e350af615b412289310a36005442b8e4682e30a6c9758e4e82db00446da9399079218843118e470836390c020807b0e661cec3ef87ad02da4b0471f416d8792197c32d91491c8904fe06680fd027e39340088db50532390414d8e4f273238fc722817107aa1eb4878413f9c8a03f41498e3b01160a64720829b1c9e03349cc80111b6a0194236813f02da391c20d837308663fb431089b50762402c03087531c6e1e6c917416d81fa0a6472082931c760a6c72780cd27320a7c31182231c7e0d7c87d413f81fa0a6472082931c7603340088db51c8601041e79399002236d4111807b1c7e38dc39d835f04ae4b9207ec07101fa39248408e471c8a03f47248071019a00446da813f1c9611cc78180d11c7600bc726855f1c9e188c0f183c902d9078e017855f1c9e393423980cd002236d4255938b02db1c849bd413f81fa392406680111b6a02f409f83c907aa157c727816d06e211940469399002236d403280bd212a1d4c84987cf03c61e741e38e330ad20bf41738e3f1c820d7c86441e3a73202340088db500ca1d543fc91d30f4e160c845835d054e196c251842107fd04fe232808d01fa392403880cd273200446da813f1c9a1f2c80c803f26f505b63cb81a7269d04fe1b880cd273200446da802f01a211d472785c70d0243c40b687ad109a1fa485386090e7a38fc190807e81fb01c40669399002236d403280fd1c9a00bc34683dd01a2116c0f18e451096393c09f847b08f208747258e4705ce1e5c04681e71c660bf471f8f6f1c81079e27385e31db6000c3f4873d04d1078e7268e450b8a116c0088db507ba03344258e4f08f2391c87087e721261eb4404939d0ae606ec1ae933081fb3914066829f002236d49c685811c9d033671e81e71c9a4edc0f38e4d01fa033472280111b6a09ec72382951c860f3c72281e71c9a033407e827b1c8e0a54721836d0abe078c727429587ca4e7a13dce4503ce03f42af8e4f1c9a03341b8912903c726449d640fd819a391407e80111b6a39249d883d303c6391c14a8e3b012643dc87a8e3904f601bc71980111b6a21ec0d286f6852b078c7238e451c92079c72693b701fa00446da909121c1078e0f18e4884f703f40088db5051643dc15a806f04ce38cc71f8e3705de0a520f1c0cd012a43d471c8e4501fa117c0088db507a64ec438c40cd9c8a03f40f380cf019a032472680111b6a08b41138e371c7200fc0f18e4f259e1e4c83887e90e6609a4724911308e2392c723879d24c611a4719426987a64e8a0f1c0111b6a00fc05e855f08f6392472593b1129e0f4c2b482e7052903f60f38e4d002236d405e827b1c7208b471f8e37007e189c72285d10ba617341518e4f0abe4634724825527620f4c22f89770cd64e8c72587330e6a1f7c83887d50f06078c168826908f2391c04683711db6139427184e70ad21d5c34e82e710aa03f482f840284d3174472782910b8a357c33b86210c9e453c37c82691c75189e3138e450547079c13d8e39054639240088db51c9a08b471b803f1c7e0f4c9d1873320e23de437bc3651c81189e37b86f3002236d40f38e4d045a38dc01f8e3f04f638e43c380cf08b60a8c72493b1056a0954143823d1c8a17442e985cd07a625dc72793a30cd6392c23c87330e6a391c3ef87d50f0602341b88edb03c6139427184e705a21d5c34e885501fa100e313851d08051e1e72287871c921bdc37980111b6a079c726822d1c6e)) (q (ReplayFast.packedGroup 6 0x1fb47eb4797a07a13b23c8c38922761e3e90388148503194c19f82af05011e2e3a58fdd06591e1e08d84d2863b046c0bf4317863a2d6c5d4831716910c763c38bbf063a30223c3c30f062630fa3bcc7791a8a198c6a547798cba19846a047739a92354432d8d4e8ecb322c0a845e589ba17923b1c0ef03751d5e0a2841a8b0b017c26e9029026d0eae1d585848eab1864976475384661d2e14c821c8e8b193495f47218c961dca38cc45f091d1bde023838f15ea027234ec1e1106e1ecc98885a68cf3078441b87b30cef4d642d346759e423cbc1788ecc8cdb1b84859466b8a0a42ca333c3ef0945197e08a81191599191e1cf93088c7738642128e168c4f395477a45e580be3ddc1d945e3812e096466b45db803e00c409945d3818606ca2e6c61325d916065598581022e046c508458194ba04545bc456981c602c22afc0e92469154e233923e8aa309a422f8f66897f017402c819c820b041425f44f58c9e42da271c10102ed11a6071841f80ae02b220dc1150622058493b9280881f43f468242878c8e0a1c201c479258d0f9632782b486b30634696400f801e34cc1ac86010bf634c21accd331a7616846998358878747cc2df43078c9e092c19c828683fb0d548dc8107060d07b673381ed23e60e640fe43a9a09e186c9be437b8b7e170c35786f505c50d7e1c485a486a30ea43ae4343867a436c02e904885fb0d0c0f9919285f700cc010813085ef0bdc08b811915690bde56e811516f50bd61688ad7022a2dca168c11702322aba165c09508ee034203ac0751cee398c12b8e72854b2bf408a8ba885471bd41b4429d89363fea14ac2951d363b940af8ddc852b0a546e7815d1d610a560ad81591c190a4e2a68cf684f733442a88cfc84a3340499b8d148483094497690b3035e0c0c0bb824105920cd456c830706d20a4c34f857f233e0abc99042518606089c1064245a02a15ba120c1cf15b1083e35b92f6841b0cd41b442098b2a163c30f41e7a5da497c113836883c714ec35d8e5e82e3420c1bd416d8c9609441cc9188829f47fc7428b10828f103c8c5414386761ae48d440a98caa02a209fc65303ee434a087c461035220ca066c0f705e21e4205ec46101b2109428e81690ef21dd43fc874507fa001c04e407580ea3db412d8f2c80eb097412c8f2880230cf4824400f98c621d46338c76801b016c3e8400b8ce619ec23c8646800b102432691c28003000472282cb019900060878e33002236d420f800b001e1cec3d687330fbe42a40878e33034e392c0cf8e35000201d471c80051c7a0334921813f05ee0bfc722800d1c6e1d9406680d3245e0a9431086872462393a006c0cd2486030405f80111b6a02f46af800d1c860f641b683bf09c24e342f28e4e827f0334921800b001e1cec42687332152043c719819f1c6a000403a8e39000a38f406180111b6a0cac71d813f1c6e19d41118e3f0b8a393434683dd0dca182209fc1c10481002e00080751c72002c0028e3d021e38cc06680d3002236d403290590072000c020803f1f0e390c71b82e7028501d60088db5021e38cc20f8001001e1ccc838875f021e38cc71f8f0920e618ea007c0cd2486034c0088db500fe258c722400b8116022431d4001819a05b406680d3002236d4032810f1c6639040d2800b212a42944198733000238e417890eb0cf2053c03a82691c890006000810f1c6639040d280111b6a019406680d3001620cc399813f1c86003c01c803f1c6e050e0e380cd018603040088db5017a08742e287d11c8e088c722887f1c99003e0878e331c8206940088db500ca0334069800b083e4162005ce41021e38cc06680c1002236d405e808b011a002c71d8e47001e38dc0e4907f1c8604fc399875f1c7e0574430413f819a00446da80fd2485003e0878e331c8203340078e3905e24c2c8388733027d003e0668001248600446da808b1c76043c7198fdd083e00446da800f019a034c84387330fbe4f0a000ce41000238e40a181471c8602f40458e3b039e023472380cd018241fc71b80891c6a002c173810f1c6605c4399875f256613847228dfd1c9607162bc857082e304fc066416d81de38f20a3c1430016043c71981a5019a490c173810f1c6600446da816d0ebe107c0a3416d802236d439980fc829f490c0664143821e38cc0d280111b6a0b9c0028e3d0ec638fa09fd2b11c8900360e3914a800b03bc066400185ce043c7198e41034a033406980111b6a490c0778e3d1c8a0f4c0028001001a46544d6410f819a03bc722810f02861ccc83887df027e38e43fb84e1017a13cc725846b077e00543c78208821f050c399813f1c721fdc27080111b6a0f4c724816d09e6043c7254143817a054471e813f1c721fdc27082e7270600446da80cd08d6490c4b182690cf2001c8d28792827f1fdc27080cd01a600446da8065017a0544722813f0e66430c725846b0f2e490c4b1874b000209a209fce45002236d471e80bd02a21fdc27080cd01a601943ef813f1c9a0f548618e4b08d61e5c86b413f817a054417d87f70dba13846af813f0b8a176c08786b309ea392a09fc7c7002236d405e81511c7e0bf4720835f05ce03340698065044638dc8618e4b08d61e5c82e926106a238ec72387010ccd043e23587df019a00446da83c507a6490a066c0cd1c8903f602083d92745) (ReplayFast.packedGroup 6 0x34600c80d08933006424c4037803200da458c0191fbd22be75d8ebf09ce3a5a455c11b022e2822450c3891475009e3d28745004d22568db84cc9127195485b47f783c2046c8218815103220ec3dd82d905b61a649154675863e0c4c50c463b863213322d2c3410a9244b2059c0b32546016439042b590e6039415a459d83c2262220ac0190986105401b448b80321672089c01902250d8e29d912e85d7061c0d942e9803204a462940c18c7636ea038c3cf1ebd01be2c589be80db19d46688ecb1d9d018e1b6838e805319342a0911e804b403c4b7401980322e9c4f0401980320ba4388870713b5006698080c1005201c4037806d004a006403189e1112a0bac97183030a1204dc45788ab0232160c2bf8363052a458c948848a85d70bac497406380c6278406085030b4a1fdc46c89770a1226f23fbc70511b225dc4e589c30bf20484284898a8b4b2664382899e840f12c48cc4121870e161c3fb406385ce0304031820702420c4444a412180c62364281806f00da009400c889311f204840a28ddb0a12057c09b8e98840f22d448540c192ca1c144ad406393c2018c06085030a0a4bba060cba71cda22844a08063128a00a4012801901824b8c48981450a22081c0d78132840f018c014806f1d2606bc08b88c0818325040318945005203040378025003204dc6948207023206bc89385a4915f241c382890c91572614382898a9143142c031850925dd227629c920e9133117c1df44178a36105a44bc653269522564588705116d182e2f8860a8d2f02dc03c460b8b0e481a2d2ce931d5a139c759402992661c3c014869685db04b41a292f302831ac41704029926600a497186d700de01c443092ed06120adc0a0861d0e26256a0a0c5ef00c6050428185090c32184c17688af06362412176c0630b4a0c6c45588a105da22722d2c8f9120223d4176c4b10d9a161c1c3906685d71c1449440cb8b0e0ef42d2883512e100a617580cb0c32184c176860b1226249c44a893d0a06142448d83bd12262494037806d005200641d98917070e38540ae8ef28c170bb4499831511621c4c49942ed92660bac389934085d71874065c0c1019614340dd40cb81960d6c499807100de182c031889705d632a417683d51eae3bb2176c07100de01b46f682ef1bad0bae031807100de01b46fe82ed05d6374c1ea8ed6912f24cc065835b0c16018c44c892512ee225c474460b913201c44898965129a0d2c3058ca912a64ba4187897711d922660388939122625941a58ca90dd61b4c4a992e9062a226249cc0630dd61b4c36a8939124e0c54457493980c601bc03685f5127237f448d83bd1e0238940ae8894927332a47dd83bd12350506037820726660502499c9330e0a24e270bc58706bd37f61a4807100de3ba417682eb1db932a6038806f1dd232a47ad4ba78a0a1434103493b8b0e17c42d248ff927638b447f8fca927724ec5d38e249bf719441d38545263d37e62128526910738c454f85411105374604880d09b9f373c73f80df1ce9373e06b80d91f01316612b8e608f0f1e1c08d8c588a5310a402383cb06da18f49a8839086f314a423b83789b8b279438289d9a51e27624f2d28f13c936d67ef84de8f9334fc3828d3a86a706841a987c90ee205aa262c7030e163282261c4c5098600da313ce550c4e394c2148f049abf118c34384909a9f3dc48c885c09a9719fc5439367152535067ee86448aef15dc2514d33834e42120adcd331c0a056c6e44d3382b205747544d2d9d2a3b7c0af8dd69a4b0ce4125910492fb11e44be472981be0f5c3944d1f95ea47348d848038126200a63fc089218d31166228c7f070e3242687d3051a3d341635c915699fb0cd41964cd185de3c8a654c2ef1de127de17b89f70236284a57ecb010e0a2bf2599c4631a492cc66a48d510be234fa597cb31166617c45974c8b85c20b0c0a848c9a02205223bcc3cf11911dce3bc8772919345dc020935286bf0e248af835e889f1154464844e96fb0bec3fd47858bea161c3c24ae18f1e134255cc01b25192ade047827e93fb2ae44fe8ae1022a2dfa098c02b026104e60198021027128363d692b885eb0bd452b811b141929861e4807a942b0cfc645924e93f327e455b8117022a2df24fcca6113f2046c50a42a5854a2a4a645c503067e271263bc5031389319e30c934898c747f426f44f7837e43cc27b4c59a4e20b62274c4b50ab213a262bc18d1a2d30fe4cd903a987706a486448318e8a20c20fec2c903f90ea60fd83a8974f0f4470e4ba581ae49225bcc0db00fd2dce231902e804f1684013474783421d1a588c4651ba12c0e21183f2927f0f7449f47f18caa1fc22afc06d0abd2bd622f93ae83c719540f14801812a2002566c53726e12ace06a921e953700ec9564a1188f237124e7c53923e111a60c98468938f061c27149b58c9646224c8c0871cb125de30c912084030cec1004975859231624b1c01d12e9257635d8ca892970cd4518493181c6473a287c0e30a1d22b602e90448293067c0a4488984b2026a43fc05b06e610fc1d8487b88e24e7a43ac2970c7e478a430c6a91ff1215e4e38fa290971fbc7ec48319fd602923fcc48307c31e141c283e08fef1e3c63941ed8c3607b23f8c39f0fdb186c74f46478c36191a3e5cba50e0a2e9a3d2c65523dd1e7696d8383102a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31d23cec4850f3927de2f88e1683db194c0f649eb81ba01e2393c72703c90d461a882e08cbf27ac32f8a2c815318443e880a88aa30db42a842f793ee0bdc52f49df8a02494a4a0c3cf1c2122ae455894115510a36146821c86a31ac41a842ed93be0bb2013c549004d1b2606f8d5e89d31b24274488981aa22225cbc31125050a1e1438644819b01a40664a99857a2a622aec1a30ab915461e9855082db024c0b645e3853e178a05ec1a301792c861ee8b9691ab193c46a4a4981b64cba4cdc0e3267d0d360d2834c849b266c126406f8d9a01ba0f8c1f11835278602f9178858745bc0aa82c3240916f632885bc8977261425d496380be0ed2371c387070a292231dc475094d12ee37084bb057e413c9274525835e42ca25dc4bb0db60af410d8309249a0cf486d89630a4a2a642eac1af0cd9149615e86db04360c2419e85d513c112ee385852509762c9c1bd86e1249a19b43818ccb1bbe2a5467b8c0b1a7a162425883190dce06bc43c8db510d912ee292870b06f619b42809253164e1b843818ccb152a302c25d8d3c8a4b49349088113067a1b8415f8381201a04b481384e321664cac2928acd0cad175637084fb216512ee953863a868b0d145904431806e14841724351858200dc1a8890682270cf435884bb0972044a1d4c1f7055e08ea1bdc70b0cda0dec1ccc6e10ba909d613a922086f710c467586e306f61b8c6758431005e0e64926437b87420dea1ccd209209e0ea42ed82c307311b8e5f086e290d733a42f98cec8dc71c0c3708aff199619b49268703152a045c67587030dc610c42808d3d0e061b8467b88410962205c6da8ddf0b1221aa6dac2b71ce2262a675c9d30cda10c4283870b086219b42808591197b1c0c6058cc919ee46ac54a439397f632f454391ab19d1005e00b87dd072533762c88bfb0be630025f0c9cb086127564ea85f31a791b0e36186c517c1288632e8d3487472a2c510834b14650e5e4ff823884f709ec2a78cdc85db04b41a282ed05c20e8c1cb890692cb306c0fc81eb12c9306e1a291a305ca04a44834965868a0ba448382e08c07030c0da42e385820b8a2fdc1e101323982092c3a7024916fe08d88e48863494c2fd860313aa494c218813f1b69163632a8d048863493433681af0b1a306c35c866d0a7e4abc32b8ceb0c06164437085bf0e061b944e88ddf15fe2a546508b35250602643db90350ffe05944b284311a2916fe3818c0a8b1b17bc60d8db50b1a16fa6dac6030c024302694c70d0e0634aa685cb49063e2892675c02f06f64824827839d058200da46bcfbd11ae38541eb8e2098c7341c2a68cea88630fec21849658a7e12dc48885330ac6259260dcc5f249a306c0d78c629837342c60d81fb0bde3f9c328906120520cf4172805f0265343e09a80009837494c68781db1a16163437085ef0c0627443818d2918362a52694c37f07064dcc6504d0fa4a6342c30185ef20c20dfc2c886e113a21c0c3728c0b0572239408c8a9498631c246184d0b8e06342a64ac3831929342e6858c690c0634f2685c5fd0c0231e2669c347041d3346370851499532c1c0994c638dc214622dfc3a726e50dee0fd837a8b231c2c2c885bf13971b84470c507216516ee1fc88e0824b151c2f786511bf64c2409285ba8b7f16fc4ea91731395164637089cb18a21c2c2c847ed8ca61fb260dc31f183516462c88c5f8dc2332a2c8d3690b221b84336870319ee493c08c884110321e048dc81af02ca0c7457f4c538a8640b2628c9d1217e493a2c8c70b0cda272c2c889d50bf61c0c2808c7898871c1463845bf8bf649422c8c6dd0bde086c96f437b805e17bc2df837b0b22164c01b4c0f8186033c25449db81e212a22ddc5ef1a161adc01785bb0d5a1a9c4ed4ba78a9a348a5bec5370df12c8e6878cfa946327841844a1980a2137a504c52d0dde1aca4f6d2b507ed278615e815301fe0b8201bc12f006d276e45684de939726fc2fe85f3139627563818d46939726f492649c3858a0d5479d91b886430c8451b831f16b50c861909142806f049c01b49bf8e1643024dec3551645267e4ba8cac933312c408d90368a4b48440d8852493170afc19a902103f2409c1c08989820204ca4c2c2bf1ce125fe3838c5e92e3494c4ea46718cde19c4068496596fa4c9a4adcfe102ee138c63148a78d72229a341ceeb0d063b924a5c94b16760c54504495381ba472a313c0c50365030631380c102ba25364a68953084a108c73c49539f2e10a473e40c1818238a421184291b7d253673f8fab084e3e624a5c30f06362862075c23701d608d24a2c05501d703ac0424941915627b2171c5db05c524f6159891a927303940584019803236d2401c019100524ce00c8dd08987006426148ad803222b2497c019129505b600c816c878700641e142cb80320b2a082c019020924a600c9080801b00640064927803241fa086c0190219249600c913c8a630064298491b8032443a126c0190499245e00c906e8a4b00642924913803237620f6c01903d9080600c82008fa300643e8490d8032334a0f8c01903e1242e00c8c0e920f0064628449f8032127a482c0191885127600c849c8a4300642904901803228c21ccc019073123e600c90ee91eb006491a486f803221ba476c01921b923a600c91ec918300644bf48b78032401245ac0192225) (ReplayFast.packedGroup 6 0xb0436c85dc829b05340088071067a0b8435586b1067a08142ee414d829608b403881fb00ba004428184fb026600cc1d988ff12e1052e19e82e5204201c435586b1002244c42ee4071802242cc27f8071067a1aec0a5836303c6262a0a5d0b32422004436a84ff067a0afc1c0900d1abe176c0fc8105202a33fa038c011067a01c486d82bd0dba42cc27f80c1a5da357c291407185c642cc00886d50dd613fc37084a309c20cf41ae86bb059e25dc90881f303d607e411183ad23d2405410282bf0702262c0828ca90266188427c80f5020215b4199851b0c8201c46238b8080e30e34038835105de0c943e187c10fe61d7c0a592bb029a05740608de501761002171d0b3002213fc19e82e522f2006c1718e35055a0acc80a80d0858727847dc42c18c3e3862130ca4b0e1a2942102d13119150506543838714bd04be8368cb0824f00cc1d941139bda2a1a008c011035e004424085108157271c7d64037948628ec2438a3e802318bc19e801101d2215a008c62f04c2050416180ab0c5e0cf400890db20420b9411d823724221ac41608971025e0ab41598037043a138c208840d094e235a008c141015618bc19e86bb03b607e40f584570472151470c8011057a081409380950916044c35982ff06d1081611c8205136a165404780bf01920c8c25388d7081516560088127067a044c01b848b06f915160a081eb03f202ac161862f067a4844089803709c6104420687391461138e2ca837c88af02ac22b833d0c5e07ac0fc8095006e10440a0840d0566129c46b82c312e1115e0f581f9015618bc19e9211022600dc2cd837c882b46e41aa839ba3ce0c0a191c64d08ad0b0e0a080ab0c5e0cf470e86eb120e07e40f586a90d4e19247168955006d0506317814104c313741c042098a8a2a042428a4a828340340558951041207ec36d861f067a18bc0f581f9242200dc01981130b8a0b0c116822303e602ac1ae82cf0a2e160c29f911f03620e6c0a09127082a19c4271837d0c7226444b8838d06a201c417783231b7617ac13081a708c203644424951815618bc19e895121b6408417292110d621abc160812f006e38d44aac2ad056638cc1be49518c5e0cf405581f903d6484445880370b361aec37482bf0d65241e19e86eb0d56137417045d78e161c0c54a8319181502ae055900c8b2f37f460444bb9c5237aa1cec1591dc50d465b08c7d18d90c8e0ae8322864f32146518559191102ae3178327130a02ac030853f067a13741709211120e0d4488f839d0cad102e4a8895f12ce175c4aa4327815618bc28483271462160c05543278c5e02ac19e89850a7e050482b81fb0a7e142419e85831b7e0b0c0a084d705ba04bc1ae86bb059e187c25d81eb2422088c11680370b2e0da42bc90251d220df42ec86570816271c4c88971071a0c9c2f58c1b04c228341e58e010d0e389a506cdff0d0e387a130cdbb1c5e380c1308ddd08de035c5064dbf83f61b6e30f82230db531b69898dda864f01c40ae8326815718bc0da80bf0156145a516cdf3179927866368a2c806f241c01b45458906122452741418282137a22bc54508ad1f1629f90168c5f0cf435d862f0f8a408417286ab0d5e014465447c59aea18be71c8dbf067a38ec31790db05c6278411d8e350e42187a39cc4a30362129a317ce170d7638e428a81f9067a0da46e08dbf0a2207ac71686e90af248440d883570d7618bc31a8e3c864f0c9c3e28739064638548c08e248c5f1aec068847d0c5e38f665483809c7338e48064e3b91b2145271cc515045a07e419e86eb0d560b840998e3782020d947d645c99c6e17242e58fa89c6f3d2c2e38f549c6b23645d24e3388220342716d2ed11b23862623c0c1188d38a67a583d31e9d191600586448bd7386c2f58e229c4b01041778e509c4342841724e1d8dd61aac8104def80be0eca191d14506461f1439c91811cd20f6473749899e42399412d8f4280e301c46f7434380220d0c4c491b889771b8425d861e9463235c4b8426784ce492a36dc33d057a1b6c5184df38e0a2f226f7cdef1be537c6382871118c137be6f783cb1be13706288857f1d2101c603883d907a63d72038c0711ec136f601e803b000136ee6dd8dc1079636f2636cef918d9386611c874b06d1385e2c18510988f311c3828c4891ff160c46bc8d711fd05760ae8c7d16c1385619387c50e7201dc8c080dd1d120f3c7434c7d87b20f3c77e4ba58ea60da2130c26118fa2e946e04e078e0a328a60dccf51a2615646a84857a4b6021409782e4873714fc047811320ae137a1c6c857071a3b54706435189ba0e6c1a8420b837e43cc10544318ca23412149c65d0cb633ba055c113130a25dc19e82bf201a0e0481381f903d6049c26d84dd09c610c48b186571836102c29684511e0e02aa128c29304a13386670870719ed2fc654a8707150116663888bf08b2f1abc2cb8599006f00dc1704dfd8e0a30326fdc705179937b63828a8a9bb31c145364dd78e0a2f726e9c70514c537462fc8a849b7f26144c54bfd8e0a2ff21f0c48507c136d632a888c98db31b463c425199c234ac2ac825085274cdc1498250871b0e341e58e069abf0b7c170805d1ff933ae7d48f550b963ee2095c387025631ca63ad0151e1d31ae0a28eea983710dc5f0c959139d27864f082e49553457c49d4a2d98d6)) (q (ReplayFast.packedGroup 6 0x13461c484d087030e04926440d8b221032290c02917550e06336838121b614842f5c9d3063e48322eeca4d14b60e0c52043518dc60d42290c5dd07020e4c1c090db0ad2274c381870b098a41342fd8afe87270d548dd438180520e041c985dd091718042054393891607f42f585210e160e4a2f5c381091617f465e85fd26d5122e24585dd83fa26fa245c3810c02277a1c0c1fd070213ec014848b0e16216c361887d0bb9122e1c083198e1600a42458545099a0c6459386e710f220dc3d9862f0d2a18cc28385ea8c67293c5e88b9715a918be5488afb172e3012266c02926d5122e18c8b2726d6133418c87b30cf2122a2f5c38524a510ee01489d2870300a429183808633342c18c843a8bbb2a1c5788b99172e2fea21dd2011a150e060fe8029070210ea2edc0671a6516be0149154819b012406641218bfe048221dc703087633022cdc6951116350a2b6c1b1224d0936496824c8a431c2c5cc42cf99960b3c1c485ab107e1eec29043818e162c9c1c045458d72193c3e2452193fa0b6a27cd2851b9912061c485aa88772bcc2908b9c87371c2c17b42f58ac6104c4e742d189a610ec16882f513e107f692685d503f90e6636e839a83fb19b40fe8507090107f6370852503fa0abc37090b30ada0e642a28481873200a4240920d0dc21c2c6288ccb05ee0c7c27c41fd8baa07f41cc859b0ca60cfc1448355203624c423490028b371b8485981fd0ada0e642a2c4fb066d07f60fe866c866f0b1419a835515b212b41cd41fd873216bc19b83990d6e170435381fd0a890cde0d783370ca6166a2d7c35505450cde6688f750ada0e6435b86dd0bb61bd42d785dd058a0cdc35945dd858a32d22edc39920521adc2a2456d8cda192c35b856d0a7e4aba2cdc33f12620a222cac6e10e16274466582f709f115b632586b70e420e644dc90290a8b4abc98e91b88a47148c3858d0a8a471c2c189831914250e6637090b30732130a290c11b09f31a4c78a86e689c704d417b800089871204260c0290e162c9c370870313a22bfc60583130dce21e43d98b9724190ce66308485191d0a1e19c824b050d0c1e46a805b060d122e5828aa1161637d450143818e060e02240c5ef21060dea1c0c70b199222542624275a1c609d219bcfe1261d0af604c8c9e84eb07348d6405980b209d20fdcbfb03e71c445f741238e223472060cb1f01323212014c1fb018200a463b40c183f60afc806838103e6030409182bc818300a44e281fb03e6403419b8509018111f637a85831ff50ece28483b288af209494b4411817e021215ec6d70dd6088c65640c18dae0af406042e585ca327a104c507001d00de104803684d300fc134439b87360cba206cbfb0bee2fe2205c50724a510063268d0486fb3254634436386b60cb21acccf9152e05146064351947a2284520434580aa02121a1c9b30e0a1c4c60941f3866e0afc1c081f300522c3a19ec5ff0bea2a32199c15b1a590c96067835a864700fc4a942ed8186031433d429399ee0a4c67942e98e0a30c2170cc29198d0a3611d828d046d0b7e29b91c683d707ac59842dd893619347fd42c18e222a52128c5f115250816389870918f107e60a28cf483e70afc0148381201a07e40f981fb0a1204cc080921a83f700a492741f3805227120f5c9d50bee17f469a410585be0942014c029070102ae48d8368805302ac0d780ab005204141a141e386d2087c1814029815606bc055900d2422041416e81f903e60cf40d8801102660404014822b06d2262c1998357121612642bc857f223e18e4319847c805340340fc80ab242204140998101067a07cc16e81fb0022262c1998029049e126488d83f70156403408281f3131607e40998101067a0b7400883330d76185430e81e30c6e140436f8b0683c715fc957414f8e0a293a082c507002102ae008833d0156041417040ab802202ac094c9a9216502ae094921103f207ac0f182c10156130c0a740ab825207cc90881eb03c60ba4052859b05da0cf416e878b040a004435d80ab21664a4c17e86a9032e061c748837d0c720cca17fc65b14410bf61f583e904710bbe655852e83c7078c176812905ba08140fc8133020242cc09481eb00220cf430e83691c3240542af833285db004494d90b285cb0e246634205a42204a40f981f9055a0acc10281231182029424580d1058204a400881f3014a1044176822d0a261bac354814f06fa40241f1847d025207cc05282dd067a1aec172863325290b960c3833285c7302c3838bf4840b04a490882051c6e148216fc2df05c617c46678c6285c709ec686854d19dd0b7e16f85f116450b7e13d8d22858319ac0084205825207e4019813303c700440e5c50b216506360c6835918ae153467c415d944e1c14512412d88ea499a094d021002204163559293216501c65008707140900460088d7500220cf4710401180e206bc08282fd0021041603881af24220044038833d12ca07cc1578035068a0572008d21100e2004419e82bf05c20b7c091812d02520294245851902520cf435d86d50d66061c0e5810482bb38d428c414d89fe42ca0a5c707152901c60a580110dba01c40a6833d09f62a6426085dc829b0cf400882bd09f6357a0a5c07100220cf4102814b05c21ac435585dc829701c40a692110296017419e82050022140c0fd81eb020a) (ReplayFast.packedGroup 6 0x29120b0c161028e2dd412f83111bf505860b0801110ad05860a3802902c2097c3898baf062228a20b0c7131699051e4b881611485028e329858f0146092c3908287028e0c1a0b0c95b18f21dac0b0897e8ed7097c1888bc882c31424626850316d605845e481e71365058608c82b9028a46bc3b5816092b700a45b149558c321baa4a9c3d312a1104600d841092a336f403c490d82a624340a8493f8be20e4248dce0b1c1e14746f148e1839200a410148c18cba3032458c1e123050e8635b83a090fb035c919445d88ba108c43b471987961c62432c0df20b6437c12a842101c1191e3af87df09ce11ac56d8f32886b10d45c4459585da06ea24cca6d0e0a29aa20ac71114010f0e632870518d1049e00e812687534b2c78743a18ca23f8a0c6c06500d638220c0ce6b1d4905c65238a8f077a29b2059c4750cf5020e4e28019882a04a4109821b030208a411083a90102020c32381fd003216540d783930165006632381fd21061d5412f8507074222c44328019078606340808170875308a411092cd21063a2c1524337874e4c220f1c64b118106060948755066e186c1d4849910fa144c0d787550c36144c0c081e303f921f648d85958eaa144a24cc129066e1d54470433782521d5428a8129093214fc43e833689331d5428b420d9d4206c6879930a825310544a88129041a06c41cdc1af026906c610b857313520f241ae825f0362020c1128229035e1264068845b07363a947588eb501be1a349ce90ff101506c61aa81b10b2206bc12f8594836346ec0d781b1042e26a412f89f91b8e254c113821f1d6a3a8401f85730792126449e8eb108b6037449f89870e7a108440680b10922000433f84251d6e11e4757495384be35a480d82a3255d2546094850704190bbe29e82ee8dcb1aa4372418d8ce615ac0c68950825304a410649518ee63eda3e1d28915f908361aa820c8c9b00c400e820285eb3d2c2358f50841b079c28a89510a7e46ec0d7820d127a46e43e1864d05e925460f3851692773ac475583cb1d5924e617b89fd0cc21602450c08507da286212fc02904bd0e6e1cd89f8912b1c1c57f488b8c2e4bb241fc6dd107d17ae62e83bd1a31097e2f5825f0eaa0e4c92746c386421c143b6432186421b0a43ec6530d6e405a12fc25f072617aa41ac87d1a7517ae2f5883490fb2e6418f8a868b8308bc2e04835906a21f43aa924e90fb20d412fc25f05d221f241ac8351116228435b81af0dba0b141528895138523fe7038c9e914320d4445850311fd222e41a888b1142246e28381af016726a44fc81350c3606040598b371602328c04c8001057b2a7c49c91e9047502ce30d8181054a26a44fc8135016600048298705057a2bf20f1d1b906aa0cd48f381e28303126c328839f03023fea450c88b1352097c69d89a904be1c1445049078c96314a47fc25f0f91222e44587550a2a20d4445853f066f1adc957864b066d222e12f888b11ab2e643828b9c9117097c0f38d3b0e0a222a326c53f0d724abc32683369183163c32248a191162e7241ac835216522562c78cb491172a2c18f8d3e910b3744520487d973a2a2c18d8c3290731c4453d483584be1d540c748258cc234e23d1c7d108a91e7e8b385aa8f1f40cc0c246df870e1e3a160c707058110067688f3e85b315fc27a425f8dbe20d40d786df07261b7c12f82a59e7a1b7419b425f904a00a432489d104be0a943828a97022a2c0212fc6df106a209420089bd199600a44e8864920a607841aa8ad923720cd411e816506d20a7c12f879f0f461ed441c877f05b20c7434c8af70b4d1006283853f0b422b648dc8335049e06c4200893305eb0bd44ad485796ca1c145b1484b962e1c1458c483f8592353241ad0b3104b1b7c0f3c2c506aa0cd40f347f797e62d523e2d1e705dd1f0e1aa91bb066d125e32680c50812125c22747c194da291c54a8a6302422a3a39cd2ab106a01ba372c6ad0d62267a36fd24f18ee493c36b80290dca271428686eb0b9a17bc5ca86df0e721c143e08b6502422e1a3e0c31b0232304c60f838709621d767b5893a8e73161c6db831b0232304460e838709622b8236fcb950dbe1c1461b831b173d1b9692789c50a12305a36fca8f17460c6c61c46db8d9a17d4955883524a91b161c2884b0f091b0e5868ba88d3b2ea42f88ba08ce32c4c0f08b648cd720dc34e93031b99192601485ea8c8327f4319c70505ed18be1aa89828127024c55b460180620b1c1098cac8bf70c649264523863230b2266d0bd1535130622881930eb9122e2458ec9034e3c72245c19f03463b9a18cc6e1063242ca205d1bd02a20b344d14319835e0b3a055c33503622b3448580aa859f493401486e1059e13042fe860106f60c6492990b3067e0954326835d084215cc2a0854509361be409a82f71ada0abc6b380df05523c942494319863213042fe8d2886331304300840b098217f43818aff06322eac59a8d150fee332218cc37b0bfa0b3c9098cbd17550b3e01484c5059e1b9437090b30bf60c6416785fd0702076c3708703181644fc3dc881722a6122c6654319859e17f426642cfa49a148c38189d30cda0c641c081db0dc20b3a2fdc7030bf617f457f45fb8bf618bc31985fa8c6f21f489f46338702076c31982b90d8a21f416a46338e162b22317c313063e27a22fdc70b1569))) (q (q (ReplayFast.packedGroup 6 0x17c270847f06ea0ddc1b9895d1e9a3d2c25d9363203d072600a8f49005205ae07f8720809b00547a48fff0099038e06c8e5d0139013600a8f49047208cc2db80611bd60134732800b05fa3d2c22f80530842109407183b080a700ec9d187350e82036404e898702f21f8a026c47f00160f244e683ed0975005600a804587963d2a00ace650852011c1bf847f002a01140268053012a3d34228836f071e00a4264802b003623cc09b81191d45014e6f58429008e03641bc80fd130e1cf44068980809b00546f58e650fba05aa022c0151bd63d14732890708521d0c3fa88090a4e237c5b9825504b23c847aa8f43039221d414b82531e9a18841f940159cca10a4023804d003600740298f2107163d4c2d183951e8a237c0228743002a221a1cacf4b0852011c1b68529072217243eb89130fbe3d4457a84e709c2054c769438b8852011c06c83f504623d1446f87430e92424c3ed880d1e96117c0318af5091a132427085730a210136005808507ea3d4c017800b010a01341bc8e6504563c84214838b0fb626741b68f4a871710a406c88090d12123a1bcc46308c23d544898f50809b3d4c0148e65085203640058f45046a1a340268f13017e123c40387410fa605e40da8507134e0bdc751404d8d1a00bc21480d9001601343948b730926123c7a68f550ae6116c23089251ea23d1c1658603052e05e43a38f42809b10a402380d91012201c3ed87410fa6027c0bc817b04aa09647518f43026a238426485a10729005e7a9800b084202bc12a83790456497400b8f211e860e241c581c10e4d005e115925d1e423d0c02685a30382005a2abc08906f30de47a944cd88521bda250c00b07da3d248f384e107ea08bc1188f4b259a3c847a28e6504ba347a20ecf4b00d6117c00591590b220ff445b88031e8e1c947a143fd9e963d542e4922d0cfe49b21bccf450d1a2192075c3ed07d60154075822b13990d4e0148134857f10747a641cd805204da0b5c73d1535040e0448557011205ac1a987750ab5002e00581cc81e310a425087d281c70dcc7a6400b80160314934400b81d213840058f4901e23d3c6f58f4b00821542005c0f11e9e002c05fc45f1e95002e270800b01e23d3c05f84f31e963b4c07180e91bd625bc807814906523c4a071c0e9001637ac0ac8ea30206017c26e82bf026d02fe7a380e31cca03a46f5803b010e215c06984f31da6069480c400b81d2038c7328f4b1bd6002c0788f4f08be215c06980bf1535090e2708af4817f265c39e400b81c637ac7328857120e038c73280f11e9e10a47a480bf018a030c47c8f4510ae2024005848705fa051a005c42101c639940788f4f08523d240e684251e9a47641bc8f4b08be215c0618d7b273a1b247a98f55243a1fc42ec8631001507360e68f4b018603140788f4f1ea223b473280e91bd600ec0778f4510ae090c2438f651e9e10a47a48f4504aa097412c8f211e86018448b424384863d3406180c501e23d3c4768e65010e03a46f5806501de3d14230885707fa095412e82591e423d0c43a91e31eaa18843438b33110215548ad880a87fb030c06288ed1cca03a46f58857099a149a121c0f11e9e03bc7a280c3018a23b473280e91bd6118442b8371084a090c6fc87430e7e424c3ea8edb0a9a0ff2121c0f11e9e109442b80c304aa097412c8f211e86478c31083ff120e1fd20e6cf511e96038c73280e9039a22ac7a641cd81d237ac01d81cd01e23d3c2308857130e03bc7a280e91bd6021c03580f11e9e118442b80d3018a02fc6bd842108521fc490e8f491e860dcc96284190c42090c3cc909b0f361cdc3a692b904d2068c76980611e26041c486424384b201ac121922f037a3c84493890710fa068c0d38f13020e3b4a3f8c421085225f41b98f48839b3d540e680ef1e890736043806b01e23d3c230885701a603146bd86c91012201c40287370e8220cc0878c7f01d209a40d38f471e2637ac4558ed300763d3408387f1084210a40a891e71e920c049a381cd124d245e8a888e084d337ac1348f20920f1cdc54d48ab9bd600ec0788f4f08c2331442bc0f101d212ea3f8c09f04b21b661958f428ca713cc76946178c2e3fa2218c6d30db2145219bc8ab147a2b3c08a8b5e8223189c2e98933230a0442144c1f70fe210c49a486a705121bac19b885685131adc32981f708624c2414483a113890a2619f82af051110c63f88619120e0cfc1d08430920f1864927443188621462482c4af0a6626ba144c6f908960a22185c9050615215e50a85148f1f04543c78b96909b1adc48347f99a921c146a2435f8ff2057c1af476b956217ec4fc46cf8ce60a6c7ee86448d5f1b3c3638c0c8aa7284c1878a368a5714ac416441d86de109c2a9841d01391ab635686af02211c8626e8bac83a308440e883628d3b1a745cd4701803e4aa233ac67f245a171c9ca87e7063219a642686088c5f302418c8bfa88df146c2b54241858a4dd4014824108de06bc00c86dd2366270a237c1e721650e6679b8f8504ba3a0a120cad9066a284431c824f23720d543108369122e0acc1658241066a0d541b491b904be0b9c0c58307255e089c6cf8d9b1b3236446ce867f073109061aa833523720da41629375127a104c7938240873311bc86a87010cd10c1e1aa8335058a0e64317428784be19d412f8bcb0622) (ReplayFast.packedGroup 6 0x540938519001635ec36a8ef7160e16b42d88236824b005428840638202061c0dc80111a9d00560318f4f0992002426e84db1e9209dc2858261084200546f583f51e963d4c092827904a218f213cc36d0fc2424c3ec8809133a3c841158f4501be1a3438c425184a22b7c54441258ca204943f6930684a317cc1284015808a002400a427784f2108413b427980c63d3c26e8f49008a1324004800b1dee37ac00ac041002a3c42130c0631e9e002413b850b04c213747a4842908d2399213bc0631e9e002401b406380c6128c13b84fd17c2065213bc063032f002c23884a8832b00242b58c251ea1018e21084c90012467426e8deb1e9201047a592a100c61f7439e812d956601e473280db04ee3d1200acf4b0e6a1f640314009802a3d3c0058583036a05e400a8f4f0b06002473282791bd600ec06a8297030e06540cb8f1306063d2415f83c907de2a6c7a982391e961ccc39a836d0fbe1d04916809d1eaa108409642bf8012399413c8deb0076035400a8f4f00163fd42558f5108e20afa181c0290b060f8c26e85e50b0a14643289162852f00547a7858321160a5c1f1834104f237ac75181591da6002400a8f4f0606067418391bc8607110c2514301805200640ab429784f237ac00a8f4f211600247328d7b1e9202941e483ef15363d4c11c8f4b0e6600bc086893d06da1f7c2e4845b078109e600a8f4f001635ec053c3f10ea202962c188310945002600a8f4f04f202940538009200e37aa004c0151e9e029421c8f4d0892108414b827903123c4c0c98ea301f2066c0bc8d7b02b23b4c845830105d6467c7a88f4508ce147406d8008814b0a5c00a8f4f0946029400a8f4f07de0c0c02c8236860709e40c98ea3014a37ac1e4819b02b23b4c14b82eb05ea06247898301007a02247a280db20310a5e00a82838b063d3a13cc0151e9e09a60058750814b00548348f4e802b0054052800b0afe06d200ac0a51e96117c00a847f001635ec141857303660b1c14b8deb097602dc181800b014a06cc14b80b706ba35ec00a82c71e96095444690cd04f23d148658268852f0a0c2b980a51e96117c00a847f001635ec1638deb0976037414b8303a0ae15a49528ea30842007402d8159091a3d24769880906da054c84984e1077d0a5e6bd800b002a02941638deb01ba0d747a5845f00d643344468f2104e609e414b42c79c6236d454f4283814a002c0da40a59e96117c00a847f032606240cd8ea31e2602946f584bb02b200f47698283058e0c060d18f5105d7430c279810b0f8a15aa163cdeb01122f1214bcf4520ba3d0a141c01503123c4c0c98ea3014a37ac2bc8f51034600f423f84bb01123d2c06e845f2031029600a81931d46062478980f90332066c0bc8f4b08be002c6bd92cd009e0f2414180a51da603ac1fa8f491ea60a5c2b985791ea21be42738af50aba424c28e88091e9a4e7422092231e890a5e00581bb0507005496683c9009e06240cd8d7b0506040c8cf8365055a41dc91141039ea606bc1ae8f4b08be01ac7a280df0d1a040c7aa85c90bce429c69087af109e217a141c01503930fd49664103831206642f78f1306d224ac7a881a30aad029600a92cd0792013c0c48f130332066c7a5845f00d6002c6bd91e101d60fd488b85791e923d4c0ab8f510df20db42c881a307fa155c13c918c80a7244c4008f510a3a3d32026cf4b1db60f147a684030b91005600a8f49009a014c0818ed31cca002c0758deb02b23a8c02f81a9014a06cc3b182eb02f206542bc8f131ea203ec05e8f4d06e62402052c00b002a3d240298ed301d637ac0ac8ea309ba02940d78352814b01340298ed31af6002c00a8f49020603ac6f581591d4606a47a381a500ce399406c81b502f2061c2298f1301f607247a88461017a1c947a68f430c7209b405241c981b2021c0058f4b08be1c947a1828b05963d3484b924083530a3c438410386063b4c005836503660cec3b185431af600a414780eb1bd61be40ac83e51d460bac390917d006209b44964053809a00547a48e6501b211fc0058d7b03523e240ab815323ce3a8c1738f1302f63d2c0358fff1bd612ec0e48b6b00a60a5c28a85170a7e15e47a881a305060c040818f4685070e941b2828303650a5e0a98033003a055c37487f712ea238c2d683b280a700547a4804d03523ffc6f581c908fe12ec732815300560de40ab800b1ea616440298f4d052217242f392ed18dd07261e481a91cca01340a9802b06f2055c00a8f4900160fa47a9859100a63d3414885c90bce1fe428688e30fed014e2128052835306a402691bd02a200cc00e800b0392102c49781b2839305440158365064a21ba0d4c4e1009a00547a48e650dba20fc0e48ea300860a5c0bc81a91ea600bc2c882c710de238c2818f4b06160f444108f0d0ff23d3423c85c8858f06a473280151e9201340e4829702f23a8c021883f09c21d94163830b9ea600bc0058f4b07a23c347a687d100aa37ac4a785c905230a4423c91848353399400a8f49009a072414b81791d46010c27080d9010e11fc0058d7b07da37ac03284ef09e60fa47a584bb1ea20bd47868f4d012a0dcc1b782f91e8e0c2c0d480611066262491d42f991c60be427d85ad00a610841d6436f8dba0dbc195898286df0cec0ce854311c6260a14bc00b060e06ca12ccdeb0076)) (q (ReplayFast.packedGroup 6 0x49bc02d80ad06e6015c20c40e780b6002c21f80ad24de0dcc2a18cd3267101de02d800b087e02b49378373075e225c43f4057868e35ec3064045a20e01e2012c0d51bc1004e0838deb002a3a8c01280f71da6004c07a80451e9e0364021800900ee1ccc39a87df0e8249047a680e71e9645d444c40259e9e036400a8ea3008600240838deb004a3d348869240804b041c6f580451e9e036400a8ea30086025c00480eb1e9612ec4a980510e661cf43af876f101a03c40128f511e663b4c8f38f130346059a012c0150012036404b80eb1e96254c39e880d08be0dcc04a8579004a15c402b40f181d63d2c24380f1024b3d4423b9268820f010402240e38906121c0a340459e9e3d240228f4f1e921f4c3a1875b2126002400a8ea30086041c265810f023a3d2c3e987430fb6424c39f8429010e01ac071836d15ea18f41c887170d9a077c2f882bb0275043e00a8ea301ee03e47698f1323ce090c7a541078fa61d0c3ad80d900861334009811e80af146c02b8f1281c7117c21483cb01c503c606c845f092200243238ed302a6041c07840e78792002c43d84ba809b10fc02d83730012489402680e7024901367a5805b087e002c8e7926f06e6138400a8ea300120f241f583e307d213f46f58f4f1ea60ed401e80dd08be07bc03c8261001a1ccc40480f50fbe065c0268ed309e60ac2075c37309c20254004800b010e03ac1e483eb07c60fa47a58deb031a3d3c7a980dd1566117c130873310121f7c1df83c5002617240cb84791da613cc0878f5081d703ac7a7847102d710cc88e40eb81d605ac6f540eb81b203ac7a5845f002a3a8c021837309c200244b780790eea1ccc39e87df101a0efc00981971da613cc7a881b51e26068c0bd8166836b13841b98f4b01d6036400480151d46010c03c873d101a117c39987df077e004c0cb8ed309e63d44277806b010e025400591bd036a11e4087c925021d06d67a5845f09c2002400a8ea30086036403c87330fbe0f1403580871eaa17247a981b5021f043c7a341b580120054751804301b201e439e880d0e6e002c6bd82f91e8a1b243bb8555148d065e004896f201e117c04a80151d46002c0a4934d1e663c4c7a38f51059614ac45b828f08423d548858f4482d7002c1a240eb88fe002c07584ba80af0054751817b01f21ccc39a876f0e82015c0b44133802a3a8c789817b1bd600240058f4910b23d3c238812d8b0612a202bc0151d4605ec00581a303423d447a3847711ea21bc02b40f1884a3d3404a8421002a3a8c789817b001215cc24180f11bd61df412a80150016054c7e681b5003a3f4429e819481e30c048f040bf9e22433c22e405f826a04cc02e900c804b11dc41692c70842399406c848c802b002c00a802500be37ac2b98f4b01e204b47a784bb08be037405f8f4909ba05ac210848d04c220220b5c0bf1e92037401280150ae6002400591cf1cb639941b98ab31e9a1cf421293b2825b160c00a40f1802a141c0128352817f009400a8573001205ac78890cf10ed017e77b850706a5009601281931cc9015e7a188891e89009602b8deb007600947a4805f02f2005400481871e2602fc76991311f12160c7a78259097601442109224817f160c6f580d500ca021c7a780f1017e018a078cdeb00121ccc25d8ab280c7067c4194057804a3d24020c00b01d5009601280d901aa015c7a7402582f200542b9800b004a467477b8f4f1e960f2422f80f0804b05e40048deb10b20a0a00ac00900c60f2401281cd1e92005409681790082108421c8e65008e014402bd19d1bd5014655980d5231d01060128197002b07347a4802500c60f2400a8f4d04ee03fc0288deb07de3d4c020813300ae017414b8e64808307347a4801504ee01446f580411e9a018c1e4800902f20afc7328ab301aa109c8c742bf84ee03fc00a8029085509de012806307de3b4c13b8f4c852f3c842d184f084ef07347a48025001246746f58f4b08ca1de47a584e109ce3d4401280631e9607347a4919d1bd601047a983c904ee1ccc3ef92372336172213bcdeb001201f20e6c02507c6018a028c0ff00a20732130cdeb001244d20f8c8c915e905ae00584210852107c732412d802a0d4a012cf4f00c60f2400a8009001604b47a4805f07d60fa46f58f4b02d6449c0998ffd1ea203d476984e7004a3cca0b5cf53005e3d3c6f580dd1e9600240bc8193030e3994789803b15661ccc39a876f0e82027492084211e9a0dcc95a81f10e4205ac07a8ed3033e191c0b492751ea104b603183c9002a04b46f583f51e963d4c014836d08be04d40bc81931cca011c21487d301c609e43a1863d0fb624fa096c00b036a00240bc819304c1018e00a80090016018c7a48ef71bd61444270812d1e9e3c4439981b98fbe2bd47a5412d8372005428884e100c63d240058ef71bd601046bd8f4b025a1ccc3ef91771db6116c7a684a51f9a10d2096c009025906e60058ef70371098642c8e6483734a84031c0150a22002c07580630012128c092c0371e9d018e09280151bd6018c7a7844500be3ed45d6406380123d2c270896f201e03741e9845f024a017c00a806302661fa40c9873d15663992031c421024a3d2c02f80150012002c76d83bf1e9a0dac0039217087a1f446f780791cca164c39a80630e823c4c04e814902f23ff47694125824a) (ReplayFast.packedGroup 6 0x1e47a4873d101a1234210842512623992020c04109c2005c00a800b02a600ac085810906020442020c4e1002e00347a680151d4600240bc80411bd600f40a9805723ce042c78980430af2160c7a88f4f0976068c28e80dd1a11010e17781948083138400b800d002a002c6bd815723ce054c37292271e2600ac00e8085003247842869377001a3d34004857907ea3d447a9851d0b2229da00bc00d1e9a3d2c1b8846500163b4c00b804109c2139c7a88579224e06ec0bc8043011e013c966900707920fd401480191e9e3d4c081867512263d52021c00b1af6399405380128083005c03180151d463b4c07b800d1e9a3d2c1b8846500d602340258edb00821d843f9874116220ffc28d862100923d4428e8f1300ee05e40c48e650086027406b80a10e363d1412a81bd047e24b47a14077879247d40bb40499e9600347a6837108ca3b4c031804b078e01043b087f307fe188402485c50ce501267a5800d1e9a0dc42328ed300c6012c1e380410ec21fcc1ff858b16221d9c3e78017002a3a8c07b806b011a00247aa85c9253e173c32d86631ea608bc79080490e36070c03b8f13033e147c056809502f221a2056c86d0f7e02b41a4835505e6302a056c35d069e3d1a04ac00b258501de035800d1e9a023400a8ea301ee0dc4024871b00160cac7a381a500ee4b0c00a8ea300921d643a0800902f2062408e8e6503ba028203bc35d069d01060068f4d1e963b4c031804b06e211941e38017002a3a8c07b806b011a00240058f3302924d347a88f131e8e024445b85c91ea608bc790804900820ffc3fa871f03821b62020c00b012222dc00680408097005475180f7001a3d341b884650012002c3f087e50fe6403c1ff8f3302924d347a88f131e8e024445b804186564a7a00bced31e9600347a680151d4600246f5803d0082005c04a8eda802f010400a8ea31bd600f40318ed301ee00347a68f4b06e21194035808d00120f2425d83d51ea6178400b8f51034e3ccc3918761037a1fcc1ff8621253e1d3c06d80d51e8a3994135892c808301046f580631da63d2c27084e71ea2012c1e491370975012e2bc80151d4600f40068f4d1e960dc4232800900963d3c06e80790e661cf43ef87d5101a48dc58883ff015a123a025cf4b001a3d3400490ed00ee146c2238b111cca1fd439b8ab2808300547518deb007a018c76980f7001a3d347a5846500123d24950804100963d44270857901d63d3c876851b16221fd439b807c81d700347a6846500123c4406e87330e7a47043ea880d160618a477780ad8cb6146c9a28f5480ef15e400584730951018e00a8ea31da603dc0068f4d1e961194004800b0842018c7a780771e92109c7329069254201047a884730af612a2025c04b22ee02563f287e9201e1cf434b8cb080ef3b4c0318f4f08420f8c8d04063884200347a68425084639947a4805b0a1e3c4c03180dd1ffe37aa031c47f002a3a8c0068f4d1e961194035808d00123ffc6f584bb007a01e40318732809b399422384a2802f002c7fb400d80160134732800d08e210e4096400d9e9e3d2c004800d1e92005c6f58f110e6e03740328077012a3b4c8f38f13011202b40d18124815b117c84a409588be01dc02b8009001a3d2400b8deb1e221ccc3af873701ba01947998f510af215c47898089033e425202bc01500ae3a8a00bc04d1cca00347a480950016013c04283c907ea3d2c7a9806b06da117c00b8279021e0f042e48479124a02b47a3875f01d63d143468fd504aa4adc78981a10aad03ae04a800900160a444898ed31e663d42056c36d002a3a8c02587d7100a26741c88f210be208ac38c80df1e89005e005804d1cca013c0428f4b08be00347a4836d00d60fd47a983c9012a00547518421015a143c0bc8f13011203e400b80b70346067c7a8841d1da5039e005804f010a00547518f490096002457a8279084202b428780af02f23c4c3f680f914d20e2408f4077801a3d2400480e70e663c4403b8dea81cf138400681b91e9101de270804d1cca00347a480151d46002402792cd07920fd47a58f5300d60db457a845f04f210842878f13011203e40f880171da6068c028c4f31ea101360068f49009a13840288f4b00ee3d3c00980d908522bd422f83cb02f2424c4048535200101de238858307e23c3a028c04d012e37ac06a8deb09c200347a480151d4600247a592a112a21ccc3ef875f22ee02ec17a8cb10ca5013600680151d46002c6bd804d1e2605ec00980a7254235ec0058015001a3a8c0268f1302f6004c0538deb1e92012c0048051084204ca026c087001a3d2400a8ea30012479c76980f7038a3d440d38f4b05ea3ccc27387690e9e1fa406a80d722ee37ac7a283cd04623d4a020cf3309ce1da43f49176801b00547518009001a39940758f4b00823d3c00980d902f63c4c7ff8deb0976254439991e71da6191c0e28f50808311c41f1816a801b0dcc00a8ea30012002c026843f00b602b40bc80411bd600f403b83c907c63d3c06e80790e6a1d6400683b50992047c02bc0f701f23b4c8f38f12801b01dc1f4805b001610fc056926f03de003407392c70a7a015a073c0e700ee0fa41e483e31e9e01040268f4b1bd60374130885d08be3d4c02d800b087e02b423b84791ea20ac47aa85c90bce4c9433f827b0c42199202bc00b087e)))) (q (q (q (ReplayFast.packedGroup 6 0x1842d7411182be04420a4c7cb06f649fa0a0c3831701020e01484ff010504ee15c859c815f4dd4057413384820a92096c541092d04962fa86c4823f097c34240518dc20142002c66f000904762fc8c2a822317fc1f0410f822a05fa084c2b72405041e0fb828903f9040e382814681f31b5494940f38b060ea2063c2b9018e4a02078c0f115a22bba078c5f50bf22bc2060c0c115cd03ae32f8aa681cf0cfc30640db8a0e072a06bd3232669032e2ff80ca80af31cc7a0878480a3015c02840bf866e16041de8a0a816f2104973838316d502be4858cfc815b00a44e840ab80522e4a053c0a1014e0c44011932c814f008c0148fce814b180c051d001072d0286011805380a6097c2ba409d86ca268a047c0291691015e12f831910b5014e12f87070e22302a011c25f00ae057402b802300a649ec4fd405380ae014c0478a5300ae053a047c08f0d6a15043d2808f0dd61a9c284850300ae00a404e82b90142280c52f8a6b1332076c0f085bd150d0286047802900ae008c04e8509026a1bac369850d0a0637640508705151d02866e98161077a17e408d8ec2813b015c50b408f8c92015c90a405380ae014c3248a9304be00a404e4053811e028437586a90da6142428685030842015c24c80a50afa15dc02987c11515014e2108161075a014c25384710a5a028c2ac80a7077a1c140a08fbe814f29745428383067a3f1a029c25f0186014a052c0570842058424c83ad014a2a345438141077a0cf47e040a5884212146f686e3067a3f12051ca6514e6295c53a812114e1028637586a718cd023e02b90510c92015c0478a93011e00a402b825f013b1c146fb408f8046108415e80230052142409a8099000227f4382802300521424271405784be175c0148057011e140c4e8408f80ae140c188808e812b27e46874063853208e202bc0290c92015c03183111752015c324806306223bfa047c25f181201de12f8dfc80c7097c324859700af015c011825f0a1a14247ac8011026a018c03b8abd158e2b0455f8aa5077a046476185f9159101de031825f00ee2f9403cc70517cd01de12f8f5900c601dc6008705180501de12f850d00ae00440118509026a018c0b0806b0dd61aa41de8ec30bf22f6c6058841101e206440d878109d628e42a58beb0a6e2522035c117022a2cf2031c50d02c20c4402b850d0022018c5c387051709018e28480570a1a00441888c41028a008c28480570a1a004409a8f5904be018c1de858102ae3a741e883cd07aa3a6c74b83e71b85018e25881450046142402b850d00221bac35e83110d4e1aa4276881d10224a5c96d8aab00c64b6c5558aaf05a2410c639837f26e62ac2031c8bd0155015e01180510a1a142437586d30d521af4014825f00c6015c4a58bae80af097c035831b154a2d1c59e8b3f077a045c94b880f1032206c3c0892102fe152c16f805680d7097c59c8bb517662aec5e08bbd25aa0ef4407881910361e0449084e90a962edc29b852f02ca0c72031c311062a2a9c5a68b4f16a22d642589297028a0ef43cb4057967e2d2c2ac8b4080a703cc07683968047014c0d7802300a1014e06280cf0a86097c029850d0dd606bc35586d306760d8c8b18fdd00ae021400f89cd04da0f94129405784be014c37586d3035e033c355833b06c63f742a19163018a015c1f28267046d015e12f80530dd61b4c0d780cf0d560cec1b18fdd0a1a03144e64053835e014601486c28047008c28681af04be48e41ad828f05322732011c6eb0d561434284843104be06bc011833b065a3f7447481ad05162732027c553144901360fb80a280970cd41238357066101265d5870717210116370825f06320c5a021c0350042080a020cb250d39005e06d922f007e439200accb71971004e36086ae801b495c3fc400b801241e467540099af6010c009800907e20292004c013008605e400b8f4b002a3a8c0058d7b1bd600f400483c907aa4a847a98583211617847e6835d1eaa00340208e65008a10842218445013a0bac0ce8e910e7e3d448de8f470f8e0b9c61d4045802637ac0048f4b07aa3d4c2c186668083160c2238666801b03540264009802a3a8c01e8041001a3d347a58009248d004e0208f4b001a3d3400a8ea300123d3c0248edb0fd21cf40098deb007a27aa009c04302f2004c7328049008a4b340c4819b03321cb40068f4d00823d2c76d87e10eb23d3c00591171ffe0fd40738f528093010c0bc80131cca06640cd8189079212ec3969012808b0054751804302f2004c73281891e2603e40cc819b011e3d3c02080171e9600347a680091af63b6c3f08771008a02dc06e80df02d237ac7a2872d259a4784029919f04624eec1808f55244614147a986511a9501160068f4d00823d2c76d87e90e7a010c0bc80131cca06640cd8189011e3d3c00b80151d4600240058c7b1bd61cb48f08301008a108421180af1e920abc1f68102808b005c0068f4d00823d2c76d804302f2004c73287e10fe606247898d2700a1010e0208f4b001a3d3400a8ea3001209a47a78043200237ac25d803d01ba0112021c2691e9e010400b8f4b001a3d3400a8ea3001635ec2b980430092399400980d9084a3fcc0bd83d11e2612847a940499c620b1c2258882808709a47a7800d1e9a3d2c2328deb097600347a680151d46002401e80dd017e) (ReplayFast.packedGroup 6 0xa1429e818b0abe15ac082845b09164b847d2408d8dd61aac976808b23760abc05a404781161bac35592ed1eb20d747ff8f9d23760abc05a8e81008e023205ac6b5259a143480090e70372062413982350532372a046cf8304aa3a04046874b039e088413f408d81d22734286897302f24002045d2ed1eb20cfc15783971c32084411c408981424854189802915d9021e13888e080af021c3fe8056810f1c2c02bc08700ae236c4ee40878e12015c49a805711b501de08c801480af015c0d7805700ee1434008808d1212022c28680110a06021c19f8111016a035a043c089010e22e444880cb11b902d635a80b516fa02dc44790c5114902de0448087023247e405b88cd10321e048f541118a82224a06bc089010e231444d896b0197115c8f5408d80ae01dc284850d0022022404388f7011a227a045c50d002214240448087011623dc44f81af011b231c0f390351231022e28680111212140c2868011011a022c0d7888e8117140c2868011011a021c04580530232098c06588190f764cf40d781e7117d032e08c91f90a1a140c35a80b71082263c4ca88cb12d61944155408d811a1dec3da88130196046c267869b09620b5c02988a28197285c94b88fa811b022404391eb030601e608b8a1680ef01e44eb40578196015c03b80290112044408e808d113e13fc28588a3170212d42a690bb104e207c82588d91391023608e91a7016a023404480d71fb647ec4d084ff1319035e35a8089011a021c41388291056207c3ff8781021e23644e4812501ae048427f88c7128620c44b48483085d035e04684b50a9a035c82581e712290496046850b0a0a25e40f380d7123104864bc81431195047605a8089011a022c8eb8e5723f220a41bf8855023a285c08b88bb024223c42d287cb23be243c481862d1d1a2722090c08d0112395c1c192dd11de240c282888b11f6035c475411d811a02248eb88290ffe209c40991f90d6a021c96b811b111e20c444d91db1165044635a808711fa2294088898f09fe14144bd8947016a04640f3891f023a1e3c4b692bf1199047604680870249044647e88a5022225ec0f3891f0eae233405a88a682234b5440c87bb03ce4cf448f40cb80ae26dc4d289bb03ce00a44918fcf0196264c27f8015115204648fc40cb811215640ea88a880af015c08888a9022200a435a811d01960aac38388d2823b0cd405a9219265614ec8d3811d0e0e263208ec089010e046c8f5877b1026134c420811d0a0a228a08ec1411135044601481e70d6a02240438053022202d490c82ab0a76047409085050256045c0be877b0f6a204c8a684cf0d360b5c477838311e104ae04680871176230c4628119024b120c1c184d3207e10b2090c12111a622ec4658bb9117d04860448087022e05f43bd8813108223ec3c7891c823b02240438fcf124640d446741118052079c19a86b5022202d49954111810e23dc48c80b50f1e0aac46340cb805202d203cc70513c501de38389e280af278c38389b68037006c098405380a60c4461780a700a60c440568fcf0a060c5430e861902c201e402b8b5b16ae2d442848121169d015e0658053062202b47e78057066a01da02bc053062202b47e78509014e01e430e81610c3217bc281805717322e0c5bb879d16d9015e0298311015a3f3c2848079014e18740b085030b0e015c08e8b7116d204444fb411d824204745b3405796f62e1402b8b6e8197014c18880ad1f9e142405380790c3a058430c85ef0a061f2c46a80cb0a422dec36d8b8481971c145c3873916fd01e60538053062202b43098199173d01de2a0912c80a7028403b861300a6097c600859900a601dc0ee831b024a01e405085ef04be140c28480cb0c32184c5f18c0117f2081c0958bff03c20b6458441258142097c3098bbc8197184c5ec407980a6077418f80a100f21fe430a828680f3028430e816080a701dc050861d00ee014c06581610a12140c050825f0c3201e45fe8bfa80f302842f7825f0b0e01e45f28bdb0dbe4a5a03cc25f00f2097c0908dd6819701dc0ca86b504be032c418818c8197028430e81610c32097c0ef84ff03f6058412f81ef024a2fdc5e78bdf070a032a092c25f02c207bc092870517a5049612f812500f107be5fa8be5024a2f420efc0a10bde097c0ef8bf517f62f6c5e8858706bd077e12f81f30b0e1c1405085ef04be2fdc5ee835f17a5065603b86b503ba0c6c050825f0a06187430c8161032a2aec5df8bbb176a009c5d8811d870a1e143f7811c832b028403b861d02c21864281825f0a1206bc5628ac915962b040ca8abe831b0634565407784be077418f8c0903ba0c7c03b41dd8142097c0ef8b4703ba2cec30e80ac83bf236405641dd84be02847e780ad0c32140c0478b450a122cfc0908b3c839b3ffc14a41cb822a3f3a0e2c6730585070e327934a829b13ec0a641c185aa3f3a0decd690df106e613e90e6836b13e4643406980d220ca035ca0700d62afc08c8aa48347111425141a185da18ea0cdc61919b506663828ba2832f1c146764195870e032a0c6c707158505de2f885f5028d059e014801881b7057c01480410232003c06d816682d705dc2fe816b19b905de0bb840d028a339a0bbc5f30bee10340b5c14510d5059e1708cbb197d057e1288a8d150a04062fe87f880bf04040c3805e829f)) (q (ReplayFast.packedGroup 6 0x35642ef82231aba355c6a98687020320d40228a5881f74dbc1fb810281eb036c06280191b1e36346aa8d8b07a6185408140db8032036c077c0511b11037631f84ac813f006435b86b90d76085411d916125320954210809e81b717bc2e280c500321adc35c86bb01124d7c06d868d1b4a0f5408183f7042a08ec6cc916100a609545bc87330e6a1f7c3a092371b560dcc85c929925fe358a06dc5c50112031406d83c901ba086c10c8d9901de211c42787df0e7a36549d1800710c503be1e4802f0bde171434f86050c120dec1678523259223a206ec6b70d6a1aec029883516f20114334873a81b7040c1ea83dd1b49034635086ed0b220dec3678d40819317c408040c58b064d5205ec0511b3102ae0288d92811301446ab4019803202ac9b640198d4a1bc466f80ab0d760144044919700320582044c0ef00a202240558231017a089c1168d57001235cc0dd803f07920fbc1f4857903b236546cc8d931b36139c06e836d1ade050407a8152817b02ac35a86b926c9022635a86bb01121a8434f80ef1b3a031405e85c51b2a17a4939821f044a11d423c8d731aae36641918d96817b1ad435d80891b3a02f41bd83c90ff2032400482251aae02ac37786b70de21ad435c86ed0d76036c0de906500be3e2409a8d611ae235bc0bc819f01f6423454d40c98b963652062c1df01a102f635086ed10e61ad435d80891b3a03bc05586ef0d6e1a7c37886b901a24b2409180c50192036c0af8d9b1b3206f4832805f1f1204d47bb8d611ae235bc0bc80fb02d602f46cb8409064e258c2148d92818b031406786a10dda04340e241238d421bb49ad40c98d421a7c35286a308262822055c0ab00a31aec02986b70d6a014490a40ab83de02ac15682b303e2032410f82271ae6355c6ce803f005e43d42e284e10d421a7c9648d952206253c8588d98819307c405586a1032e040c0f980c90246051a0f9c1ef0d4a1bc466f893c83e302ac350822504624c5a0b0c6ef0d6e1bc435a86b90dda1aec09a816082471a8434f810d0bd902ae35a80ab02461bea0efc6a50de20a3c145832c82471ad435b81230a02187a055c1230d6a1adc118822d0c3e138435d80ab00a235cc6ab803f03b30fbc1f481d88157048c11682af0d6e1ad430f86bb242a014c6b98501237e1ad428080ab03c22ca20eccd951b3215446c940ab8d6a14040554123853e1adc35a86b90dda1aec0ec87f903be07bc0f8800f00820abc06d8b2f03e60b6c3db883b0f42099404b81230be222c41bf82e5053a42ca091c1f103b2048a0f9c6bb0d6e1ad40f8804103b207bc1578b2f03c2048e35a86b71a76003c280812283e3077c6ce41ef8d6a493a0efc6b50d7602220ecd2570d6e26fc35081d90dda21cc322862109c217cc0f78db3016619ec23c8daf08b6369c6d6837103e21f843f983ff084a359413581de83e3369c6d78edb15ea0f249b789451b4507be2f98d9d0d6a1aec12f8045063219843b641df8d421bb415a831904be36720eac1d50cc6196c69e41dd83ba34ba0ecc37b0ce636cc0ec925683bb0bfc69841d986f61adc35d81d90cc6196c69e80451b39076635a8dde83ab209469b41c59252190a0b0c76b0379051e6ab8d9907a63652081c10312e2236463881471be225c40b0875512e2140c5b58b810a1200a40a3870503b10586014834302c225c40e290b7028e15fc6f84161878625c40a381610e0a37c45b286710a120eac5c08119189d071608181c5040a304a0e2c1d5028e07143278bc283ab00440a385a9028e25c446c8c4303aa051c6fd81dd0786051c0b082b90b3a24da0eec1d502c2051c4b888d9038a192c4aa8bc70daa19cc77c81dc838b07540a3897111b218840e285ef1df2058433986eb0daa28b40eecb6b03aa2e040ab8c6a83b3313c0ec8a2c838b051c38281610c4207544b88011038a0f0c5b28bcd0b120ae494e8b130caa31243888c610a0614245b58791189d07164b888d902c218640e241d583ce25c20dcc4bf040502d666b80b518b239d20ccc64b0b8226d20cbc615262d06563838af8831b4b2c8c24183946a1c5453e40e5832e33ba02cc05901ca49bc2e140698dc242cc385859104be01a435f86e680d3164412f87030e162a54373802913a601a427d8cc880d30464349405780ae01a20bec0570bb5033602b80cc8287015c38e414180ae1392098c057106504ae02b90a282533e744a08fa6824b0c942b74121863226fa08ec70700dd045e382806e822301bc3838c20820b00ec7b2408980a60222073cc4b17d1035e52b8bd515ae1d5c652406f80522e340658bed222a345c0378c5b0a0a142c62a8cd88197445468b86ff03ce309a037cd1500de1c2c68b406f805229e40298b8d0196336406b8cb30962283c61388d91a1a345403791af0572079c5f6406f8d9a0ef440e884309da01bc0a28d1104822fb206bc509081d032e53c84ff0196341c0148b8d19660e1c97388d9102a34543058d0c81971b544aa40b789de4d0a05accd70bc6096c795408d83f218ba045c029029a04a2023c08b011a0abc02390ab04fd011e37586a718ce0abc8dd802925da1b540ab80e9011a011c7ac86b503ea496c11090070792143428580091b9e400405a80e70ce6002c05b8b9f198633b46008d471a422ee454640b7816e3e143468fb2816f19fc3408f80816b) (ReplayFast.packedGroup 6 0x4161c18102813f19542a0809e8203040c1c18ca081fb3e6c7cb851d1e2d03ee0f082da81e303c408140ef93de12d407740f595c62b0409d8a9c81df27a44f789f313ea0ae4368935681cf30743828c1e802f005c0ff40e1802e053a06fc01704e9037600b86e481b7005c30640d7802e44ba068c01718a5032e00b88ac818b005c3a240bd802e3faa057c01721cd02ae00b81908153005c583409f802e405a04dc017255d022600b81d280ff005c8cf407b802e1aca03ac017106101be12780ae80cb07841d5401f803e00842cf403f807e35d4030403f802e00fc032866d0a7e493432592ae80cb1b84859801700c200fc926853f00ca16d4957406586f6175c03281290205019600b8061007e493429f85b9255d018692685d5098600fe090924c805b005c97c85ae803301bc01680190e0a06bc01f405f8bf2040a013c017004d01462838102806b12140814019803200d40288a2e80bb0e1c081401980be040c02e850d0031017e01a805f13821c3c01a924480bf018402e850900be00a409a8053006a44948e48dc71ffe24ea030c029006a29fa02ec111006b00d400cc01900b900d60f3803480bf045408c8ad680bb344c01a8705019500d608b80350032344a01ac029022e2e2c08b80350a06335408b8a7500ba045c6258bea80bb045c01a8509195d00d601a81030052017427f86d5023a3f3c5748be9002a29bc15c80530b7e0e1c030405d80be0174037406192aa33ea02fcccd0e22335202ec70700523f3c5748be90eae29ba01ac50b0a1a141401a80d700de017c383805d14dd00d6014803480bf1c1c666405d8e0e039a028c71314e900fe3838d00806b14347e740198e0601ba00bc051002e006435a86b91b1200d401f83c900ba36741f883eb1b3236546c980df0d1a117c28984e115ea1f9c84987ad10121c64248842108523584070825500c101761fa8016807f1ea401ac0351b320174081803f07a2365201fc05d0032362400b86b70d6a00fc6ce405d802e01741fa8d9c80bb0f2400c8d89006a366406f8573002e1adc35a868d07d636546c9845f105e124400488090442424c6b9863d0b4617140688d3a806b005c1f880170032362435b86b5006a00fe117861f1ae608a42e2800904164b346b04035802e00d41f38d92806b367408183cd1b29005e02e8019018a02249af8035020600fc00b86b70d3e1a9435c86bb046608e430a80511b321a1c6cf806500ea1ccc39a875f0e82017c6cd916b060a05840bc807b247a064c3268d6104aa026a03dc0510dde1bc437681bd22b201ea02fc46100bd01ee02880090d3e1a946b7830901ee05648da91411b2101d60628017006a022400c810300a201d46cc406580a2040c00c86ef0de21bb41ae836922d6366c230805f0e661e9c54d807b0542358401e825520ae06f202fc05100ca1bbc37886b90dda31fc0988d71034e017c6b781bd23ce00f427081d880c31c54154405d8d6a1aec00c80c5011200d401f8017046601fc19086b50d7626ac37786f10d721bb402e80610379017635b86b90d76017409b81350c9a064c12a81051ac101fe00c935f02060d740288d99054e1eac39b807581fa0bf46c9406194aa1c0c021ca950232332201ac089018a01d401a8da1079e369201ac0c5002e01d46bf801926be0f2437786b70d6a1ae437686bb075a049c6d283d51b5e187c2e2807f257a01846cc803506e6010c22a80a904de46446c28d6d211e41ac473407f8d6e1ad40628daf0c3e17146d280171afe00fc35c8d77259e082c3c98d630fd242e46d5837108ca145427083c680eb005c1e98d7d07a60f641e4803f018a1adc35a80751642187c2e280ab0dde1adc35c86ed0d760eb409392bd00c200d41b980431b2a1154054826f00a604e46c18d6b211e41ac84f4075802e0064119403f803203ba00bc0c5017a01fc00c80c501124d7c03a86b70d6a08ec30f83c9007e3f740288d891ae6360406e80171b3e1884339403f8d6e1ad430f83c90032097c6c48d73007e027c12a82571b0212b4120924e813f44cc39d87ad0032362404f870f055100fe35b86b50c3e097c6b980191b120f2401f825f013f00643478d88807f00fc35b86b50d7626ac69d81e11ec901fe03a80c5003201fc12f8d890446097c6ce80d1042e071c34680db0d421bb404f824b0c89036e35a86b71a761bbc35c86ed0d7645840eb8d9308b20b9204fc6b50ce61dcc6cf407f838e01d435286f10f1501d6044807504aa03d406286bb00fe177c30a82230206048c04f8d9900a60d84524409f8d6a1aec1e98da91b2a1a1c0298a4906ba0c8203fc019018a4d7c06d8daf1b4e4dbc07d85c50d763674029807f0e661cd43ef8741246e218c6d6836b000e42e404f8d6481bb00fc35a86bb0d0e26ac35b8f65135a078439e8d3b101a1c34364407580320314086935f042a03d406d85c50d6e1aec0808daf1b4e49cc9b780fb08be19641bf916112ae35e401f89ad0e661cd43ef8783246e36b485c80dd1b0e01d400b83b703c904062ef86150446040c09181011b520f4c6d84123943a35da080c1030d6e1a8435c86ed0d7604046d28d9908da0f3c0298da127120eb4399873508421f543a088df1ac642e43218dab095a0dc41ff86231b09040635b86b50d760f4c34381011b29043607a80db018a1adc35a86bb1ab6))) (q (q (ReplayFast.packedGroup 6 0xc40078005046a044c0cf8053055e04cc0ab81af0ad2004c2c290a1001a057c08687050119004e7598013000100c60148113033e014c00282af035e15a40998157046a141c09a80951d66004e7498ead09ce0302007c1130a2900161b282ad0052044c0cf8053046a371424f81af000a00a427d8501026a3ac4756820b040a3ad41188dc6800b150415681131b8a127c0098367055e06bc006893d000a0acc00781df023a1aa4358806119fa145412986151041003e61f800f24ca1014018801d0499004e00681131b8a24f40028541055a0acc15788b503ba11dc0d7800f889e1bd461f92650062007401982cd125a0802006c2af0226003402890550226065c15780650bde00340078059022600a40cf805300fe034404a80990f850036089819f00ca00a4029800f00fe194405889d1001a0abc0998013024600343258ddf0b16053c32886f3046a4a0415c87b70f621cac42a84af0c4a0fe404d811d096649f409d409b8c9604da03fc02f001a0abc01482350a7e141c02f89ab02521b1c04d864b0ca2377c0a781390b1604cc08b928105721edc3d8872b10aa12bc312927d07f204740ee893c80cb003c08980650a7e058403f80c9029d01fe089819f00fe00a40298fb90c3608c42d98e131f3e081c7d4407f8a7e01fa0b0c6730193192c03f4065801e044c00682ad0052067c029823500ca213412081e3026a3f7475a80090c3608c46e38ead040a174475880b31d6d0196089814f0ce6003c0208029033e014c03280c8826f00346ef858b029e0abc11a833502660e840098197037a4a0415c87b70f621cac42a862524fa0fe40e781d703ba0644048893c82471c1408d4065855e0192064c29f0052044c11a8867066a0e8405887050d22048c01a81af0c3604d476340b1855e044c82a82b3005206bc09c87c30162026404a40658f660194056c235055e1c149408133022d019611a92810266046a020c1130159003e089800d055e0a7c014819f00a600fc00789d1055e00a4089819f00a608d403280410f6e03ec82a404190764274382816a801f082401f800d046a003c09b81bb008207ac06481e101f608840b087b706fe126c3d0885504ca025c16e84510b76377a09bc23513a200fc82a81e1262a03ea032c13700ca04a2007c03f001e071402e8cca838b00fc4e892fb20a9044e01482350a12143411c802300a617bc30c8a17038a0abc1258112838b00a411c8053142e142401186190bde143411a81c50227044c5eb805d0f3d071612380290472014c50b85090046186428688d9046a092c16c809f0ce6160c1d68113038a3b0475e90891d4d092e08981e120a1091e01485090735090e0e285dc81db03b475a4239835e08e211fcdc7040e3ab211cc50d0a1200a411a813504723aac11d85831d6108ee1088eac847314240148135046a143475685831d6208147ff8dc681db08e47558ead03fa082c6e38eb101da0d1211cc1f91d5908d611a8029035e190211ac509035e067c11a81150a121f0a11ac02916a508b673f8f8104ba3cd2115cfaf0a3a3c6a100c20119fa06ca112c1d10239088e38480e6844303ec94288b0843f08147d8421b8a2a10c4375407d879201f20a4c3c9029108661e483c082070f7c08142158776040a109c3b9020508461e5810284170f440814207879e040a102c3d30205080e1ec810283ff0f7408141fd87aa040a0fdc3d7020507e61e6810283ef0f6c08141f58912040a0f9c3bd020507c62ff810283df146c26340198a5e00620f2c5330031077e203801883bb158c00c41d98ace00620ebc561003105d60ba801882e705cc00c41d58a7a00620e8c5390031073e29b8018833712f400c418d9a0606320a0c19b0281030e0e781d0809f097c0274069818601a20ccc58f0331074e1c6810283a3084c0e8404f80a6013a0e3c3f5114107162d0835083871c5407341c18b1218aa01fc03f0f9106f601f8596837700fc597419f807e4852046c03f0119030601f80c0812b00fc04a4197807e23fa0c8c03f120905ae01f8a5882c300fc172415f807e0d620a7c03f0ee5052601f8606828f00fc67a4141807e338a09dc03f190104e601f8c9e826f00fc59b4129807e3542091c03f1945048601f8cf8823700fc6064117807e3022086c5070206183c46b4107807e301c4608c08807f00fc92640db85620062049c1d503b9018625b8018808b0b1403d403f808a018401f806f872604ca030c9cb008b0184083804480c319b4381806f06f610ec32486e10e16493c099806118162c9c0ed863680df317c022843b0c921b84325870b249e01bc04d8133023614dc6058c15003101be370870b249e213457f4045808a26fa034c0cf00dd01462a0809a808b011409481170b4204342fd80930252048408683810a8e045c1a3806910f220dc06d812302522c6c3368b4300a104360ed810d022e04a40e181db024604a4167859100d221e441b85ab070a040c28382cf0b2201a443c88370b4e1a643d9802903810436014837b0bf601a443c88370f660432049c2af0126022a098c89d003104a62fd8c5f00d221e441b859102421b8492681230902076c292838082471314090c6e1249e045c04f866c822f045c826411d8a5a006208bd24d0632164412f806910f219e421d411192220062022c0290e160112086c6770291) (ReplayFast.packedGroup 6 0x236400d84dd06fe00c428480ed00fe072c0788aeb03ea3ec203fc05300fe03c45788ac9036a2ad203fc11500910146019805111b214245f880330a12142c00d837f0022285c1d384d909aa01fc0a688390cd61fac3828a6d151e0254541407f80fe2a1c0bb8a8c80ff07c444240518066142c01888d90036135428486031ffe0144374861901c2459410e907b04650146019801b1ffe00c4284860311b241ec1cb401b8066006c01885092001006e01980310a16142463a8033003604c428580110a12053403f401b8066142c0a680510c26004401882fb09ae006c38086e90a12180c1228c7503a601fc12f8111043a41ec0ba80cb046501fe237807e80a300cc018850920f60142030c053014202c44224051806600c4284860311b24bb405140418066236497680310a120abc0524031806600c402885470a160044284814d0dd61aa426f8061016e01040d584c1013e026c03fc1d300fe030205bc03300c2151c02880310dd61aa426f850b002214240a690a1013e11bc0648053016200dc7e18fd303ee38aa030c033006205342a380510dd61aa426f919d0682306428580110a12128c21b8959012e061c03080530582029a030c0fd123607dc1038fa6806300cc45386e900a2151c1a081790a160044284814d06ba06ac4aa80c708224b340e38231045e08a40428167097202dc03082a30e5a01d419584a308de09fc32b86210062014c05880371ef63a3c3ca8f8a806300cc13f8509029a11bc309850b06ba02d400480d70062037c08185d101f601947cd41039dc63e8c7bf817d1f4903ee23782110ba201947d740df9f3e3ecc1088fa881af253458a40c78066142c28480c701a301d425140c78066142c02880c703a50326019850b03a5031e01980510a12031c04f81308183030470d8e2b0422388a060c0c1040608147df40c780661424285801100a60534058846f00a201d425180371c5603067e182071f91021e1a0893d06d101460198547068201448b1407f80a602c2028c03300a24bb428586eb1eb21aac0d5834500fe3f740438cfc811b01640368e08810f0a640d489fe80ff00cc285805125da06ac1a286eb0d56151c26a89cd046e06a42dc92f9010e33f2036c0591f4e07fc7d14051806616cc309814d0dd2151c1a084dd12c2135428580110356059c1a2815700fe285c0468051055e089c1b2824b00da0572046c0330a8e0d0426e85b30c261ba426a802d04fa13d48dd80d7033901fe019814d0682151c26e896102ce055c28581ab068a14240d185b30c261ba426a801100a6031c060829500fe03246dc8dc71c12036422f80d1011a00b427a91bb01af0ca406f40d1806603dc00880530dd2076c0288365044e056c00480cd034a0bc4109812a80a301445d240c98066137426a802900a6229c2a3850b029a06744cd81a300fd031e019850b0052014c6ea80c71dc2081c77140c78052014c6ea80c180661374285802900a602240d18294816302c46118a82816315642a78a66815b1c14595409f80c207440a681870356044404d81e4801b0abc12481e90019026e82382ca813311bc7d7409780c2089204ac1f503e6017c081408d9bce3b340ac8ea0811308141ce8eac80ff21fc0c481e508de003e007891b040a3e9478c851d1f4101960728559174d016602c81fd0416383202cc21f1c2101460448232809b3e6470682071f4501060d58ef6807f04641104033a1660014927403188f2105a00cc19b0032076429840138c364d22007c22b1f55003619f9146800b0104089800d035e004c002819f026600c43dc877f046a003a006c1130052274402880050226067c0d7800d1bbe00a40298235009a06f4940905500261ee439882b90ca200fc2c4807f10a600cc0b1850103ed01360028132801b00342a0833501ad0036089802913a2003412084fb022606bc00981bd0067067c20d815f028a00ca006c005035e044c00985690052003404a4031972e06f2009c1130f8500160028113035e1f0a002c0290226067c0298005002646ea002c065022601342a28ddf0a7e00a44e8833f000a067c11a87b70f621ee442a87bd0efe083c01f803107f6023450f834906aa041c27d82b900b100c60188235022205940bf406582260192026c113009a019604f8196809b044c0cf803100520cfc02982352376019400987b9009a1dfc0e7817f041e059401f8019095e025a009c02900262742032c02913a21ec4009404d90a2013401f8065012d0136140804d027e08f46ef814f1fc9025e3dc881709a2332a046c33f030a05fc04b81651d163494198803f0382377a03fc1e1250e03ea02cc05300b2410409040658966332a02cc0530e0a2744063814680671c140a34031835e15b2009c23525020d540de400f830a003682a8099032d0016014811313a2044c0068029033e014c11a800f05724a043d887bd05ce00140898029033e014c009870513b224f42b2847b028e055c0a290410dfa3baa009c005055a00a4089819f00a6279409488b5127a159423d815702be1a0a007c9bd0379001600784fb0226332c0028113032e08d4089819f001a003c01489bd0a02004c40c87bb00a6274411a9281015a046a009c10509a5003e2c18031046a044c014819f00a60abc002813302ae06bc2b48013214216140078ee11baa080c772400f8052)) (q (ReplayFast.packedGroup 6 0xcc36b802900a60b2403d800300724bb402685ad024d000e00280330052014c7d1861d1f62000c2e38fb30b8a14342ca40038066001428680390c3a018401480531f460fdc7d8802f1c1a00ec2d0839f0292211c42787df0e7a000c10c80070022298473f80d324de07b4009818d08d206243564003806600a4029861d1f62143401c8061007616840a4884f0e7a21243b883f7073e05e47d185051c1a02ec05c846b08ca29847d78fab000611bc93c81691e35018600281b6807700cc00280390c3a00a40298fb1005e1434282803b1dca4b2c681926902ae054c3e68faf01b64dfc032403b806605e401c861d0a1600a40298e0d027a0a540c98f7713da39fc21080d50076463c008405f9f323ec40fc8fa280b703fc8f2814d1f1100e600291e1006600e4173802900a614349768d75259a08a41188f351cfe00240d88f80807300cc074802900a6012c281850d02ae35d477b92cd010a0d147728f351d6200e47cc806701ee15e47d781a71f4607e41b6846b1f6208a411880091b9e06fc0a1404b800a4782024c0051389011e0028db6806f1424019401b800a088a00cc50d00650056309821a801f001408a85d30c4e160c33d8eb1030208c4018400d8a0600ca005cc17000b00cc01b8019000a0464006861d001600a4007813500a63ad400a80510d1619f43448ea51d6e3ac415680b2800b005400292d90e220056019800d01f201bc0058037001e005452f8ca717b61d5c56e4015802a00145f8401580de00141718033002a003401b80f9000a1d5c67040158066002c014800d00a600dc08c80f900de2b244d88ae4801b0014005801500fe00cc002800f267618640c7800f000a42d40198029001e002c002801505ee4cec2f7806f00a200dc02e84d3102a20ec34a8dcd003628945018a9105720cfc157800d0f0e40040ed8ba48037003c014800b002a0bdc26988190f761e0401b806f00a6043c5cb88e502ca2c2c0848c04802b1c140198019000a003c99d8619001600a44fe801b002a063a00dc00500a21c446914019801e001485a401580ba2aa2005c0190e0a011c00c81af00ea002c014800f009200543c68a830672014c00d805a80931c4400c404780321c44019804701f2079c0d78037001e00546728bf718962a0a023c7050031010e04d846f03aa05cc19786b103c9006600781af216a06bc014801900a62fc200cc033035e003c02385112676079c0d580370092010c00c84b30e0e2fd454092d3101e236430c8d2124b2346a00cc1d502e6012c00c4043835e003c0238075001600dc0148d2b0202010c65080e300b73ac42c28f98809300cc0d7800f0a22079c03a81ab006e0c34024805b0e0e302c81c8a9480b7003c01b802917ea323454082b9020a006c4724049868207540b9801906ae093c1984047806606bc07c8ce10066016c0148049008e014c0a580a6809300cc94d805b0dd61aac0f381af00ea0d04186806900c20e5c1b2832f065a05bc02f816d104e204c024406180660c3402d86eb0d5606bc03a83eb01020664024880f1046017c04e80330dd61aac186806903ce0d041b48dcb11c242aa02fc16502e642ec81885591a55016e30e8032809312c401b800f25a63d8c815402d8c3200ca005c03300920fbc97683f1253606bc02f8c0f072e0d94016818b0dd61aa407c89590682276c238811d08ea016c0b286bd0d560d741968fdd0016002407280650e5e0d347c8405f835e01d202dc02d012201241f883ef00b6127424a82ad00c6021a02dc033005200b40c5804907de1bac35586a901f206bc4ac92ed02ae0fc494d89db181e11c41cb811d06ca01847ee8cfc805b00cc02483ef0dd600b42a48341035e016c4ed402d806601241f786eb035e4bb41f8929b068200a460c805f13b602f430b8449033a00b40dc828c80bf00cc02483ef0dd60d0402dc6ab065e00cc067804907de4bb41f8929b03520e5a024c1af01a1010645782d3080100de01480051f9d00c66e382051d5900b6014800f23ed006e03b8fce80230354530400f801e00c400d801100b64a92008c00f003600c419f858d1261003e019814d0a16006c02884d909ba0dfc01880110a1200b419f84f50092163410791fd1572010404585ef202a3ffc12287fb012e49940078053142e00dc05880ef1d8a3a3c0bd8f1e80930124019405191b200ca016c033005a0126018850b0a1231d2016c0330062142c008802d0092017c0288a03160a0454550405f940600cc018850b002205345858b1d160a1d5c5504049805a01240198509082a00cc00d84dd0a1614240a680ad03ea055c0e64049806600b4018850900a201c402481150e0a2a8a016c03303ce00b2028c03304be0534285801b09ba3ac47568167040a10446e340498066142c00885091f9d00b601988d900361374018850b002214240288053005a186407680491f9e045457581f51f62017c0ca40498092045403fc89515d500b601980510a160044029814d003623641bf803100fe17bc0168095011e2e7c5c281f3028a055c7714095812a2fec578875719d102560da92fb022a2b22016c03300a201fc374850b0022014c0a6801b11b2136426e84d506fe00c4284809515d607d47d1802d1e6a1e240f980f5155902562f780531f9e04547588ead25f607d42f5814080ff00cc285801100a6) (q (ReplayFast.packedGroup 6 0x5c1bf8014802f005c382800500ce002c0348029008e108400d80270105006e00280330bde097c00e811900364bec698401d804e2a1a00dc00504be00fc0374017801e002c002806900ce097c01480171a8e2a5469e8b35007e2eaa00bc00500ce005c0628672802f001412f800b009201a4033800d003200a406280171f3e17947d48eb702e204643898024802f00140348067004e024a007c01b017a012400280670036005c339800f001601a401985ef001a006400f801d0126166c41e8817004244ec14940219932328432d8c9c8037003c0058005009201a401b801904be00a409a89fd00360eb4755801f80ba0df200dc005009200dc007802913fa04d4005800d007a180403480330032097c2a08655003e0082007c049006e00a400d800f0caa18cc024800b000a003c00c800d0a82007c01b8069005204d401e86010066097c010ceab024e0084011c03100fe000a010c3e700a9007e0148005006e04d403480330032097c02e8ab1047e4b34118822f04520004004400f805201240028037026a002c03480670066006412f801f048601740828c9315a6003c5b6401f809200640028069006e0eb4014813504be18cc755401b80160014024806900ce00cc2f7800d0032005c339801b00ba007405e8039003e161c33186610f2233c200fc0e50962018a00ec005006e006412f8f9f017a0eb200dc049000a019c00b8673001601a401b800d0032097c04980bd075a3e7c0828c91190607cc7d4400b809200dc0054011800a097c00c80330052004400ac07f03a5001e00280290066006412f92cd046208bc1148009000e016c0004013800a037427788608003001412f82e71d4a08340004007800a00f4365886100890016003800500260134006814d002a054409380770052000c02f81d2800f004c01d802d000d00560028157001a012a009c157000b01240428015006e00a400286410025001601b8029002a007c4fe8005001a006400d8015003a3e3a00dc58103e6006a00fc005005200dc00a81351d5200760328080800b00a401b8015000a04d400c801301da3a4c00e80310b06000a00ed2cd000208bc11882291d423a9427b8008802715cc053802d002500164fe806b069601b400280790015005601b8019010a008400a802d2702007410e829b003d00760148019002a00b400e8021006e4e041d680bd22c206b41198051003f00a400c858300060054016801d010a0084008803727020eb405e916111a200ac011801f004e031403a80930112384a015c07110de1d4a011c01900520ccc50b8023040a37a470282d31b91008e7c78eb905a63ce200ac01d0046160c0454013806e003400c802900a6013c0178a170016004c258805d0eba288c18780148043160c00c801d0052021c0e9401f80a6013c03a8035004e294c015834b143500767ff8019005200740298573014e00b450b8013006e0034017800b00ba08bc2bc90a10081007600c800d010a4b342088543006e015c7ff80ab0676160c8098d75035a000c00e80210e5a02340b9807d00e221bc47a832903de273413f80b5008600b403d801f018a18d44a6884a80af3ffc00c8085259a05e42c185791aea06b4850800300ae01ca042c037001a006471d4057842207ec7718e7b1f4a3e9c0d280d90fa61184114873f00ae0022039c073001a00647708eab1e620214047820b01ca3e7410a8229019a0022047c0191dc23e6c2738084811b3e341088f8e8117006404640398116198432e87130071022e64d8ca10cc6325a03ec07d0e95015602a81c90f4502167ca83451c11018e9458062805f00bc042870517ce0c3c5c34085805e02145f2408780a60182042c30f1709017e029804f142e07d402f4083965a02f46494005800a03aa040c005036501fe00280f2809f0014027407d800a030a03bc005075101d600283a280674bb40194071800a0c92037c00505d101b6002865e80d31d5401940678b9a00ca032c0052471018e0028c3c80c300145ca405f800a047a02cd2f500650146002918c809b141401940438dd200ca01ec6d7006500ee36a80328073001461a402f800a039a015c005145500960028b5c802b001451a40078dd600ca001c0050052001c0278713000a001c014804f00062e3a009c00504be4ca4519400780660014003850d23c200cc00389a900660014003850d0a0a004c09281b71e0e0cec02140138066001c30e83f71f46143428280131c1a000c0148faf002a036c39081551d623b9401e81a709ce04bc03e401580660014003850d036d001e0028033000600a40038eb1005600940db8503002a02fc7d140258066009402f8619004a017c0e9822f004a000c0158f990486184402f92cd046208b482840258056001c7588fff1c1a00f40198fff1c1a05e4001802f0c320eb42108039004a39fa01cc44d015d00be7ff806d1c1900560198503002900ae019800500a23e8c2848003005607cc0c1402b800a053400181c314cd004e00180b10131001e0148fa3000e004485081d280231c8400885e4800f428402c40038052014c01c8e0d0006001c14a804d0e421794036801180661ba42d680a8800f00cc0148053000e140c0a680610072000c026801100ea0eb2008c0330052014c00180391c1a186403640078066054c0ab802b0216001c2848082800f) (ReplayFast.packedGroup 3 0x1240018001000e0042001c00b0052018408c80468003012400c800500d200dc00083ad0016019c12f8eab00ba0414622801f0476324c330800303423ada000c00f00920014033803d001a0004339812d22ba19ec10b89828003001412f800d000200a40248037026a00243208eb6801300a40248005006e04d4033801904be24e40114001805201240028037026a003c03380330032097c9668231045e08a4004800113ce24e41cc400d800a0124019801504523ffc009800d0d960162006c019259a1504006802900b6479c23e819c802b0124002801904be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31233 : (runProg 6 (evenMask 217) (s31233,get4 s31233 0) p31233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h23 h64 h76 h79 h80 h84 h92 h93 h99 h108 h120 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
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
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31233 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z910,(R Z4777 u76 76),Z910,Z910⟩,⟨Z1895,(R Z5500 u120 120),Z1895,Z1895⟩,⟨Z2680,(R Z6832 u99 99),Z2680,Z2680⟩⟩,⟨⟨(R u84 Z183 84),Z3868,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1124,(R (R Z4886 u76 76) u120 120),Z1124,Z1124⟩,⟨Z2038,Z5715,Z2038,Z2038⟩,⟨Z2885,(R Z6999 u92 92),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z418 65),Z4290,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1386,(R Z5056 u127 127),Z1386,Z1386⟩,⟨(R u108 Z2273 108),(R Z5820 u120 120),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3231,(R Z7276 u99 99),Z3231,Z3231⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4570,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1720,Z5382,Z1720,Z1720⟩,⟨(R u80 Z2495 80),(R Z6454 u92 92),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3458,(R Z7692 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z999 84),(R Z4807 u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1924,Z5625,Z1924,Z1924⟩,⟨Z2719,(R Z6864 u99 99),Z2719,Z2719⟩⟩,⟨⟨Z272,(R Z4014 u76 76),Z272,Z272⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z4934 u120 120),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨Z2074,(R (R Z5751 u120 120) u127 127),Z2074,Z2074⟩,⟨(R u121 Z2951 121),(R Z7085 u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z464,Z4342,Z464,Z464⟩,⟨Z1413,Z5285,Z1413,Z1413⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5844 u120 120),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3322,(R Z7491 u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z719 7),(R Z4619 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1752,Z5410,Z1752,Z1752⟩,⟨Z2560,Z6610,Z2560,Z2560⟩,⟨Z3531,(R (R Z7748 u92 92) u99 99),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3784,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1044 u23 23) u29 29),(R Z4843 u76 76),(R (R Z1044 u23 23) u29 29),(R (R Z1044 u23 23) u29 29)⟩,⟨Z1960,(R (R Z5651 u120 120) u127 127),Z1960,Z1960⟩,⟨Z2764,Z6892,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z319 71),Z4074,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1270 121),Z4957,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),(R Z5778 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3020 57),Z7151,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z499,Z4474,Z499,Z499⟩,⟨(R u126 Z1542 126),Z5319,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2388 126),Z5864,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3373,Z7556,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z817 1),Z4687,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,(R Z5442 u127 127),Z1788,Z1788⟩,⟨Z2611,Z6726,Z2611,Z2611⟩,⟨Z3581,(R Z7801 u99 99),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4866 u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R Z5692 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2830,(R Z6949 u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z361 71),Z4239,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1337 u92 92),(R Z5020 u127 127),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2189,(R Z5799 u120 120),Z2189,Z2189⟩,⟨Z3071,(R Z7249 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R (R Z569 u16 16) u44 44),Z4506,(R (R Z569 u16 16) u44 44),(R (R Z569 u16 16) u44 44)⟩,⟨(R u64 Z1624 64),Z5355,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2428,(R Z6062 u92 92),Z2428,Z2428⟩,⟨Z3424,(R Z7613 u99 99),Z3424,Z3424⟩⟩,⟨⟨Z882,(R Z4730 u127 127),Z882,Z882⟩,⟨(R Z1844 u44 44),Z5475,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2652,Z6763,Z2652,Z2652⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3691,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z938 u20 20) u23 23),(R Z4787 u76 76),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1900,(R Z5506 u120 120),Z1900,Z1900⟩,⟨(R Z2691 u20 20),(R (R Z6841 u92 92) u99 99),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3915,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1128,(R Z4892 u76 76),Z1128,Z1128⟩,⟨Z2047,Z5730,Z2047,Z2047⟩,⟨(R u64 Z2895 64),(R Z7017 u99 99),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4303 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1391 u92 92),Z5217,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u108 Z2280 108),Z5828,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7284,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u80 Z680 80),Z4583,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1729,Z5390,Z1729,Z1729⟩,⟨(R u57 Z2512 57),(R Z6494 u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3498,(R Z7713 u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3738,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1006 84),(R Z4826 u76 76),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1937,Z5634,Z1937,Z1937⟩,⟨(R (R Z2743 u54 54) u61 61),Z6869,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z293,(R Z4023 u76 76),Z293,Z293⟩,⟨(R Z1208 u20 20),Z4940,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2080 u120 120),Z5759,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2956 121),(R Z7128 u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z483,(R Z4358 u120 120),Z483,Z483⟩,⟨(R u93 Z1485 93),Z5296,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2332,(R Z5850 u120 120),Z2332,Z2332⟩,⟨Z3326,Z7510,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z725 7),Z4650,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1756,(R Z5415 u120 120),Z1756,Z1756⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6650 u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3546,(R (R Z7753 u92 92) u99 99),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1056,(R Z4849 u76 76),Z1056,Z1056⟩,⟨Z1966,(R Z5662 u127 127),Z1966,Z1966⟩,⟨(R Z2771 u125 125),Z6896,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4086,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),(R Z4963 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2136,(R (R Z5787 u120 120) u127 127),Z2136,Z2136⟩,⟨(R u57 Z3030 57),(R Z7178 u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z515,Z4486,Z515,Z515⟩,⟨Z1553,(R Z5324 u120 120),Z1553,Z1553⟩,⟨(R u126 Z2394 126),(R Z5868 u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3380,(R Z7589 u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z843 65),(R Z4699 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R Z5451 u120 120),Z1818,Z1818⟩,⟨Z2620,Z6739,Z2620,Z2620⟩,⟨Z3608,(R Z7824 u99 99),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3830,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1104,(R Z4870 u76 76),Z1104,Z1104⟩,⟨(R u7 Z1993 7),(R Z5697 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2849 u23 23),Z6974,(R Z2849 u23 23),(R Z2849 u23 23)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4254,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1343,Z5029,Z1343,Z1343⟩,⟨(R Z2210 u44 44),(R Z5804 u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u108 Z3105 108),(R Z7255 u92 92),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z621,Z4515,Z621,Z621⟩,⟨(R (R Z1654 u92 92) u128 128),Z5364,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R Z2449 u79 79),(R Z6130 u92 92),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3430,(R Z7633 u92 92),Z3430,Z3430⟩⟩,⟨⟨(R u84 Z891 84),(R Z4736 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u108 Z1858 108),Z5481,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2663 u99 99),Z6797,(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z944 84),(R Z4794 u76 76),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1909,(R Z5595 u120 120),Z1909,Z1909⟩,⟨Z2700,(R Z6846 u92 92),Z2700,Z2700⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3983 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z4898 u76 76) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2055,Z5738,Z2055,Z2055⟩,⟨(R Z2901 u54 54),Z7040,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨Z436,Z4318,Z436,Z436⟩,⟨Z1397,(R Z5244 u120 120),Z1397,Z1397⟩,⟨(R u108 (R Z2290 u76 76) 108),(R Z5834 u127 127),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7314,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z687,Z4594,Z687,Z687⟩,⟨Z1735,(R Z5400 u120 120),Z1735,Z1735⟩,⟨(R u121 Z2541 121),(R Z6534 u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3505,(R Z7738 u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1015 84),(R Z4831 u76 76),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5640 u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2748,Z6881,Z2748,Z2748⟩⟩,⟨⟨Z297,(R (R Z4038 u76 76) u120 120),Z297,Z297⟩,⟨Z1222,Z4946,Z1222,Z1222⟩,⟨(R u57 Z2086 57),Z5766,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),(R Z7132 u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z487 u76 76),Z4434,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5305,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R Z2345 u125 125),(R Z5854 u120 120),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3337,(R Z7523 u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z804 80),(R Z4662 u120 120),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1761,Z5432,Z1761,Z1761⟩,⟨Z2596,Z6686,Z2596,Z2596⟩,⟨Z3563,(R Z7761 u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3801,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1067 93),(R Z4857 u76 76),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1972,(R Z5677 u120 120),Z1972,Z1972⟩,⟨(R u126 Z2815 126),Z6909,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4111 u120 120),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1290,Z4997,Z1290,Z1290⟩,⟨(R (R Z2161 u46 46) u58 58),Z5791,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),Z7207,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4492,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R Z1578 u23 23),Z5343,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨Z2407,(R (R Z5872 u120 120) u127 127),Z2407,Z2407⟩,⟨Z3386,(R Z7594 u92 92),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z851 65),Z4715,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1824,(R Z5461 u120 120),Z1824,Z1824⟩,⟨Z2632,Z6745,Z2632,Z2632⟩,⟨Z3612,Z7834,Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3839,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1109,(R Z4877 u76 76),Z1109,Z1109⟩,⟨(R u71 Z2007 71),(R Z5701 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2864,Z6979,Z2864,Z2864⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4271,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1358,(R Z5044 u120 120),Z1358,Z1358⟩,⟨(R u108 Z2221 108),(R Z5811 u120 120),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u126 Z3206 126),Z7263,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z632,Z4539,Z632,Z632⟩,⟨(R u1 Z1672 1),Z5373,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6254 u92 92),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3443,(R Z7647 u92 92),Z3443,Z3443⟩⟩,⟨⟨Z899,(R Z4743 u76 76),Z899,Z899⟩,⟨(R u108 Z1862 108),Z5489,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2667,(R Z6811 u99 99),Z2667,Z2667⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z950 84),(R Z4801 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1920,(R Z5616 u127 127),Z1920,Z1920⟩,⟨(R u84 Z2707 84),Z6858,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z267,(R Z4002 u76 76),Z267,Z267⟩,⟨(R u71 Z1172 71),Z4921,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2061,(R Z5746 u127 127),Z2061,Z2061⟩,⟨(R u57 Z2946 57),(R Z7046 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z456,Z4331,Z456,Z456⟩,⟨Z1404,(R Z5267 u127 127),Z1404,Z1404⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5838,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3318,(R (R Z7355 u92 92) u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z692 80),(R Z4610 u120 120),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1741,(R Z5405 u120 120),Z1741,Z1741⟩,⟨(R u121 Z2548 121),(R Z6550 u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3521,(R Z7743 u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3778,Z35,Z35⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z4837 u76 76) u127 127),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1954,(R Z5646 u127 127),Z1954,Z1954⟩,⟨Z2755,Z6888,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z306 7),Z4055,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1239 57),(R Z4951 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2117 121),(R Z5773 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7138 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z491,(R Z4466 u127 127),Z491,Z491⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5314,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u126 Z2380 126),(R Z5859 u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3355,(R Z7532 u99 99),Z3355,Z3355⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R Z4670 u127 127),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1767,Z5436,Z1767,Z1767⟩,⟨Z2605,(R Z6721 u92 92),Z2605,Z2605⟩,⟨Z3569,(R Z7768 u92 92),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3809,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,(R Z4861 u76 76),Z1079,Z1079⟩,⟨Z1976,(R Z5684 u120 120),Z1976,Z1976⟩,⟨Z2825,Z6920,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z338 7),Z4211,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5015,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u108 Z2173 108),(R Z5795 u127 127),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u121 Z3058 121),Z7222,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z548,Z4499,Z548,Z548⟩,⟨(R u93 Z1590 93),Z5347,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2413,Z6010,Z2413,Z2413⟩,⟨Z3413,Z7602,Z3413,Z3413⟩⟩,⟨⟨Z859,(R Z4724 u120 120),Z859,Z859⟩,⟨Z1831,Z5468,Z1831,Z1831⟩,⟨Z2640,Z6756,Z2640,Z2640⟩,Z3633⟩⟩,⟨⟨⟨Z163,Z3859,Z163,Z163⟩,⟨Z1118,(R (R Z4882 u76 76) u127 127),Z1118,Z1118⟩,⟨(R u71 Z2019 71),(R (R Z5706 u120 120) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z6993 u92 92),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4278,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1379,(R Z5050 u127 127),Z1379,Z1379⟩,⟨(R Z2241 u99 99),(R Z5816 u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7269,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z652,Z4555,Z652,Z652⟩,⟨(R u65 Z1703 65),Z5377,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 (R u80 Z2487 80) 108),Z6394,(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,⟨Z3449,Z7676,Z3449,Z3449⟩⟩,⟨⟨(R u84 Z904 84),(R Z4749 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1871,Z5494,Z1871,Z1871⟩,⟨Z2672,Z6823,Z2672,Z2672⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3679,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z915,(R (R Z4781 u76 76) u120 120),Z915,Z915⟩,⟨Z1897,(R Z5502 u127 127),Z1897,Z1897⟩,⟨Z2683,Z6834,Z2683,Z2683⟩⟩,⟨⟨(R u84 Z186 84),Z3875,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1125,(R (R Z4888 u76 76) u127 127),Z1125,Z1125⟩,⟨Z2041,Z5719,Z2041,Z2041⟩,⟨(R u64 Z2886 64),(R Z7000 u92 92),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4291,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1388 u92 92),Z5198,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u108 Z2274 108),Z5821,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7277 u99 99),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4575,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1723,Z5384,Z1723,Z1723⟩,⟨(R u108 (R u80 Z2498 80) 108),(R Z6466 u99 99),(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,⟨Z3489,(R Z7695 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1000 84),(R Z4808 u76 76),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1925,(R Z5629 u120 120),Z1925,Z1925⟩,⟨Z2735,(R Z6866 u99 99),Z2735,Z2735⟩⟩,⟨⟨Z287,(R Z4015 u76 76),Z287,Z287⟩,⟨(R (R Z1204 u20 20) u23 23),(R Z4936 u127 127),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R Z2077 u120 120),(R Z5752 u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2952 121),(R Z7097 u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z472,Z4343,Z472,Z472⟩,⟨(R Z1415 u20 20),Z5292,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5846 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3323,Z7492,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z720 7),Z4622,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1753,(R Z5411 u127 127),Z1753,Z1753⟩,⟨Z2576,Z6622,Z2576,Z2576⟩,⟨Z3533,(R (R Z7749 u92 92) u99 99),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3786,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1046 u23 23),(R (R Z4846 u76 76) u120 120),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1961,(R Z5652 u127 127),Z1961,Z1961⟩,⟨(R Z2766 u125 125),Z6893,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4075,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1271 121),Z4959,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),(R Z5780 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3021 57),(R Z7156 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z500,Z4475,Z500,Z500⟩,⟨(R u126 Z1544 126),Z5320,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2390 126),(R Z5865 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3375,(R Z7568 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z819 1),(R Z4690 u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1789,Z5446,Z1789,Z1789⟩,⟨Z2612,Z6731,Z2612,Z2612⟩,⟨Z3582,Z7809,Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z88,Z3824,Z88,Z88⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4867 u76 76) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z5693,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2836,Z6957,Z2836,Z2836⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4243 u120 120),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1339,Z5023,Z1339,Z1339⟩,⟨Z2200,Z5800,Z2200,Z2200⟩,⟨(R u64 Z3076 64),(R (R Z7250 u92 92) u99 99),(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨(R (R Z572 u16 16) u44 44),Z4507,(R (R Z572 u16 16) u44 44),(R (R Z572 u16 16) u44 44)⟩,⟨(R u80 Z1635 80),(R Z5360 u120 120),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2429,Z6082,Z2429,Z2429⟩,⟨Z3425,(R Z7615 u99 99),Z3425,Z3425⟩⟩,⟨⟨(R Z885 u20 20),(R Z4731 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u108 Z1855 108),Z5476,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2657,(R Z6769 u92 92),Z2657,Z2657⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3694,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z940 u20 20) u23 23),(R Z4790 u76 76),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1902,(R (R Z5507 u120 120) u127 127),Z1902,Z1902⟩,⟨Z2694,(R Z6842 u92 92),Z2694,Z2694⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3927,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z4893 u76 76) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2050,Z5734,Z2050,Z2050⟩,⟨(R u64 Z2896 64),Z7024,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4306,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1392 u92 92),(R Z5219 u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u108 Z2282 108),(R Z5829 u120 120),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7286,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u80 Z682 80),(R Z4586 u127 127),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1730,(R Z5394 u120 120),Z1730,Z1730⟩,⟨(R u57 Z2518 57),(R Z6506 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3500,Z7724,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1008 84),(R Z4827 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5635 u120 120),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6875,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z294,(R Z4026 u76 76),Z294,Z294⟩,⟨Z1210,Z4941,Z1210,Z1210⟩,⟨(R Z2081 u120 120),Z5761,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2957 121),(R Z7129 u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z484,(R Z4359 u120 120),Z484,Z484⟩,⟨(R u93 Z1487 93),(R Z5297 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2336,(R (R Z5851 u120 120) u127 127),Z2336,Z2336⟩,⟨Z3327,(R Z7512 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u80 Z798 80),Z4651,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1757,(R (R Z5416 u120 120) u127 127),Z1757,Z1757⟩,⟨(R (R Z2586 u54 54) u58 58),Z6654,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3547,(R Z7754 u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3795,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1058 93),(R Z4852 u76 76),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1968,Z5665,Z1968,Z1968⟩,⟨(R u126 Z2803 126),Z6898,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4087,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z4965 u127 127),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2145,(R Z5788 u127 127),Z2145,Z2145⟩,⟨(R u57 Z3031 57),Z7202,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z517,Z4487,Z517,Z517⟩,⟨Z1560,(R Z5326 u127 127),Z1560,Z1560⟩,⟨Z2401,(R Z5869 u120 120),Z2401,Z2401⟩,⟨Z3382,(R (R Z7590 u92 92) u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z845 65),(R Z4706 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,Z5452,Z1819,Z1819⟩,⟨Z2623,Z6740,Z2623,Z2623⟩,⟨Z3609,(R Z7825 u99 99),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3833,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R (R Z4873 u76 76) u120 120),Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z5698,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2850 u23 23),(R Z6975 u99 99),(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨(R u71 Z366 71),Z4255,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1346,(R Z5039 u120 120),Z1346,Z1346⟩,⟨(R Z2212 u44 44),(R Z5806 u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z7256 u92 92),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R Z623 u29 29),Z4519,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1659,Z5366,Z1659,Z1659⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6142 u99 99),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3433,Z7637,Z3433,Z3433⟩⟩,⟨⟨(R u84 Z892 84),(R Z4738 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u108 Z1859 108),(R Z5485 u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2664 u99 99),(R Z6808 u92 92),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z945 84),(R (R Z4796 u76 76) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1911,(R Z5597 u127 127),Z1911,Z1911⟩,⟨(R u84 Z2701 84),(R Z6847 u92 92),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3986 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z4901 u76 76) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2056,(R Z5740 u120 120),Z2056,Z2056⟩,⟨(R u57 Z2940 57),(R Z7043 u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,Z4322,Z440,Z440⟩,⟨Z1398,(R Z5257 u127 127),Z1398,Z1398⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z5835 u120 120),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7322 u92 92),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u80 Z689 80),Z4595,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1736,Z5401,Z1736,Z1736⟩,⟨(R u121 Z2542 121),(R Z6538 u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3506,(R Z7739 u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z4832 u76 76),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1951,(R Z5642 u127 127),Z1951,Z1951⟩,⟨Z2749,Z6884,Z2749,Z2749⟩⟩,⟨⟨Z298,(R (R Z4039 u76 76) u120 120),Z298,Z298⟩,⟨(R u84 Z1225 84),Z4947,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2089 57),(R Z5767 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7134 u92 92),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4458 u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5310 u120 120),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R Z2346 u125 125),Z5855,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3351,(R (R Z7524 u92 92) u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),(R Z4663 u120 120),(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨Z1762,Z5433,Z1762,Z1762⟩,⟨Z2598,Z6710,Z2598,Z2598⟩,⟨Z3564,(R Z7762 u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3805,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1072,(R (R Z4858 u76 76) u127 127),Z1072,Z1072⟩,⟨Z1973,(R Z5679 u127 127),Z1973,Z1973⟩,⟨(R u126 Z2816 126),Z6911,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z334,(R Z4119 u127 127),Z334,Z334⟩,⟨Z1302,Z5006,Z1302,Z1302⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5792,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3046 121),(R Z7217 u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4494,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R (R Z1579 u23 23) u29 29),Z5344,(R (R Z1579 u23 23) u29 29),(R (R Z1579 u23 23) u29 29)⟩,⟨Z2408,Z5974,Z2408,Z2408⟩,⟨Z3388,(R Z7595 u92 92),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z853 65),(R Z4719 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,(R Z5463 u127 127),Z1825,Z1825⟩,⟨Z2633,Z6751,Z2633,Z2633⟩,⟨Z3613,Z7846,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3840,Z141,Z141⟩,⟨Z1112,(R Z4878 u76 76),Z1112,Z1112⟩,⟨(R u71 Z2012 71),(R Z5702 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2872 u120 120) u127 127),Z6980,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4272,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1363,(R Z5046 u127 127),Z1363,Z1363⟩,⟨(R u108 Z2222 108),(R Z5813 u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u126 Z3207 126),(R Z7265 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4543 u120 120),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1692 65),Z5374,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,(R Z6362 u92 92),Z2454,Z2454⟩,⟨Z3445,(R Z7650 u92 92),Z3445,Z3445⟩⟩,⟨⟨(R u84 Z901 84),(R Z4745 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1863,Z5490,Z1863,Z1863⟩,⟨Z2668,Z6813,Z2668,Z2668⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z952 84),(R Z4802 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1921,Z5618,Z1921,Z1921⟩,⟨(R u84 Z2708 84),Z6860,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨Z268,(R Z4007 u76 76),Z268,Z268⟩,⟨(R u71 Z1174 71),Z4927,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2067,(R Z5747 u120 120),Z2067,Z2067⟩,⟨(R u57 Z2947 57),Z7048,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z459,Z4334,Z459,Z459⟩,⟨Z1406,Z5270,Z1406,Z1406⟩,⟨Z2295,(R Z5840 u120 120),Z2295,Z2295⟩,⟨Z3319,(R Z7357 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z693 80),(R Z4611 u120 120),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1743,Z5406,Z1743,Z1743⟩,⟨(R u121 Z2550 121),(R Z6558 u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3524,(R Z7745 u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3780,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z4838 u76 76),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1955,(R Z5647 u120 120),Z1955,Z1955⟩,⟨Z2757,Z6889,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z315 7),Z4059,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1244 57),Z4953,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2119 121),Z5774,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7145 u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4467 u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5315,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u126 Z2382 126),(R Z5860 u120 120),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3357,Z7533,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),(R Z4671 u127 127),(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨Z1768,Z5437,Z1768,Z1768⟩,⟨Z2607,Z6723,Z2607,Z2607⟩,⟨Z3570,(R Z7780 u99 99),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R Z4862 u76 76),Z1082,Z1082⟩,⟨Z1977,(R Z5686 u127 127),Z1977,Z1977⟩,⟨Z2826,(R Z6925 u99 99),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z340 7),Z4215,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5016,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u108 Z2175 108),Z5796,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u121 Z3059 121),Z7224,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z549,(R Z4502 u120 120),Z549,Z549⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5349 u120 120),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2418,Z6022,Z2418,Z2418⟩,⟨Z3415,Z7603,Z3415,Z3415⟩⟩,⟨⟨Z864,(R (R Z4726 u120 120) u127 127),Z864,Z864⟩,⟨Z1834,(R Z5470 u120 120),Z1834,Z1834⟩,⟨Z2643,(R Z6757 u99 99),Z2643,Z2643⟩,Z3635⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3861,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1119,(R Z4883 u76 76),Z1119,Z1119⟩,⟨(R u71 Z2023 71),(R Z5707 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6994 u92 92) u99 99),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4279,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,(R Z5051 u120 120),Z1381,Z1381⟩,⟨(R u108 Z2269 108),Z5817,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u64 Z3219 64),Z7271,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z657,Z4559,Z657,Z657⟩,⟨(R u65 Z1704 65),(R Z5379 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u80 Z2489 80),(R Z6410 u92 92),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3454,Z7679,Z3454,Z3454⟩⟩,⟨⟨(R u84 Z905 84),(R (R Z4750 u76 76) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1879,(R Z5496 u120 120),Z1879,Z1879⟩,⟨Z2674,Z6824,Z2674,Z2674⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,(R (R Z4783 u76 76) u127 127),Z917,Z917⟩,⟨Z1898,(R Z5503 u120 120),Z1898,Z1898⟩,⟨(R Z2689 u20 20),(R Z6839 u92 92),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R Z189 u76 76),Z3881,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1126,(R Z4889 u76 76),Z1126,Z1126⟩,⟨Z2042,Z5723,Z2042,Z2042⟩,⟨(R u64 Z2887 64),Z7003,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4294,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1389 u92 92),(R Z5205 u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u108 Z2276 108),(R Z5822 u127 127),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7278,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4578 u120 120),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1724,(R Z5387 u120 120),Z1724,Z1724⟩,⟨Z2507,Z6474,Z2507,Z2507⟩,⟨Z3491,(R Z7696 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1002 84),(R (R Z4810 u76 76) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1928,Z5630,Z1928,Z1928⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6867 u99 99),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z288,(R Z4019 u76 76),Z288,Z288⟩,⟨(R (R Z1205 u20 20) u23 23),Z4937,(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨Z2078,Z5753,Z2078,Z2078⟩,⟨(R u121 Z2953 121),(R Z7118 u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z473,Z4346,Z473,Z473⟩,⟨(R Z1416 u20 20),Z5294,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5847 u120 120),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3324,(R Z7502 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z722 7),Z4623,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1754,(R Z5412 u120 120),Z1754,Z1754⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6634 u99 99),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3534,(R (R Z7751 u92 92) u99 99),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3789,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1049 u23 23) u29 29),(R Z4847 u76 76),(R (R Z1049 u23 23) u29 29),(R (R Z1049 u23 23) u29 29)⟩,⟨Z1962,Z5658,Z1962,Z1962⟩,⟨(R Z2767 u125 125),(R Z6894 u99 99),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4079,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z4960,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u121 Z2128 121),Z5781,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),Z7164,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z503,Z4478,Z503,Z503⟩,⟨(R u126 Z1545 126),Z5321,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2391 126),(R Z5866 u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3376,(R Z7578 u92 92),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z823 1),(R Z4691 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1790,Z5448,Z1790,Z1790⟩,⟨Z2613,Z6735,Z2613,Z2613⟩,⟨Z3585,Z7810,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3825,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4868 u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R Z5695 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2846,(R Z6961 u92 92),Z2846,Z2846⟩⟩,⟨⟨(R u71 Z363 71),Z4247,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1340 u92 92),(R Z5026 u120 120),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2202,(R Z5801 u127 127),Z2202,Z2202⟩,⟨(R u64 Z3089 64),(R Z7252 u92 92),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z599,(R Z4510 u127 127),Z599,Z599⟩,⟨(R u80 Z1640 80),(R Z5362 u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2432,Z6094,Z2432,Z2432⟩,⟨Z3427,Z7630,Z3427,Z3427⟩⟩,⟨⟨(R Z887 u20 20),(R Z4732 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1856,(R Z5478 u120 120),Z1856,Z1856⟩,⟨(R Z2660 u99 99),Z6773,(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3696,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z942 u20 20) u23 23),(R Z4791 u76 76),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1903,(R Z5508 u127 127),Z1903,Z1903⟩,⟨Z2695,(R Z6843 u92 92),Z2695,Z2695⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3931,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z4895 u76 76) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,(R Z5735 u120 120),Z2052,Z2052⟩,⟨Z2897,Z7026,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z430 65),(R Z4310 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,Z5235,Z1393,Z1393⟩,⟨(R u108 Z2285 108),(R Z5831 u127 127),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7290,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z683,(R Z4587 u127 127),Z683,Z683⟩,⟨Z1732,(R Z5396 u127 127),Z1732,Z1732⟩,⟨(R u121 Z2535 121),Z6514,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3501,(R Z7733 u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3752,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1009 84),(R Z4828 u76 76),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1946 u46 46),Z5636,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2745 u61 61),Z6876,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z295,(R Z4027 u76 76),Z295,Z295⟩,⟨(R u84 Z1213 84),Z4943,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2082 u120 120),Z5764,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2961 121),(R (R Z7130 u92 92) u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z485,Z4362,Z485,Z485⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5300 u120 120),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2342 u125 125),(R Z5852 u127 127),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3328,Z7520,Z3328,Z3328⟩⟩,⟨⟨(R u80 Z799 80),Z4654,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1759,(R Z5417 u127 127),Z1759,Z1759⟩,⟨Z2589,Z6666,Z2589,Z2589⟩,⟨Z3550,(R Z7757 u92 92),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1060 93),(R Z4853 u76 76),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1969,(R Z5669 u120 120),Z1969,Z1969⟩,⟨(R u126 Z2806 126),Z6899,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4091,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z4981,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5789,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3032 57),(R Z7205 u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z519,Z4490,Z519,Z519⟩,⟨(R (R Z1574 u23 23) u29 29),Z5340,(R (R Z1574 u23 23) u29 29),(R (R Z1574 u23 23) u29 29)⟩,⟨Z2402,(R (R Z5870 u120 120) u127 127),Z2402,Z2402⟩,⟨Z3384,(R Z7591 u92 92),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z847 65),(R Z4707 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1821,(R Z5453 u127 127),Z1821,Z1821⟩,⟨Z2629,(R Z6741 u99 99),Z2629,Z2629⟩,⟨Z3610,(R Z7830 u99 99),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3835,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1106,(R (R Z4875 u76 76) u127 127),Z1106,Z1106⟩,⟨(R u7 Z1996 7),(R Z5699 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2851 u23 23),Z6976,(R Z2851 u23 23),(R Z2851 u23 23)⟩⟩,⟨⟨(R u71 Z367 71),Z4266,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1347,(R Z5041 u127 127),Z1347,Z1347⟩,⟨(R Z2213 u44 44),(R Z5808 u120 120),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3204 126),(R Z7258 u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z625 u29 29),Z4523,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u1 Z1663 1),Z5367,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6150,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3437,Z7641,Z3437,Z3437⟩⟩,⟨⟨(R u84 Z894 84),(R Z4739 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1860,(R Z5487 u127 127),Z1860,Z1860⟩,⟨(R Z2665 u99 99),Z6809,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3712,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z947 84),(R Z4797 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1914,(R Z5607 u127 127),Z1914,Z1914⟩,⟨(R u84 Z2702 84),(R Z6856 u99 99),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3990 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z4902 u76 76) u120 120) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2057,(R Z5742 u127 127),Z2057,Z2057⟩,⟨(R u57 Z2941 57),Z7044,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z452,Z4323,Z452,Z452⟩,⟨Z1400,Z5261,Z1400,Z1400⟩,⟨(R u108 (R Z2292 u76 76) 108),(R (R Z5836 u120 120) u127 127),(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7337,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u80 Z690 80),Z4599,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1738,(R Z5402 u127 127),Z1738,Z1738⟩,⟨(R u121 Z2544 121),(R (R Z6542 u92 92) u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3517,(R (R Z7741 u92 92) u99 99),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z4833 u76 76),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1952,Z5643,Z1952,Z1952⟩,⟨Z2751,Z6885,Z2751,Z2751⟩⟩,⟨⟨(R u7 Z302 7),(R Z4042 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1232 u120 120),(R Z4949 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u57 Z2095 57),Z5770,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7135 u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4459 u120 120),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5311 u120 120) u127 127),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2347 u125 125),(R Z5856 u127 127),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3352,(R Z7526 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),Z4666,(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨Z1763,Z5434,Z1763,Z1763⟩,⟨Z2599,Z6713,Z2599,Z2599⟩,⟨Z3566,(R Z7766 u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3806,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R Z4859 u76 76),Z1076,Z1076⟩,⟨Z1974,Z5680,Z1974,Z1974⟩,⟨(R u126 Z2818 126),Z6912,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4206,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5009 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u108 Z2164 108),(R Z5793 u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u121 Z3047 121),Z7219,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z543 u76 76),Z4496,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u93 Z1580 93),Z5345,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2411,Z5986,Z2411,Z2411⟩,⟨Z3390,(R Z7596 u92 92),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z854 65),(R Z4722 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1828,Z5465,Z1828,Z1828⟩,⟨Z2634,(R Z6754 u92 92),Z2634,Z2634⟩,⟨Z3620,Z7852,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z156,Z3841,Z156,Z156⟩,⟨Z1114,(R (R Z4880 u76 76) u120 120),Z1114,Z1114⟩,⟨(R u71 Z2013 71),(R Z5704 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z6982 u92 92),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z387,Z4274,Z387,Z387⟩,⟨Z1364,(R Z5048 u120 120),Z1364,Z1364⟩,⟨Z2228,(R Z5814 u120 120),Z2228,Z2228⟩,⟨(R u126 Z3208 126),Z7266,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u93 Z644 93),Z4547,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1694 65),Z5375,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2462 64),(R Z6374 u99 99),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3446,Z7662,Z3446,Z3446⟩⟩,⟨⟨(R u84 Z902 84),(R Z4746 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u108 Z1864 108),(R Z5491 u120 120),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2669,Z6815,Z2669,Z2669⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,(R Z4803 u76 76),Z969,Z969⟩,⟨Z1922,(R Z5622 u120 120),Z1922,Z1922⟩,⟨(R u84 Z2712 84),Z6861,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z269,(R Z4010 u76 76),Z269,Z269⟩,⟨(R u71 Z1175 71),Z4928,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2069,(R Z5749 u127 127),Z2069,Z2069⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7051,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z461,Z4335,Z461,Z461⟩,⟨Z1407,(R Z5282 u120 120),Z1407,Z1407⟩,⟨Z2310,Z5841,Z2310,Z2310⟩,⟨Z3320,(R Z7359 u92 92),Z3320,Z3320⟩⟩,⟨⟨Z703,Z4614,Z703,Z703⟩,⟨Z1746,(R Z5407 u127 127),Z1746,Z1746⟩,⟨(R u121 Z2551 121),(R Z6562 u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3527,(R Z7746 u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3782,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R Z4839 u76 76),Z1023,Z1023⟩,⟨Z1956,(R Z5649 u127 127),Z1956,Z1956⟩,⟨Z2758,Z6890,Z2758,Z2758⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4060,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u121 Z1265 121),Z4954,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2121 121),(R Z5776 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3018,Z7147,Z3018,Z3018⟩⟩,⟨⟨Z493,Z4470,Z493,Z493⟩,⟨(R u126 Z1539 126),Z5317,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2384 126),(R (R Z5861 u120 120) u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3359,(R Z7539 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z811,(R Z4682 u120 120),Z811,Z811⟩,⟨Z1773,Z5438,Z1773,Z1773⟩,⟨Z2608,(R Z6724 u99 99),Z2608,Z2608⟩,⟨Z3572,(R Z7798 u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3821,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,(R Z4863 u76 76),Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z5687,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2827,Z6926,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z341 7),Z4219,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1322,(R Z5018 u120 120),Z1322,Z1322⟩,⟨(R u108 Z2177 108),Z5797,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u121 Z3060 121),Z7225,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z554,(R Z4503 u120 120),Z554,Z554⟩,⟨Z1606,(R Z5351 u127 127),Z1606,Z1606⟩,⟨Z2423,Z6026,Z2423,Z2423⟩,⟨Z3418,(R Z7605 u99 99),Z3418,Z3418⟩⟩,⟨⟨Z869,(R (R Z4727 u120 120) u127 127),Z869,Z869⟩,⟨Z1837,(R Z5472 u127 127),Z1837,Z1837⟩,⟨Z2644,Z6759,Z2644,Z2644⟩,Z3641⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3864,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1121,(R Z4884 u76 76),Z1121,Z1121⟩,⟨(R Z2024 u99 99),Z5710,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u64 Z2883 64),(R Z6995 u92 92),(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨Z410,Z4283,Z410,Z410⟩,⟨Z1384,(R Z5054 u120 120),Z1384,Z1384⟩,⟨(R u108 Z2270 108),Z5818,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u64 Z3220 64),(R Z7273 u99 99),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z4562,(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨(R Z1706 u99 99),Z5380,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u108 Z2491 108),(R Z6422 u99 99),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3455,(R Z7689 u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u84 Z906 84),(R Z4768 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1893,(R Z5498 u127 127),Z1893,Z1893⟩,⟨Z2677,(R Z6829 u92 92),Z2677,Z2677⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z932,(R Z4784 u76 76),Z932,Z932⟩,⟨Z1899,Z5504,Z1899,Z1899⟩,⟨(R Z2690 u20 20),(R Z6840 u92 92),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3895 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1127,(R (R Z4891 u76 76) u120 120),Z1127,Z1127⟩,⟨Z2044,Z5725,Z2044,Z2044⟩,⟨Z2888,Z7011,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z424 65),(R Z4302 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1390 u92 92),Z5215,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u108 Z2279 108),(R Z5827 u127 127),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7280,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u80 Z679 80),(R Z4579 u120 120),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1726,(R Z5389 u127 127),Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z6486,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3495,Z7707,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3737,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1003 84),(R (R Z4812 u76 76) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1931,(R Z5631 u127 127),Z1931,Z1931⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6868 u99 99),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z291,(R Z4022 u76 76),Z291,Z291⟩,⟨(R (R Z1207 u20 20) u23 23),Z4939,(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨(R Z2079 u120 120),(R Z5758 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2955 121),Z7120,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z476,Z4350,Z476,Z476⟩,⟨(R Z1420 u20 20),(R Z5295 u120 120),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5849 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3325,Z7506,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z723 7),(R Z4639 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1755,(R Z5414 u127 127),Z1755,Z1755⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6646 u99 99),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3545,(R (R Z7752 u92 92) u99 99),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1051 93),(R (R Z4848 u76 76) u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1963,(R Z5660 u120 120),Z1963,Z1963⟩,⟨(R Z2770 u125 125),Z6895,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4083,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),Z4961,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2131,(R Z5786 u120 120),Z2131,Z2131⟩,⟨(R u57 Z3029 57),Z7172,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z514,Z4483,Z514,Z514⟩,⟨(R u126 Z1546 126),Z5322,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2393 126),(R (R Z5867 u120 120) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3378,(R Z7588 u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z840 65),(R Z4698 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,Z5450,Z1791,Z1791⟩,⟨Z2619,(R Z6738 u92 92),Z2619,Z2619⟩,⟨Z3606,Z7815,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3827,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R Z4869 u76 76),Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z5696,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2848 u23 23),(R Z6972 u92 92),(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4251 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1341,Z5027,Z1341,Z1341⟩,⟨Z2207,Z5802,Z2207,Z2207⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z7254 u92 92),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4512 u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u80 Z1646 80),Z5363,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2438,Z6126,Z2438,Z2438⟩,⟨Z3428,Z7631,Z3428,Z3428⟩⟩,⟨⟨(R Z888 u20 20),(R Z4734 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1857,(R Z5480 u127 127),Z1857,Z1857⟩,⟨(R Z2662 u99 99),(R Z6796 u92 92),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3707,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z943 u23 23),(R Z4793 u76 76),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1905,Z5590,Z1905,Z1905⟩,⟨(R u84 Z2696 84),(R Z6845 u92 92),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3975 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z4897 u76 76) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2053,(R Z5737 u127 127),Z2053,Z2053⟩,⟨(R u64 Z2898 64),Z7028,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4311 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1395,Z5239,Z1395,Z1395⟩,⟨(R u108 Z2289 108),(R Z5832 u120 120),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7308,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z685,Z4591,Z685,Z685⟩,⟨Z1734,Z5399,Z1734,Z1734⟩,⟨(R u121 Z2538 121),Z6526,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3503,(R (R Z7734 u92 92) u99 99),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1012 84),(R Z4830 u76 76),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5637 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2746,Z6877,Z2746,Z2746⟩⟩,⟨⟨Z296,(R Z4030 u76 76),Z296,Z296⟩,⟨(R u84 Z1219 84),Z4944,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2083,(R Z5765 u120 120),Z2083,Z2083⟩,⟨(R u121 Z2962 121),(R Z7131 u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z486,(R Z4366 u127 127),Z486,Z486⟩,⟨(R (R u93 Z1496 93) u125 125),Z5301,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2344 u125 125),Z5853,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3331,(R Z7522 u92 92),Z3331,Z3331⟩⟩,⟨⟨(R u80 Z800 80),Z4659,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1760,Z5431,Z1760,Z1760⟩,⟨Z2592,Z6682,Z2592,Z2592⟩,⟨Z3551,(R Z7760 u92 92),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1064 93),(R (R Z4856 u76 76) u120 120),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1971,(R Z5671 u127 127),Z1971,Z1971⟩,⟨(R u126 Z2807 126),Z6900,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4095,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1288,Z4992,Z1288,Z1288⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5790,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3033 57),Z7206,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z535,Z4491,Z535,Z535⟩,⟨(R (R Z1577 u23 23) u29 29),Z5342,(R (R Z1577 u23 23) u29 29),(R (R Z1577 u23 23) u29 29)⟩,⟨Z2404,(R Z5871 u127 127),Z2404,Z2404⟩,⟨Z3385,(R Z7592 u92 92),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z849 65),(R Z4711 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,Z5457,Z1822,Z1822⟩,⟨Z2630,Z6743,Z2630,Z2630⟩,⟨Z3611,(R Z7831 u99 99),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3837,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R Z4876 u76 76),Z1108,Z1108⟩,⟨(R u7 Z1997 7),Z5700,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2863,Z6977,Z2863,Z2863⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4267,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1349,Z5042,Z1349,Z1349⟩,⟨(R u108 Z2219 108),(R Z5810 u127 127),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u126 Z3205 126),Z7262,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u93 Z631 93),Z4527,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u1 Z1666 1),(R Z5370 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6194 u92 92),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3441,(R (R Z7645 u92 92) u99 99),Z3441,Z3441⟩⟩,⟨⟨Z897,(R Z4742 u76 76),Z897,Z897⟩,⟨(R u108 Z1861 108),Z5488,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2666,Z6810,Z2666,Z2666⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z948 84),(R (R Z4798 u76 76) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1919,(R Z5614 u120 120),Z1919,Z1919⟩,⟨Z2706,Z6857,Z2706,Z2706⟩⟩,⟨⟨Z247,(R Z3998 u76 76),Z247,Z247⟩,⟨(R u71 Z1171 71),(R (R Z4903 u76 76) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2058,(R Z5744 u120 120),Z2058,Z2058⟩,⟨(R u57 Z2945 57),Z7045,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z453,Z4330,Z453,Z453⟩,⟨Z1401,(R Z5265 u120 120),Z1401,Z1401⟩,⟨(R u108 (R Z2293 u76 76) 108),(R Z5837 u127 127),(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3317,(R Z7354 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u80 Z691 80),Z4602,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1740,Z5403,Z1740,Z1740⟩,⟨(R u121 Z2547 121),(R Z6546 u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3519,(R Z7742 u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z4835 u76 76) u120 120),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1953,(R Z5644 u120 120),Z1953,Z1953⟩,⟨Z2752,Z6887,Z2752,Z2752⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4046 u76 76) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,Z4950,Z1235,Z1235⟩,⟨(R u121 Z2115 121),(R Z5771 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7136 u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z490 u76 76),Z4462,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5312 u127 127),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u126 Z2377 126),(R Z5857 u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3353,(R Z7530 u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),Z4667,(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨Z1764,Z5435,Z1764,Z1764⟩,⟨Z2602,Z6718,Z2602,Z2602⟩,⟨Z3568,(R Z7767 u92 92),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3808,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R Z4860 u76 76),Z1077,Z1077⟩,⟨Z1975,Z5683,Z1975,Z1975⟩,⟨(R Z2821 u120 120),Z6919,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4207,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5013,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u108 Z2166 108),Z5794,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u121 Z3048 121),(R Z7220 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4498,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u93 Z1581 93),Z5346,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2412,(R Z5990 u92 92),Z2412,Z2412⟩,⟨Z3410,(R Z7598 u99 99),Z3410,Z3410⟩⟩,⟨⟨(R u65 Z856 65),(R Z4723 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1830,Z5466,Z1830,Z1830⟩,⟨Z2635,Z6755,Z2635,Z2635⟩,Z3632⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3854,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1116,(R Z4881 u76 76),Z1116,Z1116⟩,⟨(R u71 Z2018 71),(R Z5705 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2874 u120 120),Z6990,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4275,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1378,Z5049,Z1378,Z1378⟩,⟨Z2234,(R (R Z5815 u120 120) u127 127),Z2234,Z2234⟩,⟨(R u126 Z3209 126),Z7267,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z647 u79 79),(R Z4551 u127 127),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u65 Z1695 65),Z5376,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2485 108),Z6382,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3447,(R Z7668 u99 99),Z3447,Z3447⟩⟩,⟨⟨(R u84 Z903 84),(R (R Z4748 u76 76) u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1867 u99 99),(R Z5493 u127 127),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2671,(R Z6819 u92 92),Z2671,Z2671⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z997 84),(R Z4805 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1923,(R Z5624 u127 127),Z1923,Z1923⟩,⟨(R Z2713 u120 120),Z6862,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z270,(R Z4011 u76 76),Z270,Z270⟩,⟨Z1182,Z4932,Z1182,Z1182⟩,⟨Z2071,(R Z5750 u120 120),Z2071,Z2071⟩,⟨(R u121 Z2949 121),Z7052,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z462,Z4339,Z462,Z462⟩,⟨Z1410,Z5283,Z1410,Z1410⟩,⟨Z2313,(R Z5842 u127 127),Z2313,Z2313⟩,⟨Z3321,Z7389,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z716 7),(R Z4618 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1750,(R Z5409 u120 120),Z1750,Z1750⟩,⟨Z2556,(R Z6566 u92 92),Z2556,Z2556⟩,⟨Z3530,(R Z7747 u92 92),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3783,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1030,(R Z4842 u76 76),Z1030,Z1030⟩,⟨Z1957,(R Z5650 u120 120),Z1957,Z1957⟩,⟨Z2761,(R Z6891 u92 92),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z318 71),Z4063,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z4956,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u121 Z2123 121),Z5777,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3019 57),Z7149,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z496,Z4471,Z496,Z496⟩,⟨(R u126 Z1541 126),Z5318,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2386 126),(R Z5862 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3372,Z7543,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z814 1),(R Z4683 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,(R Z5440 u120 120),Z1787,Z1787⟩,⟨Z2610,Z6725,Z2610,Z2610⟩,⟨Z3574,(R Z7800 u99 99),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3822,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4865 u76 76) u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R Z5690 u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2828,Z6931,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z344 7),Z4227,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1336 u92 92),Z5019,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2187,Z5798,Z2187,Z2187⟩,⟨(R Z3069 u127 127),(R Z7248 u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z560,(R Z4504 u120 120),Z560,Z560⟩,⟨Z1611,Z5353,Z1611,Z1611⟩,⟨Z2425,Z6030,Z2425,Z2425⟩,⟨Z3422,Z7607,Z3422,Z3422⟩⟩,⟨⟨Z873,(R (R Z4728 u120 120) u127 127),Z873,Z873⟩,⟨(R Z1839 u44 44),Z5474,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2646,Z6761,Z2646,Z2646⟩,Z3642⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3866,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1123,(R Z4885 u76 76),Z1123,Z1123⟩,⟨Z2030,Z5712,Z2030,Z2030⟩,⟨Z2884,(R Z6996 u92 92),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z415 65),Z4286,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1385,(R (R Z5055 u120 120) u127 127),Z1385,Z1385⟩,⟨(R u108 Z2271 108),Z5819,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u64 Z3221 64),(R Z7275 u99 99),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4563,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1712,(R Z5381 u127 127),Z1712,Z1712⟩,⟨(R u108 (R u80 Z2493 80) 108),Z6430,(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,⟨Z3456,(R (R Z7690 u92 92) u99 99),Z3456,Z3456⟩⟩,⟨⟨Z909,(R Z4774 u76 76),Z909,Z909⟩,⟨Z1894,Z5499,Z1894,Z1894⟩,⟨Z2678,Z6831,Z2678,Z2678⟩,Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31233 ok31233)
