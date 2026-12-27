import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s18997 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080947480969609240) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 17047289928) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731143) (lf 7305658333195195957270) (lf 7449731143) (lf 7449731143)) (lf 3547567)) (node (node (lf 1269899) (lf 126450683084828) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 1080992568731107428) (lf 16040452267) (lf 16040452267)) (node (lf 53332690001951) (lf 972878686393663536) (lf 53332690001951) (lf 53332690001951)) (lf 102264783036440)) (node (node (lf 10268876933) (lf 1116994974249844788) (lf 10268876933) (lf 10268876933)) (node (lf 106115288703129) (lf 828744803935240200) (lf 106115288703129) (lf 106115288703129)) (lf 13503521126143398363182) (lf 12885426187)) (node (node (lf 4228112407) (lf 17047175244) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 828747003226963980) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 3318163) (lf 83567984214040))) (node (node (node (lf 1597575) (lf 1116987273641295900) (lf 1597575) (lf 1597575)) (node (lf 1450149) (lf 125351037239372) (lf 1450149) (lf 1450149)) (node (lf 62128917192781) (lf 7674737329858134196246) (lf 62128917192781) (lf 62128917192781)) (lf 3162463)) (node (node (lf 1433745) (lf 102266124730412) (lf 1433745) (lf 1433745)) (node (lf 16174686381) (lf 114358605185036) (lf 16174686381) (lf 16174686381)) (node (lf 15369789603) (lf 1071965575314260038) (lf 15369789603) (lf 15369789603)) (lf 109960223064092)) (node (node (lf 18143619768341) (lf 1080962874132316212) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564735) (lf 828753600028393480) (lf 1564735) (lf 1564735)) (lf 9372026984762097385646) (lf 1117002667811340360)) (node (node (lf 53328528793625) (lf 131953878499424) (lf 53328528793625) (lf 53328528793625)) (node (lf 56630687899719) (lf 936849886958714892) (lf 56630687899719) (lf 56630687899719)) (lf 3326223) (lf 837768496938385432))) (node (node (node (lf 9463472261) (lf 12483035164) (lf 9463472261) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 131948912312406) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564352197) (lf 7969786161343779700768) (lf 14564352197) (lf 14564352197)) (lf 3285391)) (node (node (lf 3288604689) (lf 1144024268058198060) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 118758262374436) (lf 1482805) (lf 1482805)) (node (lf 61029808136231) (lf 8191327260602071187536) (lf 61029808136231) (lf 61029808136231)) (lf 98965106901044)) (node (node (lf 88520954912905) (lf 1116992771199696950) (lf 88520954912905) (lf 88520954912905)) (node (lf 140200551866527) (lf 999900281473581064) (lf 140200551866527) (lf 140200551866527)) (lf 1728691) (lf 15301640203)) (node (node (lf 105563922088088) (lf 1080969471202000960) (lf 105563922088088) (lf 105563922088088)) (node (lf 40136939708425) (lf 7305631310497920057364) (lf 40136939708425) (lf 40136939708425)) (lf 3490079) (lf 8412580072309605793816))) (node (node (node (lf 1237127) (lf 125351037075484) (lf 1237127) (lf 1237127)) (node (lf 96768634470540) (lf 136354743648356) (lf 96768634470540) (lf 96768634470540)) (node (lf 53332287348809) (lf 7305703377987562766374) (lf 53332287348809) (lf 53332287348809)) (lf 3187075)) (node (node (lf 1234000593027235859) (lf 1026915279752134700) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 135802505339063) (lf 7453115184498247565320) (lf 135802505339063) (lf 135802505339063)) (lf 2040037) (lf 128655074705419)) (node (node (lf 102264984453258) (lf 105565599301696) (lf 102264984453258) (lf 102264984453258)) (node (lf 106115624272032) (lf 8191291192222633558024) (lf 106115624272032) (lf 106115624272032)) (lf 136905708208312) (lf 17046757472)) (node (node (lf 55528894275619) (lf 1053967670015983680) (lf 55528894275619) (lf 55528894275619)) (node (lf 113263322349706) (lf 7674728321559367811092) (lf 113263322349706) (lf 113263322349706)) (lf 3424565) (lf 83569326866456)))) (node (node (node (node (lf 548875) (lf 1053967667331629080) (lf 548875) (lf 548875)) (node (lf 10847144907794593103878) (lf 9150666034429723279432) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14966989007) (lf 7305703369191469744150) (lf 14966989007) (lf 14966989007)) (lf 3260743)) (node (node (lf 42333143965709) (lf 17046437916) (lf 42333143965709) (lf 42333143965709)) (node (lf 1450033) (lf 81372987424776) (lf 1450033) (lf 1450033)) (node (lf 17047478430) (lf 7969930285327948841008) (lf 17047478430) (lf 17047478430)) (lf 10200743947)) (node (node (lf 47832447000599) (lf 109963242962996) (lf 47832447000599) (lf 47832447000599)) (node (lf 136901614280857) (lf 7969669054559328321544) (lf 136901614280857) (lf 136901614280857)) (lf 132507192090799) (lf 139650862735424)) (node (node (lf 10805829787) (lf 15704997974) (lf 10805829787) (lf 10805829787)) (node (lf 55530505150469) (lf 7305631306099873546252) (lf 55530505150469) (lf 55530505150469)) (lf 3514795) (lf 1035911484024258584))) (node (node (node (lf 1597587) (lf 98961147199516) (lf 1597587) (lf 1597587)) (node (lf 1450121) (lf 17046437964) (lf 1450121) (lf 1450121)) (node (lf 62128917192721) (lf 8191291199919214952470) (lf 62128917192721) (lf 62128917192721)) (lf 3473761)) (node (node (lf 1302663) (lf 1026922981165400108) (lf 1302663) (lf 1302663)) (node (lf 16174686353) (lf 12349259798) (lf 16174686353) (lf 16174686353)) (node (lf 15772442819) (lf 999917876880851032) (lf 15772442819) (lf 15772442819)) (lf 6442680327)) (node (node (lf 48930482233367) (lf 15704948788) (lf 48930482233367) (lf 48930482233367)) (node (lf 1432179870104141854) (lf 7969741112153366380552) (lf 1432179870104141854) (lf 1432179870104141854)) (lf 202317723713584) (lf 136348770959436)) (node (node (lf 53330676293661) (lf 139653279072356) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217785703672605851654) (lf 7969903243938975268876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3162391) (lf 7084369463003828371480))) (node (node (node (lf 10000375941) (lf 17047175196) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 139653278367830) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1777813) (lf 999900283084193824) (lf 1777813) (lf 1777813)) (lf 3457393)) (node (node (lf 10805715085) (lf 1116987273641558060) (lf 10805715085) (lf 10805715085)) (node (lf 99517816152213) (lf 12752191550) (lf 99517816152213) (lf 99517816152213)) (lf 16577847527) (lf 1116991672695062580)) (node (node (lf 119309428072601) (lf 125356540198966) (lf 119309428072601) (lf 119309428072601)) (node (lf 9371810785588751483038) (lf 7969849198544423469064) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 16712130743) (lf 16107044875)) (node (node (lf 2617548835) (lf 1116998268757917760) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 6272631656766815633428) (lf 48933703852101) (lf 48933703852101)) (lf 3309861) (lf 1144019868669444120))) (node (node (node (lf 79791760533807327459983364) (lf 704540) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719399) (lf 17047535718) (lf 3288719399) (lf 3288719399)) (node (lf 48934106505241) (lf 999900283486847014) (lf 48934106505241) (lf 48934106505241)) (lf 83571943604235)) (node (node (lf 12013723795) (lf 1053967668673806380) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 5903624711100845686792) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 2040009) (lf 109963646132296)) (node (node (lf 15944730714125) (lf 109963645730888) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 828743704692031500) (lf 1597507) (lf 1597507)) (lf 140203773386943) (lf 1080989263955099748)) (node (node (lf 10773132750418740527108) (lf 13422395464) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 42336231399437) (lf 7969930269934786052116) (lf 42336231399437) (lf 42336231399437)) (lf 3359031) (lf 1116976278525362200)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117021360649863192) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 136347495612492) (lf 15503515811) (lf 15503515811)) (node (lf 16040714443) (lf 936849887629803542) (lf 16040714443) (lf 16040714443)) (lf 3457353)) (node (node (lf 79174300680324) (lf 131957099724828) (lf 79174300680324) (lf 79174300680324)) (node (lf 62125695672337) (lf 12349145096) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332689952801) (lf 891820490707484740) (lf 53332689952801) (lf 53332689952801)) (lf 128653062103064)) (node (node (lf 87421443301523) (lf 12080218164) (lf 87421443301523) (lf 87421443301523)) (node (lf 16711622809) (lf 7969687068957837836296) (lf 16711622809) (lf 16711622809)) (lf 140203773485287) (lf 13422878792)) (node (node (lf 10671579287) (lf 1523808) (lf 10671579287) (lf 10671579287)) (node (lf 15369576645) (lf 7674584201973245181964) (lf 15369576645) (lf 15369576645)) (lf 3227913) (lf 139648177504280))) (node (node (node (lf 1409359877) (lf 1080962874132037660) (lf 1409359877) (lf 1409359877)) (node (lf 10994466657705893576714) (lf 786518) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 131955422773448) (lf 7969714100451206758426) (lf 131955422773448) (lf 131955422773448)) (lf 3391845)) (node (node (lf 1695903) (lf 139650460385324) (lf 1695903) (lf 1695903)) (node (lf 12148170915) (lf 96767761055776) (lf 12148170915) (lf 12148170915)) (node (lf 23891583044) (lf 7969885260326791331908) (lf 23891583044) (lf 23891583044)) (lf 900814492534374444)) (node (node (lf 48930482233353) (lf 1026919677798645812) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691405471) (lf 7231916385199915925512) (lf 106115691405471) (lf 106115691405471)) (lf 132507191877809) (lf 125353386082390)) (node (node (lf 53330676293649) (lf 1117024661466447984) (lf 53330676293649) (lf 53330676293649)) (node (lf 927851487757353094) (lf 5903633724897170210836) (lf 927851487757353094) (lf 927851487757353094)) (lf 3408153) (lf 12483493912))) (node (node (node (lf 13221666949) (lf 1035933474257109020) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 15435874400) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775721031) (lf 8781623044573571514400) (lf 52232775721031) (lf 52232775721031)) (lf 3252619)) (node (node (lf 14026940553) (lf 128654403878956) (lf 14026940553) (lf 14026940553)) (node (lf 828761849185206420) (lf 14497022040) (lf 828761849185206420) (lf 828761849185206420)) (lf 131407143526567) (lf 900819990092513334)) (node (node (lf 7969822186296669536392) (lf 17047142454) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35738356162593) (lf 7674728314962298044424) (lf 35738356162593) (lf 35738356162593)) (lf 1144050661371723958) (lf 2080903)) (node (node (lf 15235063971) (lf 15705047104) (lf 15235063971) (lf 15235063971)) (node (lf 12101460473106039095364) (lf 6494019607249497178132) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 3260711) (lf 9150485864056349065240))) (node (node (node (lf 13490135177) (lf 136347495612444) (lf 13490135177) (lf 13490135177)) (node (lf 4228243495) (lf 136355548954736) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769369) (lf 7969885243834116915238) (lf 66526963769369) (lf 66526963769369)) (lf 9060401163)) (node (node (lf 7748434236364146507923) (lf 819754093999734836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719541) (lf 7231790284410349322248) (lf 106115288719541) (lf 106115288719541)) (lf 129207851638955) (lf 1523851)) (node (node (lf 1279038238836817932) (lf 1117002671233892424) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624713411) (lf 7674512144379207122956) (lf 13624713411) (lf 13624713411)) (lf 140203706269886) (lf 1080990363466727526)) (node (node (lf 15369281699) (lf 109957605933128) (lf 15369281699) (lf 15369281699)) (node (lf 1495237412451287052) (lf 7969714098252183502870) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3277119) (lf 126454038577176)))) (node (node (node (node (lf 1335429) (lf 94564442800156) (lf 1335429) (lf 1335429)) (node (lf 1368229) (lf 15435874380) (lf 1368229) (lf 1368229)) (node (lf 1712209) (lf 8191210135125922136086) (lf 1712209) (lf 1712209)) (lf 3457357)) (node (node (lf 81605370723245044590002182) (lf 810742496698466348) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460911) (lf 81373255860236) (lf 12953460911) (lf 12953460911)) (node (lf 1585320401457250336) (lf 1071964475802632260) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 94560953008139)) (node (node (lf 819738705199775878) (lf 139650056945716) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 104466155454634) (lf 7674566185375712411656) (lf 104466155454634) (lf 104466155454634)) (lf 140203773452463) (lf 1026930675263766600)) (node (node (lf 14966579351) (lf 16644522104) (lf 14966579351) (lf 14966579351)) (node (lf 47833655337027) (lf 7674638245168773726220) (lf 47833655337027) (lf 47833655337027)) (lf 3211535) (lf 774702705234247704))) (node (node (node (lf 2483134469) (lf 1080963973643681820) (lf 2483134469) (lf 2483134469)) (node (lf 129204227498147) (lf 16643981398) (lf 129204227498147) (lf 129204227498147)) (node (lf 1080978823360086160) (lf 7969732118148251156512) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3539301)) (node (node (lf 3288473613) (lf 8855301941074556616748) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 114359947362336) (lf 12282388627) (lf 12282388627)) (node (lf 15369789637) (lf 7969930297422576746566) (lf 15369789637) (lf 15369789637)) (lf 102266662084660)) (node (node (lf 84122774184073) (lf 105565330604086) (lf 84122774184073) (lf 84122774184073)) (node (lf 140200686117023) (lf 882806691161735176) (lf 140200686117023) (lf 140200686117023)) (lf 2023635) (lf 786439)) (node (node (lf 106113677910169) (lf 1053952276852965440) (lf 106113677910169) (lf 106113677910169)) (node (lf 1035941177349128326) (lf 828747003763834900) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3277083) (lf 139650460221464))) (node (node (node (lf 188423) (lf 139650862153756) (lf 188423) (lf 188423)) (node (lf 1351104630041640972) (lf 2080864) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1540282755513507910) (lf 855785095276511268) (lf 1540282755513507910) (lf 1540282755513507910)) (lf 3449251)) (node (node (lf 7674638256168252833928) (lf 15704883244) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638307581975) (lf 118761215164496) (lf 34638307581975) (lf 34638307581975)) (lf 1974503) (lf 100064618610742)) (node (node (lf 1270031589404983306) (lf 8855473083357955145782) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 106115691389089) (lf 7969885227341442498568) (lf 106115691389089) (lf 106115691389089)) (lf 25233924184) (lf 126452897726560)) (node (node (lf 8338730055520019054755) (lf 128655746138176) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7969930299079227113608) (lf 936849887495585812) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 3391789) (lf 128653061619736))) (node (node (node (lf 221195) (lf 16107044892) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 1117018059967332448) (lf 12819243183) (lf 12819243183)) (node (lf 16711884953) (lf 891813892698193962) (lf 16711884953) (lf 16711884953)) (lf 83564762955787)) (node (node (lf 10182728842672787832836) (lf 102266661601332) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136902151184567) (lf 8191020976244990836744) (lf 136902151184567) (lf 136902151184567)) (lf 129207784521898) (lf 17047175307)) (node (node (lf 4228128799) (lf 12483035212) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 7305586270103599759372) (lf 14161600707) (lf 14161600707)) (lf 3195139) (lf 1117024658043895920)) (node (node (lf 12148056197) (lf 125357748158536) (lf 12148056197) (lf 12148056197)) (node (lf 6376005711) (lf 7969732112650693017622) (lf 6376005711) (lf 6376005711)) (lf 3408193) (lf 17046896664))))) (node (node (node (node (node (lf 286725) (lf 1116976278525444120) (lf 286725) (lf 286725)) (node (lf 8412526040113556504708) (lf 1080973869248675912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449862223) (lf 7969741119849947774998) (lf 7449862223) (lf 7449862223)) (lf 3227973)) (node (node (lf 1400971) (lf 15704260636) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 139653682069604) (lf 12819226791) (lf 12819226791)) (node (lf 1576312652513787934) (lf 999900284157935664) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 900803497418096664)) (node (node (lf 12147957909) (lf 864790089602433076) (lf 12147957909) (lf 12147957909)) (node (lf 136902151184565) (lf 7231799291609604079624) (lf 136902151184565) (lf 136902151184565)) (lf 13503521126143398363182) (lf 12886040640)) (node (node (lf 6375596055) (lf 1523798) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 7305604284502109274124) (lf 1613893) (lf 1613893)) (lf 3326211) (lf 10200776728))) (node (node (node (lf 1204363) (lf 139649519812636) (lf 1204363) (lf 1204363)) (node (lf 1515685) (lf 126450683084876) (lf 1515685) (lf 1515685)) (node (lf 53331750395921) (lf 7969885235038023893014) (lf 53331750395921) (lf 53331750395921)) (lf 3318163)) (node (node (lf 1695889) (lf 102266124812332) (lf 1695889) (lf 1695889)) (node (lf 132504104607917) (lf 118756651761676) (lf 132504104607917) (lf 132504104607917)) (node (lf 15772475619) (lf 936859785516154954) (lf 15772475619) (lf 15772475619)) (lf 9060401180)) (node (node (lf 13745439023113) (lf 1116991671688151092) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356211759) (lf 7231871349203642138632) (lf 35738356211759) (lf 35738356211759)) (lf 1974385) (lf 139651399606344)) (node (node (lf 53330676293663) (lf 128658162794596) (lf 53330676293663) (lf 53330676293663)) (node (lf 56630687883331) (lf 7674701295563557027852) (lf 56630687883331) (lf 56630687883331)) (lf 3522835) (lf 810731501582188568))) (node (node (node (lf 10000343173) (lf 125356808634396) (lf 10000343173) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 136347495694422) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564352149) (lf 891813892027105312) (lf 14564352149) (lf 14564352149)) (lf 3309935)) (node (node (lf 5436088337) (lf 11543347244) (lf 5436088337) (lf 5436088337)) (node (lf 20669964324) (lf 12349390886) (lf 20669964324) (lf 20669964324)) (node (lf 196819964190758) (lf 8781623070961850581072) (lf 196819964190758) (lf 196819964190758)) (lf 12080701492)) (node (node (lf 101715631349909) (lf 1035927976699150390) (lf 101715631349909) (lf 101715631349909)) (node (lf 140200551833775) (lf 1071957875511640072) (lf 140200551833775) (lf 140200551833775)) (lf 135255098540210) (lf 15436144742)) (node (node (lf 105563922088080) (lf 1116998268757835840) (lf 105563922088080) (lf 105563922088080)) (node (lf 48933703852103) (lf 7674566191972782178324) (lf 48933703852103) (lf 48933703852103)) (lf 3178785) (lf 1053947876122034200))) (node (node (node (lf 1368199) (lf 15704096796) (lf 1368199) (lf 1368199)) (node (lf 95119165653132) (lf 17047519332) (lf 95119165653132) (lf 95119165653132)) (node (lf 66526963769431) (lf 882806693175001126) (lf 66526963769431) (lf 66526963769431)) (lf 3219847)) (node (node (lf 10134659219) (lf 1080958476085887020) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 7674476113383164837896) (lf 105015642742935) (lf 105015642742935)) (lf 1876169) (lf 1080963975187660854)) (node (node (lf 837756402512576650) (lf 1080969476168351808) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115624206496) (lf 8781587002582412951560) (lf 106115624206496) (lf 106115624206496)) (lf 140204310388959) (lf 1035953267681312868)) (node (node (lf 55528894341157) (lf 8855464081656258527296) (lf 55528894341157) (lf 55528894341157)) (node (lf 1053955576127045770) (lf 7674737328758622568468) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 3473717) (lf 1026904284635775000)))) (node (node (node (node (lf 286739) (lf 8855464059666025971736) (lf 286739) (lf 286739)) (node (lf 10847144912192639614982) (lf 704588) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16040730831) (lf 7969786155846221561878) (lf 16040730831) (lf 16040730831)) (lf 3293511)) (node (node (lf 42334217805837) (lf 128658162090012) (lf 42334217805837) (lf 42334217805837)) (node (lf 62125695688749) (lf 82472499068936) (lf 62125695688749) (lf 62125695688749)) (node (lf 139652943691934) (lf 8781623053369664536624) (lf 139652943691934) (lf 139652943691934)) (lf 83571944194072)) (node (node (lf 47832447049751) (lf 900818887963639860) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526425) (lf 8191029983444245594120) (lf 12953526425) (lf 12953526425)) (lf 140203907735783) (lf 109960223096904)) (node (node (lf 10805829783) (lf 131953878499414) (lf 10805829783) (lf 10805829783)) (node (lf 11953832472922519257092) (lf 7674566187574735667212) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 3547567) (lf 128653061226520))) (node (node (node (lf 1597603) (lf 98961818288156) (lf 1597603) (lf 1597603)) (node (lf 1515657) (lf 1080990361923141708) (lf 1515657) (lf 1515657)) (node (lf 101553901283135817486237712) (lf 828750302701420570) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3490145)) (node (node (lf 1433735) (lf 128655344107564) (lf 1433735) (lf 1433735)) (node (lf 8855301943827497320592) (lf 107762206408726) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15772442787) (lf 7969885257028256448574) (lf 15772442787) (lf 15772442787)) (lf 9060483100)) (node (node (lf 48929945346057) (lf 131953475846196) (lf 48929945346057) (lf 48929945346057)) (node (lf 1432179319744348190) (lf 7231889363602151653384) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 1657386792661942320) (lf 1106006)) (node (node (lf 35736342700049) (lf 1080990366889279590) (lf 35736342700049) (lf 35736342700049)) (node (lf 98531217821735768159698950) (lf 7969930265536739541004) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3227927) (lf 1053942378563813400))) (node (node (node (lf 11074117765) (lf 12885426204) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 131957099724886) (lf 1417261) (lf 1417261)) (node (lf 14564237461) (lf 7969876233336327274528) (lf 14564237461) (lf 14564237461)) (lf 3482023)) (node (node (lf 11879456909) (lf 139649520074796) (lf 11879456909) (lf 11879456909)) (node (lf 101716973625493) (lf 13154844740) (lf 101716973625493) (lf 101716973625493)) (lf 16040911047) (lf 139650056749067)) (node (node (lf 6789122479188201341064) (lf 126456051843126) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9371810785588483047582) (lf 8191210127429340741640) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 17114783975) (lf 16107266160)) (node (node (lf 2886000675) (lf 12885688384) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 6493992585651732906004) (lf 44535120437257) (lf 44535120437257)) (lf 3162407) (lf 900803494129762328))) (node (node (node (lf 9740205138888510980100) (lf 6443155484) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 16108044400) (lf 4228259887) (lf 4228259887)) (node (lf 66526426882073) (lf 8191210143922015158310) (lf 66526426882073) (lf 66526426882073)) (lf 100064618266635)) (node (node (lf 14161207443) (lf 9150611975841031946284) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 6124985639985762959368) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1117024664420122824) (lf 1523719)) (node (node (lf 18143888187405) (lf 13423296584) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 7231790286609372577804) (lf 4765294659) (lf 4765294659)) (lf 140204243271902) (lf 1117018060974129252)) (node (node (lf 10773348923200854310916) (lf 1080973869248512072) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388872717) (lf 6125039690877872898070) (lf 44535388872717) (lf 44535388872717)) (lf 3424567) (lf 139648177979416)))) (node (node (node (node (lf 1106053) (lf 810742494416699420) (lf 1106053) (lf 1106053)) (node (lf 15503646887) (lf 17046356044) (lf 15503646887) (lf 15503646887)) (node (lf 14966972615) (lf 972878684648833046) (lf 14966972615) (lf 14966972615)) (lf 3490121)) (node (node (lf 94567664820362) (lf 136355146301468) (lf 94567664820362) (lf 94567664820362)) (node (lf 62126769446929) (lf 108860778528776) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332287299617) (lf 909834889216999492) (lf 53332287299617) (lf 53332287299617)) (lf 1080947482513244184)) (node (node (lf 100615582834835) (lf 98962489573428) (lf 100615582834835) (lf 100615582834835)) (node (lf 9150449853405433594008) (lf 828750301493461000) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 140203773485263) (lf 13422362635)) (node (node (lf 12819095707) (lf 15302344804) (lf 12819095707) (lf 12819095707)) (node (lf 13490495621) (lf 7674593209172499939340) (lf 13490495621) (lf 13490495621)) (lf 3293449) (lf 7084324427007554584600))) (node (node (node (lf 2483101701) (lf 12214255644) (lf 2483101701) (lf 2483101701)) (node (lf 1342097980609806346) (lf 15301640278) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 114912791167120) (lf 891813891624452122) (lf 114912791167120) (lf 114912791167120)) (lf 3424613)) (node (node (lf 1695919) (lf 864785691555921964) (lf 1695919) (lf 1695919)) (node (lf 12148170899) (lf 12349341728) (lf 12148170899) (lf 12148170899)) (node (lf 23891583012) (lf 8191246189211708604484) (lf 23891583012) (lf 23891583012)) (lf 11543085067)) (node (node (lf 10330573015638421454868) (lf 8855464075059188760628) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 140200686117051) (lf 7305703361494888349704) (lf 140200686117051) (lf 140200686117051)) (lf 16174948529) (lf 126452897726550)) (node (node (lf 87045020344130017658339344) (lf 139654084378736) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8486430125394151096454) (lf 828744804740546580) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 3490073) (lf 102264782716952))) (node (node (node (lf 13221798021) (lf 128655745875996) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 1917024) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775720983) (lf 828753601907441700) (lf 52232775720983) (lf 52232775720983)) (lf 3375481)) (node (node (lf 11879587985) (lf 1116987273641639980) (lf 11879587985) (lf 11879587985)) (node (lf 99517749035156) (lf 14899675230) (lf 99517749035156) (lf 99517749035156)) (lf 9076870067985174806694) (lf 100064618528822)) (node (node (lf 7969822190145161576584) (lf 1035927976699232310) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 175926223028272) (lf 7969876220142187741192) (lf 175926223028272) (lf 175926223028272)) (lf 2039929) (lf 2080779)) (node (node (lf 11476983971) (lf 131954281152576) (lf 11476983971) (lf 11476983971)) (node (lf 14564270279) (lf 7231916391796985692180) (lf 14564270279) (lf 14564270279)) (lf 3309863) (lf 10201169944))) (node (node (node (lf 7379382255801213173892) (lf 786460) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449468967) (lf 17047617648) (lf 7449468967) (lf 7449468967)) (node (lf 66526426767385) (lf 7969930279830390702118) (lf 66526426767385) (lf 66526426767385)) (lf 1105931)) (node (node (lf 1220629) (lf 819754094670823476) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 7305577260705321746440) (lf 12416639157) (lf 12416639157)) (lf 130857656139978) (lf 12483354720)) (node (node (lf 1279039888305586188) (lf 139651400024136) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161584323) (lf 7969660049559096819724) (lf 14161584323) (lf 14161584323)) (lf 1148553160883421374) (lf 1117019160485757030)) (node (node (lf 12148121765) (lf 128656282927176) (lf 12148121765) (lf 12148121765)) (node (lf 1495239061920055308) (lf 8191075027137100775446) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3309887) (lf 15704719384)))) (node (node (node (node (lf 1597573) (lf 1026915279751708700) (lf 1597573) (lf 1597573)) (node (lf 1450151) (lf 1917004) (lf 1450151) (lf 1450151)) (node (lf 62128917192783) (lf 7453367393773962166294) (lf 62128917192783) (lf 62128917192783)) (lf 3490125)) (node (node (lf 1187979) (lf 98967589650476) (lf 1187979) (lf 1187979)) (node (lf 16174686383) (lf 87970325725196) (lf 16174686383) (lf 16174686383)) (node (lf 12986944728738332016672) (lf 936857586492899398) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 98965106622492)) (node (node (lf 819742003801809030) (lf 12080300084) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 104466155454618) (lf 7969714090555602108424) (lf 104466155454618) (lf 104466155454618)) (lf 9372026984762366017742) (lf 1035937874518523976)) (node (node (lf 14966841503) (lf 2080954) (lf 14966841503) (lf 14966841503)) (node (lf 56629748359235) (lf 882806691430170636) (lf 56629748359235) (lf 56629748359235)) (lf 3244303) (lf 1053936881005592600))) (node (node (node (lf 2483200005) (lf 105565599039516) (lf 2483200005) (lf 2483200005)) (node (lf 129205167038635) (lf 2080854) (lf 129205167038635) (lf 129205167038635)) (node (lf 131955422724240) (lf 828753601639006240) (lf 131955422724240) (lf 131955422724240)) (lf 3359079)) (node (node (lf 2214731785) (lf 9150449846254446313516) (lf 2214731785) (lf 2214731785)) (node (lf 12550824099) (lf 118757993938976) (lf 12550824099) (lf 12550824099)) (node (lf 15369543845) (lf 8191291226307494019142) (lf 15369543845) (lf 15369543845)) (lf 102266661404683)) (node (node (lf 101715094462613) (lf 1053947878135300150) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911309471) (lf 891813890416492552) (lf 105015911309471) (lf 105015911309471)) (lf 2023603) (lf 786443)) (node (node (lf 106113677861009) (lf 12885524544) (lf 106113677861009) (lf 106113677861009)) (node (lf 1646665) (lf 7305604288900155785236) (lf 1646665) (lf 1646665)) (lf 3391773) (lf 864774696439644184))) (node (node (node (lf 319495) (lf 109956263641116) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 126459138850916) (lf 95119232770189) (lf 95119232770189)) (node (lf 1540282755513507862) (lf 7674737337554715590692) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 3473785)) (node (node (lf 1543675923) (lf 131952938975276) (lf 1543675923) (lf 1543675923)) (node (lf 170428463505446) (lf 5903588682303826657288) (lf 170428463505446) (lf 170428463505446)) (lf 2040039) (lf 1026920779659116598)) (node (node (lf 102815008776339) (lf 1117021362663129142) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691323553) (lf 8191246156226359771144) (lf 106115691323553) (lf 106115691323553)) (lf 25233924184) (lf 131950455947360)) (node (node (lf 1351717) (lf 1080969471202164800) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 972878684514615316) (lf 1663051) (lf 1663051)) (lf 3178801) (lf 1080947480969445400))) (node (node (node (lf 352267) (lf 16643981340) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 1080990361923141728) (lf 16040468655) (lf 16040468655)) (node (lf 136354006106264) (lf 7969885246033140170794) (lf 136354006106264) (lf 136354006106264)) (lf 774702707851493400)) (node (node (lf 99516071190675) (lf 102266661683252) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639129) (lf 8781316786604770230280) (lf 12416639129) (lf 12416639129)) (lf 1071985919098699946) (lf 900825487650652224)) (node (node (lf 6375612447) (lf 125356808634444) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 7453160222693544607756) (lf 15235342531) (lf 15235342531)) (lf 3227907) (lf 1117024658312331376)) (node (node (lf 15369412773) (lf 15705112648) (lf 15369412773) (lf 15369412773)) (node (lf 7449747535) (lf 6494001593950499291158) (lf 7449747535) (lf 7449747535)) (lf 3440961) (lf 1026904284635856920))))) (node (node (node (node (node (lf 548869) (lf 139648178061336) (lf 548869) (lf 548869)) (node (lf 56628540203047) (lf 1117002666804510792) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027448523) (lf 8191102048734865047574) (lf 14027448523) (lf 14027448523)) (lf 3162439)) (node (node (lf 1663115) (lf 131948912312348) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 139654084771952) (lf 16040452263) (lf 16040452263)) (node (lf 17047478478) (lf 7674737344151785357360) (lf 17047478478) (lf 17047478478)) (lf 83571944112152)) (node (node (lf 12147925125) (lf 105565196386356) (lf 12147925125) (lf 12147925125)) (node (lf 12416622745) (lf 7305586267904576503816) (lf 12416622745) (lf 12416622745)) (lf 140203907735787) (lf 105562176749632)) (node (node (lf 6375858207) (lf 12483035222) (lf 6375858207) (lf 6375858207)) (node (lf 55530505150531) (lf 7969687071156861091852) (lf 55530505150531) (lf 55530505150531)) (lf 3449251) (lf 83569326391320))) (node (node (node (lf 1597579) (lf 819754091852234780) (lf 1597579) (lf 1597579)) (node (lf 1351817) (lf 131948912312396) (lf 1351817) (lf 1351817)) (node (lf 62128917192777) (lf 7674755344256643710998) (lf 62128917192777) (lf 62128917192777)) (lf 3408225)) (node (node (lf 1302667) (lf 12483657772) (lf 1302667) (lf 1302667)) (node (lf 12953460881) (lf 108861583835156) (lf 12953460881) (lf 12953460881)) (node (lf 15504007363) (lf 972891881070067792) (lf 15504007363) (lf 15504007363)) (lf 1105948)) (node (node (lf 48929945346069) (lf 12080382004) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738356211743) (lf 7305658325498614562824) (lf 35738356211743) (lf 35738356211743)) (lf 62129856716849) (lf 622603)) (node (node (lf 35736342732825) (lf 1080989267377651812) (lf 35736342732825) (lf 35736342732825)) (node (lf 56630687948871) (lf 7674737324360576057356) (lf 56630687948871) (lf 56630687948871)) (lf 3178773) (lf 98966247473176))) (node (node (node (lf 11074084997) (lf 15704997916) (lf 11074084997) (lf 11074084997)) (node (lf 8633913991695816810634) (lf 17046437974) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14161584277) (lf 936849888300892192) (lf 14161584277) (lf 14161584277)) (lf 3408241)) (node (node (lf 5436219409) (lf 94564443062316) (lf 5436219409) (lf 5436219409)) (node (lf 20669964308) (lf 118758396592166) (lf 20669964308) (lf 20669964308)) (lf 196819494158374) (lf 12080021515)) (node (node (lf 119309428007061) (lf 128655074967606) (lf 119309428007061) (lf 119309428007061)) (node (lf 140200551833759) (lf 7231979435594699227144) (lf 140200551833759) (lf 140200551833759)) (lf 17114800375) (lf 1916939)) (node (node (lf 864779649745617040) (lf 12885606464) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 44535120453641) (lf 7969714097152671875092) (lf 44535120453641) (lf 44535120453641)) (lf 3244321) (lf 8855301930079440338968))) (node (node (node (lf 1630343) (lf 131948912148508) (lf 1630343) (lf 1630343)) (node (lf 96768634421388) (lf 131956831289446) (lf 96768634421388) (lf 96768634421388)) (node (lf 53332287348761) (lf 891813892429758502) (lf 53332287348761) (lf 53332287348761)) (lf 3416479)) (node (node (lf 10403094675) (lf 1116987273641721900) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 7969624018563054534664) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 2040049) (lf 1116992772206690358)) (node (node (lf 18143888236565) (lf 139650863153216) (lf 18143888236565) (lf 18143888236565)) (node (lf 869299194036617376) (lf 8191327221019652587528) (lf 869299194036617376) (lf 869299194036617376)) (lf 140204310388927) (lf 128658162089991)) (node (node (lf 55528357404677) (lf 1144039662563393600) (lf 55528357404677) (lf 55528357404677)) (node (lf 44535388921925) (lf 7969885233938512265236) (lf 44535388921925) (lf 44535388921925)) (lf 3506485) (lf 128653061701656)))) (node (node (node (node (lf 548883) (lf 1144039659879039000) (lf 548883) (lf 548883)) (node (lf 11745419427) (lf 6443155532) (lf 11745419427) (lf 11745419427)) (node (lf 13893198023) (lf 882806692101259286) (lf 13893198023) (lf 13893198023)) (lf 3342663)) (node (node (lf 81000833945388945089052676) (lf 1080989262411497500) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62126769446959) (lf 87970057289736) (lf 62126769446959) (lf 62126769446959)) (node (lf 139652943691934) (lf 891817192172601406) (lf 139652943691934) (lf 139652943691934)) (lf 1026904286984699928)) (node (node (lf 84022336846697872777953286) (lf 8855337974269622157364) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16711688377) (lf 7231817306008113594376) (lf 16711688377) (lf 16711688377)) (lf 140203907735759) (lf 109960223178824)) (node (node (lf 12819112095) (lf 136351925076054) (lf 12819112095) (lf 12819112095)) (node (lf 13490495683) (lf 7969714092754625363980) (lf 13490495683) (lf 13490495683)) (lf 3178761) (lf 1080947480969052184))) (node (node (node (lf 7158066364012550996100) (lf 12080021532) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 828759099600830600) (lf 17047568460) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 132505178595529) (lf 7305631313796454940698) (lf 132505178595529) (lf 132505178595529)) (lf 3514795)) (node (node (lf 1695879) (lf 1080966176693944364) (lf 1695879) (lf 1695879)) (node (lf 12282405043) (lf 114359276273686) (lf 12282405043) (lf 12282405043)) (node (lf 8634112179769926238370) (lf 7969930293024530235454) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 6442680331)) (node (node (lf 18143619751945) (lf 136351522422836) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691405495) (lf 7674611221371986198536) (lf 106115691405495) (lf 106115691405495)) (lf 202317723467824) (lf 704523)) (node (node (lf 53328528744465) (lf 136355146842232) (lf 53328528744465) (lf 53328528744465)) (node (lf 113812943986883) (lf 8191291194421656813580) (lf 113812943986883) (lf 113812943986883)) (lf 3277079) (lf 864793393237590040))) (node (node (node (lf 13221601413) (lf 105559559241756) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 136355146301526) (lf 26941055131685) (lf 26941055131685)) (node (lf 1613973) (lf 7969885240535582031904) (lf 1613973) (lf 1613973)) (lf 3506545)) (node (node (lf 14026940557) (lf 11543429164) (lf 14026940557) (lf 14026940557)) (node (lf 101167217918116) (lf 13289062470) (lf 101167217918116) (lf 101167217918116)) (lf 16040911015) (lf 102266796302390)) (node (node (lf 7969714099905612644488) (lf 15704965174) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9371806279240076607646) (lf 7305793433487435923464) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 17114783927) (lf 16644104312)) (node (node (lf 11476967587) (lf 125357211287616) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 7231871355800711905300) (lf 48933166948361) (lf 48933166948361)) (lf 3211559) (lf 900803494800850968))) (node (node (node (lf 9740205143287027277830) (lf 15704178716) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7449485359) (lf 16644915320) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769417) (lf 7969876236634862157862) (lf 66526963769417) (lf 66526963769417)) (lf 105562176487435)) (node (node (lf 12013756563) (lf 9150666019036560490540) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 6493920521460625080328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 131407411962027) (lf 1523847)) (node (node (lf 1279039888305635348) (lf 1026930678686318664) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033730115) (lf 7305577262904345001996) (lf 5033730115) (lf 5033730115)) (lf 140204243271870) (lf 1117018061242564708)) (node (node (lf 11611185315) (lf 1117002666804346952) (lf 11611185315) (lf 11611185315)) (node (lf 1495239061920104516) (lf 828750302432985110) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3522871) (lf 10201333784)))) (node (node (node (node (lf 1138821) (lf 94563100622876) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 786508) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714439) (lf 999900282413105174) (lf 16040714439) (lf 16040714439)) (lf 3244363)) (node (node (lf 94567463469188) (lf 1117024657037197340) (lf 94567463469188) (lf 94567463469188)) (node (lf 11215908654132681342992) (lf 114358336749576) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1585320401457315920) (lf 936856486981271620) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1116976279532273688)) (node (node (lf 6715326495144419672198) (lf 1080962874132234292) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015911211163) (lf 7231844327605877866504) (lf 105015911211163) (lf 105015911211163)) (lf 140203773485231) (lf 13422911560)) (node (node (lf 14966579355) (lf 1917114) (lf 14966579355) (lf 14966579355)) (node (lf 15369543813) (lf 828755799320117260) (lf 15369543813) (lf 15369543813)) (lf 3195149) (lf 774702704563159064))) (node (node (node (lf 4630585349) (lf 100062001020956) (lf 4630585349) (lf 4630585349)) (node (lf 129204361732267) (lf 1917014) (lf 129204361732267) (lf 129204361732267)) (node (lf 1080978823360086160) (lf 7969930273233320935450) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3457381)) (node (node (lf 7600842271574581133446) (lf 105564659515436) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550856883) (lf 108862389141536) (lf 12550856883) (lf 12550856883)) (node (lf 195719848296484) (lf 7969930296323065118788) (lf 195719848296484) (lf 195719848296484)) (lf 1116987274648551468)) (node (node (lf 10330573015638421438472) (lf 12483739702) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 140200686117047) (lf 7674638242969750470664) (lf 140200686117047) (lf 140200686117047)) (lf 132507124760752) (lf 131950455947350)) (node (node (lf 87046200935750735069642768) (lf 139654621249656) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1035937878814244998) (lf 7969669061156398088212) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 3522841) (lf 128655343943704))) (node (node (node (lf 1105927) (lf 1080969471201902620) (lf 1105927) (lf 1105927)) (node (lf 1351106279510458404) (lf 16107044960) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48934106488855) (lf 828755800930730020) (lf 48934106488855) (lf 48934106488855)) (lf 3408249)) (node (node (lf 14027071633) (lf 11543511084) (lf 14027071633) (lf 14027071633)) (node (lf 101167217803412) (lf 108864805060676) (lf 101167217803412) (lf 101167217803412)) (lf 1892581) (lf 12214919222)) (node (node (lf 7969822190145161560200) (lf 128655075049526) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 175926223028256) (lf 8191237149027105013768) (lf 175926223028256) (lf 175926223028256)) (lf 25233924184) (lf 2080907)) (node (node (lf 12013887651) (lf 136352327729216) (lf 12013887651) (lf 12013887651)) (node (lf 13490495625) (lf 882806691967041556) (lf 13490495625) (lf 13490495625)) (lf 3162411) (lf 83569326784536))) (node (node (node (lf 1138699) (lf 15301640220) (lf 1138699) (lf 1138699)) (node (lf 7449600047) (lf 17047683192) (lf 7449600047) (lf 7449600047)) (node (lf 16711885001) (lf 8191327237512327004198) (lf 16711885001) (lf 16711885001)) (lf 9060483083)) (node (node (lf 29139004465171) (lf 8855256909476329340980) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526455) (lf 7674512142180183867400) (lf 12953526455) (lf 12953526455)) (lf 130857656139946) (lf 125356808634379)) (node (node (lf 2214846491) (lf 12482953292) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 5903633720499123699724) (lf 15235326147) (lf 15235326147)) (lf 3162371) (lf 136355146424440)) (node (node (lf 11611185285) (lf 1117002666804428872) (lf 11611185285) (lf 11611185285)) (node (lf 5436465227) (lf 828752501456273430) (lf 5436465227) (lf 5436465227)) (lf 3350935) (lf 131951596797976)))) (node (node (node (node (lf 1204359) (lf 128654403534876) (lf 1204359) (lf 1204359)) (node (lf 1515687) (lf 16107044940) (lf 1515687) (lf 1515687)) (node (lf 53331750395977) (lf 7674728322658879438870) (lf 53331750395977) (lf 53331750395977)) (lf 3178833)) (node (node (lf 1187975) (lf 9150395803058917769260) (lf 1187975) (lf 1187975)) (node (lf 12953460909) (lf 90169349013516) (lf 12953460909) (lf 12953460909)) (node (lf 1585320401054597152) (lf 972886383511928902) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 98959536390155)) (node (node (lf 819742003734659206) (lf 98962489655348) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104466155389082) (lf 8191075019440519381000) (lf 104466155389082) (lf 104466155389082)) (lf 9372026984762366017710) (lf 128656283328584)) (node (node (lf 1318945) (lf 125356808634464) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 891813890684928012) (lf 47834058006599) (lf 47834058006599)) (lf 3260687) (lf 9150359763266782461976))) (node (node (node (lf 4630683653) (lf 12482871324) (lf 4630683653) (lf 4630683653)) (node (lf 129205167055019) (lf 125351037239382) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728707) (lf 7674593220167616217120) (lf 1728707) (lf 1728707)) (lf 3457383)) (node (node (lf 3288473609) (lf 109962706092076) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 108862657576996) (lf 12550824083) (lf 12550824083)) (node (lf 125909249589412) (lf 8191327255104513048646) (lf 125909249589412) (lf 125909249589412)) (lf 864790093561856052)) (node (node (lf 88520954929289) (lf 9150449851752004452406) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200551866551) (lf 936849886690279432) (lf 140200551866551) (lf 140200551866551)) (lf 1859795) (lf 1138784)) (node (node (lf 864779649745617040) (lf 105559559340096) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 44535120453701) (lf 7969687075554907602964) (lf 44535120453701) (lf 44535120453701)) (lf 3440925) (lf 105563317338136))) (node (node (node (lf 581639) (lf 13422362652) (lf 581639) (lf 581639)) (node (lf 96768634470564) (lf 15705342052) (lf 96768634470564) (lf 96768634470564)) (node (lf 1540279456911376406) (lf 7969885242734605287460) (lf 1540279456911376406) (lf 1540279456911376406)) (lf 3506553)) (node (node (lf 1812111379) (lf 136350985551916) (lf 1812111379) (lf 1812111379)) (node (lf 170428463505430) (lf 828739306377019400) (lf 170428463505430) (lf 170428463505430)) (lf 1892553) (lf 1035927978913873974)) (node (node (lf 86871821664394) (lf 105565599137856) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115288670369) (lf 7674755336560062316552) (lf 106115288670369) (lf 106115288670369)) (lf 16712130777) (lf 136348502524000)) (node (node (lf 29140078338083) (lf 1116998268757999680) (lf 29140078338083) (lf 29140078338083)) (node (lf 12175202411205714526218) (lf 7305793440084505690132) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 3309873) (lf 1116976278525280280))) (node (node (node (lf 614411) (lf 2080796) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 17047568480) (lf 11745452199) (lf 11745452199)) (node (lf 1826911) (lf 882806693846089776) (lf 1826911) (lf 1826911)) (lf 810731504870522904)) (node (node (lf 12147925139) (lf 12483723316) (lf 12147925139) (lf 12147925139)) (node (lf 16711622839) (lf 6124994647185017716744) (lf 16711622839) (lf 16711622839)) (lf 1957999) (lf 105562176667712)) (node (node (lf 2080595991) (lf 131953878499404) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 7674521151578461880332) (lf 14161633475) (lf 14161633475)) (lf 3260675) (lf 774702701744455704)) (node (node (lf 99517413499013) (lf 131954818023496) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449731147) (lf 828753600967917590) (lf 7449731147) (lf 7449731147)) (lf 3473729) (lf 1035911484024815640))))) (node (node (node (node (node (lf 155659) (lf 8486529178191163850776) (lf 155659) (lf 155659)) (node (lf 10846928735012479320070) (lf 139651399286856) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027448519) (lf 828759098526138390) (lf 14027448519) (lf 14027448519)) (lf 3227975)) (node (node (lf 1155085) (lf 136347495694364) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 139654621642872) (lf 16040583343) (lf 16040583343)) (node (lf 14966964382) (lf 7969885249331675054128) (lf 14966964382) (lf 14966964382)) (lf 10201653272)) (node (node (lf 810731505810817156) (lf 900818887292551220) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16711622837) (lf 7674521149379438624776) (lf 16711622837) (lf 16711622837)) (lf 132507192090831) (lf 1116998269764829248)) (node (node (lf 86441664369572614550798358) (lf 125356808634454) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 55530505183301) (lf 828750301761896460) (lf 55530505183301) (lf 55530505183301)) (lf 3482023) (lf 1026904284635299864))) (node (node (node (lf 1335443) (lf 864790088797028380) (lf 1335443) (lf 1335443)) (node (lf 1515697) (lf 136347495694412) (lf 1515697) (lf 1515697)) (node (lf 62127843385361) (lf 7969930271034297679894) (lf 62127843385361) (lf 62127843385361)) (lf 3440993)) (node (node (lf 1695883) (lf 102266124894252) (lf 1695883) (lf 1695883)) (node (lf 16174817457) (lf 87970996813846) (lf 16174817457) (lf 16174817457)) (node (lf 15504007331) (lf 1071971072872398928) (lf 15504007331) (lf 15504007331)) (lf 229387)) (node (node (lf 18143619768329) (lf 125356405981236) (lf 18143619768329) (lf 18143619768329)) (node (lf 11732417495893667069982) (lf 7674593206973476683784) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 202317723713616) (lf 136348502523980)) (node (node (lf 53328528777241) (lf 1117018064396681316) (lf 53328528777241) (lf 53328528777241)) (node (lf 98530627489893313900199942) (lf 7969885229540465754124) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3195157) (lf 8855247886883911794712))) (node (node (node (lf 13221568645) (lf 136351925075996) (lf 13221568645) (lf 13221568645)) (node (lf 8633913990596238000266) (lf 1117018059967332438) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1777861) (lf 972878685319921696) (lf 1777861) (lf 1777861)) (lf 3441009)) (node (node (lf 9731940489) (lf 1080958476085723180) (lf 9731940489) (lf 9731940489)) (node (lf 169328347742228) (lf 12349423658) (lf 169328347742228) (lf 169328347742228)) (lf 16040911075) (lf 98965106982964)) (node (node (lf 119307817394313) (lf 12214599734) (lf 119307817394313) (lf 119307817394313)) (node (lf 7084410014100092207262) (lf 7674701293364533772296) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 16712130791) (lf 16107233392)) (node (node (lf 105563922038928) (lf 128655746056256) (lf 105563922038928) (lf 105563922038928)) (node (lf 48933166964745) (lf 8191075026037589147668) (lf 48933166964745) (lf 48933166964745)) (lf 3195173) (lf 9150449835259330035736))) (node (node (node (lf 9739988966106397196292) (lf 136347495530524) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719403) (lf 136354877866086) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882121) (lf 972878685722574886) (lf 66526426882121) (lf 66526426882121)) (lf 3383707)) (node (node (lf 10403111059) (lf 139649520238636) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 5534689829625983565832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1974473) (lf 105565599621184)) (node (node (lf 18143888236557) (lf 109963645648968) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115221553312) (lf 8781623031379431981064) (lf 106115221553312) (lf 106115221553312)) (lf 140204310257855) (lf 128658162089995)) (node (node (lf 55528894275589) (lf 1117021363334217792) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388921869) (lf 7674755343157132083220) (lf 44535388921869) (lf 44535388921869)) (lf 3522869) (lf 1080947480969527320)))) (node (node (node (node (lf 548899) (lf 1080992563630833688) (lf 548899) (lf 548899)) (node (lf 12282290339) (lf 131948912230476) (lf 12282290339) (lf 12282290339)) (node (lf 14966972619) (lf 891813891356016662) (lf 14966972619) (lf 14966972619)) (lf 3424585)) (node (node (lf 774698310208405636) (lf 139653278367772) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62126769446957) (lf 90169080578056) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332690018337) (lf 972881985465417790) (lf 53332690018337) (lf 53332690018337)) (lf 1035911486239457304)) (node (node (lf 84023517438318590189256710) (lf 98961818484788) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 136902151184537) (lf 7674539163777948139528) (lf 136902151184537) (lf 136902151184537)) (lf 140203907735727) (lf 13422362631)) (node (node (lf 14966595743) (lf 17047175254) (lf 14966595743) (lf 14966595743)) (node (lf 15369543875) (lf 828752500785184780) (lf 15369543875) (lf 15369543875)) (lf 3211529) (lf 1116976278524887064))) (node (node (node (lf 1089541) (lf 98962489376796) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 1117024657037197388) (lf 1400875) (lf 1400875)) (node (lf 132505178546321) (lf 7674566195271317061658) (lf 132505178546321) (lf 132505178546321)) (lf 3539297)) (node (node (lf 1433759) (lf 1116994973712973868) (lf 1433759) (lf 1433759)) (node (lf 12550840499) (lf 91270202834976) (lf 12550840499) (lf 12550840499)) (node (lf 1876069) (lf 7674737355146901635140) (lf 1876069) (lf 1876069)) (lf 136348502523932)) (node (node (lf 48929945329673) (lf 17047126068) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691405487) (lf 828759097586614280) (lf 106115691405487) (lf 106115691405487)) (lf 16175194321) (lf 9060483158)) (node (node (lf 53330676293657) (lf 17047568570) (lf 53330676293657) (lf 53330676293657)) (node (lf 127007083520195) (lf 8781587004781436207116) (lf 127007083520195) (lf 127007083520195)) (lf 3293463) (lf 102264782553112))) (node (node (node (lf 11074183301) (lf 1026926274868150300) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 15301640288) (lf 26941055131661) (lf 26941055131661)) (node (lf 118761350267028) (lf 7969930276531855818784) (lf 118761350267028) (lf 118761350267028)) (lf 3539313)) (node (node (lf 10805715081) (lf 94564443144236) (lf 10805715081) (lf 10805715081)) (node (lf 101167217918100) (lf 13960151120) (lf 101167217918100) (lf 101167217918100)) (lf 16577781959) (lf 864791193073483830)) (node (node (lf 7969822190145161576596) (lf 131953610063926) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1581121) (lf 7453367386077380771848) (lf 1581121) (lf 1581121)) (lf 16577781943) (lf 16643981323)) (node (node (lf 12013838499) (lf 126456722931776) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852041) (lf 8781397857995132813332) (lf 48933703852041) (lf 48933703852041)) (lf 3227943) (lf 8855337958876459368472))) (node (node (node (lf 13490069641) (lf 131948912230428) (lf 13490069641) (lf 13490069641)) (node (lf 3154468903) (lf 2081002) (lf 3154468903) (lf 3154468903)) (node (lf 53332287234073) (lf 7674737338654227218470) (lf 53332287234073) (lf 53332287234073)) (lf 109960223064075)) (node (node (lf 14161240211) (lf 1144046258291081260) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 828743704423596040) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 131407411765419) (lf 1523723)) (node (node (lf 1279039888305635340) (lf 1080973874214862920) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13356277955) (lf 7453151215494289850380) (lf 13356277955) (lf 13356277955)) (lf 140204243140798) (lf 139653278367755)) (node (node (lf 12148056227) (lf 13422477384) (lf 12148056227) (lf 12148056227)) (node (lf 1495239061920104460) (lf 7305631311597431685142) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3244351) (lf 125354526933016)))) (node (node (node (node (lf 1204357) (lf 11543085084) (lf 1204357) (lf 1204357)) (node (lf 12416508069) (lf 15301640268) (lf 12416508069) (lf 12416508069)) (node (lf 16040845519) (lf 1071957876451164182) (lf 16040845519) (lf 16040845519)) (lf 3391821)) (node (node (lf 385055) (lf 810742496027377708) (lf 385055) (lf 385055)) (node (lf 11216124826914795126800) (lf 118756383326216) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1585320401457315872) (lf 972885284000301124) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 139648178380824)) (node (node (lf 711652314142883974) (lf 1116991671688069172) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 102816351084699) (lf 7305631303900850290696) (lf 102816351084699) (lf 102816351084699)) (lf 140203773452495) (lf 109960223260744)) (node (node (lf 12819095703) (lf 16107651184) (lf 12819095703) (lf 12819095703)) (node (lf 1026930679425286276) (lf 828759097855049740) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 3162383) (lf 94568200896536))) (node (node (node (lf 1409392645) (lf 128655074705436) (lf 1409392645) (lf 1409392645)) (node (lf 102815948431523) (lf 16107044950) (lf 102815948431523) (lf 102815948431523)) (node (lf 131955422773392) (lf 7674584212968361459744) (lf 131955422773392) (lf 131955422773392)) (lf 3506533)) (node (node (lf 1140957193) (lf 864785692898099244) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 111061412429856) (lf 12282388643) (lf 12282388643)) (node (lf 195719848296484) (lf 8781623064364780814404) (lf 195719848296484) (lf 195719848296484)) (lf 819754097288069172)) (node (node (lf 88520954929301) (lf 1116994974384062518) (lf 88520954929301) (lf 88520954929301)) (node (lf 140200686117039) (lf 7969786148149640167432) (lf 140200686117039) (lf 140200686117039)) (lf 2023651) (lf 136348502523990)) (node (node (lf 87046201075363972919787536) (lf 109964048269376) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1035941177416278150) (lf 8191029990041315360788) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 3195163) (lf 1080966175351767064))) (node (node (node (lf 73735) (lf 1116998268757737500) (lf 73735) (lf 73735)) (node (lf 1351106279510458380) (lf 16643981408) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 52232641372183) (lf 828759099465662500) (lf 52232641372183) (lf 52232641372183)) (lf 3424633)) (node (node (lf 14027202705) (lf 125355869110316) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 118760544075846) (lf 1499191) (lf 1499191)) (lf 16712081639) (lf 12214255627)) (node (node (lf 1269787) (lf 1116992771199860790) (lf 1269787) (lf 1269787)) (node (lf 175926222913568) (lf 7674737322161552801800) (lf 175926222913568) (lf 175926222913568)) (lf 3080313) (lf 125353386082400)) (node (node (lf 15235113123) (lf 1026926274868412480) (lf 15235113123) (lf 15235113123)) (node (lf 14564335817) (lf 891813891221798932) (lf 14564335817) (lf 14564335817)) (lf 3309867) (lf 1026904284635693080))) (node (node (node (lf 106507) (lf 1916956) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 128658162090080) (lf 11879702699) (lf 11879702699)) (node (lf 14564270233) (lf 828759099868315690) (lf 14564270233) (lf 14564270233)) (lf 83571943637016)) (node (node (lf 29139004497941) (lf 9150404814656219037748) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288719513) (lf 7969660047360073564168) (lf 106115288719513) (lf 106115288719513)) (lf 130857655943338) (lf 136351925198968)) (node (node (lf 2214846487) (lf 1523788) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 7231799293808627335180) (lf 13624729795) (lf 13624729795)) (lf 3187075) (lf 136355146457208)) (node (node (lf 15369347237) (lf 13422559304) (lf 15369347237) (lf 15369347237)) (node (lf 5436465223) (lf 7305649325995941199894) (lf 5436465223) (lf 5436465223)) (lf 3375425) (lf 136349643374616)))) (node (node (node (node (lf 1335431) (lf 1080958476085461020) (lf 1335431) (lf 1335431)) (node (lf 1368201) (lf 16643981388) (lf 1368201) (lf 1368201)) (node (lf 62127843418185) (lf 7969876227838769135638) (lf 62127843418185) (lf 62127843418185)) (lf 3359063)) (node (node (lf 1302673) (lf 819749696624312364) (lf 1302673) (lf 1302673)) (node (lf 11879686289) (lf 12349177868) (lf 11879686289) (lf 11879686289)) (node (lf 15772459235) (lf 999907981276201030) (lf 15772459235) (lf 15772459235)) (lf 100064618266652)) (node (node (lf 1253401) (lf 1026919677798563892) (lf 1253401) (lf 1253401)) (node (lf 102816283967642) (lf 7969732104954111623176) (lf 102816283967642) (lf 102816283967642)) (lf 8855513644349823500462) (lf 1080973870792310856)) (node (node (lf 35736342749209) (lf 15704997984) (lf 35736342749209) (lf 35736342749209)) (node (lf 56630151028807) (lf 909828289194442764) (lf 56630151028807) (lf 56630151028807)) (lf 3293455) (lf 1144008873553002520))) (node (node (node (lf 4630814725) (lf 1523740) (lf 4630814725) (lf 4630814725)) (node (lf 129205167022243) (lf 15704260694) (lf 129205167022243) (lf 129205167022243)) (node (lf 1728659) (lf 7969741125347505913888) (lf 1728659) (lf 1728659)) (lf 3162479)) (node (node (lf 5435957257) (lf 8855337969871575646252) (lf 5435957257) (lf 5435957257)) (node (lf 6863008549520194945170) (lf 114360215797796) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1892455) (lf 8781623065464292442182) (lf 1892455) (lf 1892455)) (lf 900818890580885556)) (node (node (lf 119307817394327) (lf 9150485880549023481910) (lf 119307817394327) (lf 119307817394327)) (node (lf 140200551866543) (lf 972878683709308936) (lf 140200551866543) (lf 140200551866543)) (lf 1859763) (lf 15301640199)) (node (node (lf 88521290481808) (lf 1026926274868248640) (lf 88521290481808) (lf 88521290481808)) (node (lf 48933166964805) (lf 828750302298767380) (lf 48933166964805) (lf 48933166964805)) (lf 3473693) (lf 864774697781821464))) (node (node (node (lf 1122439) (lf 6443073564) (lf 1122439) (lf 1122439)) (node (lf 792728653582860428) (lf 131956697071716) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1777753) (lf 7969930278730879074340) (lf 1777753) (lf 1777753)) (lf 3539321)) (node (node (lf 1812127763) (lf 17047060524) (lf 1812127763) (lf 1812127763)) (node (lf 170427993604118) (lf 7231754255613330292744) (lf 170427993604118) (lf 170427993604118)) (lf 1974501) (lf 128655074705415)) (node (node (lf 102265185853578) (lf 12886425664) (lf 102265185853578) (lf 102265185853578)) (node (lf 106115624272048) (lf 7969930263337716285448) (lf 106115624272048) (lf 106115624272048)) (lf 16711884985) (lf 136348770959456)) (node (node (lf 55528357404707) (lf 139650862415936) (lf 55528357404707) (lf 55528357404707)) (node (lf 129206509461699) (lf 7453367392674450538516) (lf 129206509461699) (lf 129206509461699)) (lf 3391797) (lf 10201251864))) (node (node (node (lf 1155211) (lf 125351037239324) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 1117024657037197408) (lf 12819226795) (lf 12819226795)) (node (lf 53332690001999) (lf 891813893100847152) (lf 53332690001999) (lf 53332690001999)) (lf 819738704125280280)) (node (node (lf 99516071190661) (lf 102266661765172) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526453) (lf 6493929528659879837704) (lf 12953526453) (lf 12953526453)) (lf 62129856897103) (lf 12886007872)) (node (node (lf 4228112411) (lf 136351925076044) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 7969669056758351577100) (lf 15235375299) (lf 15235375299)) (lf 3293443) (lf 864774695634042904)) (node (node (lf 125906229502117) (lf 136352864600136) (lf 125906229502117) (lf 125906229502117)) (node (lf 6375989319) (lf 7010510428015306260502) (lf 6375989319) (lf 6375989319)) (lf 3522881) (lf 128653061783576))))))
set_option maxRecDepth 524288 in
private def p18997 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dc6b34d69853a0d7a2decd610b79359e21083ee9acb0a240ce83629ac701e403b816f835205ba6b0c6570aa9357e03f80c901692e6602680908c0b02fc05b80bd17310ea61d4860500d535760c780d51a4d0c9e1358351064d356e25184f29aa30104048410d83020b6408645ad832e045a255c4ab1aa10dee2a6856a86f30dec1bc854284df0b6406d826f0b5a04326acc50d0ad5355e0e48d1d1a36081a6aac2ad0599354e289856a9a8b141427b4d4383360d1a695c3310169348e13c819b1a85104e20983b69a3f127c27c4d179a4606d2333c0cd012119960158396885718b421545d583961752331c197023516462c8806a8cc310541b783b28bab17541194659832e038c08a46518ad2122a325c569050e0d2a074c02701d20b3c101437581aa06fa1b9c37506e6150a321c0d508650bb6071811685cb0b9429d82ec8aef01742bb464182ee345a31fc1771a8918f60bb8d2a8c7705dc320406b80ae01aa033c05700cd01a602b8068840f016c103415980f205621d4c05d07510e9e02e83a6875701741d5420b80b6082a087c059021d043602c810c87bb01f41ee408d80ee023231ac42107d908ce03d82328c1f196430745eb8cb217aa319c6590c65185e33286168bb319942ec45bb8cca16ea2bdc6510af518b63308d1e8aeb19842ba46018cc218fa070c60101c117fe30085fe8bcf18042f345b58c0216d20c3c62d030d18ae316862a8c3718b430d46138c5a184a311c64b0c79186632586188c23192c30845c98c9618d22e3c6670c75170631186428b47188c2e445798cc615e22c1c6630b8d061e2e0818681c3168c07040118b0600422bfc57f002115f62be80108af715ec00845798af200422bac575002109be02d826e99fb020c67e4cf7810633da67cc08319f10f8604283e0812b01fc04a421580c60852124c0830491090604182408487020c12142458106091266bc08319ad091e0418246876701941d9411580c2045208ec061023901ce02f8072812301fc048408f80fe023a049c07f0125045e030811681df0204077415d810205720b0c08102c10ed603283b4876f01941db4ce186ee3382665c063199504ee09d8d4e9aa312a40164d4f81c6046603081188bb702f42ed4d4d8316046e030811a8b3b167419543b980ca0ee26a5c25303d135261dd8d478abe11ea69dc5050ae117ce31185f28b9f0cac2e786510bdd17c60c085f08ba7004469d85d29a8b036c090810c8413016c1044d4381ae349e20480b49a330a6405a429b853602d2302c6050b19181e32786010bfe0d5a137c26f1a31166e04182770169165e06981be81330264693810e800b02642cb859b0cc219442c68607000a0e9a1f1c08507c50016002806a8c3b0b642f8442b8c3a10aa2d0c5a10131350604c85970cc216340354d2b80ae049c0874d1f8b2e02622cec59d0131347602b8d1c80db015c0364d1d8066019a320c127017609a42f8c0570be2188c2e982070016000c68e45f180ae164c2d78d2a8b3b167432085f08c1b004404c8d1f0af1175e31185d68c07194430145f58bea18322ccc599013134fe69e8356846301ec1184d3d8cae17ea69dc6230afd34e621d84968caf196432b459f8b3e026269bc22706c534d6110835e9a67102c05a45d58cc21752698c6510b9d348e2e285918ca216422edc05b0bb5343e161860b9a1e155a0a0c0430281176e01880668b2b198c2ca45cb8bb60a5a2c0c0b904a60a5a2bbc5cb0ba615dc2c0858d0c16348a697c59b0131348e691806a9a5b19443034d2b80ce00040864d29810a101405a4d259a4a02622d5c6510b55349e2d586510b3534962ce8ce5021917762c085dc9a4700141d445a98cc216a268bc059006602ec09380670132345c2c645b98c8216e268dcd1b0b95348633085ca8b6f198c2db46058cc2181268fc6630b31174606081b30132345c2e1415f8102057a2d6c5ad0c82174268ec10d00ce16a468dc6610b19169e33185a69a33072c10345db8132176c68bc6610b2d345604f864981420d322c3c5870c91058e04081628bdb142c2b6458b8b1617b2689c1a7092d3446079814c9a1f19542efc6650bbd161632b85850bf60d4a686c3a108b1342e15682ce9a13152417c8560839f073c0164d07835e0d522fbc35505ba17dc2f4c6670bd134160d483549a070c14680c2af02060b3a2d9c5450ad916262c485b28c3f199c30f4cff8b7a178632c85e0895b009c01484ac99fb075c140824299f71194084845a99f309fc12041ab852606ac1ab4cf784fa090a67ac555092a10ee32b86590c4d10c621880a3087533ce18d831f0106073413f824299e30ccc18d4cef838206fc0c6835e89130ddc2444ced85fe0b32675c0e3020d33a604f80a3090d339e05180b1037d0ec603283b08283017c067814100e5339632085ac99c70abc16641d1814e02b401641cf839e07442a14ce180ca10341d84cdf831e121a66ec0cf031604f40df46218cc218820e3c09d0152070a0e0c1c7013e070266dc5450ac1336605781c28913021420683e0890b122405884848ab311c42ac4cd783a6090266ac55719a712cc32a86318cca18c2668c46b0ab103be077815c999f10f421f802c921b243423b87a6999b0a3c2964ccb83a609f410a4cc988c210746624255851e0952663c41f084a289a662c3a107a1) (ReplayFast.packedGroup 6 0x1cda704cb0b1527017c0328a929b770eec6dd4dfd86b207126ddc39f08f534e60a481c496ab34e42ad4b0b877a0f1405680a900be2c2c2438b549987051423d4b6782fa36ea585c3c3015a02a42238a89890e3852281c06300be2ca402a8b67195a09cc28146938d6a1b240f1876a8bef177c16144d780be2a221d4c0a9013a047c0e286dc873f02a404e805f073e2c2c2fb855f07520eec23c81c519860f141de8b3908961b7434984d71bf9330e23c855f1bfe330a371ccbb16750ea658583a909d211e434143a9961615742af806300c21b8c17582b508ea1ba2007c00f00060ea22fbc5f716160e7c23c8cc29c0f0a8c1b34cc389d21394349868297bb017c59c4af180ca2bc41e283cb17b92bc6032805f15e60ef457846dd80c2017c70745f79616157c36e85f7073e02b4054847509161c8c704805f078a2d0236ecb0b0abe0e7c36e86e3078a0f2c0328061181e3244091844b17ad1b8e58584750abe02b405480610da21c34084848718291b7658584750dba1b44703870c8dbb2c2c2af839f00ca017c66184250e6a381c37184d70dba0e8459d4e078212381a39ac4e50e69381e585855f00c2017c5804cc38db21cbc030805f02122c0265dc3c507963242585ccbb16160e7c6618e151c2e0c3417e8e069c2b019402f8b65078a32f2703c0a9013a0714030805f09b613943498e211bb22c2458d8e0702120b645a4864b195a1cca6ecc06500c20f14611812718991a4e34584250d25330e2748cbb161602a404e80610d06385418682fd038a38143688bf102121c3265dcb0b06223862102cd1d0b1a08143164b0b873e32ec1888e170ac213a42a28cc316160f3c3914cc38e1a0f0c7044cbb89d2387a592c06500c6017c1e183cf16490e7e65d8311073d32b6032805f16ce13045ac4b5b815201940308c2719720b642608cad0c96330a1cfcdd916b632ec05680a9013a0194031806100be071427482270446136c27284391c3e2d7c6138c731972317c6278c89024e381413486690d1e0e7c3204c3997f22c7c0938c389c43018c030805f1652300c0938c3e9c3f387c710872f08de1c32710c46508d21c5a70fc68b0d0611843424b5b861a32ea585c06500c2017c5b28b0b08aa2d6a70ec4e90c0532ee6ec805f1c2e2d046ec8e171c3930a60308065015a027421c8cc1185232ec1e384550e19387603080651952327c60a83c708aa386e274870c9c2f02b40548e169c2b02b405480611c2a38640958e171829386605680a91952385e2b085450915385605680a900be15842a2848b1681384e59f81291601383e5df8e0f15de018402f8e1182422c02707c061177e017c5894bbf977e049c0968bb2977f2efc0918bec9c1b048c6084e0b824e312258ec09d015a10ca57cc06100be2c2c58e812115f138260328c9e9bb3157c6ec4e078db206bc36746158aea18543164e058e2e1a0c0d786fa8bc317843134e0386660d8a700c06300c20cf415a82ee9bb313a46ec4dff80ca018402f8c0f1676049c6214dfd8d1e1a0c1d086849bf7018c03082ad05d5376627280ad013a10e4567461586460b6a301c0ad013a37622fbc06300c20cd4172432782f20c9a2bbc577041105fe0be817f0bed0fd629e854103b10f760e482730411010602080c700e5009600d8021004a00ac667844e87170fd41f283dd0716180c30a4df9882a0eca6fbc4a309f537d61b883e09be715342b6431580f601e45968315161d37c60c2827506550dfe1bf8542826f04dc08b4def835e35d26c5cd8b0ca937b62a5856a9ba3153419a856e8bc70e1c25842c79ba2178c1634da9831a36a26f5c4b107da186e30d86369bd30acc07e82d29bcf013404a4ca199322d0c1e08ca08c6718cc3234d918966364431c4de58bbe0b1a6f1c07f010607fc1314de183e6097a6efc1f305a9377623c85609bb711f424c45ed8a9617b25cac4e7086d2df61298b9496ef376c5be83e516ed376e1f383e91839376629784389baf11f427e85709773121c2b84b69977e2ee40b38b689bab0b142f38dd38cbe15526e8c5c90965373e25985c90bc5373632a85568b8303dc16245038a0617042cf4dcb83c63352263c4c70a8537262c385269b8f02140418d449b8b07cc1314dc385ba15542c5865e9b83141429a4cd399a615526dfc169171907560ea81d70a8536f62a181d7063d099e03d82670b3d15d602d81c90ae936ee06f80989b7309c40c28d2e95b702e40608ada8927123c2498b6083d307240f44db783260c540b140d381a636d60c780b49b67325c1e58ca49b6310541db41cd839a090213cc18d04f20d6c1a34daf808a01ca5b5c3e707ca2daa6d6c5291b57161c32d4bcf84d209b45e74c1f879e0f2c60f4da9810609fc05a4da78af2163a04cc059013136960c880e7023936562068d949b47064c18a827f068d368618a8cf89b3f0cb415a83189b3b18c42594d9b83e60b326ccc10306020b3a6cbc27f069536561bb83b29b2703340474d918bce0b0a6c7c53f09793636157831e9b1718c42584d89855e0b4a6c3c30105a90b460fd82d09b0b0ab41684d8384760c7a6c0c6570aad35fe24f84f2887710ec2aa4d7d854e0d9a6bdc383096135e623185549aef143c05a4d758aaa35ce69e83549ae30a3c12b4d6f83f60b326b6c23b09e935ae11d83189acf0734121407d80fa)) (q (ReplayFast.packedGroup 6 0x4c12981eb095e0e5a25dc0ad013a0084009864a852f02f401880650776018461183cf025e308403385930bba19c45bc806100ca018c6008269015a02740108013086a0e5c29184bb052e094c5fb4671813a004c04843ab8756002a2d3c0a9013a06fa0a2c00b15260eec0328bd915960512249c28f06ad0eae054809d029206fa0a2c145079e0f34657414599620f2c65c400b8016019455a400b80022a4c018806500c601840968bd907560514249809702ee05e46078c01184230241e7800d0bb6308c2c6858f0abe34842d380f90016081c6e1875c89272a4c000812d006201940318061092631bc6108c8501b6176c2d0c58f0b4e03e2249ca93000204b405d8031001a1dd20a2c3ab152602ec000803100ca0184249800d044e0514607449397b201941138c9a875700041d580a9003a05721d5c065013a004c0488b82828b05dc555400d89222a22004c07b039615e2003c46108ce0e7c3ae40018776019402f8009001a00040a283ab000e19c457940078776018402f855f159619c45738ae908ae001c08f847a875702b404e83bb028a10e4000849300120194031806100be01540098b3b16422c0459c83ff0306115c1b586030a66328459784c1075617d42d0866715b90516000849300ca017c0a28b3b16720ef459e4145892600040a24ad580ca017c58a8b19077a2c5a0a2cad5001a05146a44b03877a2c9a571cae3077a2b7a57acb31077a2cd22d0c07704d202e42d04af180c2017c58183bd160d2b5602f8af115e92b2e0a48d46800302b4000809d077610ca338c1451a8d000633883cb00020034032844917c52aae09387759a2e019a338c4930002019456a40018002047c1e28493001a0eec6a383bb00ca32ca000c3c109262b2c004800d09260f0433880630eea05145e6822700022f4a3bac00909260f0433884570d0919c60308aaa8927111c006414382862cec1e68c9082870f1c1df8b38801b2f6400480650c1600340a1867109261dd465c83cb089a32c23bac065079a0f3c2268cae8ce3050c02f8671078e0f0c1df844d16a119c603180610eea0f146398c27189e049c0008b5a81330f1456c400187fe01540c184570ce202f4134862d0132163400080668e6b0eec056809d08721cbc291846d0e6a1cda006c065001a2d745f283cf17c52d761e38afb878a2fa2006c06500be0034579460b80ca182c57d83c7164b0f146524afb993a2a561e78c9a8eeb018402f8b1b16be2c24248869388ae1cba249c47d00ca018402f8b1716b2124c58284530e5d192e70a84348c3b1de414787068c17019402f8b3b167e0f0c59e45d58c160b12285cb5d07d22b8a26bc54d1c0112e662283c5188500262ea861d0012192c3ac40098012135c22584d70c3a002425c83bb015a027402f850b16720ef470b8b3c8a1700241cf83bb1986135a25cc44b078a0eec056809d00ca136421c87751859002630e85d5073e1d741dd80ad015201940318693078a0f1c25c864b0eb2155432a865b0c62161c0048a950916152c26984fd0a16149c3ad4a9589b230a2349c05f152a2a5a325c3a10e5d12e61e083c5077602b404e8063196a31b434984b90871187626b861d08be17541cf875d1b76040c320cdd50d8d1876032805f0c3a2a545ac461d8c3a0eec056809d00ca2a5465883cb086632e230ec5d50cea135c054806500c2017c57d841908962bac54a8b59193a32f46118223017e18241138c8704d2050c6268dd902ee18ec320868b0c3a0b5c1fd830b1956192c65f4143815202740a14afb8baa0e7c3ae8383152a0f443088aed8cb6155254ac5d5073e2a543ae4aeb80ca018c6388b2518dd182662e83cf18b5135e2ea84d700ca017c579860917c62f5c1e78be50abe1d745c4872e8c1317541dd80ad013a0e7c3ae843909b21d643048a9588ce1cba304c39f0eba1554329861f1a1a1cba26bce0909ad12e626084d90eb1003657b83c315e900261c184b909621d5a003c06100be2b9c0bb80ad013a10e40318aeb00ca2bcc02a85330c062bb457d8bcf018210042608007075600240068098800f18246968ce51a5e001c08745d58baa2a545ecc3bb16392a9635781a90e0d2a56544805f152917561dd8bd9154a17543bac39f1985175654485d5078e33d43ba4b5b844e32223bac5d5078e2f6454483bb073e02b404e80630eea30a421c8c730446317c01981c9044e322405e826918f61a540338d5706160bec2c68b5b1a42082263dc061184e02a404e811f024e06fc62747758baa0e7c26c877307421cda349ccb50c0632da2eac39f1c1e2f645528a8907760e7c05680a9013a019465c84390c0614cc65f8c8719ea088c26f8c5d0baa050c62645d5806601940318c71017a09cc0308c23015602a409381770c761a5430e806705ae0c2c1828cab0b1a1dd42ea8693068e08ec63d4e1789b210e2552ce0900ca2a92704ca8907760f041e38b1d17c2111c5f44d398152027469c4bd995120eec056809d1c1210cc5ec4e099512385c54483bb015a0274704839f1c1d385e1dd8065089632ca704c433194932ce58e8c2d99362c2e1e08c9495132c2c7048a89079601946168447196530b605680a9090d2e262ad86530c3e11625c1cb83185a05a45c44b8382d605945c14a89879e02b40548a888287050c0df4e1589be0e5a707c46d08c2) (q (ReplayFast.packedGroup 6 0x3112336c4e708f512ee25d884e8cd706a43c5466985ea0b92328c0010e45192e00087208c7f000437d463d81e60f520b1c02702c5182e07982c48c1334fc2aa43e388220a041f146038a96134a1f1c24900560f8a300c2e90bb70644073815c8b93035421c45c5864235d2063c333018d170e0ab83d489db0a7427645af9bca19520dbc1b702e516ae1ab85a99a7a155a2d0cdb3167d15de20885348aeb10ec24e4569853a099228ec4db1359146e0d48d748403080425e45038ed20004271871e8a03000435f44ed83ee099225dc1a70f81129e00086a087ab06a40b6427d83a609f412440c78ae215bc2a580c6875715142b7439d80021c721c5c4711bdd03a607180e886db0db41c5439b870e37aa1ccc05b1b7109be0c0826e83d300cc0f4437b832a057209bc18b026d0dae1878ddc864f02f456d4315855e0c62077c19501dd099e2768cfc84b709f466b423189b2139c1d9400f8982003a0e5c417050202d20dbccff058906d62108494836703dc163417d8a760c620bbc1e319a5051615a82e6821f0cd46f9410d855e0c6a06fc0cd0125031e208828109de147a007c00f0aed030620b819b0ca102de12d8dbf1861025e0e48271040d019e0638d50808f129c016403d83a633da01bc34906f60d1a010c51b0166147200fc23b04b9003603c80df02fa1832005c04707aa01ca003cd8b0aad0006056809d00c20eec0058001001a001c1e383c50866309a003c06100be2c241e18b070e6a1144003400d8002002c1dd80ad013a10cc223806115e20f041e28c1c800300040a28d49003d002614b865c80030004223814480032f64005802100ce017c1d58af504d2051400f814915aa03040bb811f0002036c02a8037001200340db8097061619b2004c06704d2052456a80c1023e036c004810d05b216bc2f983268013017c5a8803d06d6052456a8067023e2d1c185817701b6017c02a866d012e06cc1cc80b7165a00242cc403780be00841d5800b15ea051400f814915aa0d4401b83f7016e2d1a01bc05f00420eac0058af5028a007c0a48ad506a20d3c01b8ae300ce09a40608177023e000404e8055003a004c08783bd001a2d1418a81b502ca023c586824b1b6e2cac0e582310bae099a18ac17701b6017c02a85c5012e16ac03d80790c7e2cac58682d71b45043e0a48ad506a2019c13480c102ee047c06d805f00aa2d445a3836b007a0c542cc8009165a043c1ccc05f003a05946db8b0e862b0d3c05580a900be0c5417d8346821f036c087403780160084033805f07562bd41348145003e052456a80c102ee047c00080db00aa01dc01b816b012e06d40d9800d06a22d1c05b810f8c5a169407c40b780be02b4054840107fe2d8c3288b60812f17142e185ab0c5a0e74087406780c6017c5818b2280432f640058001028a007c0a4811f012e19c411180db00ce02ec1e280ad0152018c5c98b911a3a16342d48d21004218f40868bad07422e8c24583dd0ad22eba033c0bb0062036c0b585a100cd025e1e2803101b6018c02a8c3d0ce22e2c03b80b7044630dc0e480971a3a0e646d34097839201dc05b8d1d0b1a16a46908575021e0e6c04b820884b705ac0b28b84828b00040a281230016007c25d850108ae096a280c00b097614040a283c70002048c1e280db003e03cc031806100be0e7c34a814d033a126c31785ff17b231cc1858707044e32242ed858d0b5204341aa45018eba1a4c1cf44bb877602b404e8433001605141e283c7015a02a425d8457090e330225dc001028a048c00583c5078e03cc030805f0e5e1a142ad814d0cba067414bc62b0939096e39b83110d0905160a2800b08aa1caa0a2c001001603cc030805f04b60a5c0a68145073a1a120a2c25b00be00040798061052e05343348b1b003e0eec25d805f000203cc030814d163605145af44bb82ee017c056809d044e2cdc06084390c06148c28143ab844e007a14bc01f00162f6400080db04b6017c5af83f7038e018c02f8b2900aa0d741ac8b37169209a406282d90302349433482f70cd5096e02f800102422c6c08f85a6803f000402f801f04b60a5c0918125167d0a5e12d800b00c2017c58083c71825096e000801f00be002c1dd806104b62c041e28b1d1c19096e000801f0246111c02f800b07762f741de8b1d1679007e02f801f17b2182c59e800b077a111c59c41838b922bb20a2c00d0d15007e00f80bd016e05143388b96828b0eec056809d028a14cc21a414580160f14032860b088e30b200fc0010062019c00f8bd9088e182a010c18308ae043a00fc00b0782018c63183c5192a163430083bb015a0274032805f0872180c2918533194231f420084c104da1402005ca93004201941dd800100c2303c0918b1d193602fc06d806318ca017c02a801f028a327c0c183f9052e002c63f82690bb61634316807b00ee01e463c8b9d186608b412d8da080170084549800100c20194607812301b60eec0058b1d193602fc0a28c9f03060fe414b80a9013a0d6c0e1429780c20194607806318ca01541728c8d04e20b643358d24828b019401083bb163a326c23e8a8880432a4c1dd80ad013a01940108013044e05141d58297190e0f3c3258c84852f0eac0a28001152619c414b812300620eec03284bb15d6176c2c78583044618243ba8ba5079e2e9a3bac1c90042) (ReplayFast.packedGroup 6 0x162a2d3c0a9003a05743b4458b80021c34056809d00ca017c22f858b172a0f622c5c0010e1a0e0c1c880070e6113be2388cbe89070e0c20c83d888bb15141ccc4e90ca1067e34a803101520274030801d00261abc08381bf034e03dc5d840bb8842139c3bc40318e5e00c436c86f309ae1d82018c03109de1d74030805f02121a2c05d830b060a00042ab86c70e2e19542ef82c501e611dc0e3814c817702ec01881090d16018c02f822d051213bc3ae806500be00042ab87170cb6139c27185870eb61d5c003852d0706106423b83d8817713bc3ae81db0002155c38b865509c618c425987568063000438b80bb08ee120c3ac819f074a00c4260845d09de1d7405d845f0aaa196c2c386550c62194c00087170cea139c271875b0eae12cc00385290a4e00fc06285e900020b7430f806100be116c1cc85911515120e00084dd0e2d117636c84ef01761a2c3ae845f0aaa19542ef80a9013a018402f858b05e60bd436381c5058a2a2c0968aa6833f13bc3ae80bb08be1554329861f08b902ee277875d00ca018405d8c2308d61a2c607830b090603cc0cf44838d1601840328c0f060a1b1c27785d50eb902ee277875d0b1602ec18583050d8e067c165c0f30ba9067e054809d00c2017c0e1814c8177162c00084ef0eba018402f868b08d62c242d38bf115ee02ec2e982ff05961c145fc8cd1033e00cc329806b0c3e1634310845b07fe120a2e9c06100be13bc3ae868b08d6169c09086408b170184554403180c601845fe803100c201940318c0109de1d7405680a905f61b6416f858b0cbe155422885d28063018403180ad01522ff401885d3890e3012018c06100ca018c60083ff09de1d74345846b180611ec1dd805f15fa19d402a85d3006204b45f58d3906b20d745ff8bfb030a02f41358d408ba7018c030868b015202742e986c705fe1c140e286ab034a2faa2e9c4ef1baa1d72277c4e90d7d0f8e0488264840b35b411d8af2812f07242e98096839f13bc1f1413781c604da0bfc05b040905d60ba817e808b01140e742878a8a15ac14383aa99fb010c03945198a9614642b64cf79b02191a67ac11d19cb0acc1674cd781aa34ca5a2c56d05022d1418e80ed02b9330e6b98556997f03dc6ea450d8a1a35da65bc35f196709ec0694cab86720cdc05a4c7797b62cfc0918c12842f0ba410b82ee8227044c17545098a7214ec07842778a1209dc29a4bbf977e2c4c7088aee98ab0204041831e96fb31dc5be8c5482c7058c1204c83810a320a650c19b063509de13b827b09e9324613b8240974b027c5d241918322045a646c2af059d32160c880e70229320e1b8802c976b0dc42bb83e095ef04845e28af7024e2ed2640c2a304c904860908b09025a2fc2090c12102462c6a5b3c27f04910df61be83e08b5b0bac2d682e68f9b115c5b344b989722c4a3e5c7cb0f9903ae17580eb0a8531fe27c8509048131f615882b300590ade15b82b900593186204843297f7318422b8bfa96672ccc22b8afe98f706bc63c4c6998d22d046418c150c76312263cc41d093931be6f482d3056200b2636c41f198931962a88542818303040cc82e498b7152462d4c63814602c40e24c5b85720b9a4f4c425166227a2197c32f1a55313e6b38314987b060c2f146b180021ac261bc1db045930ce1b783b498630bfc6be4c2d97d20b325a2c33f168a0c6251ec7fb08d628f2614c46308e21f8a610c1091551129631885e2808f12940234c1d88d62012604c2f515b92fde23184710fbd2fa60f781f900592f8e23e84fd0ae52f760ed84b297b30e1c0034b0d856a2c340a24b918c7218c42ff864506a62e44294463787562f3c24346138c2618da5e9cdbd160d181e303852c8b63177c2d84bcf8b66105c1d54bcd881e121a5d7c41f07d918a63148bad8b0e33325d2c0b108652e8e059828117712e4e20b8486972313f419085b29713000438f4b859ac2191c293464d8c5619325bcc31f1b2e0c6a5bac28f0b092d8e00086828be3304c6338b3f19022f6c647827105b2048c05e85f096c3045c17244a1894207c425e490788c6241a5aec08101060c724f8c41719bd1f863fb846514711f2e238846308da1f2a3e6c7cd08d611cc4f847cd8f9a119c3f042bb85760af401647698ed22cd25adc33306c1187630e86b4969310946664b47851e0d4a5a2c2810ad9099e18c82670a852cd6199856e9663108420e89fc965f088425e4b2d8cb6107c6e44b2b856a0cf418d4aa188422a821f7c42101160fba573c28f0a512a760458a9c9543022c55040c7818e2b9a593c1db1a1d2c8e0d484968f3717043cd4b1d8b82202258cc1a702d927ce231846d13e52c560848b74961f06bc5aa4b0d807a0c62583c31f063609fc1214b03883a125257ac46d19a516ae0d485aa95e714fc18c4af1811605ba576c3a10212303a575c2b50a92150a2c2c5850aad2ba61a583189557084c5554ae7866605f2571c54905f20b9a2e3c5c70ca52b76153835e85530a9c29a429b85520a6a56dc5450ad5186e0f18d90896b186c25a4ad5809602521bfc37d06fd2b2e15a832d06352aae2a781449527012c0484a899b1615523bac1db058515de20285768ed314ec678473583ee09720bec17d0add1c7618c819302b91afe00087168d4306a40d287fa8d27294c2318a348b5f16bc2aa4671884a)))) (q (q (ReplayFast.packedGroup 6 0x363215fc02b00520afa351cbf10abe2fb234dc083010a347a100c39504011a5e11d801f04c6032c0484317862e150a345c1f304b91a1607a82c48417072410544b5896a0fca341c0cd080a10d233fc21b06bd19f611483668ceb0bfc56e4673831e06243b4466f86662f3c1d5866f0b65099e18b80ef04cd19be65b8b5a8ccb09fc6a142e7851e2e42075c2e705d6065c07581168ca30cd46b4463f86660d7a31dc33d1555060e0c184b68c67006433246218092025230fc1db19a91856288810e8c17033c0df45ef883e14b22f5c417196517961dd87ca8ba70654650459180ae016402e8b04891f2b6c69185b286f708ec18e831901da0dea22ec59108ba123a2d7c2f31aa91696041828119ad16460b5848e801f1004007458b8042147c20b856e8aef0a041244407880e0eda248c49116d9141e5b98bbd02ce2f12248cbc102ce2eea247cb8702ca2e0222ec1691855116e67b852c80d300cc03441319c2604c40938c1288b3116409881271815116657f8129166d1156013810688a30754120440d881e37d21d4c1d519f10e8e00b83a2874b066408d43a380520e5a1b9c02b00520afc1b9408d80720232197c4e9008106464408789035e2142073c0e703210ca60218cea85c310341bb83b885bf0b7c4ef87c9034e216216fc2df1112069440242df835e06a43c842db88060fec24a429580b2016c16f424b865e0c542cd835e83af040c16a40fb98fa00b407d82ce8363040c23b844e835b103c1f041a38a4e18cc25841a18aee141c279419f85e2342a0cdc2f11aa9061e02b8d4082ff034402f819b1a4d03e6122824103ae13ca06dc49f09e902ee28284f4811f0a2461b405588f2336a01ac0350d82015439b80310d0a11c46ea80350d821a1407b86a280ab05fc01ac75100aa00c40328061030e00d4047839f19b611f42b7856b017603e405d839f000200c40d8849101b60424274868281b7018470e8c26817702a404e8dfc811f061c000875100aa00c40d1808f0c961a0c66881090ca6370c30f819e811f00c40d1808f034200c40c381a3006a0b5c05680a900ca0c4c06d84870175068601881870346023c08481a1006a1d4402a80630d020ccc2b681ad18ce0b6464741ad8d2a02b4055822309ba138c27382270a3e1a3400f81770cf5068e23184650d29023e01a818705ae000404e806300c2017c0098b091806304c189834f0446089c5fc8c0b006609a405e806b0b26177414a824b04a6023c5bf41a1806a061c16b875100aa00c403085010cfa11940848c1309d21b241898cd10ca6187c0d04035830e1d4401a81a3021201541cf847d0ade0c84018800105ba17ac2fd84750dd22cd468386fa8347000423a8682806b00d4343419f864215bc23e845a806b061c3a88035033e1b240188cd10ca6187c02a81a183422cd435c419f830e04240cf81870ea2042422f8055006233446e186530642187c2b781a188fa33ea01ac10908be0b5c000803101520274031806100be071418986dd17da2c045fe844b035e06840d68c0d0e0e00d46e18271065216442f74187815202b4243875100aa0b6c3a881a30062061c0d786cf09ae1b9a0c3c187013a02a40e281a300ca017c00e801305c2115c58b8123020e2f02170c09d015207140308aa685b72cd46e886cc836301940308bf108ae31320d1c1a30ea1061e3a88187034719fc26b8680830f0e7c3a881870dca135c37b4187830e00c423280550aaa068c0d88b350d9906c61cf80310152027418986cf038a18820d1c6550bbe02a404e8dd1038a182c0ba41878d6e135c35c417f8002386a0bac06115f205d45e38127176d05d6091812d17e503e62298451091e2fba05dcca908aa327a02ac45d00aa162c2d38031154a1b242d3803100aa117c032806100be071c39b846108ca1c8434a8727029a03cc16280bb0bca18ac24c845308a22fba02ac45d00aa1d3206dc06500c2327422b8c1280ab169c37f80db00621b0c00081870d0e1d442a5817f0aaa197c2ff865d0c56194c2f486550bbe169c032806100be015439586d50e861c44339848108fe0b0c6ea81db01e6068c0e3814d05b612440d8817506a20c8c316858d00da03e216dc6730002017c02a835506ae127419180c50c5a16340368a8c8347018c030805f02960674345418782fe00c436185550cbe17fc2a985a700c6017c08f81af06ae0a2418983a901e630dc2d7417f8a9a1d420bac06500be0b6c6e1817f08ae0f5c5ab40f9844e2cca06dc5d30b4e02b405480db0a9a122c38482d70aaa197c2ff806300c2017c07c835506a606741448c6905c231ac5a5863b183103e6031806106420bec17240db81b6152c00084dd0e45036e01885550cba18ac31f8b230ca2194c30f85e90caa177c00085d3023e19d428086d10e3619bc1618dd501b605d407c865f0bfe197431581b1093603141ab41758346042c1928175030d036e06d845a81f300ec02a80f90b4a11641d283a30c2919d601885550cba18ac31f8b230d36174c2d386748d170d5c144822c8ceb018402f86748c7f174c2d3806100be1af431f867588ee071c6888dd48ca300c42d385550cba18ac37e8b230d45190660a8e0b168118860d78c488ba7169c05480310aa602b424385d30a9a0c4c56945d38e122c3c34b45a78ea202b405484870b4e1bb22c5c03108c6) (ReplayFast.packedGroup 6 0x2ac08f80348157047c054809d038a02ac37f80ad0152018c030805f1bfe00c40d78bed024e1cdc08484570dca19041728dfb0ace122a093c061006206bc5f6805f0262117c6ff8063024e12d417385550cba18ac369869f08ae344a047c0ab0dfe018c030805f0002192c0e3814b011e040c2538b63034a049c5f686cd07321b4425ac2d91ae9023e37f8501038e02ac3258001006212d47028e1f011d12d6000806500c2017c0a9845f094e1c340d48b5517da115c621439f8a820b3a1ccc06300c20b9e2e282e48297018402f814b177e2d8a047c5550caa177c031805f0586023c30440ab81560e62137c5470ac102ae26d84e109ca13a437f80ab013a018c02f800117121c64173822d05120aac25a85010c061514137856b08fa0e7a137c0ad0156018c030805f09fa147c294823b0c8a193c2ef85ff058a2aa45488ac3158e09bc1a9460389d2000437444b589ca1bfc2748b890002138438c82e719c61ba2173c1db096618e42f382c30a0207cc17386b088a3019403184a30a22180a208c33316ba1e221b5c40f082215aa0d8ccab0f21060e185875a82d313cc27c828108a101166cc853b06d60c0468089990206361c1808d99008a34040ed85410362040c227845f03f625ac4c9818312ed04060808967084225ba080c41d084a25f2022c3010206377c0818d8700a62c341808d010de2366429d82b30a8205a408084b5005a000402244b59b3214ec1b583011a020e341c7897b115225b44d388431bce11b40458447154504060818d8707062c341808d010de2366429d836b03b615040b48ac1115e1bdc080897112fe211c20e808b09692b060818d8700a60c0468086f11b320acc29d854102d22bd4022838d1582118c4b44045805a011403086e908ee0542560c1031582361a57ac1db15e9060e1c38182961b0c0468089909583076c6694101820203ec1c68ac082d30ac46cc4167874a198c1d5416582ca05a40b38bc282cb2a640b28b8a960b09345c74079881e0df202cc07900b12b0666781b08e5f2ddc3978b7b07d63092246c56d09191ede05f84111ad9072e4b784730f6d00ce56c8ac5152e2b0420f80328107020c0e54b0386660c62171c2e305052c0629b84f48d731ae454c411d831604722f5c56d0bd615ba06bc0d708711d463e58a0508ca1f42178cdd1066a0bc43a84aff8f961fa44fa846f14852bf6210852c95f315bc315847d16452bce011810683eb07b40fa802c908306bc0d2884095df06a4661466b8cd6276444181a50ffd214e40087c503521e32142cccb042a0a1406d46e78a76150437347e18e0e2b3a076c0ed02c11f0e212841f14291bee13886fa8a6302bc3e1410188ee0402194c0d70a6104e609c83288ca30bd432847cd854609721ffc33f1689011602f804480b30ffc3e6400d80b200323e1c3371745171e5fb87e081d3005c07443c981922e621dfc04d06e20e5a103c2070b8e0f1c1e183bf16a1081e10387c3079a0f245ab47c3995e0f3c5a64207840e32c2371c6e319351c2629b853f0e1119ae33581a7035e214a335c66b0f852b8e238843b1a252b4e2368b031557129431246138c263322314c62909392a2e17a87908cff042433f49e98212309a080c1010726113a4efc55f182118062a68b2b056a0cf430048ed9b5a155a103c20719711cd614e87348a63102c29848898a22356a290c4f909e60a0429045b1821216c20ecc23f03b1049e61d8bfd024e2c8242cc22d05070a0c10a434b83260d2a428c303059a14ec2b047c98a8a0daa3c8c7510add1e26199875116691d6e0dd875a8ec333dc293475d98a6316416c8bf48eb70a941b343d787ae10c23acc46b0e191d5e093812915c91d461b0835f0bd615b23a1cb5107ce2d3a397cb771835093e043824f16f90ec61bc83b08e57032404947278a0a043a202c40507c1199e0248666831303940c4815c8e2f032402480908b6303dc09985b105891c261bc83b483ff07fc0b1c1631b1e0b4a383c9e916622872131c23b04c51c1621085268dfb14142b646cf834a35d233fc55b0266162432e462d83e616ba2d1c0290036041a2c9c8ed11ca1084464412f810a103c6da412b832a2f32092cc77024a2ecc0978b00824b04ac0928aee8b1b086c1b244c985460d7a103c5c707962d620fec4a3093e13aa0f5c67f15c504c609886ce82c70e3c1ca844d18dd02fe11d84f880db07f408282d280af06240b18c8d004303940ae40058042148420884f88007015c3168d2f030e00142c68d31000601b408482068067072401980bf03d6168c2c9420b841600cc26446dd893e12f2297c0d50a5e102c36e46fb85b2081a379c56b0a6e13ca376c01b00e514c629884388dcf075412446dd87ae10e20cbc19702391b662a9847a8993346c03540bf817e01aa263c4c9098d143605a850d1ab2102429a46d58a9a0cf42b685051619171e2e38b53078a32d22e3c3bd07822d7a262c5570b8e131222ec45d16d11b3e62386cd962604ac5f646c996d62f82088c11117ce0fa45b8411187d60f945b740f1822203c2363c31f03260c62360c1db003d09be091826e81a3034467e46bf811606da35ec4210939141e03f80831b8902de05b85068d7309441278bca8d6f020437846af810a020c6fb40a5814e0294243449197061242355c085010613e2040c0830102)) (q (ReplayFast.packedGroup 6 0xfd20c4c333166a2e4c2b640cb866604341808b5b03123232049c2a50739015e199810d00260abc17f863f16b6366c14c80568107032c04940018002020a0d8c00103611046000841088a300042f541f5800207d221ac0010cdd10a60008790884700043c4429b80020a6a0ffc00103fd106e0008c6e825f000409740478002011a0b1c00102c50fde0008d2887530004286439d800234621ccc001091d0df600085a486a70004655424b8002092a07dc00101f50d460008c82863b000463e42b780020ada178c00117d10aee00082ba85cf00046d442ab8002166a14fc0011abd0a4e0008d5c851b000469140b5800202d2016c001005909fe0008cce84af14146b6823b0a7e14dc6a2831f025615aa12ac2210a6905d60ed8174847b06a4249422f99c2134a0e3c54d038d082e29d853f05621bf467c80ba83d309242bb827f0ad9071e0008335151501e613f80f900f20ea2069cd4501a602ea0dec0010a9a0bc203cc53906fa01e46a9404b812a379c02586dc82eb0c14671406180c228020a6c1a90c51052e0798d888243193429540ad8a86023600084aa80d70004616406193f602344fe806113ee01ac4db81210bf6189c05682890a6a10640a5832106a2376c69d414b824217ec4fb806b136e06f41aa4121811a27f432b8557024102b64fd808d13fa018403589b712d60d4c19080a98dfa34ec29d8537015a0c6a046c06b136e01840468adb015227ec4b5828f117a08ec6b680d309ed02a604689f700d626dc03085b306420d4c29185fd0b0e1c1c296408d8a4601844fb806b136e27ec389870f12d627fc05485570caa196c32f85d90b0e17fc0fe8d6d117a0a3c666849306a62cc420d842902f206a413a859909ea16541178255011a095a030c00100d626dc4fd871512d613f428a85050a2627f40a589ff029a0c841a080b513f625ac03088bd04760a7c12e84e10d16076c4fc8d911211052e0a589fa829b05344fd850513fa14544fb806b136e25ac31b809f031e06540ba823b117a0aac1478ab1037b06a442e4175863a25aa0a6c9fb0a0a27f427e83ab015227fa0a5c4fd0a0a02a44fe41278abe2aea090c4e513fd034e25481ac8153155c32d858700d626dc4fd896b11da2b9c14488bd0476007c34581db1a1e2422035c9fb00d625ac054853b0a6e158c67880ad825613ca054c0a913fe27ec035896b066615b437e84fd082e27f4476828919be0d8a054c00112d60ccc5ae830d0cdd0276000833316ba104431f8b5b0a76034c11e8b02811f1d4457f406b80d625ac19989f713f634ec383406b92d60ccc2b884fd075627dc4fd89ef13fe34ec2318b8513f901962888dec80c715546d5870480c30a3c1a985fd0b0e2b9a02fcb2d0aa900d63a18ade8003169c000403388d619fa018c1b50e0a11f427e856a803b108c3064013855e2c0a001c2231b110006019806b0062053401a8475015202740de808f00c20bcc00086e50d2a1cdc5528109154d0006019814d0dfe00c4054809d037a117c00080ad00ca017c00e80130aaa195432e865f0b7618ac2ff84490122057424380630d4a358c0d4849106aa182424e83f7030a09ac193800280c702a404e814d037a1bfc59181750ced000e032806300c2017c5578ab5154e000c546406b8066117c0a6808f00021bfc054801d16c601ac1838721094e06946ba83210dd20574086406b811e0534019806b06260004374800109ae1c8a035c55f011d00ce00080ad013a00cc035814b0e36049c21a812082971bfc0478001006601ac0a5814d09d2088c26e868f0ee6048420c873319a211ac22d865b0cba0a3414985870c56149c10581c703d1082e032806100be082c5ac84571611082e032806300c20b9c6388c2318ba042410542e780c601840078457180507a6032806300be2d9463a800f1979071e20c814d0d1e1bfc23e8031035e126a0a5c71f09ba1dc2093c4db09ba1c82090c0010066048426a84e30e350486032805f02420f641c185570caa18c401984dd029504862a9806b0002071a035c03300021364273871a806701ac019814d011e1bfc032806100be04840f486950ed6139c113877905ce1ad430e812685cf023c1118227013a004c1f141e989d20482093c1e908b2181c2fc84190c6235ec1ec412180660534047864b060e00d2035c03309c61384325403380d6049c2818121011e00040a68b63015a02741138223086a1d64000870b0aae197c2ff814d16c607a4031805f00650486035814d0242138c346412189c601ac09041e98dfe018402f828f08b2124a090c6ff029a023c054809d00c2017c398846b0062071401a81af02420bcc33f86da824f01ac00084e709be1c62035c06b00021d1c273871080d71bfc04785570caa18c42578553097e0534032805f0a4612cc25881db007e0e0c17383130582049c1448293051e13ac1ec84190ec201ac1cc867b0d22007c340406b89fa0004031839d00d6163c2c181e915890e76031805f195a2ca21ccc4710061049e29184af0aa612fc09384ea85cf023c179814d0069071e275872308a20e720a6c001029a1c420a9c46316a905360e3808f060a0c44030805f08ee0534079874d0aae19542ef82c50d85052e2588762824f019402f80070906116a055c3211a75023e0558687011e02a404e806100be11dc0e181528157) (q (ReplayFast.packedGroup 6 0xde6685837889632ca463883c518e5042e1a782c103f6042a1bcccf502a1042e1bc810a89030b041a7810a8763028405781be86f3154c21184ea83a3133c1bc81d10761035e06b83b7040d11fe42c835e88a30d9c280835e87ff36bc039810505a906f637181bd16162cf21e3c3c708de11843f443c7900611a452143c3878e2cf41e18b3a878f0f1c54a43f38a7e0e021f2c2b9059d0ef62098db115b50e9633183a50add09161228c9686271fa452181a710e10c26084895685b7107451740d781ae17241b341d794f629041d08a02837b32ec1de8b38821724a408581bd03ad093606a8436837b0bfc2748777049a06f4543424d849a13a4526881112b6140c610424d89d226b40658a8683af042c02281d6848b2cfc1e08c9c83af042c0eb82ff150e176c4d641d783ae0c0c2ed899483af135c18189af055e338c6468cf30b6203f40ae4175982e30442928c068217279c274810b1372276423089c68217042c184812788f22b42085c66b0382049c559403b8f7a11ac4e2403387ca0fac5d4401d929a007401989d111b2294c43b85ab051e137c5354033807627442ab865f0bfe19542dd801d0066042c4458a7703520d5419089a3060a1652085c10b0aae197c2ff86551b3a22ac422899f03520d5c182824d15662b1c22882448217155c32a81751b3900ee00e892914ba372c46c401d8066075c50d803313a224a468781db0aae19542ef82c501e60074085865d0c5621dc52981a90075042e23b8391097a14f4227403b93e631e4030401d93a2286c49488770aae19542ef8685058a343c01d86530bd20a5432f85ff0cba18ac3188a3514a629743a28463021606a46828b230962078424e832308fe0e1400e426d89c601820bdc4210e0a1af40da852d05b609b40bd85d085a30c14168410192f225f445081011999042e192810b05b90af6333826480671fcc019847108d628fa0a5c1a5057904361c7831c818b022c20f83f2806700cc31483bb0aaa197c2ff8655018a1b8436f87ab128a20dc3678955034a0d5c13585bb15c617ec23f848103561672062c93b006718a427183130c520eec2aa865f0bfe00cc44589e1101223a43b38765034a124c0628a7680672744314831307fe18f449485550cbe17fc32a85bb0c6219ac1aa8321029600cc07986310966076c086414b97ba052a1ffc5550cbe17fc43689c709ce0ffa189c4bb0aa60c4c0e0866b156512ee4e881f30976155432f85ff0caa16ec335814b021a03cc1aa8321006504366c48994806700cc3da87ff0b8604320a5c78b0296211225dc5550caa16ec43687e5138e1b3c1908989021a36240ab80f307aa28fa1ffc8d10fca116452542bd90aa06bc44241eb8c921a8425d89d68297052c01940f1857a03c204bc2f903d5016e02d8096849702041254273815e0ffa127c289049d003e139800e83ff378c0ff4649909e1e1c0d7887e8c83245424988968c7b156c32a85df0c7a372c58e888a8c7b1e6c40e45039a9e339408c44d78a06135a0ebc30503e6075a313c6c715d1135e14e84d705fe04140f9825d04fa366c0f9822d008201cc6f080a10dcd10be2a5842e88471354211443f86ae189c3dc442f808e10ba211c423087e340c4d74627834a212221fc42309ba154c3e5847b135e0abc3138ced03b610fa313c2df03822aea211c54b0c4e0bfc35b8423132918e623d80610bca2b4231bc1f900a20b52313c4dd132a340c31386298aa611ec0e0866b1575189e68187ca85e30ae417882d481f70c1418e80fa887f334c541406b85fe150421f843d00d518766148a3c8c07124c40d40fb81f6009c03545fb9ac6031207fc1f901fe361a108c21104fd17e648f8463126117ae0d3849c846f06a435e4211846e08421f1cccb04b907b600c81ed07c5176e5ad863f0b2f19cc2cb41c3860a070a1c9c393071a0c720e1c071020611dc0aa81510316070a1a5c2af19c6176c1a58cf28bb70abc6718d670631172e0578243062b0cc418a40dd81ba0972130c0c904c117161c7802c88e711cc23688008b6f0e3c15882b881e3056c07845b1815e0cc4627421781ce085a287c0db1a3e144c1f043438686143c6f945a783f616ba2d2c0a1016610da2ccc1310ff106460c881a503521ff2215c1a918f103765498260818b11c42aa865f0bfe197431586550b7606bc689849d0c120d541fc80c5030a09ac2e5842b0b32022c57885b702e603740ac459b8542007a2cac10d191a055c31e4577865a302207cc0f909ed10be13f8542885b10b421780b48573041415c4567874605722a3c547148a11c43f5454788c63072295cdd1082e043a286c50d148211ac400450d88e2118c3f342b981fa00b2089c2b90225038e07182ea8a17069c35e4503855e0bfc6cd4501831a19240df44d785fe377a117c22f1ab50bbe2ed82ee896b06a40458a9a895711e41848cda80f3141403c86fc84cf0ccc2a68dd104ce043a054c5050151099e1338d9e81a731841fb86f280f301e406944a7834e11942d8449b861a1042248c30b1ad1123e14f825e8917162c2b644838a96104222cc1a5092511460508cd886b70d6c22843e987d20f9e22c83e707ca2e6a22ccc9307d62e7a01ac0350a160f941f58ae087d32e8465183e91929115e2b789f10ad90fd622c8c40873b1f3c2388a0286030adc17542118422) (ReplayFast.packedGroup 6 0x2c1c085802081730abc2a88d890102045c11f80ad9bd2041405c80ac801f2c6c6208c51187e313462583270782003a08bc31f0d8e0082088c7c7022e215a085c0af04861b1a01cc4d90071011e3e38047117500e602c8307002603fc01c810b136500e60858059060e26d40918059060e00e426a85570cbe17fc085869b093e092c182810d05e207fc088412380262594085c039049607ec6c480510026127c157810b0d3603f42e240398026016418380ff0072266a088c8b1051e10fa085c1d9047e08343134039855e020401c8059060e088c10e8d891bd2041404681d904fe319201cc4dd007100d6088803502461cba04acd950cc213ca036c4a3045d011e1348c3904a60fd201cc059060e13ac02c822b007201641118de90862089c1838013060a266c04082af003e362402b806d003a0844023847b011e150c10484cf089a081a01cc059044608741138013060e0c1407f8de9086212fc16084a305ca02041578d89020a11ec047809503b202e40e884c700c212ec13b84b10392042c2e6858301f200e46a540f9869a2b92015cd9501f200ac065434b8fc60e8440342ff874211a464e410d872a0432178c44518c90b9603089b5131e119c4b989a90aaa196c6c58587070e0406080895c859315041f9424b83f61b72065c4a9019501664cd8d0100b1075626e8060836314dc0654137998e0752098ccd314c5045e0d381a513b901be29e86ab04fd016603784e7022e10f40fc81f303de01bc0098131059e03f44cd8081057209fc1c68059015e027c058834b086e023409b8543075e13a42a84131855e0b2437c8393073d045e08b8449059d045e157899a81ff007454340fb8b6e35ba037c06f01021be2037c0fb00de366c15789ae81f701bc00980fb055e32341a580fd015e016207dc06f135d03e61d98df91b2a02cc07c40e981d20462065cc7f09e501be21e81ef03f20f94254802904fe004c4cd82af0a8601bc1ff809f00b101be01481190382032c014811900dd032e3fc855d026101be23d859880b305745bc4057990a196418d40458a2615c2009c04505fe045c03781f300ae07bc12580131329015e35b811705fe015c07f80cb030603ec0d8853b1b3633b469a802b00b106c625481b100d7144c1ef84f280b3159467c806b06a5015e03781f3022e0bfc02c805703de34d42b28cf9160101ae1ef821480b30bfc08b841100b213a44cc811705fe1adc03781ef082207e40fd81db00b20f94035838d0952150c164844f08be0a0e6698992822f011408b419f853a13740cdc3e30459045e17f8117191a067c0cd8450826f08941ec4117822e266c196806f05fe04dc10c82e4826f04dc1108364842b12a427d411783361adc03782c903de07cc17f805900d603f4178838109d2154422885430952045a0cdc22100df0bfc166853b0d6e085402c806f06d6066c14181b083370bfc1b5819b19c611421b5c229042b016417f82cd03360ac41b5822d09ba08521c0c4dd00b10dae17f82d5020a0a9417f82cd0a7e14ec2a086b700b20c741c9848103620eb41b5838089030bfc21ecce313350f760d3883e8507339c1b342158506140c10a434d869a2eaa1e7cdf50a41044608886c917bd0c566138c1f16110826218820884ef2cdc64483c5190d09a65bf8757171908263e889f5127e27a40eaca0913da1084502405985fe016208bc11703aa2f4c18a8020822f0abc58385cb0041042e1ee820904d2322a05cc541087a0ae41694059808a01641ff82a5019e0d9a02cc045021602e461882a70cea33bc13b818d19ce190c243809b019207e40f782a907ca139426c82190a0a36c4014847b011e045c0ae8059024a113429643c38c6e02141b883e486a32b2c19681fd81ce0b9205cc10b017218dc1e181fd079e37a41668ce305aa1adc2a0853b056216dc1a884eb02d20a746ad84cd04590f3e08580b9078607f431b81f303de1adc1f2806b06e20f3c64682cf0a7605a21e7c0b90c6e042c1e181fb0d6e07bc1f2837100d613ac16484c71ab50f0e05c84470ac214ec22682ce869b0f3c1e28ba686070f0c27a40d78a02200420f87d48173042c06b83030dba01842758481086202e2181c0d703f607e40f784eb0d6e0f940148303073e0b2421881d109650c0e022847a81af035c16a844910a1035e26d804504420c0c1a68cdb19ce035c500434d87ae339c1db834c86df33846d88d7e8497090c12380a1015e02cc125410b82160b54226810b06de12044288061008a149404785a08903112416a436f82160b54226810b09022144022808f0862135a085c10b1862011433a8533099611ec0478ce70c860184022818d037e026c0f781f907ca0dbc27a4533821630c402284cb08f6339c32184d9076e12ca296c207140114962998ba506ea0d9a265c4e50215023e265808e8903011423d85530901140e1d8836487cb0c741f24501883a10943ed44cb8f960f1a1cfc39f089d050e0a182448173081c67084cb1ab5016650084b10a02140c5888b5915ca2cdc5848b65017209a402c4503878a3272280cc8916be309c65c8c35198209a43028058869b06f4030427783360b34671835f0a7e06341ba853504ee14141a644f5993a2c9459f4005800a13d227bc4f509ee0214046430386060d9a26bc5a100c112ee58f8c5f078a3172259c20700c1))))) (q (q (q (ReplayFast.packedGroup 6 0xc741bb84d3043e06f2017c009002618b400e8039001a128c2a5851109ba0874117400d801200346ef81030026002400681f319c6070401d400d8012004c316801d007207cc01780bb001a141415082bd0a6902ee34b804904c5003618280790012004c01781f301e60c141138265010e155432a85bb001a05cc41f402f801207cc169853f0a763624009862d003a00e401785050dfa02ec332856a805f089c00481f305a614ec6c480130c5a007401c868b046a00bc0e7856d1a8615aa017c00903e60b4c2a080ff089e04a41e9862d00260074283845f060a0eec6c4853f01f60b24279841b09fa00bc09989970aaa196c2c381c10a4e04d4006c00d01a104d61b68ab6826715546c5899282530c1400480ff03e60b4c2a086d9089d03fe00481f305a614fc009862d003a00e407f850505422ed427940ff801207cc2a980fb05a6141c1c984ea81f70024009862d003a092c28380ff01f6004c004862d003a092c28382270d1608e409440ff83fe002600485a701fd04a61c782b881ff0024009801d0496113407f41138aaa197c2ff812881ff0024009801d03f61a6c0b140cb89fa017e4cb806100be25da022c6b9179100de55e8061157e0f14547402b8ac606b4279402387c2103402240098046136401180090056032c01b86d519c632341568cf31a02139c0ab80f303b6004c0b881330f95032e4ca802b8226032c015802300120ab401b8553002603fc09a8c8d0382139c23d817f067608940b6417f83fa0c6a0b6c2ed0b3104d6015899a8227061c00440ff8432032a015c02300120ab401b855300261b542a683430a0a371c37e856b068a032c0ed81ef03f209540c2817f085a0a3414983a3005601846c982190226179423d8209001d032e2d780098aa6004c00e800900260074011803902da07bc01f80ff0a6e032c1ef8135017505b601180390026007401b8ce304160b320a5c08f15a103fe28280ff007e14d429b8c91017504d60e68cf9015e121c69d40ff807e10140d84023806e03fc1568135004504c62338a3a8047008c09881a50a8d008e01b80ff055a15340d2802302da052c10c80ea8297153425681c28047069407f80370a9a0ab40d581ef03f2052c01181c3843216b20a5c2ad029600a41f241ab834a03fc01b82ad1b0a338c08280fd0de2052a0d2c0ff030f00dc0994185811a00b41bf84f309f2145412041358a9e084c21184a301d604ce0818d0a826300dc09a813319c6076c09841718aaa19542dd8cd3111e20340d289e4826b03fc15680370266338c6808134826704cc0b6c5af01fd052e2a6808d0a8603ac107827e826b1534595833d042d04ce0ed82828253265c452895f107e08f44c8412388621f844c840ff802600742a98009132e22944bb883f1306257c4c8846301cb10840a640a188ee040c00980710386027c1bc403b95661ec41ee8990806f004c179801d0076154c00482f30072004c282803f0a6e139c113853503422e942198487014200dc2b840798f6211ac4c1403b85e6004c182855300f20074004803a81c317940ea407985e6004c00e855300120c1403c40d18aaa19743158961107625743d6850b12c501e60e080d101fe1ef201dc5570cbe17fc03c803a81a3155432f85ff00f3265c41f87b108b2229201fc50500f215aa006c8410f61002604080390012141405484d9067e0d040068ce3191a095421680611a02112422680d1080e023c122400d860a00e400480a90682088c6c4808109b214140098de90892113408281c10c42023427b84f3047e332c24482b907be0a6c273822b00c2023c2aa800f03d6362c56b83c1152d002601f800d002634040e080091566214c0a5812280130abc190831b191a338c0ed8cd503d605c4004403f855e0034190831b060a004c094803f00060abc190831b02ae03cc070814b0a1a374c2de85b502da04cc41c810910dd03863c6880107aa14342de403f855e0034190831b02520c1401c81c900060abc190831b063208fc0ab808101e6039408282b9085e0da42ab8cd50caa196c32f8d8b0b76161c2ff803f03a206ac0d280e108e204d2070c819106a1aa4356886b1102077c5738323064a042427f80e10c1904d62ab865f0bfe06ac32e862b0b1219542dd83d5035e2d543048493026a12740c283f904d61a641e5818683a31fb41ea8782834b06940b641c982520c1400981eb000605c60ab80f30c3a16f46e9816d0bfe180a094c013060a000c0ab80f30aae19542dd8129116e21340b8808b137904a63de8b191095002600487c0801b004c00681291a0207940e481d1029507960e08ab2825300340098d0119c63234157805703b607940e08aa9156604a4104ccd303d5079666a87c0801b004c182800d039207440a581e48393072442981e58a1a35d20e8c38b19862dd40d2881883932dd43cc8aef0ef900360098305038203fc006412390aa22e44ed89c1034e11c404585bd02e62a6c0798ad51b1100264f181eb13ae26fc23885590842002207fc9bb13a6272c425842108e2069c55d83d7157100363e287bf0f261dfc3e087a90f76155c210808b19aa195432d86531b16116c0ed81e503be16ec30b85870bd20e14148828b1b120fbc38282dd01e60ff40068170817306bc0d2888680b3139c03040399336016418380130072088c05c80fe8217) (ReplayFast.packedGroup 6 0x14c432d861109aa092401884a0810f00b401b80050ad2019c14e84d50e6a332c26f84e3045a0c2c36e823b0396156c32d861100630e0c080402d8aa600dc002856900ce0a7426a8735199608b418584e3000600b40478031125101fe19980e506c500c63f98cbf10ed00b601b80050ad2019c14e84d50e6a332c271822d0616154c0478037000a135414e8569010e019c39a8ccb045a0c2c26f849f0dba08ec1e4820100fe08e41c7802d1732027c05183830ab6196c32e85870c5600c429083db0ab6195430b83f1130100c6226844706c6057c331850915ee1ebc01887b2800b137c05084e3000a02de4f98a52814302840028a6a814302840028a1a814300dc27185530862018420f8ad908f60c2c567409d9252218c2e087d88093185c0244099884a281c20f8a28804704c4030400589be008c36e855309aa154424f869b071e0e544cd82bb000900e6065846d120d008e01b84e300721f2c18586dd071e137c04c8d7f00460ccc09140998f960c2c28981230666017c31f809d0ce60a94155817c812b06e40dd80fa80bf0ccc69b8b5a80731b7401b8447072a0e3c26a80ad093e138c04a84df0d3600e411f82bb066600b418d802302b635fc07d82a50c7e08ac218804b80c22a5c04c8ad680731b7401b8447089a02b429884df09c6135424f8095009609040138ad102c2155432e862b0cb6161c1a7830b045604642c8805f09fa00e405b8af701421e12048c911197e1f4a01bc091003a1b7401b899b009b1a5c0268262812300dc00e849f04021a5c062809081972474233890a818b260c2318990812300dc00e849f04021a5c36e84df0722048c26f8227003a00dc36e838f0a1e0e4424f82010d2e08d41328091013e33a41a380cb0ae100de26a84df006d01be0aa811d02a100de00e80370a8214ec24f86dd072a1a6c1c782bb02d20f6c1c8838300de156c32d861101fd00de01b801d0dba0e0c1c8806f80de01842338a3680df155c32a861700c2119c2368a0d10d603144674049975e018201bc01d0dba127c2a98395022600dc2a880058a8601bc1e7823f0166001201bc01d093e1b741c880951bce000c21885550caa177c02480d9006e219446389eb1382289448a8a2b141e0b0c2d583a104a62e9a01bc5550cba18ac21880f10206089c115806104ee00dc12980f881b3155432d8611003a1b741c88383020a018420f8ad88093007436e844b0882127c2aa86550bbe0e442188113012a379c1ca838f00060364024810310ca231c4f589c1144a24545158a0f0b560b0c1d082531739040e2188061159a2b3c20e81d681e3207c47188b9085622fa024c04900c22b34567842514460e8450640498092018206cc55308f6155432a861708621b746f38383093e1a6c113821d045605240ec80d9005a03c407d8d7f07b6040c50e83ed16622952081c5550cb61844081810580c2286450587c31989040e2aa865b0c22195430b863500c228c46368a5081ff03fc080c97d1342262c4d58cc912dd03fe2ad865b0b0e195430b8061175e040207ec2ef063503ee34d80de81db102c204857081d304ac06340e58ce6339c01c81890a96147a06fc5150a2602d206bc3370a3103460d4842508da1272055c54b0a222224032856d081e0ce424340a18f1a19e40bd8780811b1ec44bb883f0a16265a040c8d30116284201cc35919ce337c2b8400f8106037c29a400d964606a423e80ab06a9002629881cc80070024007800d00060bcc31d84db14e9000e00784db0012003c0068081055e00e4001810501fa10bc08b823f14d9000e001800d801e136c0064057884a048424a400380063232023c3a10fa100ee1d08c0e80270a1c28f400f808e003c67181ef055e366c646810b03f2004c157808101fa09fc046854315d6151401c40138012003c02382af1b36338c0fd80131a0229d456a803b03821804074805701722aca023c99b008e040c0508994815f109420f885e8143003c02380a11bbe0b3c1058047095602bc27540bb89f213cc28a81cc815f092c34d810d05a100ee0e0803a808f011c4ca40ad8a1e0dc468f4049883e2b3a023c00f001a336c2248013001e003466d81c1015a0ac4156853b08be1384274806109ca0f5c1de80ed056604646ef804905aa076c0fc8ad5044a2efc06b81bd07060f0c1cb821509fa02bc29381c110a6011c3c640af8c8a191c318860f096e0d2c1e840ad815a041407e800f001a336c2a284430a861bc404640ad801e0b3a02bc1c11176215c49e8057138500ee01d87c680af2724088808b1629011e0b28c2e80771e743ee878f096a200a007c00f00120c1c536400f801e0c1c0048223044e007c4cc400f844600ec6c482af022e08fc0078d89055e0204056400f85e600e429b803b055e088c6c48117047e18841828057010208ac10e8227060e002400982b9015e02ec28284e70a6a0684279844d08920edc03084190c86023c1ed8047001e02e40f5839b0fb902ee004830700260c1453889d514ae21ec46e8a1f0b8e0392057c38f049501261208cf9015e02cc28a848d0ae500ee183800c805f057c0c981950add00364cc80098012004c316801d00720034251854b0a221374017821b045d00be00481f3002618b400e800d09aa141c01c84d909ba018401782cd1bbe144444484a30a96099434183bf0092)) (q (ReplayFast.packedGroup 6 0x3c18585550cb619742c3862b009201e41998b5d0c7e2d6c0c18289053206740dc80b5092e11f42b884fd0a2614a45404079934a04144bd404990fe2884470899d011618fc0418a9e801f001407d8033007200b418582a70c7e268c454897b10861414045800f153d00fe39389a28067001407d802d0c3a000c01f811713260ccc2aa865b0b0e374c2f380d90122012401980fe8093218465f87d6807f264c19980a914b900e60c1830b01c900ce6b28afc805b03ec019854b005a00e418584dd082201842338048807300b407080338aa603ec0168033053a02640028651022601e4199801f06c619cc1d88ce70a3e2ee2019c02d01f60234019830b0072118c01f809d0a9a10444ba810f09fa0c2c2a68411019a078c45684210ec103366ce86450e0a262a04ec03f006603ec016803908da0184038845f013a032e18584110a7633c46d282cb02a1027601c803f005a118c6e588a2807f000c01980fb005a00e4231808d121e000c231830b007e0ccc31f8b5d16b6060c14c8083037202d444c8921105603b4550403f8006118c47d4039805a03ec0198039061602742a68411007d0276080803f066618fc20880830a7633c45818da5199623540f1875d021a20d201cc30b000600e42a6841111fd00e6001830b08be23fc2088b5b0a7606e467880391b4a01c4010815080670014019802c807f372c4534033800600fc0198924811b023404e802d09ce0184233846d1b96233a04ec02d01f6139c030846d02510236085802c807f11c42318003019500ce6e588d4805b00b414e80fb007e023406b8033061613740c1849106ce018419c80f10a2e37b423e8ad30156286a019c11d005a00fc14e80030066156c32a85df013900ce019808d807e00b414e80fb0ca2000c0028553023a0334089855b0caa177c046809d813a007c41e84ef0f5d023601f8553000a03ec0168651019a044c08e829d0bbe155432e862b011a0ccc00f836301f2067407f40cd805a0a7407d865100061f346408ccb00ce139c11680610616156c32a85df094a02742828dc1046a03345d280d2823b00b414e80031252007c47e403f805a0a7407d812b007e217c65f87ed061618fc4bc403f806600b414e80fb0ca200142a9812b007e0474089c4eb00e2044a08ecdd51322007c3ff80f7110500fe09580fb005a194414e87cd1902332c03384e7045a018418585550caa18c42ef82c50bc61f5407b885e806730f40ea402d807e047407d802d00660c2c66981e31186334c0f185550242196c31f858705122bf446d4121820a22b2019c0030616155454489110cba18ac32d8587023e0e1c47e863f08222d6c14480830a76067457e8cf1093a24340748032805b047418580fb054e139c016863f00c230f4091403f823a0c2c07d812b007e152c090403f807e047418580050261048620881208263154c568847709d500fe08e830b01f60a9c273863f007e25e2095c003124904a6001830b054e18fc47f412399a6078c450411d823a334c0f18817197e1e5a090c177114d047607d8003005a2494048c5550cb619742c3862b023a0244414411d905a04743d387a10e0a06d41998dd6823b069c35e892a805b000c2aa8d8b09ce01841c3802c81f703ec0028a62820b108408241178ff621fc65f893082270a74185819a81f703ec52c8463147504360f18a9c8133117c04c830b0217139c3e540999902019c3e682a71c0e132404c822d0e2e13640e982e302a103ee07d899b0207028453740fb81f6040c0bb88ca820703ec0818cd303c623bc4738823084232fc3cf830b020b2b3c1eb8ad08207334c0f184e7187a2302080cdcb118903fe21d86bc807f00fc54440fb800624ba07cc80f0b822242078c2e7091d039614e856903da019c23f40d9901622342e0893281971e8c3ca8dcb0fc501ae254806a818b0d3c0c840bf84ce2b2a05bc23b06f605f2050c23b0d2e005c00d80a10a7e1c746c140a1817e1edc1f040999c0e132467380c905cd021e19084fd040901366e588ca807f0e1c0304037857e0dfa002c4d50003001400084e3016d000600084df0ab6001450d865d0c5621dc5358a53046e2742011c33d1be6122c1408318800b0014011854d00021a6c36e849f072a0e441c782b70a8609fc056823f047200fc08987cb05f6048a011ca6f0dba0e440118036809326142368968807b013436e400189c60014024810f0a9a0cd40008087007901260118048810f09ec15384d50b15012626a803d000200140438001007a012414485550cb6161c51680610bde2a12043c3350a9a043c13d82a70b150126153803d8002001401e826500ce0974043827d0091021e196807f85ea0d7a01ec087000a00f419a835e807b00040028087135e0ad41968d9f007a05fc03f822c810f0bd4002404985ea08b2000c0050dba0e3c1ca869b056e01241c887cb05ee0004011407f85ee0d9409e86688093135400286dd071e1a6c1ca82b705ea00dc000c3350a9a043c6e8850f05d233a40cc8000806f1b7426f83910706155432d8587006e0f6c6bf84fd14e6149c04c8a00806f155432d86110caa29cc024810480630cd42a68428805b23e44948919066602a2002c037000a15a4033829d09aa1cd466584df09c608b4185802d010e00c4239839c8063156c542830b053a1cd4298807f0e6a) (q (ReplayFast.packedGroup 6 0x31ea015c537005503960ed80048047151401140e1825e222205bc0ef062d00063ba8000805f0e84234802e81030204438404f88ea295c070804f034e21ea027c475000624b42738a7114ae117c05b88dd143e1af43128a6d0bbe0b0c0ed81e3009e298205bc47509ce29c422f8003125a295c50f86bd0c4a18bc2ef85ff133202dc4ea8357051229b436082c2816f0ccc05b8a6c81c703dc44340e181c211d423b87f681c311dc22f80dd0006156c32a85df05861e9206ec1db000d03661d0802e81a70ad407e403d83ee00f2066c1a91aea156c1908af90cb9032e0298475072d02f60cb814e8173076c6c840b5882e02d2059c031023502c60fb8004815f011c0e2409781ee069c0db408986060182017c2d7023e04242af802f011208ac6a6813b16b231340968be4805f0eec0178c33076a101c0148119062902262af8c22808b025c022408780321152041c083010e266a041c2f5065a0d7c1108007056a31540e3808d14e90156188805480b72bec5f24051866602da027c3910db9011e0c6818f0755010e63185c8805f0edc1da80a30dd9004600885530c71004605c808300b600bc008851c805f020c03080b9006200bc2a680bd015e0ef4027804300a208b40de8329073100be041854d006200bc66d808f018a011c64e402f811200c405c805b038201042a6802e811311ec1de84e501960182017c02f08ba20fa041c083011102be2d18107056e038a044ca750a921582041c47b09b6022423d8549017200c404181390086168c180408388f6020c272847b038201042a484470862266c15a8aeb0b5a0bac25680e708ba0c7c27880b107ce02bc42d40b183820b7c62240af815e0f9c4324089806202e423d8083019a1c241db8aeb016602c41a48088819b00c423d84e5019903162098db10ad502f6047847b008e168c1da8c9c817302f4272847b0295011e047847b0382311c08883130172011c06240cd886228040e082df097102f6109821f09d602f40308cdb077a032e21880c1888e06f205ec03103820b7c559408785ea021a03fccef06cd00c617a803100fe0bd41a8899a80ff086c03f832d1335004e0098ada804b168c01240a984c2037204ec1f504bd026611284bc812f2a6435c825317a1024641080f70f39023615a832d012d021e6e8852b066a043c66f8087090d022662d8b60810f163406040838a9214f42a080ea80f30e1c30985e280db0ad46b54023856a018c011405b8a9a016a034c13714fe0b6c5044063856a0cf46b5405d809e080a02dc33d028901262108383034500fe19c833706a60ea429b81a080670a24593801e805b0c2c038819e801f2c9c003400d8c3e001e0028007142e001c0028a5d000a001c006800f149e21d453181a908c635e428d81530cba0c8423e862b1a761af452f400f800a001c519400d800a003c4e680078006001c50d8007001a00b40508032801b00b40078007001a240c4148913035224642a6833d0b5224a405086fd0c8100b6003897680231534288821309ba01b2003c003000e0034008802d0baa00fc43b80f70c020bec3f9403f801a00440168dcb000e0cf42a680a10dfa205c01f88d50352236c466846301fd00fe00788b4805b24a40078011001a001c19e854d01421bf401f8905124a24ac44d828f005900fe413882f102620c414780398842116a008c007125e040c6e588de800f004447e800d000e0e1c1c280610baa343c0f081e7107e03dc07a87b113221bac37785ab05f601c42bc8a910b1e02f4034402d835210843034011801e257a006c011001a000c016800f1b96007401c8a15007e16ac1448033003e25da01fc865107a205400f828911da021c2c24039801e26ea016c00f003a240c4898915105206a42ab88f90cbe17fc1ab84930512007c44b4011801e0034001801d000e33541c483850022155c32985e9052a00b46e581e1007200fc0248817014220fa024c5570cbe17fc32e862b0cb6161c32a85df0b761a142d581a91ac634142bf857d0af60c9419185dd0b7205640b780890b020fac69787050806126201fcdcb1322028446a403992be028445a402d801e155c32f85ff003a241447e8925105a06a41ab8289003e24ac249889a802300340078007070e018466a8385071224e401685d5002220cc01c81a909ba256407f8463128500e626e8952802307846e5800f003a155c32a865b0cbe16ec31185ff007220cc0d480f51ac6341402d84c509860174200857f002217cc2fa8df102a60e9a01cc89f01422642016c00311ea23cc41281a9007e03fa006c00f005a000c0248dcb00c600e402c800f0aae197c2ff865d0c560074006859b00f220f2006c8c5001a205203cc5570cbe17fc32e862b003a25e4006c46d0019018e007801d1166166c4ae404d8cba11b414b4049803a240c48988290aae197432f862b0bfe24640068463121d00fe23188f08073003c00e898101420132019cdcb118500b62738bd900c1003e07d800f0a9600cc1858411000a00b44c9400f800a00b407d80330616003c2a68411007200fc2318986807f1534208899c8073043c27e830b0a9a104401c899d134a018c4bd403986161534208803e801f0014016803301f600e4007845f061601e4024846d08c6018403880cb130d01e6002802d001e000c2fc400f800a03ec0198039005a) (ReplayFast.packedGroup 6 0x1400082230821000602e80010096017c19b856501b60734002405f8006012c02e80010a9a152c29b855300be001400481f109c6143c06d80ad050a00a404a8b2f0132088c2d187cb08f604642f8405f8096000429b805d000a00240568b2f04460d92025c05d00021a6c26f853b19e203a46bf851301122c0c2a5855300be0c2c33984e30c160df423d87cb06de012a044cb5b0c7e01f42cb40018d26155432a85df0a9601740018001125101ae2b68571177200ae035802a80bb0174043c3bb00650176044854b0122089c02e8086812300340448483132502262a984eb01120a9c185863f010d02260448223000d0226001855309d60a9c31f800b0f61021e006899280fb0c2c03e867316b501f618580930c7d01ee186800a804b17cc012859e80b31fdc07b8313036d014623c806e80871394008403989c21fba017c01109c2297a008c04100aa00cc00887df0fda1f4c03c84db0fe10046020811f006600e41dd802f00b201f4008816709b60ef40288043138a24e457689ce80a328c44a38aed14a1010e01c8033077601040178cdb08be016403e8011023e059c26d83bd084a06bc077804300a201ea021cc9b0086310a008c11f006612bc1dd8003002101f6020811f00660eec04d80a70e061cf40578439035e19c202cc041023e12bc02c8dd1014a03aa02cc02f0082151420889830082047c0b3854508222aa40848934805f0c3417e855f00660164020811f0a8a0e9401c83bb09b60ef4017807b00fa251c06c8a5080fb047c1dd8425035e01f41d0894b0212309c0218bf080fb32e40218c4c80f700cc51880e714150166234846f146100be4e28939005e273a029c46916122d64028c1090742252a01cc4af0e9600e423c80eb008200e423c87f5146e295401983bb129e059c08483d70e0e277a01cc04119b60c440208cdb05fa295401987f508de010466d894f09b6299406c8a36806700cc01c8059017a29c201cc059001a297c00281db000600e2022c00d14bd00e6687892a806709b40288053008a00345278993142e2974019803880ef018c52940758a762c0c298854b0666147c2b885d31771017619984571c05014e05e89ff00a20114029805d03b602844cc405d8586138c6e78a6080a702f45364051817a01444ff84e3017a2374022861b14c10146020805100a6011402e8dcb00c201d427e84e3139a0a3c476407580ea0cf46f940759b96138c4e68949004a0a3c6e5873f1a1e16142ea855711da116c0ee8275064a195432f83fb0bb217fc24980c30b3e175c1198d7102d621d202ec8bd001a138c46b4053817a2664022806109c622946e5899280a3011405e806109c6014453088d71a1e07745198041149e118c02987ef197e21d2029c30b13262b441998b5b0c7e04fc10d8ac9155203c45614051801a186c46e4045800602f449689090006003427189268083010453a804509d22802022c051008229d41888045024d0106001892f0aa6010468780e514c50146001892f00a229d43fc80450aaa19542ef85c110f90146001892f0eaa014427080ea80a329643fc8a3b12a2129c43e404581f22962020c00d14e900c65be824f04a2315a012c0251b9a01042dd8031000603ec4924041804a03742fb4031804a155c32a8701004a003401880450006014c3a2805100821aea029c76700a21bd2022c025001a1dbc00186cb0caa01062ef802501ca0b0a018c6b3004a003432a85d900ee01ec12c81db004a00143a040258d4e1d3c012873b0e02358c2df86190e4a01f42728748804b1cec3a780030e5a1bbc36280250d12023436b84a70d4d009603a830f0ea610d437740158a4e2f8c24a400b823e1394273847b09b2139c08f800b002a137c56e83311afa15dc1538ce70c16009431983a308fe045402981070249009627380250462022200acadd06620dd46be400b8106047c00582a706ce0d7c03f80d51b823452005c6f1023e002c6be8015006204940c580b28063047c272866c802b136426f801515ba0a9c043847f16ce02a402e401580620054579400b9afa0894273811f0082320406780730032091c005814109ca137c03082a7000e224c022889d119223ac048838717a9011602280f71201039e55580e681f7358c34e40a9854602a470340f581ee21ea05ac18f016903ce23780f280df0c3403740f3884a17aa037c4e500de336c53940bd89d20182037c4e901ea03cc1378cdb186601bc03080bd148a0bfc40240bd99b609bc29180f5186601bc03080f3084a02f43f5846f01f502f61d08461193901be03080f504de30cc07980bd19b601bc52283a1089a2f5a037c06f19b603e62308a3a80df03e407a8d0909c20e8c226806e81f302f433e814117b503d6274806109c213a407a8523084a03e423080fb8862329207cccdb149210c45098387192903d6274826f01ea03e40308143080e36c42d08b43079a326207cc0f509fa01842b0853704de336c0a18d9509e629f207ac5610a7208a4227814106cd02f605e80f384de336c53440bd817a336c51d40bd81e6342466d826f0ac214e427484e101ea113c2428c33074602f40378cdd01f20e8450040f9993a327c2298c0e81eb113c61980610742327423487f8817b342405e836081e309c40c082d90b9e1bea077cc1100861a8a075c2fd000613a400840e788de)))) (q (q (ReplayFast.packedGroup 5 0x10c2a284e900c2042426d830d09c2296c062803a801b13a40308003123628c443487df002a01ec51b4007800e076c687800c802f039468740158b8217840794013884a0052006c00d0006249a002c00516b5002e26f8a70801300cc46e89d510f610940a64005866600240dd8673000a002c29d8b0319e214c40ae80270922090a005c33316ba2cd42b68273016900263398009037e339c30580d50016062419985ed0a7633c426f866d09ce0edc0308567040d002e6738005066601d422b40098a8a126c3e4854500120c34378835b19d201fa004cadb00de0eac1ac852f1ba209e426d800509ca004c20a800b001201bc0a387b080132b6c03783ab06b214bc6e8827909b61514002811f09ca13a400980a701461054005832f044a01cc00c8017003607a404e80091155002e2a284e109d201840378003037a18cc1b980cb08fd001600284db000a00840dd800100161fda010c06501ae0382005c0050a9614442b6835906661abc1ad806501ae0a4c30a80010006240400580311421002e6e089b1023e35344c68175005a0c22002c00b000a0c2c17a8d4d061a00043fb8359000606fc6738673031e34ec1268901132200ac4c6400b800a0c2c17a8d4d061a00043fb835d000603546e0800b124624ac49288f7122e11942108109184e013c23d400b800a0d7406a8dc101920c2c17a8d4d061a00043fb819d0006008401484ed0ad2076c005802b10e206cc523402b805a00c2005c00b058e29e2014c7f7005200c4015802d805a24da018c941144e129c433402d8212129c44a8421155900a6438808100b10086000800506ba03546e0830d0192033c051809f06160bd46a687f719be031c3b4815d004200a41dc8a1f006a111c016402b801600aa016c7f7006628e407a83c700b6014a015c8870d7e2392005c0e3124900160008005005600dc00187f70016021c275402b8a8a13a40628061008e01bc272800507ae182c06040058f9200dc00284e7000206ec0dc803f005613f4289851501be0a7c042877b0e521db43af804907d100ae01b8005007e0004273802b044218fc4cc402b821e01c4000802d0056164c567402b8e56043c0dc802b00d609e4018822c80570ccc5ae841100fa00ac2b8403f89ce06ec0dc85a5049a10241fb840b0de500160dd84eb0a0a0aa400280ed0c8500de00084df010613842718a67006e0254218806901b635fc6538ccb05c22b0c2608c9a806f138400084e309be11ec2188069011e3292018c25b00132df40188b05172d00166e38727066609e401f400180ba02c4025899500ba001402580090002000c24f80bb0a1e020c01b404b80ba) (ReplayFast.packedGroup 4 0x6c536806d0012118451c401b806610942a6833d056a010c2d983ab08fa126431785ff0926006c595831901a6008c26880b68037138446b401390f6010c006c4e110e9002e00089d5008613844e6400580020104002806314d6003400589d0801b010403b800480171a4c01985570cba18ac212849d035221da002c0410066153419e8001000a274c52a887908da0332002c0330aae19743158001000a22d446a80d1102d0016019854d0aae1974315865b0b0e00144e5846d0025001601985570cbe17fc32d858705ae33345738493168e2d241fd842704ea05e4195873900490006002800100150016002808d001a13944cb400d800a02344c884e900c20014037845f05f201042958dd1021e0cd466f847d09fa0d9414480568017002c00286510081002e0028041017e2662002c03300820004006800514c228e450f8a5700f2299c0558a6c800b00040068a1f0002003400588dd10f6000c496808b14ae025c3fb830b008200144cc400b801a000443d8003125a002c01984d503ee1cd4276829d1996019c116830b0fee005452b400b801a002c00d804514e1006e000800b001a29840068a5709b2299c50f803300f228e2005c00d001600060008040803300442708926801b0144006804102ce010c01c8043003213844a440198082)) (q (ReplayFast.packedGroup 3 0x264c8800580120014005801100090026002800900060062004c009000a01040198011005e005402a8038800b00340008005003a29b2006c00300120034538800f125500360008003001a241400789d4802f1094009c46d0ae900360198013001a001c5308a57035210943038289051e237405c801e8027000c49689250aae06a4212804c801b00cc00b8a57001a109401e85fd175a2372006ca57035200f424988dc80130014000884b10e621e4004887b003a001c6c08647007a205c5a4803280130044006400580820014004802f14e10026002800914ae010c005c4e1149d0026002800b00660cf400080130352) (q (ReplayFast.packedGroup 1 0xe00280030c3624b2002c00109be001a000c005132e0014000895f0012001441f81a9001600cc00b899909c2264a005c011035200cc21280131331) (ReplayFast.packedGroup 0 0xc27280008007000426f800514da001453089990002000c46e82570081))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18997 : (runProg 6 (evenMask 217) (s18997,get4 s18997 0) p18997).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h84 h106 h107 h110 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u109 := (R u126 (R u110 (R u106 Z2380 106) 110) 126)
  have u112 := (R u126 (R u110 (R u106 Z2386 106) 110) 126)
  have u102 := (R u126 (R u110 (R u106 Z2391 106) 110) 126)
  have u78 := (R u126 (R u110 (R u106 Z2393 106) 110) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s18997 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4886 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,(R (R (R Z5686 u45 45) u63 63) u109 109),Z909,Z909⟩,⟨(R u7 Z1996 7),Z7220,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3620⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5037 u78 78) u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5857 u53 53),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2408,(R Z7693 u28 28),Z2408,Z2408⟩,(R Z3994 u29 29)⟩,⟨⟨(R u106 Z481 106),(R Z5338 u29 29),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1432,(R Z6754 u28 28),Z1432,Z1432⟩,(R Z2848 u53 53),(R (R Z4439 u45 45) u109 109)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5541 u29 29) u63 63) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,(R Z6922 u28 28),Z1706,Z1706⟩,Z3326,(R (R Z4740 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4935 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5732 u102 102) u112 112),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z2044,Z7273,Z2044,Z2044⟩,Z3750⟩,⟨⟨(R u71 Z321 71),(R (R Z5224 u29 29) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1221 84),(R u61 Z6083 61),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2542 121),(R Z7753 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4074 u78 78)⟩,⟨⟨Z547,(R Z5387 u107 107),Z547,Z547⟩,⟨Z1553,(R Z6808 u28 28),Z1553,Z1553⟩,Z2876,Z4506⟩,⟨⟨Z765,(R (R Z5569 u29 29) u112 112),Z765,Z765⟩,⟨Z1773,(R Z6996 u28 28),Z1773,Z1773⟩,Z3390,(R Z4785 u29 29)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4972 u29 29) u78 78) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1070,(R (R Z5799 u107 107) u112 112),Z1070,Z1070⟩,⟨(R u106 Z2164 106),Z7440,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3823⟩,⟨⟨(R u7 Z342 7),(R Z5257 u63 63),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1288,(R u61 Z6387 61),Z1288,Z1288⟩,⟨Z2632,Z7843,Z2632,Z2632⟩,(R Z4278 u107 107)⟩,⟨⟨Z583,(R Z5462 u102 102),Z583,Z583⟩,⟨Z1595,(R Z6845 u28 28),Z1595,Z1595⟩,(R u121 Z2963 121),(R (R Z4627 u45 45) u109 109)⟩,⟨⟨(R (R Z807 u78 78) u112 112),(R Z5605 u102 102),(R (R Z807 u78 78) u112 112),(R (R Z807 u78 78) u112 112)⟩,⟨Z1822,Z7075,Z1822,Z1822⟩,Z3465,Z4832⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5006 u78 78) u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5826 u45 45) u109 109),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2247,Z7581,Z2247,Z2247⟩,Z3866⟩,⟨⟨(R (R Z410 u25 25) u41 41),(R Z5292 u112 112),(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,⟨Z1374,Z6725,Z1374,Z1374⟩,(R u116 (R u84 Z2707 84) 116),(R Z4355 u53 53)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z5514 u29 29) u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6875,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R (R Z3120 u122 122) u128 128),(R (R Z4670 u63 63) u112 112)⟩,⟨⟨Z873,(R Z5639 u53 53),Z873,Z873⟩,⟨(R (R Z1919 u102 102) u109 109),Z7147,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,Z3566,(R (R Z4869 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4890 u53 53),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z940 u20 20),Z5705,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2012 71),Z7241,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3647⟩,⟨⟨Z262,(R (R (R Z5041 u63 63) u78 78) u112 112),Z262,Z262⟩,⟨Z1182,(R u61 Z5959 61),Z1182,Z1182⟩,⟨(R (R (R Z2450 u107 107) u109 109) u112 112),Z7723,(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R (R Z2450 u107 107) u109 109) u112 112)⟩,(R (R Z4019 u45 45) u109 109)⟩,⟨⟨Z503,(R (R Z5355 u45 45) u109 109),Z503,Z503⟩,⟨Z1436,Z6760,Z1436,Z1436⟩,Z2855,(R Z4466 u63 63)⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5555 u29 29) u53 53) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1731,Z6939,Z1731,Z1731⟩,Z3337,(R Z4746 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4941 u78 78) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R (R Z5737 u63 63) u102 102) u112 112),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2050,Z7284,Z2050,Z2050⟩,Z3761⟩,⟨⟨(R u71 Z327 71),(R Z5229 u29 29),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1227 84),(R u61 (R Z6195 u28 28) 61),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2550 121),(R Z7763 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R (R Z4093 u78 78) u112 112)⟩,⟨⟨Z553,(R (R (R Z5393 u45 45) u53 53) u109 109),Z553,Z553⟩,⟨(R (R Z1577 u29 29) u63 63),Z6814,(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4548 u102 102)⟩,⟨⟨Z774,(R (R Z5576 u29 29) u63 63),Z774,Z774⟩,⟨Z1788,Z7023,Z1788,Z1788⟩,Z3422,Z4800⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4978 u29 29) u63 63) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1075,(R (R Z5806 u63 63) u107 107),Z1075,Z1075⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z7450 u28 28),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,Z3829⟩,⟨⟨(R u71 Z362 71),(R Z5266 u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1322,(R u61 (R Z6535 u28 28) 61),Z1322,Z1322⟩,(R u116 Z2644 116),Z4306⟩,⟨⟨Z591,(R (R Z5482 u45 45) u109 109),Z591,Z591⟩,⟨Z1603,Z6852,Z1603,Z1603⟩,(R u121 Z3048 121),(R (R Z4639 u45 45) u109 109)⟩,⟨⟨(R u1 Z814 1),(R Z5623 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,Z7083,Z1829,Z1829⟩,Z3495,(R Z4837 u63 63)⟩⟩,⟨⟨⟨Z163,(R (R (R (R Z5021 u45 45) u78 78) u107 107) u109 109),Z163,Z163⟩,⟨(R u7 Z1135 7),(R (R (R Z5831 u45 45) u63 63) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2251,(R Z7594 u28 28),Z2251,Z2251⟩,Z3895⟩,⟨⟨(R u65 Z427 65),(R Z5299 u53 53),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,Z6733,Z1390,Z1390⟩,(R u116 (R u84 Z2712 84) 116),(R Z4374 u29 29)⟩,⟨⟨Z657,(R (R Z5523 u29 29) u107 107),Z657,Z657⟩,⟨Z1659,(R Z6891 u28 28),Z1659,Z1659⟩,Z3257,Z4682⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5655 u45 45) u102 102) u109 109),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1931,Z7163,Z1931,Z1931⟩,Z3572,(R Z4874 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4899 u53 53),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z947 84),(R (R Z5723 u102 102) u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2019 71),(R Z7252 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3656⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z5051 u53 53) u78 78),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1198,(R u61 (R Z5991 u28 28) 61),Z1198,Z1198⟩,⟨Z2463,(R Z7741 u28 28),Z2463,Z2463⟩,(R Z4034 u53 53)⟩,⟨⟨Z520,(R (R (R Z5365 u45 45) u102 102) u109 109),Z520,Z520⟩,⟨(R u84 Z1440 84),Z6775,(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2862,(R (R Z4482 u45 45) u109 109)⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z5559 u29 29) u45 45) u109 109) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 Z1752 106),Z6954,(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z3353,(R (R Z4750 u63 63) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4949 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1044 u29 29),(R (R (R (R Z5789 u45 45) u107 107) u109 109) u112 112),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z2077 u102 102) u112 112),Z7303,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,Z3776⟩,⟨⟨(R u71 Z331 71),(R (R Z5234 u29 29) u63 63),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1270 121),(R u61 Z6307 61),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),Z7799,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩,Z4206⟩,⟨⟨Z564,(R Z5397 u112 112),Z564,Z564⟩,⟨Z1582,Z6831,Z1582,Z1582⟩,Z2914,(R Z4598 u107 107)⟩,⟨⟨Z778,(R Z5584 u29 29),Z778,Z778⟩,⟨(R Z1813 u107 107),Z7038,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z3433,(R (R (R Z4818 u29 29) u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4986 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,(R (R (R Z5818 u45 45) u109 109) u112 112),Z1082,Z1082⟩,⟨Z2194,Z7485,Z2194,Z2194⟩,Z3854⟩,⟨⟨(R u71 Z367 71),(R (R Z5281 u53 53) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1338 u122 122),(R u61 (R Z6555 u28 28) 61),(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2652,Z4322⟩,⟨⟨Z596,(R (R (R Z5487 u45 45) u63 63) u109 109),Z596,Z596⟩,⟨Z1614,Z6858,Z1614,Z1614⟩,(R Z3069 u107 107),(R (R (R Z4646 u45 45) u63 63) u109 109)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5628 u45 45) u53 53) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1839 u52 52),Z7107,(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z3503,Z4847⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z5027 u78 78) u107 107),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u7 Z1146 7),(R (R Z5835 u45 45) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2261,Z7614,Z2261,Z2261⟩,(R Z3939 u107 107)⟩,⟨⟨Z436,(R Z5318 u107 107),Z436,Z436⟩,⟨Z1421,Z6740,Z1421,Z1421⟩,Z2764,(R (R (R Z4392 u29 29) u45 45) u109 109)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5530 u29 29),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z6896,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z3261 u125 125) u128 128),Z4698⟩,⟨⟨(R u84 Z894 84),(R (R Z5673 u107 107) u112 112),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7198,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3610,(R (R Z4878 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4930 u78 78) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R (R Z5727 u45 45) u102 102) u109 109),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z2030,Z7262,Z2030,Z2030⟩,Z3675⟩,⟨⟨(R u7 Z317 7),(R Z5199 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1213 84),(R u61 Z6031 61),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7747 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,(R Z4055 u78 78)⟩,⟨⟨(R Z543 u107 107),(R (R Z5372 u63 63) u102 102),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6788,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2869,Z4490⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5564 u29 29) u45 45) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1767,Z6987,Z1767,Z1767⟩,Z3384,(R Z4777 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4963 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1056,(R (R (R Z5794 u45 45) u107 107) u109 109),Z1056,Z1056⟩,⟨(R Z2081 u112 112),Z7407,(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3783⟩,⟨⟨(R u7 Z337 7),Z5244,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R u61 Z6331 61),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u116 Z2589 116),Z7823,(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z4258 u29 29)⟩,⟨⟨Z574,(R (R Z5435 u45 45) u109 109),Z574,Z574⟩,⟨Z1589,(R Z6840 u28 28),Z1589,Z1589⟩,(R u121 Z2956 121),(R (R (R Z4621 u45 45) u109 109) u112 112)⟩,⟨⟨Z790,(R Z5594 u53 53),Z790,Z790⟩,⟨(R Z1817 u107 107),(R Z7058 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3446,(R (R Z4825 u29 29) u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4990 u63 63) u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R (R Z5822 u45 45) u63 63) u109 109) u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2210 u41 41) u59 59),(R Z7522 u28 28),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,Z3861⟩,⟨⟨Z386,(R (R (R Z5288 u45 45) u53 53) u109 109),Z386,Z386⟩,⟨Z1358,(R u61 Z6675 61),Z1358,Z1358⟩,(R u116 (R u84 Z2699 84) 116),(R Z4342 u112 112)⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z5500,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1638,Z6865,Z1638,Z1638⟩,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z4654 u112 112)⟩,⟨⟨Z859,(R (R Z5634 u53 53) u112 112),Z859,Z859⟩,⟨Z1866,(R Z7132 u28 28),Z1866,Z1866⟩,Z3528,(R (R Z4855 u53 53) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5033 u45 45) u78 78) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5841 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u106 Z2284 106),(R Z7645 u28 28),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R Z3975 u78 78)⟩,⟨⟨(R Z462 u42 42),(R (R Z5329 u29 29) u102 102),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1427,Z6745,Z1427,Z1427⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4420 u29 29) u63 63)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5535 u29 29) u102 102) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),Z6910,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3319,Z4722⟩,⟨⟨(R u84 Z904 84),(R (R Z5681 u45 45) u109 109),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1986 7),Z7211,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3615,(R (R (R Z4882 u45 45) u63 63) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4887 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z915,(R Z5690 u112 112),Z915,Z915⟩,⟨(R u7 Z1997 7),Z7223,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3635⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5038 u53 53) u78 78) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5859 u53 53) u63 63),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2425 u45 45) u63 63),(R Z7694 u28 28),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,Z4002⟩,⟨⟨(R u106 Z482 106),(R Z5341 u102 102),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1433,Z6756,Z1433,Z1433⟩,(R Z2850 u63 63),(R (R Z4440 u45 45) u109 109)⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5551 u29 29) u45 45) u107 107) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z6925,Z1712,Z1712⟩,Z3327,(R (R (R Z4743 u45 45) u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4936 u63 63) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5733 u102 102) u112 112),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2045,Z7274,Z2045,Z2045⟩,Z3756⟩,⟨⟨(R u71 Z322 71),(R (R Z5226 u29 29) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1223,(R u61 Z6087 61),Z1223,Z1223⟩,⟨(R u121 Z2544 121),(R Z7754 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R (R Z4086 u78 78) u107 107)⟩,⟨⟨Z548,(R Z5388 u107 107),Z548,Z548⟩,⟨Z1558,Z6810,Z1558,Z1558⟩,Z2878,(R Z4510 u63 63)⟩,⟨⟨Z768,(R (R Z5573 u29 29) u53 53),Z768,Z768⟩,⟨Z1779,Z7004,Z1779,Z1779⟩,Z3410,(R Z4790 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4973 u29 29) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1072,(R (R Z5800 u107 107) u112 112),Z1072,Z1072⟩,⟨(R u106 Z2166 106),(R Z7446 u28 28),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3824⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5260 u45 45) u102 102) u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R u61 (R Z6411 u28 28) 61),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),Z7845,(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩,(R (R Z4282 u45 45) u109 109)⟩,⟨⟨Z584,(R Z5476 u107 107),Z584,Z584⟩,⟨Z1597,(R Z6847 u28 28),Z1597,Z1597⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4630 u45 45) u109 109)⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R Z5606 u102 102),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨Z1823,Z7077,Z1823,Z1823⟩,Z3469,(R Z4834 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5008 u53 53) u78 78) u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5827 u45 45) u63 63) u109 109),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2248,(R Z7589 u28 28),Z2248,Z2248⟩,Z3868⟩,⟨⟨(R u65 Z415 65),(R Z5295 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,Z6726,Z1384,Z1384⟩,(R u116 (R u84 Z2708 84) 116),Z4358⟩,⟨⟨(R Z651 u109 109),(R Z5518 u29 29),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6877,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z3254,Z4674⟩,⟨⟨Z882,Z5640,Z882,Z882⟩,⟨(R Z1923 u109 109),Z7153,(R Z1923 u109 109),(R Z1923 u109 109)⟩,Z3568,(R Z4870 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4891,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z941 u20 20),(R (R (R (R Z5717 u45 45) u102 102) u107 107) u109 109),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u71 Z2013 71),Z7244,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3649⟩,⟨⟨Z267,(R (R Z5043 u53 53) u78 78),Z267,Z267⟩,⟨Z1186,(R u61 Z5963 61),Z1186,Z1186⟩,⟨(R (R Z2452 u107 107) u112 112),Z7729,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,(R Z4022 u112 112)⟩,⟨⟨Z512,(R Z5356 u112 112),Z512,Z512⟩,⟨(R u84 Z1437 84),Z6761,(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2856,(R Z4470 u102 102)⟩,⟨⟨(R u71 Z736 71),(R (R Z5556 u29 29) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1734 u42 42),Z6941,(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z3339,(R (R Z4747 u53 53) u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4943 u78 78) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5744 u102 102),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2053,(R Z7297 u28 28),Z2053,Z2053⟩,Z3762⟩,⟨⟨(R u71 Z328 71),(R (R Z5231 u29 29) u53 53),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1232,(R u61 Z6203 61),Z1232,Z1232⟩,⟨(R u121 Z2551 121),Z7778,(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R (R Z4094 u78 78) u112 112)⟩,⟨⟨Z555,(R (R Z5394 u45 45) u109 109),Z555,Z555⟩,⟨(R (R Z1579 u29 29) u63 63),Z6821,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,(R (R Z2902 u54 54) u64 64),(R (R (R Z4590 u45 45) u107 107) u109 109)⟩,⟨⟨Z775,(R Z5578 u29 29),Z775,Z775⟩,⟨Z1791,Z7027,Z1791,Z1791⟩,Z3425,(R Z4809 u53 53)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4983 u45 45) u78 78) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R (R Z5811 u53 53) u107 107),Z1076,Z1076⟩,⟨(R u106 Z2177 106),Z7464,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3830⟩,⟨⟨(R u71 Z363 71),(R (R Z5267 u63 63) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1328,(R u61 (R Z6539 u28 28) 61),Z1328,Z1328⟩,(R u116 Z2645 116),(R Z4311 u63 63)⟩,⟨⟨Z593,(R (R Z5483 u45 45) u109 109),Z593,Z593⟩,⟨Z1604,Z6853,Z1604,Z1604⟩,(R u121 Z3055 121),(R (R Z4640 u45 45) u109 109)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5625 u45 45) u109 109) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,Z7084,Z1831,Z1831⟩,Z3498,(R Z4840 u107 107)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5022 u78 78) u107 107) u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1137 7),(R (R (R Z5832 u45 45) u53 53) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2252,Z7602,Z2252,Z2252⟩,Z3915⟩,⟨⟨(R u65 Z428 65),Z5301,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,Z6735,Z1391,Z1391⟩,(R u116 Z2713 116),(R (R (R Z4389 u29 29) u45 45) u109 109)⟩,⟨⟨Z663,(R (R (R Z5524 u29 29) u45 45) u109 109),Z663,Z663⟩,⟨(R u1 Z1663 1),Z6893,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z3258 u125 125) u128 128),Z4686⟩,⟨⟨(R Z887 u20 20),(R Z5660 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1937,Z7189,Z1937,Z1937⟩,Z3575,(R (R Z4875 u63 63) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4921 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z952 84),(R (R (R Z5724 u63 63) u102 102) u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2021 71),(R Z7253 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3658⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z5052 u53 53) u78 78),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1202,(R u61 Z6003 61),Z1202,Z1202⟩,⟨Z2472,(R Z7742 u28 28),Z2472,Z2472⟩,Z4038⟩,⟨⟨Z522,(R (R Z5366 u102 102) u112 112),Z522,Z522⟩,⟨Z1443,(R Z6783 u28 28),Z1443,Z1443⟩,Z2865,(R (R Z4483 u45 45) u109 109)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5560 u29 29) u45 45) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u106 Z1753 106),Z6966,(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z3357,Z4771⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4958 u45 45) u78 78) u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R (R Z5790 u45 45) u107 107) u109 109),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z7355 u28 28),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,Z3778⟩,⟨⟨(R u71 Z332 71),(R Z5236 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1271 121),(R u61 (R Z6311 u28 28) 61),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),Z7800,(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩,(R (R Z4223 u45 45) u109 109)⟩,⟨⟨(R Z569 u28 28),Z5405,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1583,Z6832,Z1583,Z1583⟩,(R u116 Z2923 116),(R Z4602 u107 107)⟩,⟨⟨Z779,(R (R Z5585 u29 29) u63 63),Z779,Z779⟩,⟨Z1814,(R Z7043 u28 28),Z1814,Z1814⟩,Z3437,(R (R Z4819 u29 29) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4987 u53 53) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,(R (R (R (R Z5819 u45 45) u53 53) u109 109) u112 112),Z1088,Z1088⟩,⟨Z2196,(R Z7491 u28 28),Z2196,Z2196⟩,Z3858⟩,⟨⟨(R u71 Z368 71),(R Z5283 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1339 u94 94) u122 122),(R u61 (R Z6559 u28 28) 61),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2665,(R Z4334 u107 107)⟩,⟨⟨Z597,(R Z5489 u112 112),Z597,Z597⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6859,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z3071,(R (R (R Z4647 u45 45) u63 63) u109 109)⟩,⟨⟨(R u65 Z849 65),(R (R Z5629 u45 45) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1852 116),Z7120,(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z3505,(R (R (R Z4851 u45 45) u102 102) u109 109)⟩⟩,⟨⟨⟨Z189,(R (R (R (R Z5029 u45 45) u78 78) u109 109) u112 112),Z189,Z189⟩,⟨(R u7 Z1148 7),(R (R (R Z5836 u45 45) u63 63) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2262,Z7623,Z2262,Z2262⟩,(R (R Z3943 u45 45) u109 109)⟩,⟨⟨Z440,(R Z5320 u112 112),Z440,Z440⟩,⟨(R u84 Z1422 84),Z6741,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4394 u29 29) u112 112)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5531 u29 29) u63 63),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z6897,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z3263 u125 125),Z4702⟩,⟨⟨(R u84 Z901 84),(R (R Z5676 u53 53) u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7199,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3611,(R (R (R Z4879 u45 45) u53 53) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4931 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R (R (R Z5728 u45 45) u53 53) u102 102) u109 109),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z2038,Z7266,Z2038,Z2038⟩,Z3677⟩,⟨⟨(R u71 Z318 71),(R (R Z5200 u45 45) u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1215 84),(R u61 Z6043 61),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2479 u64 64),(R Z7749 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,(R Z4058 u78 78)⟩,⟨⟨(R Z544 u107 107),(R (R (R Z5382 u45 45) u107 107) u109 109),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6789,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2872,Z4494⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z5565 u29 29) u45 45) u63 63) u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1768,(R Z6993 u28 28),Z1768,Z1768⟩,Z3385,(R Z4780 u53 53)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4966 u29 29) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1058,(R (R (R (R Z5795 u45 45) u63 63) u107 107) u109 109),Z1058,Z1058⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z7413 u28 28),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,Z3784⟩,⟨⟨(R u7 Z339 7),Z5245,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),(R u61 Z6335 61),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u116 Z2602 116),Z7824,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4259 u29 29)⟩,⟨⟨Z575,(R Z5439 u53 53),Z575,Z575⟩,⟨Z1591,(R Z6841 u28 28),Z1591,Z1591⟩,(R u121 Z2957 121),(R (R (R Z4623 u45 45) u109 109) u112 112)⟩,⟨⟨Z801,(R (R (R Z5600 u45 45) u102 102) u109 109),Z801,Z801⟩,⟨Z1818,Z7061,Z1818,Z1818⟩,Z3452,(R Z4827 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4991 u78 78) u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R (R Z5823 u45 45) u109 109),Z1108,Z1108⟩,⟨(R (R Z2212 u41 41) u59 59),Z7547,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,Z3862⟩,⟨⟨(R u1 Z389 1),(R (R Z5289 u45 45) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z6716,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,(R u116 (R u84 Z2701 84) 116),Z4346⟩,⟨⟨Z637,(R Z5504 u53 53),Z637,Z637⟩,⟨Z1640,Z6866,Z1640,Z1640⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4662 u112 112)⟩,⟨⟨Z864,(R Z5635 u112 112),Z864,Z864⟩,⟨Z1871,(R Z7133 u28 28),Z1871,Z1871⟩,Z3545,(R Z4856 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5034 u45 45) u78 78) u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5844 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2293 u107 107) u112 112),Z7669,(R (R Z2293 u107 107) u112 112),(R (R Z2293 u107 107) u112 112)⟩,Z3982⟩,⟨⟨Z469,(R (R Z5331 u29 29) u107 107),Z469,Z469⟩,⟨(R u84 Z1428 84),Z6747,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R Z2771 u125 125),Z4422⟩,⟨⟨(R u7 Z714 7),(R (R Z5536 u29 29) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),Z6911,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3321,Z4724⟩,⟨⟨(R u84 Z905 84),(R (R (R Z5683 u45 45) u53 53) u109 109),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1987 7),Z7216,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3616,(R Z4883 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4888 u63 63) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z935,(R Z5691 u112 112),Z935,Z935⟩,⟨(R u71 Z2007 71),Z7224,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3642⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5039 u78 78) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5870 u53 53) u63 63),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u112 112),Z7713,(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R (R Z2448 u107 107) u109 109) u112 112)⟩,(R Z4014 u107 107)⟩,⟨⟨(R u106 Z486 106),(R (R Z5344 u45 45) u109 109),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u84 Z1434 84),Z6757,(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2853,(R Z4442 u112 112)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5552 u29 29) u107 107) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1718,Z6928,Z1718,Z1718⟩,Z3333,(R (R Z4744 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4937 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5735 u102 102) u112 112),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2047,Z7278,Z2047,Z2047⟩,Z3759⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5227 u29 29) u45 45) u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1225 84),(R u61 Z6143 61),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2547 121),(R Z7759 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R (R Z4090 u45 45) u78 78) u109 109)⟩,⟨⟨Z550,(R (R (R Z5390 u45 45) u109 109) u112 112),Z550,Z550⟩,⟨Z1559,Z6811,Z1559,Z1559⟩,Z2888,(R (R (R Z4523 u45 45) u102 102) u109 109)⟩,⟨⟨Z770,(R Z5574 u29 29),Z770,Z770⟩,⟨Z1782,Z7017,Z1782,Z1782⟩,Z3412,(R (R Z4791 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4975 u29 29) u53 53) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1073,(R (R (R Z5801 u63 63) u107 107) u112 112),Z1073,Z1073⟩,⟨(R u106 Z2171 106),(R Z7448 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3827⟩,⟨⟨(R u7 Z344 7),(R (R Z5261 u102 102) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R u61 Z6435 61),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R Z4283 u45 45) u109 109)⟩,⟨⟨Z588,(R (R Z5477 u53 53) u107 107),Z588,Z588⟩,⟨Z1598,Z6848,Z1598,Z1598⟩,(R u121 Z3045 121),(R (R (R Z4635 u45 45) u53 53) u109 109)⟩,⟨⟨(R Z809 u112 112),(R (R (R Z5617 u45 45) u107 107) u109 109),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1825,Z7078,Z1825,Z1825⟩,Z3471,Z4835⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5009 u78 78) u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5829 u45 45) u109 109),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2249,(R Z7590 u28 28),Z2249,Z2249⟩,Z3875⟩,⟨⟨(R u65 Z418 65),(R Z5296 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1388,Z6727,Z1388,Z1388⟩,(R u116 (R u84 Z2710 84) 116),Z4362⟩,⟨⟨Z653,(R (R Z5520 u29 29) u63 63),Z653,Z653⟩,⟨(R Z1657 u128 128),Z6878,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z3255,(R Z4677 u53 53)⟩,⟨⟨Z883,(R Z5642 u63 63),Z883,Z883⟩,⟨Z1925,Z7154,Z1925,Z1925⟩,Z3569,(R (R Z4872 u53 53) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4893 u63 63),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z944 84),(R (R (R Z5718 u102 102) u107 107) u112 112),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u71 Z2016 71),(R Z7249 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3651⟩,⟨⟨Z269,(R Z5044 u78 78),Z269,Z269⟩,⟨Z1191,(R u61 Z5971 61),Z1191,Z1191⟩,⟨(R (R Z2453 u107 107) u109 109),(R Z7734 u28 28),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,Z4026⟩,⟨⟨Z514,Z5360,Z514,Z514⟩,⟨(R u84 Z1438 84),Z6771,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2859,(R Z4478 u107 107)⟩,⟨⟨(R u71 Z739 71),(R (R Z5557 u29 29) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u106 Z1740 106),Z6942,(R u106 Z1740 106),(R u106 Z1740 106)⟩,Z3351,(R Z4748 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4944 u45 45) u78 78) u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1017 84),(R (R (R Z5749 u53 53) u63 63) u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2062,Z7300,Z2062,Z2062⟩,Z3763⟩,⟨⟨(R u71 Z329 71),(R Z5232 u29 29),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1265 121),(R u61 Z6215 61),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2556,Z7787,Z2556,Z2556⟩,(R (R Z4095 u78 78) u112 112)⟩,⟨⟨Z557,(R (R Z5395 u45 45) u109 109),Z557,Z557⟩,⟨Z1580,Z6824,Z1580,Z1580⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z4591 u45 45) u107 107) u109 109)⟩,⟨⟨Z776,(R (R Z5582 u29 29) u53 53),Z776,Z776⟩,⟨Z1792,Z7028,Z1792,Z1792⟩,Z3427,(R Z4813 u29 29)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4984 u78 78) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,(R (R Z5812 u53 53) u107 107),Z1077,Z1077⟩,⟨(R u110 (R u106 Z2180 106) 110),Z7470,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,Z3831⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5277 u45 45) u107 107) u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1336 u94 94) u122 122),(R u61 (R Z6543 u28 28) 61),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R u116 Z2646 116),(R Z4314 u29 29)⟩,⟨⟨Z594,(R (R (R Z5484 u45 45) u53 53) u109 109),Z594,Z594⟩,⟨Z1605,Z6856,Z1605,Z1605⟩,(R u121 Z3057 121),(R (R Z4642 u45 45) u109 109)⟩,⟨⟨(R u65 Z843 65),(R (R Z5626 u45 45) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,Z7099,Z1833,Z1833⟩,Z3500,(R Z4842 u112 112)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z5025 u53 53) u78 78) u107 107),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1139 7),(R (R (R Z5833 u45 45) u53 53) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2259,Z7608,Z2259,Z2259⟩,Z3923⟩,⟨⟨(R u65 Z430 65),Z5310,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,Z6737,Z1392,Z1392⟩,Z2758,(R (R (R Z4390 u29 29) u45 45) u109 109)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5526 u29 29),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z6894,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z3259 u125 125) u128 128),Z4688⟩,⟨⟨(R u84 Z891 84),(R Z5661 u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7192 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3579,(R (R (R Z4876 u45 45) u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4926 u78 78) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,(R (R (R (R Z5725 u45 45) u102 102) u109 109) u112 112),Z969,Z969⟩,⟨(R u71 Z2022 71),(R Z7254 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3665⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z5054 u78 78),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1203 u20 20),(R u61 Z6011 61),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7743 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z4042⟩,⟨⟨Z540,(R Z5370 u102 102),Z540,Z540⟩,⟨Z1487,Z6785,Z1487,Z1487⟩,Z2866,(R (R Z4484 u45 45) u109 109)⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z5562 u29 29) u45 45) u53 53) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u106 Z1758 106),(R Z6972 u28 28),(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z3373,(R Z4775 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4959 u78 78) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1053,(R (R (R (R Z5792 u45 45) u53 53) u107 107) u109 109),Z1053,Z1053⟩,⟨(R Z2079 u102 102),Z7388,(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3780⟩,⟨⟨(R u71 Z333 71),(R (R Z5239 u45 45) u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1274 121),(R u61 Z6323 61),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z7808,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,Z4246⟩,⟨⟨(R Z572 u28 28),(R (R (R Z5423 u29 29) u45 45) u109 109),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1586,Z6834,Z1586,Z1586⟩,(R (R Z2928 u118 118) u128 128),(R Z4610 u107 107)⟩,⟨⟨Z780,(R (R Z5586 u29 29) u63 63),Z780,Z780⟩,⟨(R Z1815 u107 107),Z7049,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z3439,(R (R Z4822 u29 29) u53 53)⟩⟩,⟨⟨⟨Z88,(R Z4988 u78 78),Z88,Z88⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5820 u45 45) u109 109) u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2198,(R Z7502 u28 28),Z2198,Z2198⟩,Z3859⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5285 u45 45) u109 109) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1340 u94 94) u122 122),(R u61 Z6603 61),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R u116 (R u84 Z2696 84) 116),(R (R Z4338 u45 45) u109 109)⟩,⟨⟨Z598,(R (R Z5490 u53 53) u112 112),Z598,Z598⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6860,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R (R Z4648 u45 45) u63 63) u109 109)⟩,⟨⟨(R u65 Z854 65),(R (R Z5630 u45 45) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1860 116),(R Z7129 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3517,(R (R Z4852 u102 102) u112 112)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5030 u45 45) u78 78) u109 109),Z194,Z194⟩,⟨(R u7 Z1149 7),(R (R (R Z5837 u45 45) u63 63) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u106 Z2282 106),Z7627,(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R Z3947 u112 112)⟩,⟨⟨Z446,Z5324,Z446,Z446⟩,⟨(R u84 Z1425 84),Z6743,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R (R Z2767 u118 118) u125 125),(R Z4399 u29 29)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5533 u29 29) u102 102) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),Z6902,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3317,(R Z4714 u53 53)⟩,⟨⟨(R u84 Z902 84),(R Z5678 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1981 7),(R Z7205 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3613,(R (R Z4880 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4933 u53 53) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R (R Z5729 u45 45) u102 102) u109 109),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2041,Z7267,Z2041,Z2041⟩,Z3689⟩,⟨⟨(R u71 Z319 71),Z5206,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1219 84),(R u61 Z6047 61),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7750 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,(R Z4059 u78 78)⟩,⟨⟨(R Z545 u107 107),(R (R Z5383 u107 107) u112 112),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6790,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2873,(R Z4498 u53 53)⟩,⟨⟨Z758,(R (R Z5566 u29 29) u112 112),Z758,Z758⟩,⟨Z1770,(R Z6994 u28 28),Z1770,Z1770⟩,Z3386,Z4782⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4968 u29 29) u78 78) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1064,(R (R Z5796 u107 107) u112 112),Z1064,Z1064⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7418,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3789⟩,⟨⟨(R u7 Z340 7),(R (R Z5250 u45 45) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),(R u61 Z6375 61),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7827,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z4262⟩,⟨⟨Z577,Z5441,Z577,Z577⟩,⟨Z1592,(R Z6843 u28 28),Z1592,Z1592⟩,(R u121 Z2961 121),(R (R (R Z4624 u45 45) u109 109) u112 112)⟩,⟨⟨(R Z805 u78 78),(R (R Z5601 u102 102) u112 112),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1819,Z7064,Z1819,Z1819⟩,Z3454,(R (R Z4830 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4994 u45 45) u78 78) u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R Z5824 u45 45) u53 53) u109 109),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2213 u41 41) u59 59),Z7548,(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,Z3863⟩,⟨⟨(R u1 Z392 1),(R (R Z5290 u45 45) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z6721 u28 28),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,(R u116 (R u84 Z2702 84) 116),Z4350⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z5510 u29 29) u102 102),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1649,Z6869,Z1649,Z1649⟩,(R u116 Z3105 116),(R Z4666 u112 112)⟩,⟨⟨Z869,(R Z5636 u112 112),Z869,Z869⟩,⟨(R Z1893 u45 45),Z7145,(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z3550,(R Z4857 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R (R Z5035 u45 45) u63 63) u78 78) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5849 u53 53) u63 63) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2401,(R Z7689 u28 28),Z2401,Z2401⟩,Z3986⟩,⟨⟨(R u106 Z476 106),(R (R (R Z5332 u29 29) u45 45) u109 109),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u84 Z1429 84),Z6751,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2825,(R Z4434 u107 107)⟩,⟨⟨(R u7 Z716 7),(R (R Z5539 u29 29) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),Z6912,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3323,(R Z4734 u78 78)⟩,⟨⟨Z907,(R (R Z5684 u45 45) u109 109),Z907,Z907⟩,⟨(R u7 Z1993 7),(R Z7217 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3617,(R Z4884 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4889,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z938 u20 20),(R (R Z5692 u63 63) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2010 71),(R Z7238 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3645⟩,⟨⟨Z247,(R (R Z5040 u78 78) u112 112),Z247,Z247⟩,⟨(R u71 Z1175 71),(R (R Z5871 u53 53) u63 63),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2449 u107 107) u109 109) u112 112),Z7714,(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z2449 u107 107) u109 109) u112 112)⟩,(R (R Z4018 u45 45) u109 109)⟩,⟨⟨(R Z487 u78 78),(R Z5354 u107 107),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u84 Z1435 84),Z6759,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2854,Z4462⟩,⟨⟨Z728,(R (R Z5553 u29 29) u107 107),Z728,Z728⟩,⟨Z1724,(R Z6936 u28 28),Z1724,Z1724⟩,Z3335,(R Z4745 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4939 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5736 u102 102) u112 112),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z2049,Z7283,Z2049,Z2049⟩,Z3760⟩,⟨⟨(R u71 Z326 71),(R (R Z5228 u29 29) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1226 84),(R u61 Z6175 61),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2548 121),(R Z7762 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R (R Z4091 u45 45) u78 78) u109 109)⟩,⟨⟨Z551,(R (R Z5391 u45 45) u109 109),Z551,Z551⟩,⟨(R Z1574 u29 29),Z6813,(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4546 u102 102)⟩,⟨⟨Z771,(R Z5575 u29 29),Z771,Z771⟩,⟨Z1787,Z7018,Z1787,Z1787⟩,Z3413,Z4796⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4977 u29 29) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1074,(R Z5805 u107 107),Z1074,Z1074⟩,⟨(R u110 (R u106 Z2173 106) 110),(R Z7449 u28 28),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,Z3828⟩,⟨⟨(R u71 Z361 71),(R Z5265 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R u61 (R Z6455 u28 28) 61),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,(R u116 Z2640 116),(R Z4286 u112 112)⟩,⟨⟨Z590,(R (R (R Z5481 u45 45) u109 109) u112 112),Z590,Z590⟩,⟨Z1600,Z6851,Z1600,Z1600⟩,(R u121 Z3046 121),(R (R Z4638 u45 45) u109 109)⟩,⟨⟨(R (R Z810 u78 78) u112 112),(R (R Z5621 u53 53) u107 107),(R (R Z810 u78 78) u112 112),(R (R Z810 u78 78) u112 112)⟩,⟨Z1827,Z7079,Z1827,Z1827⟩,Z3489,Z4836⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5010 u78 78) u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1132 7),(R (R Z5830 u45 45) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2250,(R Z7593 u28 28),Z2250,Z2250⟩,Z3881⟩,⟨⟨(R u65 Z424 65),(R (R Z5297 u63 63) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,Z6731,Z1389,Z1389⟩,(R u116 (R u84 Z2711 84) 116),(R Z4370 u29 29)⟩,⟨⟨Z654,(R (R Z5521 u29 29) u102 102),Z654,Z654⟩,⟨(R (R Z1658 u94 94) u128 128),Z6880,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z3256,(R Z4679 u53 53)⟩,⟨⟨Z884,(R Z5648 u53 53),Z884,Z884⟩,⟨Z1928,Z7158,Z1928,Z1928⟩,Z3570,(R Z4873 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4898 u53 53),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z945 84),(R (R Z5722 u102 102) u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2018 71),(R Z7250 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3654⟩,⟨⟨(R Z294 u78 78),(R (R Z5046 u63 63) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1197,(R u61 Z5975 61),Z1197,Z1197⟩,⟨Z2461,(R Z7737 u28 28),Z2461,Z2461⟩,Z4030⟩,⟨⟨Z515,(R (R Z5364 u102 102) u107 107),Z515,Z515⟩,⟨Z1439,Z6774,Z1439,Z1439⟩,Z2860,(R (R Z4481 u45 45) u109 109)⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5558 u29 29) u63 63) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u106 Z1746 106),(R Z6949 u28 28),(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z3352,(R Z4749 u78 78)⟩⟩,⟨⟨⟨Z35,(R (R Z4945 u78 78) u112 112),Z35,Z35⟩,⟨Z1023,(R Z5750 u102 102),Z1023,Z1023⟩,⟨Z2075,Z7302,Z2075,Z2075⟩,Z3764⟩,⟨⟨(R u71 Z330 71),(R Z5233 u29 29),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1268 121),(R u61 Z6299 61),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2560,Z7798,Z2560,Z2560⟩,(R Z4114 u78 78)⟩,⟨⟨Z561,(R (R (R Z5396 u45 45) u63 63) u109 109),Z561,Z561⟩,⟨Z1581,(R Z6829 u28 28),Z1581,Z1581⟩,(R u116 Z2910 116),(R (R Z4594 u107 107) u112 112)⟩,⟨⟨Z777,(R (R (R Z5583 u29 29) u53 53) u63 63),Z777,Z777⟩,⟨Z1794,Z7030,Z1794,Z1794⟩,Z3428,(R (R Z4815 u29 29) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4985 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,(R (R (R Z5817 u45 45) u109 109) u112 112),Z1079,Z1079⟩,⟨(R (R u106 Z2186 106) u122 122),Z7479,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3832⟩,⟨⟨(R u71 Z365 71),(R (R Z5278 u107 107) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1337 u94 94) u122 122),(R u61 (R Z6551 u28 28) 61),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R u116 Z2647 116),Z4318⟩,⟨⟨Z595,(R (R Z5485 u45 45) u109 109),Z595,Z595⟩,⟨Z1606,Z6857,Z1606,Z1606⟩,(R u121 Z3059 121),(R (R Z4643 u45 45) u109 109)⟩,⟨⟨(R u65 Z845 65),(R (R Z5627 u45 45) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1836,Z7106,Z1836,Z1836⟩,Z3501,Z4846⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z5026 u78 78) u107 107),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5834 u45 45) u53 53) u63 63) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2260,Z7613,Z2260,Z2260⟩,Z3927⟩,⟨⟨(R u65 Z431 65),(R Z5311 u63 63),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,(R Z6738 u28 28),Z1393,Z1393⟩,Z2761,(R (R (R Z4391 u29 29) u45 45) u109 109)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5529 u29 29),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z6895,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z3260 u125 125) u128 128),(R Z4691 u63 63)⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5672 u45 45) u107 107) u109 109),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7195,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3609,(R (R Z4877 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4929 u45 45) u78 78) u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z998 84),(R (R (R Z5726 u45 45) u102 102) u109 109),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2023 71),(R Z7256 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3672⟩,⟨⟨(R u7 Z314 7),(R Z5197 u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1205 u20 20),(R u61 Z6015 61),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7744 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,(R Z4046 u63 63)⟩,⟨⟨(R Z541 u107 107),(R Z5371 u102 102),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1490,Z6786,Z1490,Z1490⟩,Z2868,(R Z4486 u112 112)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5563 u29 29) u45 45) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1761 u102 102),(R Z6982 u28 28),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z3382,(R (R Z4776 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4962 u53 53) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1054,(R (R (R Z5793 u45 45) u107 107) u109 109),Z1054,Z1054⟩,⟨(R (R Z2080 u102 102) u112 112),Z7406,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,Z3782⟩,⟨⟨(R u7 Z335 7),(R Z5240 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R u61 Z6327 61),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7814,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z4254⟩,⟨⟨Z573,(R Z5429 u29 29),Z573,Z573⟩,⟨Z1588,Z6835,Z1588,Z1588⟩,(R u121 Z2955 121),(R Z4614 u107 107)⟩,⟨⟨Z783,(R (R Z5590 u45 45) u109 109),Z783,Z783⟩,⟨(R Z1816 u107 107),Z7050,(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z3443,(R Z4823 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4989 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5821 u45 45) u109 109) u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2207,(R Z7512 u28 28),Z2207,Z2207⟩,Z3860⟩,⟨⟨(R u71 Z370 71),(R (R Z5286 u45 45) u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1341,(R u61 Z6639 61),Z1341,Z1341⟩,(R u116 Z2697 116),(R (R Z4339 u45 45) u109 109)⟩,⟨⟨Z599,(R Z5492 u112 112),Z599,Z599⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6864,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z4650 u112 112)⟩,⟨⟨(R u65 Z856 65),(R Z5632 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1861 116),(R Z7130 u28 28),(R u116 Z1861 116),(R u116 Z1861 116)⟩,Z3524,(R Z4853 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z5032 u45 45) u53 53) u78 78) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5839 u53 53) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u106 Z2283 106),(R Z7633 u28 28),(R u106 Z2283 106),(R u106 Z2283 106)⟩,(R Z3974 u78 78)⟩,⟨⟨Z452,Z5325,Z452,Z452⟩,⟨Z1426,Z6744,Z1426,Z1426⟩,(R (R Z2769 u118 118) u125 125),(R Z4414 u29 29)⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z5534 u29 29) u45 45) u102 102) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),Z6909,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3318,(R Z4716 u53 53)⟩,⟨⟨(R u84 Z903 84),(R (R (R Z5680 u45 45) u109 109) u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1984 7),Z7208,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3614,(R (R Z4881 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4934 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R (R Z5730 u45 45) u102 102) u109 109),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z2042,Z7268,Z2042,Z2042⟩,Z3716⟩,⟨⟨(R u71 Z320 71),(R Z5215 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1220 84),(R u61 (R Z6063 u28 28) 61),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2538 121),(R Z7751 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z4062 u78 78)⟩,⟨⟨Z546,(R Z5384 u107 107),Z546,Z546⟩,⟨(R (R Z1498 u94 94) u125 125),Z6802,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2874,Z4502⟩,⟨⟨Z764,(R (R (R Z5568 u29 29) u53 53) u112 112),Z764,Z764⟩,⟨Z1771,(R Z6995 u28 28),Z1771,Z1771⟩,Z3388,(R Z4783 u63 63)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z4971 u29 29) u45 45) u78 78) u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1067,(R (R (R Z5798 u53 53) u107 107) u112 112),Z1067,Z1067⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7419,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3818⟩,⟨⟨(R u7 Z341 7),Z5255,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1282,(R u61 Z6383 61),Z1282,Z1282⟩,⟨Z2613,Z7829,Z2613,Z2613⟩,Z4266⟩,⟨⟨Z579,Z5452,Z579,Z579⟩,⟨Z1594,(R Z6844 u28 28),Z1594,Z1594⟩,(R u121 Z2962 121),(R (R Z4625 u45 45) u109 109)⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z5602 u102 102),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1820,(R Z7072 u28 28),Z1820,Z1820⟩,Z3455,(R Z4831 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5005 u78 78) u102 102) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1125 u118 118),(R (R Z5825 u45 45) u109 109),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2242,Z7557,Z2242,Z2242⟩,Z3864⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5291 u45 45) u63 63) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z6723,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,(R u116 (R u84 Z2705 84) 116),(R Z4353 u53 53)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R (R Z5513 u29 29) u45 45) u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6874,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u116 Z3117 116),(R Z4668 u112 112)⟩,⟨⟨Z871,(R (R Z5637 u63 63) u112 112),Z871,Z871⟩,⟨Z1909,Z7146,Z1909,Z1909⟩,Z3564,(R (R (R Z4868 u45 45) u107 107) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5036 u78 78) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5850 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2406,(R Z7690 u28 28),Z2406,Z2406⟩,Z3990⟩,⟨⟨Z480,(R (R Z5333 u29 29) u112 112),Z480,Z480⟩,⟨(R u84 Z1431 84),Z6753,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2831,(R (R Z4438 u45 45) u109 109)⟩,⟨⟨(R u7 Z719 7),(R (R Z5540 u29 29) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),Z6913,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3325,(R Z4738 u78 78)⟩,⟨⟨Z908,(R (R Z5685 u45 45) u109 109),Z908,Z908⟩,⟨(R u7 Z1995 7),Z7218,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3619,(R (R Z4885 u53 53) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18997 ok18997)
