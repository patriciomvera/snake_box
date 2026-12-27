import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s19633 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 128658296356966) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 972891881875374148) (lf 127005875298467) (lf 127005875298467)) (lf 16040714439) (lf 3195157)) (node (node (lf 2214731785) (lf 936833394015420424) (lf 2214731785) (lf 2214731785)) (lf 7449468971) (lf 729173) (lf 3277151)) (node (node (lf 118208171548823) (lf 7969759128750899150860) (lf 118208171548823) (lf 118208171548823)) (lf 3691323417) (lf 127558718603460) (lf 7822338305145354944536)) (node (node (lf 86321998758028) (lf 1044926383752790048) (lf 86321998758028) (lf 86321998758028)) (lf 6912860231) (lf 131407344877774) (lf 117659019165736))) (node (node (node (lf 2483134469) (lf 128657088397396) (lf 2483134469) (lf 2483134469)) (lf 3288670217) (lf 14698602707) (lf 3162407)) (node (node (lf 1812127763) (lf 1044926382142177288) (lf 1812127763) (lf 1812127763)) (lf 11215841098488869093392) (lf 122060489244826) (lf 3457387)) (node (node (lf 2214797333) (lf 720657306655916052) (lf 2214797333) (lf 2214797333)) (lf 4094124061) (lf 131407143526567) (lf 98966515908636)) (node (node (lf 10671579287) (lf 127554757672996) (lf 10671579287) (lf 10671579287)) (lf 180325813108804) (lf 2023603) (lf 117659287601196))) (node (node (node (lf 92369178402948) (lf 999887086058979360) (lf 92369178402948) (lf 92369178402948)) (lf 129204361732267) (lf 118761551708356) (lf 3424565)) (node (node (lf 99516071190675) (lf 5534689831825006821388) (lf 99516071190675) (lf 99516071190675)) (lf 12282388627) (lf 122610245099679) (lf 3219847)) (node (node (lf 972861642219094152) (lf 7969741119849947774998) (lf 972861642219094152) (lf 972861642219094152)) (lf 860289795624386718) (lf 128108541542568) (lf 8043735265026314502172)) (node (node (lf 88521290514584) (lf 1044939578295173158) (lf 88521290514584) (lf 88521290514584)) (lf 1053955576194228418) (lf 16577650871) (lf 8412670159695316156468))) (node (node (node (lf 253969) (lf 5682227753418909384712) (lf 253969) (lf 253969)) (lf 33538393350181) (lf 122609976631495) (lf 3457353)) (node (node (lf 7822230220957885309074) (lf 675616912335618060) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4228309015) (lf 7181492323) (lf 6641602569237720039448)) (node (node (lf 837756402579759250) (lf 6125039693076896153626) (lf 837756402579759250) (lf 837756402579759250)) (lf 6778626117) (lf 7315742821) (lf 100066832859176)) (node (node (lf 55528894341157) (lf 8191327239711350259754) (lf 55528894341157) (lf 55528894341157)) (lf 114362968211596) (lf 3187075) (lf 128655075131446)))) (node (node (node (node (lf 548899) (lf 8634031101774372962380) (lf 548899) (lf 548899)) (node (lf 1035927981531660455) (lf 1071971073811923014) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 114912791199888) (lf 3277079)) (node (node (lf 10805715085) (lf 1044923083607244808) (lf 10805715085) (lf 10805715085)) (lf 11879702699) (lf 14564384981) (lf 3514795)) (node (node (lf 819742003801809042) (lf 1044931879968833548) (lf 819742003801809042) (lf 819742003801809042)) (lf 1531963) (lf 15571132612) (lf 8412670144302153367576)) (node (node (lf 4228128799) (lf 936853186835628064) (lf 4228128799) (lf 4228128799)) (lf 127007486173379) (lf 131407076245678) (lf 98967589650476))) (node (node (node (lf 10000375941) (lf 126458199326806) (lf 10000375941) (lf 10000375941)) (lf 128104447402121) (lf 14698569875) (lf 3309863)) (node (node (lf 10403111059) (lf 936845488643506184) (lf 10403111059) (lf 10403111059)) (lf 97318457409704) (lf 761947) (lf 3309935)) (node (node (lf 5972893705) (lf 1044923084412551188) (lf 5972893705) (lf 5972893705)) (lf 1564735) (lf 131407143297191) (lf 7527091322972686172188)) (node (node (lf 14966579351) (lf 999895880608120868) (lf 14966579351) (lf 14966579351)) (lf 12175328513094859710530) (lf 135255098540210) (lf 126455380754476))) (node (node (node (lf 95117487743109) (lf 13959651364) (lf 95117487743109) (lf 95117487743109)) (lf 102816082649251) (lf 118761551593620) (lf 3162431)) (node (node (lf 86321931657349) (lf 6124985642184786214924) (lf 86321931657349) (lf 86321931657349)) (lf 1482805) (lf 122610177917086) (lf 3441021)) (node (node (lf 50031738724379) (lf 936853186164539414) (lf 50031738724379) (lf 50031738724379)) (lf 5033746499) (lf 109412288176133265261609002) (lf 125354795368476)) (node (node (lf 1335331) (lf 972891879862108198) (lf 1335331) (lf 1335331)) (lf 1679437) (lf 1908953) (lf 119858847760436))) (node (node (node (lf 647215) (lf 6493884492663606050824) (lf 647215) (lf 647215)) (lf 96768634470540) (lf 135804116066455) (lf 3260747)) (node (node (lf 1237015) (lf 693631310845132812) (lf 1237015) (lf 1237015)) (lf 100617327796375) (lf 15369789603) (lf 7822230218754297856024)) (node (node (lf 1286173) (lf 936839992293244954) (lf 1286173) (lf 1286173)) (lf 125907840311491) (lf 893005) (lf 116559507521576)) (node (node (lf 1368103) (lf 972891880533196848) (lf 1368103) (lf 1368103)) (lf 7449731147) (lf 3178761) (lf 119859250413626)))) (node (node (node (node (lf 1335443) (lf 8634103159368411021388) (lf 1335443) (lf 1335443)) (node (lf 2751782949) (lf 999913480042299466) (lf 2751782949) (lf 2751782949)) (lf 1728595) (lf 3277083)) (node (node (lf 11879456905) (lf 114358336389128) (lf 11879456905) (lf 11879456905)) (lf 11745452199) (lf 119311374647448) (lf 3457381)) (node (node (lf 963870386419851410) (lf 936857583540027404) (lf 963870386419851410) (lf 963870386419851410)) (lf 102816351084699) (lf 13208400238163494748198) (lf 119856968712216)) (node (node (lf 6375596059) (lf 972891879459455008) (lf 6375596059) (lf 6375596059)) (lf 126457663250626) (lf 24696946736) (lf 117659287601196))) (node (node (node (lf 1122313) (lf 128657491050586) (lf 1122313) (lf 1122313)) (lf 1044931881915957384) (lf 102762974726248130400632900) (lf 3195179)) (node (node (lf 14161240211) (lf 936856483759947784) (lf 14161240211) (lf 14161240211)) (lf 1466419) (lf 761941) (lf 3457393)) (node (node (lf 88520954929289) (lf 8191147083631627206676) (lf 88520954929289) (lf 88520954929289)) (lf 11732412989545260630046) (lf 8781695141208057757862) (lf 119857237147676)) (node (node (lf 2214846493) (lf 114362363183140) (lf 2214846493) (lf 2214846493)) (lf 120410416455883) (lf 7986798679) (lf 116560312827956))) (node (node (node (lf 95118293049477) (lf 127556637384774) (lf 95118293049477) (lf 95118293049477)) (lf 1053944578930204834) (lf 52232641372183) (lf 3350935)) (node (node (lf 117108257235077) (lf 7231790286609372577804) (lf 117108257235077) (lf 117108257235077)) (lf 3557072917) (lf 6376071201) (lf 3383707)) (node (node (lf 10404369013426501148690) (lf 936856484699471894) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 15235326147) (lf 131407411765419) (lf 94569274638376)) (node (node (lf 11476983971) (lf 936853187506716714) (lf 11476983971) (lf 11476983971)) (lf 12249124504285601103884) (lf 1007675) (lf 128654940913716))) (node (node (node (lf 1695889) (lf 5903624711100845686792) (lf 1695889) (lf 1695889)) (lf 11812577420) (lf 9076770979996205891734) (lf 3375445)) (node (node (lf 10256632915856673923090) (lf 720652908609404940) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 135801968320663) (lf 15772442819) (lf 98966247473176)) (node (node (lf 18143888187405) (lf 8191210137324945391642) (lf 18143888187405) (lf 18143888187405)) (lf 125907840311429) (lf 7315497005) (lf 126455112319016)) (node (node (lf 10847144912193109426215) (lf 7969885257028256448574) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 14027448523) (lf 3293449) (lf 126457528238156)))) (node (node (node (node (lf 1089541) (lf 8634058127770183745620) (lf 1089541) (lf 1089541)) (node (lf 2751782921) (lf 127558248693854) (lf 2751782921) (lf 2751782921)) (lf 14430150867) (lf 3244321)) (node (node (lf 14027202705) (lf 6494001586253917896712) (lf 14027202705) (lf 14027202705)) (lf 16040452263) (lf 104576584825608357357961242) (lf 3408231)) (node (node (lf 2214797335) (lf 693635708891643924) (lf 2214797335) (lf 2214797335)) (lf 102816283967642) (lf 131407277777095) (lf 128653061865496)) (node (node (lf 10805829787) (lf 114360349671460) (lf 10805829787) (lf 10805829787)) (lf 5973270597) (lf 811059) (lf 8633995055385167888428))) (node (node (node (lf 92919001391241) (lf 720657312494387220) (lf 92919001391241) (lf 92919001391241)) (lf 10994520702001000833058) (lf 102762974726248130400518164) (lf 3178801)) (node (node (lf 46731190542357) (lf 972891877848842248) (lf 46731190542357) (lf 46731190542357)) (lf 12148170915) (lf 1826911) (lf 3506547)) (node (node (lf 119307280490633) (lf 1044923084546768918) (lf 119307280490633) (lf 119307280490633)) (lf 105015844192430) (lf 15638257893) (lf 7822338307344378200092)) (node (node (lf 10625473221738958618640) (lf 7010555472807673069606) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 120410416439491) (lf 2023639) (lf 1474612))) (node (node (node (lf 774704907479523460) (lf 130855843307630) (lf 774704907479523460) (lf 774704907479523460)) (lf 33538393350187) (lf 135804653084887) (lf 3260743)) (node (node (lf 117110136348821) (lf 7969660049559096819724) (lf 117110136348821) (lf 117110136348821)) (lf 12148162708) (lf 193520221224992) (lf 8043483061248158040088)) (node (node (lf 102814874558611) (lf 972891878788366358) (lf 102814874558611) (lf 102814874558611)) (lf 14161633475) (lf 130857655943338) (lf 94569274638376)) (node (node (lf 15235113123) (lf 936857585553293354) (lf 15235113123) (lf 15235113123)) (lf 114362968260804) (lf 893021) (lf 112162400469046))) (node (node (node (lf 113261375897744) (lf 936831194992132104) (lf 113261375897744) (lf 113261375897744)) (lf 4228259887) (lf 5973401685) (lf 3490133)) (node (node (lf 10256777044239291965458) (lf 855760899175383052) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 1107986125593821334) (lf 13134604257418382426148) (lf 125354526933016)) (node (node (lf 88521223348365) (lf 1071971070859132954) (lf 88521223348365) (lf 88521223348365)) (lf 1026932878448541828) (lf 61030076833839) (lf 8633995053186144632872)) (node (node (lf 100617059377319) (lf 1044957172092092478) (lf 100617059377319) (lf 100617059377319)) (lf 13893198023) (lf 3244303) (lf 1736788))))) (node (node (node (node (node (lf 286725) (lf 1884262) (lf 286725) (lf 286725)) (node (lf 819750800968704162) (lf 127557309071428) (lf 819750800968704162) (lf 819750800968704162)) (lf 16040845519) (lf 3162391)) (node (node (lf 3288473609) (lf 7969687068957837836296) (lf 3288473609) (lf 3288473609)) (lf 4228243495) (lf 5973385241) (lf 3318163)) (node (node (lf 118209782161559) (lf 1044928581433901068) (lf 118209782161559) (lf 118209782161559)) (lf 3557105689) (lf 15571132642) (lf 112160387203096)) (node (node (lf 87971467526284) (lf 8781415878990712094752) (lf 87971467526284) (lf 87971467526284)) (lf 6912925767) (lf 131407344877742) (lf 119858042454056))) (node (node (node (lf 9463472261) (lf 8634058128869695373398) (lf 9463472261) (lf 9463472261)) (lf 10920688686960707141640) (lf 14430134467) (lf 3211559)) (node (node (lf 10134659219) (lf 6494019600652427411464) (lf 10134659219) (lf 10134659219)) (lf 97318524526761) (lf 122060489179290) (lf 3539307)) (node (node (lf 1677893641) (lf 6125039689778361270292) (lf 1677893641) (lf 1677893641)) (lf 4094074925) (lf 127008828350631) (lf 8043591149838238384156)) (node (node (lf 12819095707) (lf 855780690384781348) (lf 12819095707) (lf 12819095707)) (lf 180325813092360) (lf 1859795) (lf 119858310889516))) (node (node (node (lf 92369178460297) (lf 127554087198752) (lf 92369178460297) (lf 92369178460297)) (lf 102815948431523) (lf 118761551708308) (lf 3522869)) (node (node (lf 117108257235091) (lf 5682263784414951669772) (lf 117108257235091) (lf 117108257235091)) (lf 12550824099) (lf 122610177982670) (lf 3375485)) (node (node (lf 972865490711134344) (lf 8191102048734865047574) (lf 972865490711134344) (lf 972865490711134344)) (lf 1597507) (lf 1925227) (lf 8412670146501176623132)) (node (node (lf 88521290514576) (lf 936856485773213734) (lf 88521290514576) (lf 88521290514576)) (lf 1053962173398221003) (lf 2023657) (lf 116560312827956))) (node (node (node (lf 385041) (lf 5903588682303826657288) (lf 385041) (lf 385041)) (lf 26941055082509) (lf 118211661586583) (lf 3490121)) (node (node (lf 7822230218758660702340) (lf 6272568601973985820684) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3691307031) (lf 15504023779) (lf 94568200896536)) (node (node (lf 981871590655615122) (lf 7010483408616565243930) (lf 981871590655615122) (lf 981871590655615122)) (lf 6778691653) (lf 7315742797) (lf 102265856147496)) (node (node (lf 88253503491431971867082756) (lf 8781505959779352690736) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1695823) (lf 3252619) (lf 112162668904506)))) (node (node (node (node (lf 1204357) (lf 116561923440716) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652258) (lf 8191327255104513048646) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 114912791199888) (lf 3293463)) (node (node (lf 11879456909) (lf 747672307484622856) (lf 11879456909) (lf 11879456909)) (lf 11879702695) (lf 119311441764505) (lf 3375461)) (node (node (lf 963857191877664914) (lf 8781442889593360089100) (lf 963857191877664914) (lf 963857191877664914)) (lf 34638576050203) (lf 1892455) (lf 116558433779736)) (node (node (lf 6375612447) (lf 936856485370560544) (lf 6375612447) (lf 6375612447)) (lf 127008023044291) (lf 1076488969238724782) (lf 100067101294636))) (node (node (node (lf 13221601413) (lf 128657222615126) (lf 13221601413) (lf 13221601413)) (lf 128104984289417) (lf 8043744303020015894674) (lf 3326247)) (node (node (lf 12013723795) (lf 7969786148149640167432) (lf 12013723795) (lf 12013723795)) (lf 97318457409680) (lf 6241869909) (lf 3375473)) (node (node (lf 88520954929301) (lf 999880487445233684) (lf 88520954929301) (lf 88520954929301)) (lf 11732412989545260630046) (lf 135805189808295) (lf 102265050841116)) (node (node (lf 14966841503) (lf 127555160375332) (lf 14966841503) (lf 14966841503)) (lf 12175328519692063703115) (lf 958565) (lf 128654404042796))) (node (node (node (lf 95118293082253) (lf 118755510911012) (lf 95118293082253) (lf 95118293082253)) (lf 129205167022243) (lf 1761367) (lf 3244351)) (node (node (lf 99516339658901) (lf 6272559594774731063308) (lf 99516339658901) (lf 99516339658901)) (lf 3557187605) (lf 122609909481630) (lf 3473789)) (node (node (lf 50031738740763) (lf 7969849206241004863510) (lf 50031738740763) (lf 50031738740763)) (lf 13356277955) (lf 109412288167125515646877738) (lf 8634112140179386712092)) (node (node (lf 2617548835) (lf 8191327237512327004198) (lf 2617548835) (lf 2617548835)) (lf 42336231399437) (lf 16510681304) (lf 8486529193584326639668))) (node (node (node (lf 1216014783430770704) (lf 936825697433911304) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 11812577450) (lf 9076798002144061571270) (lf 3342667)) (node (node (lf 30238650343447) (lf 6125012663782550487052) (lf 30238650343447) (lf 30238650343447)) (lf 105015642742935) (lf 15772475619) (lf 7896017195049270280216)) (node (node (lf 18143888236565) (lf 1044926383350136858) (lf 18143888236565) (lf 18143888236565)) (lf 125908377182403) (lf 892973) (lf 117659019165736)) (node (node (lf 56628540153895) (lf 8191327243009885143088) (lf 56628540153895) (lf 56628540153895)) (lf 6375989319) (lf 3211529) (lf 125356808634426)))) (node (node (node (node (lf 1597587) (lf 128656551526476) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 999917878491463768) (lf 22542605918217) (lf 22542605918217)) (lf 5839167571) (lf 3293467)) (node (node (lf 14026940553) (lf 972852292208590856) (lf 14026940553) (lf 14026940553)) (lf 12819226795) (lf 1794139) (lf 3506533)) (node (node (lf 1253401) (lf 972891878117277708) (lf 1253401) (lf 1253401)) (lf 104466155454634) (lf 131407277777123) (lf 8634103130781108699160)) (node (node (lf 4228112407) (lf 999913477223727136) (lf 4228112407) (lf 4228112407)) (lf 126458200121538) (lf 1007715) (lf 128654404042796))) (node (node (node (lf 2751668233) (lf 126459138850916) (lf 2751668233) (lf 2751668233)) (lf 127554691580040) (lf 102762974726248130400632852) (lf 3260715)) (node (node (lf 7748434236364146507923) (lf 936857583271591944) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691421747) (lf 761933) (lf 3482023)) (node (node (lf 119307817394327) (lf 936856484565254164) (lf 119307817394327) (lf 119307817394327)) (lf 105015911309487) (lf 9076843046387410583718) (lf 125354795368476)) (node (node (lf 18143888220177) (lf 118761215164452) (lf 18143888220177) (lf 18143888220177)) (lf 120410282221763) (lf 7986798647) (lf 119858847760436))) (node (node (node (lf 112710479093893) (lf 118761215402072) (lf 112710479093893) (lf 112710479093893)) (lf 1053944579064422562) (lf 119311441748167) (lf 3547567)) (node (node (lf 117110136316053) (lf 7305577262904345001996) (lf 117110136316053) (lf 117110136316053)) (lf 93091568025196665124454420) (lf 193520355475544) (lf 6346382606463792283672)) (node (node (lf 87421711769747) (lf 936857584211116054) (lf 87421711769747) (lf 87421711769747)) (lf 13624729795) (lf 129207851638955) (lf 7822194198753371848744)) (node (node (lf 12013854883) (lf 8191210146121038413866) (lf 12013854883) (lf 12013854883)) (lf 114912724082885) (lf 1007725) (lf 1490998))) (node (node (node (lf 1433759) (lf 5903633718300100444168) (lf 1433759) (lf 1433759)) (lf 1433647) (lf 9076798002144061472918) (lf 3391829)) (node (node (lf 10256777031044749778962) (lf 6125039685380314759180) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 855784546461073558) (lf 15772442787) (lf 100065759117336)) (node (node (lf 85837127663781805736280084) (lf 936857584479551514) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 125908377182341) (lf 1957999) (lf 128654135607336)) (node (node (lf 10847144912193109418018) (lf 1044946176975650878) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 14027448519) (lf 3244301) (lf 1671244)))) (node (node (node (node (lf 872488965) (lf 119860995244116) (lf 872488965) (lf 872488965)) (node (lf 3288670245) (lf 1071978771064406110) (lf 3288670245) (lf 3288670245)) (lf 14698586323) (lf 3178789)) (node (node (lf 7674638256168252833928) (lf 7010510420318724866056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040583343) (lf 104576584816600607743361050) (lf 3359083)) (node (node (lf 1677910025) (lf 6125012668180596998164) (lf 1677910025) (lf 1677910025)) (lf 855786745484361882) (lf 131407277777063) (lf 6641602571436743295004)) (node (node (lf 10805829783) (lf 127554489204772) (lf 10805829783) (lf 10805829783)) (lf 4765294601) (lf 111830139851395718072385586) (lf 112161729380396))) (node (node (node (lf 756688309946753156) (lf 891800695001890848) (lf 756688309946753156) (lf 756688309946753156)) (lf 10994736874783114616866) (lf 119311307530437) (lf 3211569)) (node (node (lf 46732801155093) (lf 999913475613114376) (lf 46732801155093) (lf 46732801155093)) (lf 12148170899) (lf 6376087639) (lf 3252619)) (node (node (lf 119307817394313) (lf 765694402843934742) (lf 119307817394313) (lf 119307817394313)) (lf 105015844192414) (lf 128108608659625) (lf 8043699236229295472668)) (node (node (lf 88521223381137) (lf 1044931881713664038) (lf 88521223381137) (lf 88521223381137)) (lf 129206509461699) (lf 2023607) (lf 8043699249423435006004))) (node (node (node (lf 918820095555379332) (lf 999917872384557144) (lf 918820095555379332) (lf 918820095555379332)) (lf 26941055131661) (lf 122610110881943) (lf 3293511)) (node (node (lf 117110136283269) (lf 8191020978444014092300) (lf 117110136283269) (lf 117110136283269)) (lf 1482900) (lf 1859683) (lf 8412417942723020161048)) (node (node (lf 120407060603027) (lf 999913476552638486) (lf 120407060603027) (lf 120407060603027)) (lf 15235375299) (lf 129207784521898) (lf 98967321215016)) (node (node (lf 1017911383730471075) (lf 936859784576581674) (lf 1017911383730471075) (lf 1017911383730471075)) (lf 936861435992506508) (lf 892989) (lf 116560447045686))) (node (node (node (lf 1187857) (lf 7969669054559328321544) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 729175) (lf 3359067)) (node (node (lf 87421443301523) (lf 114358604824588) (lf 87421443301523) (lf 87421443301523)) (lf 1107989974220062870) (lf 107598678076771388835266596) (lf 126454038577176)) (node (node (lf 720662262378037388) (lf 747685501624156192) (lf 720662262378037388) (lf 720662262378037388)) (lf 1026937276495052932) (lf 13503516619794991923246) (lf 112161460944936)) (node (node (lf 127005338443943) (lf 1071984267414585406) (lf 127005338443943) (lf 127005338443943)) (lf 14966972619) (lf 3260687) (lf 1753174))))) (node (node (node (node (node (lf 286739) (lf 1917034) (lf 286739) (lf 286739)) (node (lf 1035923583082487970) (lf 972891882009591878) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 8781650092566125297862) (lf 3211543)) (node (node (lf 3288604689) (lf 936836692550352904) (lf 3288604689) (lf 3288604689)) (lf 7449468967) (lf 5973385241) (lf 3408225)) (node (node (lf 118209782145171) (lf 7010555458514021908492) (lf 118209782145171) (lf 118209782145171)) (lf 1405152774043533336) (lf 127558718603460) (lf 7896161310237346398232)) (node (node (lf 2214846491) (lf 936845490254118944) (lf 2214846491) (lf 2214846491)) (lf 12027736550504854511682) (lf 1076488969238724782) (lf 98967589650476))) (node (node (node (lf 10000343173) (lf 119861129461846) (lf 10000343173) (lf 10000343173)) (lf 97318121824393) (lf 14430134419) (lf 3227943)) (node (node (lf 10403094675) (lf 936842190108573704) (lf 10403094675) (lf 10403094675)) (lf 97318390276241) (lf 120410617757850) (lf 3260783)) (node (node (lf 2214797321) (lf 7010483405318030360596) (lf 2214797321) (lf 2214797321)) (lf 4094074909) (lf 135805726941383) (lf 8412526031313100505116)) (node (node (lf 14966579355) (lf 114361020842020) (lf 14966579355) (lf 14966579355)) (lf 1663051) (lf 1859763) (lf 8634103141776224976940))) (node (node (node (lf 1155085) (lf 1071944680097038368) (lf 1155085) (lf 1155085)) (lf 129204227498147) (lf 972894631594852500) (lf 3211577)) (node (node (lf 117108525670547) (lf 5903624713299868942348) (lf 117108525670547) (lf 117108525670547)) (lf 12550824083) (lf 1004422578034032798) (lf 3391869)) (node (node (lf 972865490711117960) (lf 1044926383081701398) (lf 972865490711117960) (lf 972865490711117960)) (lf 4765294659) (lf 61030076604459) (lf 116558702215196)) (node (node (lf 88521290481808) (lf 936857585284857894) (lf 88521290481808) (lf 88521290481808)) (lf 1053962173263995074) (lf 2023641) (lf 8412679166894570913844))) (node (node (node (lf 647185) (lf 630578717038575624) (lf 647185) (lf 647185)) (lf 90673421238057828838834188) (lf 135804653068487) (lf 3195211)) (node (node (lf 7822230220957683957892) (lf 6493929530858903093260) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 34638307581975) (lf 15772459235) (lf 7822194189957278826520)) (node (node (lf 981886983818403986) (lf 936836693758312474) (lf 981886983818403986) (lf 981886983818403986)) (lf 55531042086981) (lf 7315742765) (lf 8633913988392851816488)) (node (node (lf 88255274378863047984037892) (lf 936856486444302384) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5302214727) (lf 3318163) (lf 128655343566906)))) (node (node (node (node (lf 1335429) (lf 117661435084876) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 1044953874094030918) (lf 1384489) (lf 1384489)) (lf 14027440272) (lf 3195163)) (node (node (lf 14026940557) (lf 765686706262540296) (lf 14026940557) (lf 14026940557)) (lf 12819243183) (lf 14564384921) (lf 3391845)) (node (node (lf 963870386017198226) (lf 936853185493450764) (lf 963870386017198226) (lf 963870386017198226)) (lf 105015911276715) (lf 61029808136231) (lf 117657945423896)) (node (node (lf 2080595991) (lf 936857584882204704) (lf 2080595991) (lf 2080595991)) (lf 127008023109831) (lf 24696963180) (lf 102266124582956))) (node (node (node (lf 13221666949) (lf 125358956118106) (lf 13221666949) (lf 13221666949)) (lf 96768366002312) (lf 1744981) (lf 3424553)) (node (node (lf 14161207443) (lf 936853185225015304) (lf 14161207443) (lf 14161207443)) (lf 97318457376912) (lf 6241869901) (lf 3408241)) (node (node (lf 84122774184073) (lf 1044926382947483668) (lf 84122774184073) (lf 84122774184073)) (lf 1432179320012849198) (lf 9076870068535266394310) (lf 112160655638556)) (node (node (lf 8191210140627843104918) (lf 114361960480804) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12175328519692063694914) (lf 958549) (lf 102266661453876))) (node (node (node (lf 112710479126669) (lf 891809491497566256) (lf 112710479126669) (lf 112710479126669)) (lf 837765199746654370) (lf 52232775721031) (lf 3277119)) (node (node (lf 117108525703317) (lf 6493920523659648335884) (lf 117108525703317) (lf 117108525703317)) (lf 4094074917) (lf 1004422578034032798) (lf 3506557)) (node (node (lf 10404224882845128286226) (lf 8191210135125922136086) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 13624713411) (lf 131407411962059) (lf 126454307012636)) (node (node (lf 2885984291) (lf 7969786166841337839658) (lf 2885984291) (lf 2885984291)) (lf 12249124504285601153092) (lf 1007723) (lf 125356405981236))) (node (node (node (lf 1302673) (lf 5534689829625983565832) (lf 1302673) (lf 1302673)) (lf 96768634470540) (lf 8191327264458147414166) (lf 3457357)) (node (node (lf 47830836387863) (lf 7010456379322219577356) (lf 47830836387863) (lf 47830836387863)) (lf 135802505322663) (lf 15504007363) (lf 8043591147639215128600)) (node (node (lf 18143888236557) (lf 936842191316533274) (lf 18143888236557) (lf 18143888236557)) (lf 125908377247941) (lf 7315693645) (lf 119858042454056)) (node (node (lf 10846928735012546469922) (lf 936856487383826494) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 7449731143) (lf 3227913) (lf 128655343566906)))) (node (node (node (node (lf 1597603) (lf 8634040113371674230868) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 127557846040664) (lf 3288670247) (lf 3288670247)) (lf 6107603027) (lf 3391773)) (node (node (lf 11879587985) (lf 999873890375467016) (lf 11879587985) (lf 11879587985)) (lf 16040452267) (lf 52232909840411) (lf 3539301)) (node (node (lf 1677910037) (lf 8191327223218675843084) (lf 1677910037) (lf 1677910037)) (lf 104466155454618) (lf 128108608643239) (lf 125354526933016)) (node (node (lf 6375596055) (lf 8191327234213792120864) (lf 6375596055) (lf 6375596055)) (lf 126458200178887) (lf 1007699) (lf 1409068))) (node (node (node (lf 9740061028098951421956) (lf 128658162139236) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 127555161366664) (lf 102762974708232082422267924) (lf 3309867)) (node (node (lf 1220629) (lf 936859782294880264) (lf 1220629) (lf 1220629)) (lf 12282405043) (lf 761885) (lf 3359091)) (node (node (lf 119307280507017) (lf 999913476418420756) (lf 119307280507017) (lf 119307280507017)) (lf 105015911309471) (lf 9076870068535266164902) (lf 128653330300956)) (node (node (lf 2214830105) (lf 122059750096932) (lf 2214830105) (lf 2214830105)) (lf 129206375243971) (lf 7986667575) (lf 125356405981236))) (node (node (node (lf 112711552835717) (lf 118761215451224) (lf 112711552835717) (lf 112711552835717)) (lf 1417261) (lf 119311441748119) (lf 3211591)) (node (node (lf 99516339626117) (lf 7453151215494289850380) (lf 99516339626117) (lf 99516339626117)) (lf 1482930) (lf 1585318752055656480) (lf 6641530511643681980440)) (node (node (lf 102815008792731) (lf 7969885235038023893014) (lf 102815008792731) (lf 102815008792731)) (lf 14161600707) (lf 130857656139978) (lf 7895981175048344272936)) (node (node (lf 15235080355) (lf 1044939578563608618) (lf 15235080355) (lf 15235080355)) (lf 112713566560397) (lf 1007709) (lf 7822338321638029361206))) (node (node (node (lf 1695903) (lf 6124994647185017716744) (lf 1695903) (lf 1695903)) (lf 3288719403) (lf 9076798001593970114710) (lf 3424597)) (node (node (lf 10256777044238889312274) (lf 7010483400919983849484) (lf 10256777044238889312274) (lf 10256777044238889312274)) (lf 1107989974220161190) (lf 1876069) (lf 116558433779736)) (node (node (lf 88521223397517) (lf 936859783502839834) (lf 88521223397517) (lf 88521223397517)) (lf 1026937276964839618) (lf 7449960551) (lf 1376296)) (node (node (lf 100616656707747) (lf 999913479236993086) (lf 100616656707747) (lf 100616656707747)) (lf 14966989007) (lf 3162383) (lf 117661971955796)))) (node (node (node (node (lf 2483101701) (lf 125358553464916) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 1044957173836922968) (lf 26940786647049) (lf 26940786647049)) (lf 14295916739) (lf 3195173)) (node (node (lf 1204243) (lf 936839991085285384) (lf 1204243) (lf 1204243)) (lf 1450033) (lf 122610245001371) (lf 3391851)) (node (node (lf 48929945346057) (lf 7010456383720266088468) (lf 48929945346057) (lf 48929945346057)) (lf 4094124085) (lf 128108608413863) (lf 94568469331996)) (node (node (lf 12819112095) (lf 114360618139684) (lf 12819112095) (lf 12819112095)) (lf 5973270537) (lf 2023651) (lf 116559775957036))) (node (node (node (lf 83572548509828) (lf 891800695404544032) (lf 83572548509828) (lf 83572548509828)) (lf 10994736881380318601250) (lf 117112149942421) (lf 3244337)) (node (node (lf 46732801187861) (lf 127557308579848) (lf 46732801187861) (lf 46732801187861)) (lf 12550856883) (lf 12913148743045081579550) (lf 3449251)) (node (node (lf 720660063086346376) (lf 792716001010810902) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015844126878) (lf 15638257833) (lf 8633995046589074866204)) (node (node (lf 725166411895472272) (lf 7969849215037097885734) (lf 725166411895472272) (lf 725166411895472272)) (lf 129207314768067) (lf 16577781975) (lf 112162266251316))) (node (node (node (lf 918828891648401540) (lf 127558247948382) (lf 918828891648401540) (lf 918828891648401540)) (lf 33538124898341) (lf 135804250415303) (lf 3342663)) (node (node (lf 6641530511650192507012) (lf 1044916486805815308) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1499191) (lf 6913040483) (lf 85772107743256)) (node (node (lf 120409073885339) (lf 127557308694550) (lf 120409073885339) (lf 120409073885339)) (lf 8338874188302428700867) (lf 1071985919098699946) (lf 7822230227550390878248)) (node (node (lf 55528357437477) (lf 7969903260431649685546) (lf 55528357437477) (lf 55528357437477)) (lf 114362968260748) (lf 761917) (lf 119858981978166))) (node (node (node (lf 1140957193) (lf 1044917586049024008) (lf 1140957193) (lf 1140957193)) (lf 3154468903) (lf 5973401625) (lf 3391835)) (node (node (lf 100615582834835) (lf 972854491231846412) (lf 100615582834835) (lf 100615582834835)) (lf 3691421737) (lf 13134604257418382180388) (lf 128653061865496)) (node (node (lf 87971467575444) (lf 1071944679626670112) (lf 87971467575444) (lf 87971467575444)) (lf 1026937276964839556) (lf 131407411994831) (lf 116559507521576)) (node (node (lf 127005875314855) (lf 936857587298123844) (lf 127005875314855) (lf 127005875314855)) (lf 16040714443) (lf 3293455) (lf 1785946))))) (node (node (node (node (node (lf 548883) (lf 8043735291414593568844) (lf 548883) (lf 548883)) (node (lf 1035927981128999074) (lf 127557309087814) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 14027440332) (lf 3227927)) (node (node (lf 9731940489) (lf 7969714090555602108424) (lf 9731940489) (lf 9731940489)) (lf 7449600047) (lf 729113) (lf 3490145)) (node (node (lf 118209782210711) (lf 7969786150348663422988) (lf 118209782210711) (lf 118209782210711)) (lf 171527438139416) (lf 15369781444) (lf 8043735262827291246616)) (node (node (lf 2214846487) (lf 8781442900588476366880) (lf 2214846487) (lf 2214846487)) (lf 118211393151171) (lf 131407344681134) (lf 7822230229749414133804))) (node (node (node (lf 13221568645) (lf 125358687682646) (lf 13221568645) (lf 13221568645)) (lf 128104984289447) (lf 14698569923) (lf 3260711)) (node (node (lf 12013707411) (lf 8191120055436793167880) (lf 12013707411) (lf 12013707411)) (lf 797232803100295312) (lf 999919527894007962) (lf 3285391)) (node (node (lf 5972959257) (lf 936836693355659284) (lf 5972959257) (lf 5972959257)) (lf 4094009373) (lf 135805726941351) (lf 98966515908636)) (node (node (lf 12819095703) (lf 972874282441244708) (lf 12819095703) (lf 12819095703)) (lf 58829979623499) (lf 1728691) (lf 8634112148975479734316))) (node (node (node (lf 9887652997286160605188) (lf 96765278027812) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 129205167038635) (lf 117112082825364) (lf 3309881)) (node (node (lf 117110136283283) (lf 666609713080860684) (lf 117110136283283) (lf 117110136283283)) (lf 6863008549520194945170) (lf 122610177982622) (lf 3416479)) (node (node (lf 1269787) (lf 6494019608349008805910) (lf 1269787) (lf 1269787)) (lf 5033730115) (lf 109412288176133265261609034) (lf 8486484144393913319452)) (node (node (lf 88521156264080) (lf 7969885243834116915238) (lf 88521156264080) (lf 88521156264080)) (lf 1053962173398212802) (lf 16577798361) (lf 117659824472116))) (node (node (node (lf 647199) (lf 6272523563778688778248) (lf 647199) (lf 647199)) (lf 97318390292621) (lf 122609976533143) (lf 3244363)) (node (node (lf 7822230220957885309060) (lf 936831195260567564) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 105015642841239) (lf 15369789635) (lf 94568200896536)) (node (node (lf 981886983952621714) (lf 1044923084815204378) (lf 981886983952621714) (lf 981886983952621714)) (lf 117111747289283) (lf 893029) (lf 112161460944936)) (node (node (lf 88255274414894044227608580) (lf 936857585955946544) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 6375989323) (lf 3482023) (lf 1523770)))) (node (node (node (node (lf 1597573) (lf 119860458373196) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 972891882278027338) (lf 26940786663461) (lf 26940786663461)) (lf 14027423888) (lf 3244315)) (node (node (lf 10805715081) (lf 792708304429416456) (lf 10805715081) (lf 10805715081)) (lf 16040468655) (lf 14564368537) (lf 3424613)) (node (node (lf 963870386419859607) (lf 936856484028383244) (lf 963870386419859607) (lf 963870386419859607)) (lf 105015911211163) (lf 13208400242012121219142) (lf 8486484142194890063896)) (node (node (lf 4228112411) (lf 936859783905493024) (lf 4228112411) (lf 4228112411)) (lf 117661570228418) (lf 202317522370608) (lf 116559775957036))) (node (node (node (lf 882786900221427845) (lf 126458467762266) (lf 882786900221427845) (lf 882786900221427845)) (lf 127555161366694) (lf 46734814781461) (lf 3162411)) (node (node (lf 12013756563) (lf 8191210127429340741640) (lf 12013756563) (lf 12013756563)) (lf 97318323159184) (lf 6241869853) (lf 3441009)) (node (node (lf 119307280507029) (lf 8781397857995132813332) (lf 119307280507029) (lf 119307280507029)) (lf 1432179319744348190) (lf 9076870068535266394278) (lf 116558702215196)) (node (node (lf 1318945) (lf 127556100014116) (lf 1318945) (lf 1318945)) (lf 113813212455107) (lf 958517) (lf 112162266251316))) (node (node (node (lf 112711552868493) (lf 114362497802310) (lf 112711552868493) (lf 112711552868493)) (lf 1053937981860438178) (lf 48934106488855) (lf 3309887)) (node (node (lf 99516071190661) (lf 7010429357724455305228) (lf 99516071190661) (lf 99516071190661)) (lf 4094074901) (lf 6376104025) (lf 3539325)) (node (node (lf 10404368998033204142098) (lf 1044939577221431318) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 14161584323) (lf 131407411962027) (lf 128653330300956)) (node (node (lf 2886000675) (lf 1044931881982099498) (lf 2886000675) (lf 2886000675)) (lf 100344827939107644646129676) (lf 1007707) (lf 126455917625396))) (node (node (node (lf 1433745) (lf 5682263782215928414216) (lf 1433745) (lf 1433745)) (lf 11611226252) (lf 9076798002144061571222) (lf 3490125)) (node (node (lf 47832447000599) (lf 1044919785340747788) (lf 47832447000599) (lf 47832447000599)) (lf 135802505322647) (lf 15504007331) (lf 8412526029114077249560)) (node (node (lf 15944730714125) (lf 8781442897289941483546) (lf 15944730714125) (lf 15944730714125)) (lf 117111747289221) (lf 7315693613) (lf 125355600674856)) (node (node (lf 10847144907794660253730) (lf 936857586895470654) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 7449862223) (lf 3260681) (lf 119860458373196)))) (node (node (node (node (lf 106663500726404) (lf 117661971955796) (lf 106663500726404) (lf 106663500726404)) (node (lf 26940786663433) (lf 1071975472529522776) (lf 26940786663433) (lf 26940786663433)) (lf 6107619411) (lf 3178785)) (node (node (lf 14027071633) (lf 127552475922440) (lf 14027071633) (lf 14027071633)) (lf 12819226791) (lf 104576584825608357357961290) (lf 3359079)) (node (node (lf 18143619768329) (lf 5903633724897170210836) (lf 18143619768329) (lf 18143619768329)) (lf 104466155389082) (lf 135805726957799) (lf 8634112137980363456536)) (node (node (lf 6375858207) (lf 792724797103849508) (lf 6375858207) (lf 6375858207)) (lf 1035945575865442498) (lf 811091) (lf 8412634126500250615852))) (node (node (node (lf 92919001325701) (lf 114358337052680) (lf 92919001325701) (lf 92919001325701)) (lf 1400875) (lf 102762974726246480931749908) (lf 3522861)) (node (node (lf 29139004497941) (lf 7969903241739952013320) (lf 29139004497941) (lf 29139004497941)) (lf 12550840499) (lf 6241820749) (lf 3391859)) (node (node (lf 119307817394325) (lf 7969714098252183502870) (lf 119307817394325) (lf 119307817394325)) (lf 860289795624386718) (lf 9076870067985174806694) (lf 1277980)) (node (node (lf 2214830097) (lf 999917870841004068) (lf 2214830097) (lf 2214830097)) (lf 129207314784459) (lf 2023655) (lf 128654940913716))) (node (node (node (lf 112711552966797) (lf 15570960507) (lf 112711552966797) (lf 112711552966797)) (lf 26941055131685) (lf 122610110881991) (lf 3227975)) (node (node (lf 117108525670533) (lf 936830095748923404) (lf 117108525670533) (lf 117108525670533)) (lf 12148162708) (lf 193520355475488) (lf 85772107743256)) (node (node (lf 120407194837147) (lf 936859783234404374) (lf 120407194837147) (lf 120407194837147)) (lf 15235342531) (lf 130857656139946) (lf 8043555127638289121320)) (node (node (lf 12013887651) (lf 936856486041649194) (lf 12013887651) (lf 12013887651)) (lf 114912724033677) (lf 1007677) (lf 8412634131997808754742))) (node (node (node (lf 1695919) (lf 6493929528659879837704) (lf 1695919) (lf 1695919)) (lf 3288719399) (lf 1777753) (lf 3473749)) (node (node (lf 10256777044239291973655) (lf 1044923083875680268) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 1107989974220161174) (lf 13134604257418382426180) (lf 117657945423896)) (node (node (lf 86322065875085) (lf 972891879056801818) (lf 86322065875085) (lf 86322065875085)) (lf 954875284410613892) (lf 7449927759) (lf 8412634124301227360296)) (node (node (lf 127004935774371) (lf 8191327250706466537534) (lf 127004935774371) (lf 127004935774371)) (lf 16040730831) (lf 3211535) (lf 119860995244116)))) (node (node (node (node (lf 4630585349) (lf 126458065109076) (lf 4630585349) (lf 4630585349)) (node (lf 2751766537) (lf 8781650096957661364312) (lf 2751766537) (lf 2751766537)) (lf 14295916691) (lf 3309861)) (node (node (lf 1543675923) (lf 8191102041038283653128) (lf 1543675923) (lf 1543675923)) (lf 3288703017) (lf 122060489244874) (lf 3441003)) (node (node (lf 5972893719) (lf 1044919785877618708) (lf 5972893719) (lf 5972893719)) (lf 4094124077) (lf 131407143526599) (lf 7822194192156302082076)) (node (node (lf 14966595743) (lf 972870983906312228) (lf 14966595743) (lf 14966595743)) (lf 5973254153) (lf 2023635) (lf 8634040091381441675308))) (node (node (node (lf 92368641532036) (lf 114359947714592) (lf 92368641532036) (lf 92368641532036)) (lf 96218878664867) (lf 119311307415701) (lf 3309873)) (node (node (lf 83418980840616371656237060) (lf 1071971069651173384) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 12282388643) (lf 122610245099727) (lf 3187075)) (node (node (lf 972865490711134356) (lf 6494001593950499291158) (lf 972865490711134356) (lf 972865490711134356)) (lf 105015575691422) (lf 15638241449) (lf 112160655638556)) (node (node (lf 725166411895472272) (lf 8191210143922015158310) (lf 725166411895472272) (lf 725166411895472272)) (lf 981897982156300482) (lf 16577781943) (lf 8043735278220454035508))) (node (node (node (lf 918828892453707908) (lf 5460866824533992112136) (lf 918828892453707908) (lf 918828892453707908)) (lf 24741897609229) (lf 119311441649815) (lf 3408201)) (node (node (lf 7822122132367603810436) (lf 8781316788803793485836) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228309031) (lf 7181475939) (lf 92369177608216)) (node (node (lf 120409073868947) (lf 720660605190799386) (lf 120409073868947) (lf 120409073868947)) (lf 1613893) (lf 893035) (lf 98967321215016)) (node (node (lf 55528894308389) (lf 999913477894815786) (lf 55528894308389) (lf 55528894308389)) (lf 112713499443340) (lf 14020074998952721350716) (lf 126456051843126))) (node (node (node (lf 2214731789) (lf 5903651732698609958920) (lf 2214731789) (lf 2214731789)) (lf 4228243499) (lf 5973401625) (lf 3490139)) (node (node (lf 100615985504407) (lf 127552744357900) (lf 100615985504407) (lf 100615985504407)) (lf 3691421721) (lf 128108474425541) (lf 1245208)) (node (node (lf 87971467575436) (lf 6272640670563140157472) (lf 87971467575436) (lf 87971467575436)) (lf 1630279) (lf 131407411994799) (lf 8043744278822639026216)) (node (node (lf 100617059360931) (lf 1044943978355015748) (lf 100617059360931) (lf 100617059360931)) (lf 14966972615) (lf 3326223) (lf 1867876))))))
set_option maxRecDepth 524288 in
private def p19633 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cae0d48108965313942804b2789260542592c30b031e0532591c33d16430cfc15e8318963f0a340d58af094a706ac5294b1d81be039c05382d49637024401e4b198146044257ec1a715f92c5e2858390962b1b3c1bd4b13801600f2588c40315b92c3e17782e70b51294e14d8a5296130ffc5844b0d8c1207c2585c3f509952c26233839488130fcc2044b07802a0de2570c45101f12b7614d85889557100403c4a9185360cf2524c087007d1b4618483368c5f095c0e6862e8d9f0d441a785a88d9b00d45488a9c8d8f0a6c19f46c58d961a1c26942fb8cde1b2a179c2f30b420bea360c64d1609185e04286168c5f09d431746bf804a00f235ec3ef0979178e1f385e28d67025452446a9830e2b82353c1871555152e2e6854a8a9317342a445478b9a151a24bc5cf092d13ee2d584fa85a716bc16944358b5a10d221cc5ad087110de2d68436886716b4219449b8b9e126a218c5ad086113f62d584fc89ef16ac27b44f98b5613e2316c6bd0c591a3e35e868e8d131b1c36246158d8e1852329c6bf15b9190e32986428c6f194c31b46878d121a1a33fc6890cfd19e634486788cdf1a2433746638d12198a350c6b30d4119b6359866c8cc31acc33046918d661a4234dc6d10d351a5e36886968d071a0c35446478d06191a30fc6830c3d1a0635386808c3b1b0430e45df8d9e177a365c6cd0bbd1b1636285de8d871b0c2ef46c98d96177a35cc6c90bbd166e35c859a960b0c2c0c7827f06552a760508a9c958b0fcc56244998b9e1262581c09314812c0604b8a4a94af0d4c52b4aff804e071a57ec29b157d2bee0118087007918be317823a95b3066c0958a94959f13c400b4a87833604c408446bb84f219ae04282a08c330b7c31241b98c3206e2198cacf0661192e10b864a8c9f1a0c327464b81062b62312c2830c4918a617186288c4b063c1858a870662189435d864a8ca319443354af9834a2bc257bc19b00f118c6318823c8bf7009c51d406b8bf601aa57ac09915e70fcc03c4af18132181e1fa80788bf308ac01f45f580d617d42fc86bf0d7617a4303803501e2083416e820295bf0d2456f4a8f951e01aa577c27d150d2bb604c8a9e95d70e0c41746558caa19963608664953f0a2403c40f380d62a7c0794ae981162b9e145807895cb0b9455a4ae380e20ab22ffc5ff00d52b8608b80f295bf15141d64add8bea01aa56dca8903dd2b6608d8628959f2b3c03546b78d8e1adc2cd4ad78426007401a4ad58bda18f2569c34b071d2aae08b8081042e09dc3144a9380da01cc156462995561a0c31481ed000a000c5494aab8be2182c5554a8f951e07c2568c06b065e2b3e2fd864d8d4e193231ac6830c692b3603b840c959706a422d810a8cbb194432e45f78bee01aa2f9c5ed0be52b261858238893312a420b84bb09312b1e146833c8c332a8c30c4ac58a3a0e52561c28b04052aa60368aa894cb15cc29b467d8d8e19f22fec5fd00d519ce36386728c5f18bc53282a0958304c40204abf87ee01e255ec40309912a060368a80953308ec318c06b153218c255dc6bf0c5d2ae60e7850d03e52ade35d86248bdb1aec2f64ab580d62a7c07c4a33812e071235ac59b0bbe28cc35a4ab38d8218c2547ca8f0c492ac62fc806a8caf1aec32b4aaf8c521a0c32d4aad839e07ba2f1c34908a20e122f0c0830442046c03585f50bf217842f185e90c0e2aae01a800101e12aa6012803a954f0fc403c4aa5953e01aa31fc63f00d52a8e35d8606954302145424a9f8c0e2a3e35d85f88c7f17ec52f80f08bcb179431f46038d7e180a541c03500d62a0c2f446118d4e1842310ca8f0c412a760c680f095371afc310460d8d82183254cc6c10bed185e10a81ed0372188435f8616952f06e40358a830c2d2a5605181088c1318243538626952703c401a8a918c062a3e35f85e88c031b043004a8d8bca18a2545c29705f11a76363869c951318a403585e50bf92a1e0e781ec950b0a84035863915071afc2fa4a8180520162358c58f0bcf179c3584a3f804e28fa19dc3ff09990ce619d8073067107560e981d50b5105ce08182f8829305240b94a7f856a0b5a53ec1ab067a01dc2654a7b8832122453d4a79819629e253dc0d9088529e615b82d694ef06ec066817c94eb10642458a73819a110a33ac6bd0ce919c6338867b8da219ea538c315062e0b0c12746418d7a1902537c291049d103e1db83d8880f101c038840e94db16b423c8413086129ae005801306ed29a623384610165299e1fc8353078d299635f86388c931afc32441bf80e201d40df4a63872216f41c74a618cb2297e353860894bb0adc16a4a5b8b5613f452cc5df0d1e1af43644a5787f20e3a52ac5b90985294e201807894a316742d1846e949f067c2624a4d8b6e172a0e3c08f027600f20e0c1c700da0702525c3f5081929261568a4780e6070a522c095055511ce147858888db11cc2cf846c94730d3451c4a4387e6131e1a583908987131c03a84c294830fcc2064a3f812600fa51ec3f3072128ee049803c94730f4c1f883be946f0fcc1c744ad895a173c1d38563092e28d62ef867b14671b443614a3183a20932346c6c70d1928be2e784ad074e126a516c529145128ae20e841f002d28a60e882910415289e25485cf0976105c24b4a2588f62882511c56909660f32510c3830741) (ReplayFast.packedGroup 6 0x2f02634c19f09952b2613f8ac895bf0f9456f46bd832e1af255cc281157130fe09d8c3e987b069461e4c2f834a30ba133c08b04cd30060cd8c0097cb157c5f24bb785322eda61cc515187129260118a4894630a4451849d793b2275c1cd88a498bb3174632805c98cf0f0c1e0801506b22dbc12841bf826606fa632c00d001e318e1278077078131860ae8c5f8942169c18c4c5d80de01c412780150781316e201829500f131660f0826498af05746234c55857a0bd2629c0a30016004c5c0837a98a30b8c6124c4f8ace13da310c1f10c4200d2626c5a705f1312e12b86ba984b072c10881ec97ff073c5ff4bbb86ca2eea230c55f0ad2159c408433b81220ab2023c8bd184a281a00dc01b008d03c6230833a81430464050816d00fe03c2624c1cb050607b25a6c0871699311e20d84a0895f06940734149895e0522622c4ef002d310e1a58a3698830c641a04a6f8a322cca03ec1d114dd011e03e8047006930fe047804283730494040803481e3061c0dc80f0987b0fec24e84c8981f13c41da85549807003c1a68c03056a303a2c1c1a7067d16062c080770b0530ee123826a987316742d1822703aa0a2c102426784ce30de0158058986b009c01e4c1b8122306a608c50d182130ce25584150861305e0e58c16976b2ed426c4c3189261312617c49d02c530b60c3808501e529865308384985710ac2d44c298a02168c2234c2785ca1a9a612c39d14292b5e0e78ada955b09f4556421384262b5a5e8c5c117a118ee30e863a800f001c1c24c17841e305a1e5c8b5079621aa611c4e30a052f1e2d1859d08e121fe33286228a6b137427b45318a6a16742984871876e1552437c05707c1218e0c68bc690c32184438885f02da21ba430c86110c605bc43f486182e205ac4304c2183c215bc27e49bf8ade26fa439c4130861047e08f887290db0464436491790e604544384123824a048c08d8916983f2e4c16a4c1d97da2dc260dc22b008530662a885530a59305e13b8ada8c53046c3144c158b46169c0ed4c138396304614281ee981f11040714c0d80ea01c409981c498170f54604c34d077d2a5e0c48a96980f12540a84c05831a028407c4c0388460d6c2d44c018256042a5ffc27d03e52ff601683788e87064c07c472587622d2a384c3730a0d1bbe1fe854d06b60f0236dc6ef0e121b6c05d87428e1302dc05e87088ddf1bbc39280b90f812fee20c8bf98b8216a25f8c56d17e12fde1b18bf589be13da5f9c421093e2a9423a4bf186c213da5f7c19d17652fb62b384b109022fae1b18b8a885f165c21784fa97d30edc1ef466d89ca09042ab43d18d9219b41e84be78b8211aa511c2bb018e0b6217dc4b305f6288a5f2c57509c2151a5f1c12502521362136c05704d92f8634786ae8b6716cc27086b4937f077427e48e791ce0f2c4a8494d929a0b8c4df4bdf8a7a082a5eecbb509a9166e2cd8bdb8cf210c2069c0d305b52f662d282d4934724840b688c6920b097c12b890491f323e412d89a297af137c27c49638906105421945138a2616a2492c6c90bce1632358c6b10d9123d6364869109ed23b64768bd7124a05bc47a48ed91da258a48ecb91086123b648e817111d92f5e0b5816d119d2f5614881d104092f4e015805c97a3040c20c844108de11c41ff84c6979f075c0ec85a8979b0b0c5e5c5a903b20c6232ac3e506920e1432a83ac97930fa41a4850d07092f1e05080f2978b033c16d4bc383460c3c0b04bc1812a067403c4bbf88020e52232c42308ca0d5c2d44bbd88422dba5ddc4df09f5047646c811d11812ee604b808911ad24be13b827b125d2ede294820a8be701bc0e240478be6011a5dac6870d952ece1498078813f027c05088c2976301c40378586847709d40e6825704752ebe03b8071040a003401f4bad834202a40884b9987fe0e52552c3f917310abe0c38aa501ed0aa6157806f05512eae02b81829753100c239494185c225025d3c4dd09f12e9606582d69747108425040e7814a0582070c0e70016038230ac6150d092e862d18500973f0a4c19f4b9d883611025cdc5ab0d912e661a98390972f1a3c34f437d80ae09c21bac375001e0df25cac6c90bce16425c9c5a50a0d2e4633c86ca971f12a426a4b8d8836110a5c5c6730d1a13dc2cb84309713106c2234b878b8211d25c2c5c105ed111620c84448a971b24350854a9707168c2814b818832110a5bfc3b709492df61b6850696f7170408182f696f3091c18c4b7789ca15525bac3b7093d2dce274850096e31a142694b6f82ba12825b6c4e9002d2dae149833c96d3035c2234b6789d2139c00b4b658836127a24dc4ab09352d8e06c82d896c3091c2ab4b5f89ca140a5aec24706252d6e06c82da96b3137c2a5449b882a126a32bc65715612d5e1f4865296ab00ac02d4b53833e025c3034b5188a2178c53080f8969f13ac2aa433184f20cc25a6c02300b52d2e25f8421093d2d260d080a902c103c617080f0968f02bc15b81608bf3024401385f8968b0424088845b02892d0e0cd81c4959f10041ae452589e62b3a28fc51f0a4a16a25a0c11303892cfe1728b04967b0a341554b3b86ae0d542d4463184fe0c2c3184b398d9e0dda59bc6270c9a0cba59ac41908812b5e0e58ad70c4207b2153c26f054d2cce200839096630ad416a4b2f81320ab2596c1a700f1)) (q (ReplayFast.packedGroup 6 0x1c0e07187b28cfb167428144d787ea0ec41ec44ab87f6132a24dc4ab093511664ac831287a312a42b2411589ce141a077c7bd08b20dac1b980ef083216e41e88a2681df11641b684070e060dcc1b580ef09861f1c26b86eb142610ec21f8935144e00442748ccb021a256c08a86f089af1eec066848f1432110c0a384110cfa1a1426b81af03062f4c04381448e07106c62b815d094a0fec3814a19819a29dc5e981808acb126425d8b7088b3159420d8c5702ba1104252864107f6116426547c98a6614b40fd85868acb15943dec2b716c51bae243847b0dd515960778ce916da1f1c2b284070f7a28623e3c7c909761f1a3dec5390fa21f243de83a719452db65d080d716f91ece3ee83150f5f06740be467d8cfa1edc3d78a2f0f651eee25984a90f7529564ac8314944f256400b8159049d256616182c5002d20c627481da90570a0c109480f901e0bfc1818760901f1bcc17e86de901b299c1e18ca908e91f760be8181011207123d0ccad07bd03be077841b18ae057425283fb0c82132c381844108b311641e88b93049d1c0e1b6867b869a0f022b2c4c319d20dcc1b584c3083229542448443018a005c1e8c2c309d216a2077c0ef02ab157c67240ef8b5e15941af836d06d60dcc3f7867b10621e8c4078b6d0b9a0c8c412840707a211ec0228bb5035e060c0bf80c5019a10f421f8155002e1c4408584e912b2332c07787dc8cf716bc33d8703101a0c8c5b6847b0f4120362e7835f08f62032381cb6d08f620aa33dc36d0b5e19ec19187ab0f360e9c5b68cf88cf7173c1b6835f0d961a1c381867b101b33ec1b68b6d10191c0e5b68cfc8acb15943f787fd0b5e289c23b8441089210640668cff0e060c8c3d0847d0dcd1c0e23b84410832104438184870e191c0e25d847d095a1c0a67fc82b08fa1c62513ca2706461eac3cd8ce9074e33e667c87a0944f173c2d786cb0d0e34042d78cff0cf7173c361867b144e0e9c3f94d0199d233f641584bb09a515962b28cfd07bd33fe67487fa99fb014c5be4cfb874e0bea67cc4bb16e2289a657c3230f291e662af879896fb32bc5be4cf78a72172a657c5a309d2139c657844696db0dcc1b5841909122e040628b6d0b72005c16185a899eb16ec24785ca99e70fdc2064ba18892111c2e48ba099d31064244844096d314cc2978401071d15962b283fb187a1324320c073035629c22b2c79518ae299c40285cd0b5e0e9419185650c822da41e183fd19221fbc6794b6986da2da428085c919d21102679c6c90d861a8433d8be5105e289c4144b698b462da2678c36d19bb123c66e4cef8b9e20c2676c48d149b14f45264ceb8a7e172a662c5cf198933a62d1850699cf078452d4ce58ad61eaa671c34d07891e662b4856b0f31190620c864099c3172428047a58ad6159c3d24a8584f62a125b4c36d088e1694274835b049e0f1c052807507e22da40b14cdf821211d266ec0cd0891327e01f81428c83122464f45998c8216641694cdb8b7e13bc2d44cd9867e29c266bc029011601625b4cb69002e0d341f08177088d093e18c83150526093a3f7c4a909661fba398c4a90e61335615e8bfa99a716941894ccf8836333a668c4e90a05333e2208b8d199b0d345fe473f896612d439f4ccb857a16ec2d44c63895212d43a04bdb97ea1d665ed86928e4307843ac456398c61c82192c3250ac533262748506998f12041b18430998b105448e4cc380ae09ba2b8c1fd0ae1319e1918c66879f0c8c1e74cc181721bc2590c16316420c5a65fc45111b50f3e2e683ce997b08dc5ac4cb999721a4a3acc1df0eb112de0068ac2879f12dc1e74ca18a12140c1b88b6c99030af45ddc5bf05f124762d6891c8ac70c8c38e454b809a05fc6508180879f0d942b185ad0d961ae42a5866f0d1e0f3c12f8bba98cf07846594c658ac232f2631c3270f0931766318c6518ba01f4633815d177a05fc03b80750772005c250818114e2075c2cf8c0119012046191878e8ae316fc62a456d8ae215bc2b687988ae31e942b88810997b15942b1879698c700440098c6299770ddc283472f896a1cba39cc4b1096a12cc39c4cb98cf210e25a6c235169a09c25c8cb91087132de1a983f907812c860b18b20996b1ff451387fa9967173426f85611963296427c4caf818a005a656c3c707e20f8263acc750e6532ae03a833e96d30dbc5b44ca980ea0422653c1a306792dc633e8b7099471f3c2af857517ca328c2c64ca5863a1f9a5acc56116b1328e34d86aa994306ec0714c7386b60f1a636cc6d18e5327e2dc846a993b19e43494c9b869a141a64ccc790f71325e0d080a902c5325604b840c99270ff42c34c918a72138c6444c8f8a7e1422646c6ad0b19322e19a82f6991316dc29646dd817a02ec36e4671884a16a224dc415093619c42184c87884a04145c34c858aea207a287c3830a1d320e1b18a6c8a6f0e3c29b4c8185f20cfa63fc3710a0d31f629d82ac98f72e5c27c4c79864a1cda63bc253051209c263ac1b50df131ce3d683210e4131c641f8bb498df074414882528a9717342b084df0a9531b618e83250e552d160cc81c2920b06a45a24631831e18c2314c2190c5123e648288f897a3122c5e84b51832a2d42325c2770c952eee2b08bba82930c840a449638956258a603c191180d2fde2b08bf698d702642044bc1851a) (q (ReplayFast.packedGroup 6 0x5a51ac00d002a32ea4f3c29304a5279606c84470b4e0b5a4dfc2f905ea069c085431789ca0c5a219c06d0865258e0818173170a22a614b8204903b12ac252458b8536162a1ffc3ff0721054e0a9817d033602ca407c8a913ca0e6c4f3480d96fa12920abc4c102ae12823f3c31f0fcd202e2df87d18dd616a23e7c34b002d1ef61a587028f4b0be43bfc0ad0b511c46037806d067919c62e086708e0b2f64281470385720aec00b46eb857e1baa18bc3170aad1bae16080168d870a64102417582ea05dc0a246b594460b64351c2b9002d1a7e25884b310151a765158017018a110a321c05707b9032e06582da8c83169c17a463789021c122f9c71109761c322efc02d06ee038c15a86ce8b87041c5c345658b7615922dac07100ea07122b2c2c105e9152e0ce833c8a930c0c37f431789ca156c1fe826f0a0609ac025828f18fa11ca0aec4e5048e155c2a4815d18be0c5c14d81ab164515262a482471985152627282470aae156c1fe8c9b077d143e1918ce689bf16f429744d788e22cac23544cd83ea305225fc15d094910f621e87a0895b01bc036833e89370d2c1c9449989be151a24bc4130efd120e146833e88fb15d4287443380e2133212cc57504b1105e3de880c879f12c43e143c180ba05fa1d3c5bd0b5213b4622436586ce111a12ec0b506be11220b9c5c102e509662b785ab04b21a243618cb30d5a1a6c2c782570865096612c86ad0d1a1a745eb825d08650bee24885ca858b120460e42618066126c4df40ef89122e02029c0ef00a61ffa11bc48d0b9501f61b1880a80a703bc03e8053046e15b413085ab14ee1fcc3ca87fd100a1ee41d38caf05f60f3c1af8ce90ff109862d587f30ff61ff440287b9082e12ec65784ac846f01f40298a79056e08dc53d87f30ffa201437f87f909060d9211bca790fe61fec3fe88050dfe105c1d384bb08fa125a03ec07d046d096626f858f04b2098463d843280fb16ac02987950ffa2014254807d14f20f0203ec0530ffa12a440287950b5603bc158807d058a0f0663387b8858b1bfc15b8a7b0ff20b5c05a89630cee1a445fb42b18abe1e9203ec0ef0ffe0ac453c85ab00fa051c0298a7705890b4e65787b8856301f40a3805314ee0ac2162c7b9195e0b12158c5ab05620b163fe87fb095228d424c42b18bba1ff437f87fb08fa159203ec07d046f03bc3ff407d81de296403e8a7900a608dc3dc4265819a09262478442846f092415e85bb06322dc411b80cd19ba06041af804504ca1e52124ccaf0b5629dc3e987fd0ff6201415985b50952105c26f86b480fb03bc3ff80ef14b201f20ecc22d17be08d203ec07d056e076405a82b100a629dc12487b883b305f40ec87dc849332bc2d587fd0952177c32182d303c21e520ecc073033a29c203ec24f063207641e08ccb173e128c2db824900da0aac03e800d00a6130c25f8a5d007a0b142e18231101d12fe1e085c509450f0602983150f66093c00a80110856167c21e831900fa12fc19a83c0897f093c00a8053173e01b403a840d078e0f62162c5810dd61f1c3e882c5143d10ce26f85488783042c17c42c58aea1f3a029c15d00a610cc2dc8bbd0842130425f84a5094632dc1e082b7057a0b14007834d19b22db4674806f01c60174246817f025611c2219c15d1842167c2d38429049e0c64006807d16da317432084cb173e01c402e82f9180205fa029c15d086616e45de8421098212941d984a3057a25640298cd918ca17cc0bf44a39796093a219c15d01de308c2d3841b084e093c006837b0866190426b84ca8867057461185a7049e003420d84290e0629e42a58315063208dc20880ef09460ec45f7817d02fe02d4022880502aa10cc6468481103910ce0ae84a3016a05541d28b590d3e19d431b84b1090210ca31bcb590d4618dc3e1881118b21e72646c5cd0f9a16bc40e84b1086619e465786ca8e07057461185a7049e0034214841b14ba1c0a62ec15d18ba128a610c15d16de129432084aa94b315843d246958b9a29645fa42658646078461082650c6e1a52632c0c900a60602611c15d094a2dbc1d8864109952f965f0859097a72fb464646a18cbe0e8a24dc6930cc60e8a1b2c3a706ca30cc24d8677028e1a8465e83188adb31942b64b71849e0c64008801508562f3a517cc9d09f9289e03884ca92b702b408647d9853e1da23b6c29f0ed9125e2548b71092d1ef61fd83c28847108c2d440ef94ba03bc3dc470588f6121c38247bb96da16ce015818081df2f4c077815d0f7903be6578bd31846201453b8bd30b5e03bc4ad8799100e1b0c34d87bb193e1ff43cc8415100616bc361869b0b660acc3ec45b38d861a6c2d987d997ca1f623ddc0ef0f76051c4038a2e92b72f4c077815512b60d7c3fe84a90ff21204662495b92b6289c2804bd3995e2f4a64fc80b1036207c5f2c3a717c928be2e687990d9619fc3fc87f3145e1ff25cfc319173e0c5262bc19d193d2f4e402853901de05543fc85cd0b5e12c434486ad10061aae2ba858c8d2f1a5c35547bb8f760af41278b630a092e4e144831296fb0fec1e048078962201a5b6c17d0302022402e4a2f882a28ba5b1c00d002a0dda403c4b30952201a53bc5cd19dd289e27484e7144d28661b485068a7714ec281495b801e014c1b887a0926b0a7c5ca47bd8a061eee2d284e9049d) (ReplayFast.packedGroup 6 0x293401f4ac184422334529cc3911b928ee68a88c6927b086c463492f84e609d413b827b1196232446f81d1045234623aac8c1026a236232dc51d11b911b61f5893d11b5113e4688a3f06ff08a446e413b853a001c46f808f06fe0a6428d822917aa08141048c3f1196003415f88c704d2236401d8ac104ae230410d844f0eaa11b45298b7a800f15cc57f892f118228ec466865b0226001c46482291476233432d813b11b22abe047894307322342003c27b07da268c28682e303e2189c3158a5f0cba001c07a4a3b8bf208ac4688c3f0732236232dc08f186a234457f88c7041e23241148042841f083c28b850d0cb62a34609492f91be2bfc0478131186a234446b8a3b118e010c005822b04522a1c46688c9125e0b7428b8aaf18492bfe2258b8908a22bfc65fc8db194b0fd446b4b899182066c6524aff8896113c22888d911b604ec57f8a4f17121242652c1310216002c51d88d6833f023c57b80791182067c65f44b7844a12dc01f4b8582322a724d1c20f118d19ee1e9867a927b06ac46b466b84ae231a325c197031e236c24e88c28c73192c4604381834e0e04087810908b6002c46c839d11ae28ec42f4381834e24f442f8135026223644628399030a235c46888dd012628fc1fa85f91766231c1068229119a232c12b88c904ee02143358aad070218e249ec1a7073a236446b845b161524de10888c68a2f14341a283ed0709144e28b851291cb012c0c148e1888629cc073488794020e6c45c47ad994a1ee23c3c95f063e1eb222ec45d08a616a238fc2350411047e08f8887023624da08fc129023d1c6e38d825f04ae239238dc8e104b624f2372c6dd0e151b863758b848da71b4c370871f01761c6a370c0b701721e1a369c6e50da602f4370499b8a522efa4afc323063a1e324a6c11701ed039601680e49287009c01f49219336087c450491792862532393c31903460c4a36ec6dd19821c9a0b0c0af02c1048e3ad87210edd04860918121122d246624684c291e312cc5da48a38b421694296488d8b76172a434c9a3123105be478895f02de2482433c16f11e52196433888d10ca095c434488d84b6097c447453383fa14cc2d282f490cf219c4468263114535165528a3d07b9350e1378a9f04e13506009842710db1294436849e8e6312d43984c3b848e30ec69fc26f1a7b022c02d4689864e12d43444d3b8ace163a69cc49d149d0f5e1eb8b549a6f082c1164d3589ba23d234ac5610d2934ce04581829a630a9413841d38406074c16a4d2f88ae295a696c2f505f2069c3d28bfb021534ae20d8443095f1294257849e9a53090c18c4b07801a2c1a622c2b905a92f961b68440920f311400b463b8ace087c11084fd97ca13f210ec1a5120d078e0418275039a007412b821d054218ec0f149858102261256acd15043a2b52693c419010f170408184708047008c0434d25805a1102691c10302811ba62d685af0dd1348614a8c6492e306140c5818912e123ae0b8816b11d519062cf86409a3f0a5412949bb87e60e52491c9230422086c4dd4923935608544cd491b9192246c0b689229a3b23441cc88d2923f24a446e816d123d259e0b8816f12cd345600e8d1490f70a6c2c3412782320494093887a991b085c64643818702194a68dcbcf0499346628d82049a2f0d441bc4ad595aa0a8268ac21d0069344e05681108cf70fc433d4d1180163442436c1a502c1048609081af024621b2317c8cd118e18bc4654d1180260de2687c01500260b1c3674d0d8126010a5a1c08f1685342e049840d1492101c1f883de9a132a1c0058ac09a0f138c29c85029553028c55481089a0b024414582ac8fbb1f740cd817c834302a40d046d585a204840b886d49a0700940714d01821e04340368b1299ff0fe41a983968013002456d4cfd8dfe06d439b4ae3851e2b8c2394cfb9872141a269c3ef09a514ee271853a99f30fbc2bd4cef95f608b2673c0a302192e3e25d8b8e99cb16942814cd98e06005c06082d6998b13b41c5853294ab295405480168ef315a43bc4cbd8eea1ee417e87d29977066404b8aa68c0f075410341ab812606ac3034ae1832a2b825e9c56717a532ce339865e995f0af417c4cad874a1552654c39b1405250e17082df1285328e2d2859d05f1192e171864a98c7015c1ef44998ac212622b1c4b118c50c96192856297eb15845fa4c0386b2300a198c1890661327e14782aa8c2f09dc30b4c4985be312264dc50d17922abc0f84c8d8c4e17bc01a800303dd31f60978a7098f700b453580de98cf0aec16b4c65812e2afa62fc07300ea161a62ec10518b311c41ff846e988b1bac3384c2381fa0be2610c59f0b4202ca5b4c5bf03fa2da2043c08700b93076273836b0a0130060e3818297f3142428184e706ed2f662d2859d05ed2f5e0fa81da979706640e24bbd81fe0cf2293c5270b512e7e0d5833c970f16fc2994b7d8836107c0b34a35840a0bca4f5c19902cd273601680e2936f13a451a499f802e056452a44238b82108a3f6c5d10b9a1fb23f4c5cf0ba21fa2483c1ab06292406258877c91fb23f44e6890704be269a47ec8fd04ae098c48048fd91fa096c4cf4915936e245413189ea96471bac5914b7189621e3a5b6c4b109b12d6627383690a012c8e2108bf894f30a241478556834306840854a71834202a40844a59869a)))) (q (q (ReplayFast.packedGroup 6 0xbb63b08a8285032f0403c827f830a048e5dc88c481e32f04089810f0b7a16a428a88dc816309cc14088df002230140588cc1041502c614088df180a330416082dd0502237c13f88d301e23014034806304e60044102820d0c9a233413a82791196233c2a782eb05da16a446080b111860c3c42f88c70246235a187c11b14fd0a060788c0504e600442b9827b119a0a045a782878c9a0812140c287119e09cc5e0833f01e20a04465855304f6233414388cf0ae609fc4698c0500c609cc00882dd05820bac17685a9118210a405888c3061e14b41fc885f033a235a1fcc39b11a228e446b430f840a083411288c710be007408d86cc84ff03c4602827f11aa0fe446f8287061e233a1fcc01300222edc294854d058215e2187c273178209fc46a83f900f212b413f88d507f203c414088cb0aa6004c16084b684ff03c460283a5061e0b0413f88cf05d6113c46f827b119a294c2aa444f802614a42278425162202ca13fc2c101e23014009828704fe237c46585290a9e15e6338844e8a4f024c579430f874a03c460282730022082c5db8b4e81e3301413980110a4e237c13d88cd01e2193410140f1980a149c46f8281119631bc14388cf061e230c009800b12b20c2404e8bc105ba0bac46080b3085215e446980f114ce236c46a8c070c1e2a8c54e8b8502362b522bcc0130016301429388df0502232c6378959050e233c18782eb016610a42bc88d5190e0f1a2bcc0130016301429388df0502232c6378959050e233c18782eb0166109421488c105ba230c04e85790986236a2bcc49508a22d442bc88228a4f2a1c2934585858202a417583148a4f30141398cc10b09148629085268a27144c46e4c059192235c14288df17820fdc5764b03850a11442868c048bdf297c2f78a3a8eab23240e588d3182218ac55b865d1606348446d844d08a21d52581c3ed050a145c46880271606236c690cc5111ad2c0e00388c503162ac403d8085007e233411588dc833b0264115804317822afc46f85f911a2231c0ce88c90396348458188d29a43314446d89370732304446c862b026a197446084510a2d2afe1478abe9a3b04cc5194c518126292a624c65b119130fe5468bfe985f001c46288c1030e30ba5e0cb0d11ad2cde5e78252964f094c1e38309164d2c3603a806d08192bde042808315ab2314003885e955f0dfc42f4a3191a2290c469432b810609e456a832b04aa095c465830914612aae08c88c494ff1d8436646598d021962530c12511891d8600e88c68de7020c0cc464d844e237225bc671071d03a60d780e9119e04f417086f2889f10041cb41ab812a2bda0ccc8dd044e2332091c123119e001c4628119030e024c0cc88c90356189c52f80f708a235420d5cc2504e609dc46688dd04562cba0ccc007118a04641bf82970126001c4628187147e00fc0d588d1001a236c1a2820508a2142c53080f68247235c1708007118a061c09188c9039608441418b3703d9048e227809305c2001c4628329030e03a41af819914fe2f6446e8229033a233413c8507119a086c3ad81230ede07841348aa117aa0fb428d88de833b08a41458b2e833312dc466821b06fe1d8209dc2e11181001e46e808f0332234c003819d11be233c09d88cd04560a3c1564199811e290446b413b8276232432688d903322aba326c199187d067600388df0c9a23240ce8a8787ee235a3a9cc25118d1936047864d06fe00fa326c37f001a0a5c10288dd0a3a146c469800711bd067e58680f68333231c1068c49156e18f4313864d14be08ac46682df0506001c46f875311960a5454380750332066c0cf8c5111852a1e69088d68ea7231c12b82a100c20cba0cec08f033a1d4c469800711be0a6c03c4753811e2fbc46588c70ea608ac466827d039608340f4819d150e07b43118ab304762aac46f854511aa14f45524753811e2fbc465827d118e072c0218c3f128600fc09888d911a2003c00c88c117820b8c10888cd04d207b412b86231a3a18741c781e5088a0d8c3a94b1387e6235a555c29b15552a1e16e808f11920b8c4608a8702622c4a002c19305ca2ac455a8ab7000a07ca60bcc17118d3556139828b051a232446781cf05ca30160f986091809354e46f806f07de235c6a8ca4b11b5353e20688d69a9b061c0c48d4b91820bac4674d4985d604443bfc0ab0efd351e08981170da30424460423984ea095c3688238990f0fc446b4b11852e00440578b110b5219c42de820a9623004c00882970a42082c5998b11190d34665148cc18a362372628cc05118130e62a18252985f112c1428c2f18a2231a617c62714be0b8c07b41ef800a07ba5d7c51d175e0e425c4c09100f12e1616e82eb170a23025bdc21f118d2b4e04c88d68c432334089807b1475185e1ce88d285cf235c173885f00ca01a41f1810301fe044c174861711a50ba616e8ad313760e3c468850b0b7e2cec00f82e91192086431042e7826a0b9a57fc39d11b12bb613b827d119a2bb4465461787d6132c46d42e7820604c446b8617119e0b9c1778aff11a60fb4236829b11bd2bfe59d8a368c4b2ee40a2809311ad185e30b80930289185e0a288c5020603f407f811305ba019c1f18aff11a60f941f583ed11aa236c46f807905320a5414788c9119623340e782150c2e18940b48c2f11852bfe51b89bb001e) (ReplayFast.packedGroup 6 0x53601d88c10a16233c46e851b11be04ec05788d307da063405885fd0d0606cc465814d061206fc637414d807623040c6809d016218fc08985f70c1a0cc40a688c502d207020d9c03b1182063404e80b10c7e044c2fb860d164a0c2c0b48331038223120cfcc21114614b42d180b2823b00ec17188c0815f02bc01d88c101ea196c08e4191919e2ecc4654185807623045e08184823b004c08e8390830b2c7c04c88cf15ce0b94464411d815e0b7401d88c1002201dc10580f585c62322057cb1300762304058801300162f041c783910896142c46b80af10be001c2938093118a00fc01e8187041a07ec089819f119102be0c288cd00260e3c212844b072200ec460809d01ea115c46d819501f2297c08d8af70a1600ec46080b1191a23241408529015e237c46183ef10c503d60c288cd15ee004c1c8850b071e1094531803b016211bc08e80f514be3234624418591ae2f040c2809915ea2afc6a940f58076230404e844b08ae047407a41858076230404e8013030a0a2c14682891192233c465838f0722112c2858743031f18245ff418580762304058809d178201e45c4807b012a217c4628117030e18fa09dc03b027503c6309864f167d02a657b850d182d00ee01d807700de353a01dcbc1031e01e409181b711be12b405488c3030a03c40c888d5036e237c0d98bc1031e01e403d803b119202c404e8013002201ac2fe86110d062b5c2bd88cb0a862c9a078c0f111a6063c0098b1681e3064446a81b711be06cc5e0818f00f201ec07888cf0076232405488c3015a02c4009850d07da2ee446281850bfa0bbc34182f1037f150c2bd4191836e237c0d98bc1031e01e403d80f1119e00ec46480a9118602c404e801107d20644469850d177223140c2806b0bfa0bbc56b86110d06236c4658c07061e15ea0c8c18f00260e3c0db88df07d22f040c7807900f602a446180ab0162112c53488db032212540358681097906de0c78589178202a405580ad01e2233c13f81b711aa142c28f81bf11a506de2a68551036e16a213fc18f01e2233c05680ab0a26162a0dfc1b31782063c03c807b01e2233c01d88c90152230c058809d07ca06fc46d827f05df2a3c2fe82dd151a0e020dfc191151e01ac16e861106820c2460341b39782063c01d88c9134623345c481b2836f0bbc620418f8076232449b818e8367086442f418f91ae06cc0c788cb07c601c407888cf0076232405488c301620fcc57e83f511a6237c46d850d03222b5a0d9c03b119202a40568bc1029e235c1f983f507e2234c25389370366217c04088c51a3a2bfa0d9c8c311ae0fc446a83f511b612541f988df000e23140bd8085119a06cc0ce85308367001c46288c911ae0fcc469850d0e8e06cc3878755118d063e05488c3089e321c05488c301620f8c03586110bfe19440c7809d002223540db82530612301c65f41b791aa0f8c05885ff0ca2150c5bb81b7092a32fa0dbc3e30026002c1d683ab068e0f241bc88d0831f0f8c04e80110802100c1fe88d311b6235424a8c0706920fe2078c0a9118602ac058809d00220ca40c780f1029e06fc308831b07c6100420183fd0bfe234c46d88d50ca212546038349061606dc1d6431b81e202b405585130b1203c2178c4a1078d06fe00980ab015a03c405488c3031e02c401d88c9029e01ac5e083e300f20c6c46d86270652004446b8af10126233442f8217037e234c1f288d50b12142c55688cb0aa20bc218dc3eb11a606fe28f8b32829f2f0403d8a8700f103c605488c3031e0ca401d88c9015602c404e80111782237c078807b00f2235c1f983f507e2234c46d88d50a1a125418d844d11b2053c352866919f22b7c0dbc54305e2232a0a7c8d707ea236c1f888d5092a18440a78169036e06fc462431b9792196435e40f191be03c401d88c90152230c058818f063617f454682df0ea50c6e05580a907de0fb41f488db11a623545348cfe81e3237c05480130a160c6c2de80f1072e0fb446b8a3711a50e5e2a1850b11be230c0c780b10bfa1a0c2bd40f18152230c194803b119202ac00882f111960b7c078431b8a16237c05488c3031e0ca401d88c9015a02ac05880110b5213ac27182f111960c6c0e7830b072e2b242568ad7118e07743f544ad815602a400983ef07da236c46b88d314d228da1cbc0b1013a18cc55986110bee05441f683e90926234c53388d485e30c5412940f197fe1b04313403b8152230c05680ab016203c416e82f101fa0bac2d488cf031e0e5c46984ad03fa148427588df0b0a31bc1f688cb061600ec2fe864f160900ee63788cb00162f0403d80790076235c1f8885f11aa2b042a28764895b0e5c46980f1020a02a446180ad178212b403d807911ae0fc41fa88d5094e236c24a8aeb104912b646b80a9118603c416e82eb119e0e5c46984ad11be03f40828bc118ca0fdc46280790126217c09286fb07061bda256c18f01620fb42fe864f031e02c4197439781e202ac05682f10b520414009852316260e5a078c0ad0156004410580f111a60a06291852b0b5103c605680ab0022082c10180a9118602c4140837f10be1bcc078844f832232fa1fcc3ad061f0c2461c40f18a420dfc42f88df07da083407882ec850300441018aaf178201e403d80ad01560044105852111be0fb4101820d0152230c05880f10502)) (q (ReplayFast.packedGroup 6 0x112c2e084930842027c461894d0c0a182c306864f0bca054458283091196346c12a82210d7501ae42f811701d101a61f18c3d11aa0f9446985290b110196462885f00c223241f18065187a23541f288d30a522b72032cbc107c6132c225811700ca027c2f786a880c3019403380690c5100ee14c829b1192309c4674005815e234c03588c3000a0fac1f288db187a2352002c06b118600ec46080b1013a2f0405488db0276001403088df080601e446b8bb915f2024c46288cd10be045c61640618152236c002806b118601844668af911ad018605788d301e6232428680a911b6001408e813b0076230405889a30012061c0ad88c4800b04ec07988c9015e234c01d88c101620534030814f11be143400288cf051a0a4c46688cb13462ab446b862b0cba2f2428b88d514722342030c077027603cc46480a911b602bc469803b118202740308af711ae23340c2828f051203e446f88cb0c16143461f414f827603cc464803b118202c404e818c829b04ec07988c900762304058809d029a053c46f818d8536233c0c98ae4829f053403588c30152236c24e88d5092604ec07988c9015e234c01d88c1016214340028655119e151414988ca829b01dc09d80a911b600ec460809d00c22bdc46b88cd030a0a3c14480f911be232c3028665029904ee07988c90152236c05788d31782112c09d8af7023a235c4668077030a0a3c14484c511be232c2868bff10fe053209dc03b1182112c05488db00d6230c09d8187118a053c0adcb5311ad053e0378077149e056c5a2413b8076230407988c905c600ec460844b0152236c058809d0276237c0a78aab0c7d04ee07988c9015e234c058850d15622adc0cf40f38152236c09d829111960a6446f80b10516233457b803b11820a5c46781930bfe19440a68077013a2f0407988c5031a112c262414d80d6230c05788d30926127456f88d481e704ec14888cb01620a2c4668af70076230414b88cf032617fc328829911be01dc05488db00d6230c05788d301e6112c0a68a4f11aa124c56f40f382760a2c4668af70076230414b88cf032601bc058809d17822d04079414f880631a20a6c3fb1a7104ee05488db023a00ec46080b1013a00445e088d716a60fd44628079030e024c42f81170ec217d208ecbc100f6329403c40a9802202a4464811d052e04ec16e8203029a2bdc0cc414d80d6230c08e813b05ba004405488c9052e082c285803b1182065405788d308a202c404e80f30bfe197446b85e311aa046465d88c4827702a4464811d052e00ec4608195015e234c22880b1013a2ad40088af7029a053c466411d8152232400888cf0276047457b88cd051605340a7c50b050d047646780af11a6027401d88c10276065422880b1156902a608e80a9119a02bc469814f11be14340c7803b1182065422880b1013a053455a418f815e234c01d88c1013a0a2414688cb119e0b940c78ae0829f02a4466803b1182065405788d308a201ac46180b1013a2f04147814f01e62ad40d9811305ba0b9446288cf012a0cdc0ac81bc836702a4466828f029e00ec4608195015e234c22880b1013a0632054c03b1182065405788d308a202c404e8af70152217c00388c5031b046407940f18a1a268c00440a995ee00ec46080b1032a18a2004c65700120e12035c0f10152237c03588c9007623040c680b117820a3c0a781b3171218a442f41b381522a1c46f40f18076230403588c905c62334078806b119202bc469803b11822f040d988cf036e0f8c23680791772217c35388c4836f233457b80a911be00ec460818d015e234c058809d17822ad4225845111b6100c26541b381e22bdc03588c9007623040c680b115a200ec4608bc107c601e446b80931772217c61388c481e32bdc05488df00d6232401d88c1031a02bc469809d17820a6c14a88cf11960b9418580f1036605441f58493157a236a054c06b119200ec460818d015e234c1f681b7015223320dbc1b700ee02bc469806b1192143401d88c1031a02745e08289051a232c46781cf1aaa0c2c1728b0308962ae446d86230c1a30c40a841b7815e234c03588c90a1a00ec46081b705c605320dbc03b118201ac46482e3015e234c1f6803b1182063405885fd151a01ac464850d033f07cc0e588c6829b02bc469803b118202745e0807b00f2235c1fa83f111b62d4446a406b802205340358af7119a0a2c143406b828e05340cf803b118201ac14882970516232c46788cd05c206ca035c03b118206340588147029a067c0358a5f015e234c04e80111782082c16e82c1156a2b8405988d70896236c21483f50989067e05788d3007600445e083e307da0fac46f88db0532082c03c82c1016610a42128432829b051c05788d3007600445e0814d052e06dc0cf88cd037e080c16e82c1016610a4212827f07c60fac03c843311b509fe01d88c1031a02c404e863f0bc2046456a41bf833e23340a3814d052e06dc01d88c1031a02bc46980b11982237c1bf83ed10be194c46385e9023634520cfc8d7028e053414b80af00762f0404c8abf033e089c59741b78a1602bc469803b118202740088bc100f62bdc0a7807911ae23340cf83f507e2089c56188db11aa0b745a8414d8076051c610801111ba053457b81b6829b237401d8147184200440a681b7919a089c56182c105ed) (q (ReplayFast.packedGroup 6 0x1960e68238807f000c03d800705da217a00fc003001223040c38122800b001c42f801f000601ec003885f000a2f0401a8bb9030900260018ad311ae00fc00488d308ce236c22f88d90006025c0b34009800e217c4668065119200fc225800911b6116c57f400984ee001c42f821700060fac004818b02450026001807b03260022032c8cd000601ec003885f00ca17a451d81250245019646680650c922f04002810905d6233c13c82dd118e027446c8acb11b604ec197409d800e217c16e800302520cac6a6812280cb00fc001806f02060194469846308d2075432d820a80cb044c466800300f6001c42f80650bd228ea032c03f0206233403288db013a09ec13a88df1a32232a04ec3eb000601ec5dc814d0ca501960018007000a2ee4482403f800601ec003885f000a2f04088810b02260184466803f11920bac4678279044228ec2f485f10c92179415088c704aa09e416e800300de095c46581d1049a0c24196403f807e234c0c98061119a09dc003885f042e00145e0811102160b7400181f1153617a4310406195a6000a01fc0051782000c0038061033e00fc569809a807f00145e0810b02260444001807b00e2001c42f809905d2233451b89bb15da09e427685bf007e2322030c0051782042c312800391ae02a404e88d307e6001c42f8065031a232410b8af71782000c07a8bb3119601842858a4311a2007c07686670bda2adc01a80eb15dd03b604e88d307e601842858391068603c446a88df1782000c07a8bb31196151407683a907921022030c0f111aa237c04e88d307e62f0400180f51766232c2a2818d1192073c076806504ee001c42f8217000a2ab43118ab30cca08f4184840b07920eac249814b00c1000e04e88d307e603b4032818d119209dc003885f042e2bdc5e080f915ae000c0c840f980ca0634464827715ee001c42f80ed013a234c10b8bc10a16290c4dd80f911a2236400f845f15062304089811714662312001c0ed00ca06344648277000e217c10b8af7000a2f0456d8a8f00060b741728a83029e230207ac8cf032e062446d8b01118903c604e88d306a60fcc076800710be01940c688c915ee28dc552850b02a2305c468839f11b2117c69788c1032a236a076c3e31a9d02760028bc101da019c04e80f10896042c173811081db001c42f800517820e7446c818f01da0b7407a88c10222042422d8133029a236a07ac0ed031a03d2075c2dd000a2f0408980eb0da103b60c788d7000e217c032818d119209dc10b80a911be0e6c468811d01da326c46a83f102a103b608980051782112c0768198823b0634464800710be019413b811c833f04cc085418f831a232446b818f00ca09dc003885f042e2bdc0028bc1013a03c4225811105ba2a3a0c7c50d033903c607883e507d623540c788da81e3235c032818d119209dc57b80f10339063e46b83f5000e063c42f419d8152237a04ec065031a2324003809c8333042c460418d91ae23740cc829111960a6446f8065031a234c28e8aa511aa15140ce418d83320a444658297119e0a6446f827300ca2bdc1f6818d033e235433d8a390a86192c2fe88c70c6a08ea0cfc1990522232c14c88df0a8a01940cecaf7053a24f4317418d800e063442f41999782235c55388d5033a0664469419d91ae2f04579419991ae354446b8065000e217c0028bc1073a02a446c88df033204ec0c58195118a23040998108833309ec57b800710be2d5c2f48bc1118e34540898a3314c1019646b88cd148201920c7c151031b0e6c468415187a6102a032c8d7081a234c0a8806500ee0ab2032c07711ba001c42f8bc1041a089c46388c9003a063c46f8c130c562a6c32e85e90372231446b8af107e2236c46a85e317920194460415182a223240c688d30327143446f818f8152235a0c6c50b154a235c6358a4307bd06166a388c482b7187c2f841518a162374113828b17aa0a9a0a7c113021103ce0ea8204800f001c46e403f9a92233a003c8d7000e067446640078152237c0a788c1000e231462888db07de231c0c38af7125e054401f822911920b8c5448c24807f02a446f814f1182001c4628093023200fc0078a37175e03ca0a8c92f15ee02a446f814f1182001c462811918a2236c1f7818711a6056c228800d004e195c4688517068a23241c282290a160abc16e8206829f054422588d70152231c46f814f11b204d422f8c1b1a1a17ec46988cd0452234410788c8829f053c46b416789a223120adc0a911be231c049803d007e0834114875482a300145e0810b11ae04d446c814f800e231462884d111b505360c588c4827706540cb8d4a81f30e741cf8a3081e730bc46440e9954a1552058c4e50a0d02a603588cd11ba0fdc0548bb90126231442f80b1119203a40798277024a2bdc16e80f881e72334462885f119203cc4608005178204242468110823b2bdc07cc213118d03ce17186a681d302a404988d907ee217c03785890a32185a058c06f015f146c2c440a9919a0fdc5e0807915ee09cc14d82950532233c46588c905be08545778ab70c7a19ac150409f869629ba04ec63910bd01ae1fb806981321032032c0051782112c226810b02662362030c167118500ee5e0803b051e2bc201dc8c510be233403088c900ca233c03582dd118a217c01d806707c62f0426584c900d2) (ReplayFast.packedGroup 6 0x79a2bec205051609aa2bdcbb119e515e626286b48ac30814361866c8aa703fc19a82f28a9f152c179454d8b8231722a1c37316cd14ce28483691941129e274827e865f139c19741c380e201d40e143c7869a09fa193c3c7094d059e0b38321064e1e32296c41908e9055e21081568a53106c257452780da01c4264452380da289a290c02b0305147e20d85a88a2f138400b45159456202a289c13305f1142e199833500f1131606d84c489df13bc221844106ce09fa277c41d145609fc1b7844888c713bc2d184ed04fe110a18ac2bd08c60c520a6c3d9029a0f72270cd250885132e0528164898b031c00b44bf8582308a25ec56911e112662e6883483e707cc4df43cb8932015c1e544b78afa15fc03c44ad979e0942255c5ab11e9113e0378a4687972e34221841f089d0eb61d6811b079622c2227c44f030112665c684430892107c20e8379093200ac227449d9a1e0de224cc3f506f111f61198b1b045d11e661a822c811709ac137808b055911b6119822f004e2c6a234c1a10fb9119e0d187ae88c7068417b445b8a4a2d8201fc36706de00fa22bc24719a6018201fc37916fe057c01f445198c22dbc12183c6889f27ac0c1428986ce110204ac09505120ab2085c0a3021510ce1cd89c28853138423e412590fa049449c442782360464444442387362632205cc9d189d017602e817a8813085444743fb85c20b7c4a241df83be27021fcc55f0d550fd601685b287df22f46548a0687db15542ad82951a350a46149829087d70db461443e9891a16e467543e78ad216321f2c9fb13e615144ea417197ea2e5c24c416f90d205bc0b8816b11d102864f1896f130e028448543d78b8211c45e385a70846241a1e9c5a9078f10a42138016875b239c4ab41b9843e06e21d4cb2f00ee01a2072c0e50a0d0e8603083fd16c10e7e514822c848b13cc122855684b7267447d825b13490e5e27884f304fd0cbe1978a5083bf0b8c4a741dd8e421d7c0ee81df0f110e3e2d085a50a5d0e161ee8c3707b10e0623c8a6d19660e821bfc4dd17e10d2612284f317ad0d1e2d5869480f7122403d42378832019c245823704fe0d2c2204345947e342a1a1c6eb002e13cc5fd434192ce23dc0b588ee866f0e442e14269840a2f54145826886631b743728745016e1f0a197c3ff178d0cae375832a865b29ac072432b8b822a2c37040a981521c1c05e86ec865316b418dc5af0f610c3e2d685af0eb90c2e258872e85e3157c40442ef8ace1dda176c06f0e2228d2175c4e505d314fc28142e78ace157c3894227844e31bc13442c585460a9403c42af8f6a1be4181876e854f116c5a48ba28543121c38a42918b42169c59b42878b4a16842d38bcf18de347c297427f8186034400b42798962331a13ac3b31a8109ce2468d22817716f405d425984aa1e1a112c2251a0908ee0418984847304b4554413182622d0a11bc48b1a4d08762de8cc4842f14fc382408d811a0f5a109ca6b0bbd083e2e08c02840716b42cd41f385821e920f8c56117b507be2e6825883b70afc66d408981122d520e8c59f1899073e0e78887073a0e6445841cf940a27f41cf88b2839b16742d2811c837f1bf40da8734837b16e42e541b789620b120d9cd131632110a0cfc4030b0d06762df8532833312a43d141978ff202f439b419581560b1a06fc3b7095e10a406f802d00522fa20c9c55b0aaa0a542c44045808a1c6c471419188e2028c26b418f8b7208da0c6c24b03b5038e016843f14d6038a079c2f705f20a5c0794149829218545c7418989021e720c3c4a908f6061625d86c482cf1c7418f872a82c716b45c84045808a1c6c49d8263128d0546006801101bd053e008801516c632841bd414d80562c520a5c97b11e6097c4bf413b82fe00a40be41298d72164c27b412796ce141a091c0a502c5047e014805a823b2cec1c941178ab609bc1fe8c0a81f3248410c8211112d03de00a824d04a20a5460740f5848e09ba078c0ff057a322a076c70305b103ae1b78446817713b41c5852c8173004c00780dc815302743a080b70f7d027605c80bb0e45001e003890911fe095c481409b8132292a04bc127023d01ee20c8be480cf122c5c04065857a2dbc25f821d09550186123855a807f005c279824b00770edc2ad401f811a0162004c5a50b3a0bd2003c007139e097c4d5400784c6096c4d0400580562962001c5810b120ff42ad4001800e025c000800300c2233404d827b03390006001809d1772007c00380610006026c00288d5118a00fc46980091182217c03288c9000217a43018a9b14ae2a94225850b03de1aa2002c0091182001c1f483e700750006462806511920024460800710be045c030800301362334033801f007e234c03d8035000a00044688a431886142c2258c8d14be1aa2032c8c700122304003885f022e01844668067000601ec0378bc11a2a17a42f88abb0bca02a44658c4b00ca233a054c067003e00fc469865b14510276030893d1199019e00f82dd00ce232400488c10006001c42f88d71772026446286a71199019e16e803f11a6019c00488c1000601ec003885f118e235c5dc8099118a233408b8d150bd2180c07b844b158a237201fc0091182000c00383ed07d6235c5dc803b91be00ec46d401f800e217c5bd80091182001c42f811b003e00fa04bcbb90005))))) (q (q (q (ReplayFast.packedGroup 6 0xb242d385a1095a01e421f85a5038201a408d80e909120e5403b858a80d3101c33383af00d103a60e0853d024901e621f8ce7152a117c58680af1502078c3ca404780f20b5416d85a70b42169415b838702ca2c74315864d001e00a4137827104820a9402380e90382029a074cce7152a064403a8a4d0721011e0e08491008e03a41cd83bb149628f423a43bb87b62a9408d439b87760f82074c4070236049429e8a6f01d1049609286fe808f2a5458683e1152a2c34248845f0382011c51486ff049b0ce41cd84330ffe1cdc16f81b513160d843054047952a2c34248845f0a7a011a0b2c07905aa169c15c82db01b615e42d08387057616940e08165049a043405343878d022bec0488270849b06441a983870716064a0b2c07905aa0aec15b85a705720b6c06d857901be059424485c9021a130c23e85ef0b660ae415182a503f6082a112c5b9032107662d58cb08237046c37f414b80de1b0a06fc0130d8102be039806d055501e60a582db163a00940e0807919ce1244053c0970dfd01e60a5862b05b62c74012800f14ba0b5415c85a50b42169c05381c100f201bc0368071049a042405780df03b20e4437f84070235076620381c10dfe14f41198557176e046a057c4c90aae11d42c48bb70a7a08ca03cc1c100f2037c05781d90dfe101c11282e500ee0e4408d42e5855634da112c4b70a7a137c301823483b301cc03a84c10556089423a40af94e22cac5d14079815e042403c80770556076203cc4c900f211d453c82258a3a0e42057c07300ea09341558557046a02bc116414b85aa0b6c0a585bf0161052e16a82db014e297415c84c50a52036c2d285a70cb201bc0368071049a042426486c70a5a1bfc52e824d02962934001414b94ba093406d805f0d56101c19c81c1098a14a43f48477087e0894105839502362e240a58181931204644a4414b82ce07043ff8795008a04642d5814b05ca06045da422580be101c0e0853d08fa0a0452b811b044a001e00387948a5b16942d0852d06a60e2c2c4855c8cb31bfc16d82d505721314366865905b6070467380970da3172409241fb896e14f40fd838e8d9b0b542d285a10b4e2974366835307d91b3616a85a10912177a294c3bd0a511b1e2d286bd0e051b0e12680028d830ef443646bd876a156a35dc57510651ad640e84a08ba317443f546ab8ad615a42b38796875f0ebc1ae46a798320d721dcc3af0772105a340c03d004a0b6a08dc11b0d01147611a851d045914ae353821f043226621efc3ff07220f7c237446b88d611d2023c3ef0a56011a354c861043217a2353c89104222272235c12f08d51a9632d87bc8caf2b646338108882f105c00983c48a5710fc63d439b93da22b41cd89ee87e730240c9425b87422b720f1c865101e275c0f1825a87bf01d454a40eb8cae279206cc0d901d501362038a5707e60f7c026840c850313ac1ae82810a56266c15b8d1b0ab91a5628d822c8d07295c5df8b768d03221408c88788cf710cc10a880e8ce30ed42fa43bb961a01ac5538b4e83f712dc0fd8b4f077601e2001c0030aad182e30587d6852b0a54126466d8a4a155a335c89d073a2712334c66905c60b7c4a54669928226f2213cbbf06b904962138124886710cc44e466787e601a232ec221043e08644cb44338866271208dc11b12a20e6c4a9465b805a0b6a32cc03d01b60b6a32bc43f01d70d9c07546558b4a0d72329c36319722fda328c5750e99193e1b18a2f1905193660f862b8c560b6a325c5ad0d921a441b184f70b2e2472324ccb90371190e1c183808c7f2d9c3758bfa886f106c31f834d09490c7615e82750dd50b6618e875a824f13dc2cb843681db03b406780c1024e0da42fa40ed85b203b42d28a1881db0b6407685a518fd17965a385e48bf306ec472431989162cd2044c08904e10b5e52485f904e10b0e066827f02470b0c12183190e4e048a075c0eb05ad18fe20d880d188d18f663b826e8c73035c0628b668c6b21bc52c8642821f0a2c105405d821e2eb4673806d03360172319ca2b04863052271c26b04e228a4677435589521cea197c39306aa1102075c5a701d50c36271832e8373159c29a401d803a06e2148c30d05210d9620e8364822f045c2ab41298b5604a20c3c5cf030d083e009820e829f00340a7462f96fa2382214c5b1085118ae0168b1c863f1e4c18f87e486431f8c190872c8c53159c3ff462783f60a8c116404f809e34c2312c029004a089c116462185b60b5415c8617163a015430fc2710c2b1854137461799860df430ac2a304a5184e151822e8c230d8c1b087008c1f1ffc306c56f0f29182e1b187d48c1312c441043a78f7a0e9a075c2b9098a03ac3814605898a0b6a301c1fb055517fe1d787c88bf71d6c19187508bef20443d8419f98be067c66f45f58e060b522f8c55f0ef1068e0d186c68bdf0ce40e081ac8bdb151454c45e9923623ac43389608bcb039c16b45e389661e6a2f0c4b10ff1177e2d382bb09ad035616a82db01aa1c0a12cc95f04b21e120c0c4b509661ca2025c159133e060418c817d0166012c6068bee8b870df4138805117f116fe1b582b9098916f62458419051209fc03345b384e22bec11a459b83f608ba2c5c071055515f65ea857c863b0c743b145858abe1eda178c56905e103ce2d280f283cf10942a6415b82b6) (ReplayFast.packedGroup 6 0xd8c4ff83830ff600740118025038e060c0bf85c5187a31f45f940f7880e001c1a689e5021e03dc16a82db019616841c381190922073a08cc40706b20d3420b83b902ae2a54162822d044e05e408d40f7880e0d341ac810f002a09442e4800713ca1e540e7822b004603dc47e410f80ba13c42aa810f00ba13c40758007069a27941de8119024a032c1c3412581621aac012c8070fd21e543f380248233005402f410f80ba13c4075834d002a001c2e4810d01961a041c3814a821b101c0e740f785b6032c1128636808b1ffc3fc88030ace0d8c65c804481d714f4644405d800e035402e8007080203ac2c085870a320a3c2cd40eb86ae01e4200819301270d2c4f2838b149a032c2484091801e11f203cc35301a901ae3648163123a1a44217405d80f20174003821700d6160429e85b7149a03ac048865b06f6001c02e807900d6160429e85b7012229340758013069e0d443e480770196067c24840918b020f6406a83f709da1f22035c2170122196c06c837b002a004c1a880930c6a01ac1be409198c6035427880f70d7901e602e800701aa0ed41d985810a7a16dc048405d842e017400382d500f203a65ad8374818301bc038858880f3169c2d2835d01a9017600380cb00ba0ff403c847309c501e602e800701aa101c1c3834d0a7a0fba02ec2d5000e035400785a100f2177c02e801501d20d344f283390c6e101c06040e98aa20942060c1cf003a2bec11582290cd223f43c540798dde01e400380d507fa03042c4858100e60ef455e40c18b4203541fe853d0f920ef455e8527015e1a040604079800e03541a689e50922168400380d506b2003c009847514e201e4084806d0781033e6428820814f22fc1ce8a08812f173c40d401d942a0074501400794ba001a00ec399140d001e10b800701a62f1406780a7003a0b6c05a80e8803b04340038bc5003a033c2fa82db05aa0ae404b84cb01a6029c2d080b50b4a169c19c853d149a02441438477026e04e4097891904d609bc11981ad053a2ba41c488a306ba15cc1af87ff0ff210e433b85e71a7504360038bc5003a033c2fa82db05aa0ae404b84cb01a6029c02780b50b4a0ce435e8c0f04820434087835f0ff212043ff87f90c92200a086ca4d03f604dc09789190359033e003801d05aa0ae416d8bc5019e01f4129806f00e601dc08f8d42819f001c5e2801d00fa0b6c16a85a70b42169406985f5019e02d4086410f8b4a169c2a88acf0b11043639c80e98ffe159c3fc880306c614d43498679090210e2067c53d149a33b409c837504661a9c52b8a2d0aa9030634a823480fb34fc135402197161ab200ec2170ffe001c5e2807d003a029c10b80210562059c3f685ab0d7219d434782db016a1fe41b18126814f158c13a85f481431aec41a409189da299c2ff401d842e01f4010856d0e721fb40b3801d149a009200ec2d505720b6c0038139003a172402fc235021e08ca012c7ff10060094022401d85b6001c09781370272123423b82d50b42101c01085a7095a033c02f82170ada01f439c816706720b24106853d046a08cc057828b0bca1ad4155807117620f0c048801d09861ce43f683e513f2192c40c84bb102902462b687ed02ce1ffc325895d05c21f6a010c00700420b6c16a80cf0b4e16842d28090804301f439c821702ce1ffc30785ab0042293440180450d261a4433c86c90b2a09e43fc4021800e0084023c2db05aa030406786a2804313c40078013000e123410b860f00fa0dd40b382db05aa04e42d38021008e101c29e83ef046a08cc52b8a790501025e13a8cd88127156c14a8554804321b41de85f4803b26244d6890d13a222b400e802104be056a048c67107d901f6069800680f3066c32b40478ffe200c02287e90d3e0092022c4dd09ee0dfc03e40258d222e6a003c047000e0b5416d85a105720adc0128b1d005201142e586150c49011600382db004a2c7401482d5056e0e1c0238621080e193423087390c561fb415c81c108ee011403c811b154a1bfc1d687ff0642192c3fc40798922117c54a807304161bfc20381c10499011616a82b70572189c0224025800e0b542d382b705720b6c02380db098a00941448a4d09c60a8c69e804584a609ba012c007070e1bfc24482d503820aec08686d0800f2974003804505b600940e080a702a20b546738a950b42177c0368078808b0b6c0038045004b009458e4045800e011c10b804502a212442dc82d50c562c742d3800f005202441f0809308ea28f4333851c8127026c5258235045a01bc5ef409188ee059c0e087390dfe101c08d8cb705621fb41d687ff0f2a049429e864b100607bc404407980e602bc28e82e4808b054454a807300da02bc11a853d05c9001e52e804703820b6c16a8a230b4e168415c8605095a001c37f80450d022bec04884410696135c3ca88fd00d311fc3fd4045812e339c54a819100e601b41c582e4800f0b540238a2300d21a04036810915f6169c2d084ad00da2d1c0488093000e0ce40e08bb100da122429186b5008a060437385f311f2274a022c33903821bfc3ca8803008a0b8408c80790aea1f8203cc0a11306095c4be400795f6024429e800680d30b5402382b90c0a0b2416d82d50b4e16842568079087e0ae40e08069045a03a4105848900de01dc2068395023503a629e823480d3)) (q (ReplayFast.packedGroup 6 0x116a06fc41d002a001c63680df05de123c22083f314b201c42aa805b0ae6159c3f485ab0d92179c138829d0b1d052e068827f0dd60d22078c09901e2123c224844309de0dbc0fa8633017d03c604c800109ea101c0c980f1029616042478b8d0492130c20e844906f209d401b802b02820514138844f0355052e27a848f171a09242d1841d08920fcc1bc81c3006e051207bcb7510e200ec5bf8523034a316a04cc14b0002026407b80d1091e16ec14484ef0dd607d417a82f901fe325c096822d19ae2b1c5e6818d087903de000814b0132001c19283650e62123c224844309de0d7c1b785a3083e066c2b3834701ee296a0cdc7e903fe29da07bc1f50b4e001c05f818d035902660c98bd1000e0c9410684f505ba106c1a980d1063a03dc0cd82b1091e16ec27784410a3e2f3c0e481f506be136c651800909ee03fc096868b048208b434d83090666335c04c82ab07ba148c1d2824b068e06b4053424b800e092c4d984cf1369029e2c089b30cd6029c14281ed0c462acc11e899c849713d415881ad0a8e071e25a8650835b1edc0f087aa83370e5c0e34193891e29320a5c4f50d5600040038325091e16ec526840717a2064c068810f05de052c22085a7145604740fa81d1025a073a0a5c5ab09ea0d7c5838379068e1b3c1a882bd02961fa43db8d3504ba1e9a087c41b021e2e7468b8cca8327123c52684f50d56001c19285ab171a092422485a30b4e10741af8b0706f200dc0a281410386325c1df8193049e1fb43f78173868e296c69a87b703c21e9a078c1730832122c0cd81e7010d02ee20d86b48003000405d84f5019a123c13284ef0796090c26640bb80020d6c0668a7509ea123c66e8265149a16ec5c683cb160e126c2d1841d1456101c26182e501e20f14028858104e209bc2028a9e800313d400080bb0d55000605d800082d30a6c5de40bf83ea305432081ad03a102ee247826509de168c2d381f5182a0d743208b6b0516014a000c00700020e1c2478cdd149a0d7c2f182d3049616ac69a87a880030e2423b8a75019a2e3426184490886107420f85a302d210b40898007041a13d416e840706f21eec15d8019005606ec4f5805301761fbc1c583050f8e191430080bf000224ac131893087170c8c12e81e110910e260668a75000e13d41c384c3091e33741328b071a22168c51584070f760aec01581bb13d6014c05d89150f8e07844d94387819a0d4e2478b8c84bb07841c3825d06a50bbe25a82ee86a716ac1a943878ade143a1aac4b106a905ce15f8172866f2fac3c742cb85961ada0fcc233046a07e41558a451a650cae1958336870b19e413c408f811e05021bdc1f90c250cde19e8b9f00ea0cda1bac06d01fe315a1b3cbe307450d7606680ff08ce0bca1adc0cd0bf1050e2a980ff05e6152c0a1429b80ee0a6c29b435986ce303c1da842682ff004415f81f5137d02962e787fc80af015c5d580a502fd046608c855486af0ed400b435589521fda1a9c6b90b320762052c0a5139900fe20d803f081d0c862e7878282e707d40b94029805218f218fc4eb101506c60d88aa0831b13cc0c640df8836037a177c4b306a9079e00981e68513107414442e580c20e841df42c98b3a12fc5b3408b811615f215dc0c90a410ae60288b66856f0f9c1e6857319590a8e2e68804852b0dcc28441b38b52129c2214029805206ca147c15f086d0a2e0fa818c8497173c3d141ff8dd6005c0c6824b03fe1c9c59040a9958e09aa04ec4391866027405486d881e7168c07942878a0e15f4004428188320dac2a6837306d618fa13ac49b19c61012120c41b0481097e0b788ed10c220ac2f4425784861452129c4191702138405c854d01b9094611a8bf9004e1422043c1030282021c01387ce849b31bc4f382f4848318bc35a41a98352311a025c9590d3a28ac00b843f009508ae4018a210ff5089e31c8ba0844b157c2b4873c842f0e945bb416182c21ad208bc247022d07ee3fd8383100507be61d802b01e904fe1a68b76811f250c047813e83c71db43ab41c7876e21c40c980c107ee0e12045cbd503fe022a0d9c07d023e01bc12941ad81fe2daa0cfcb6707a5066e2458444830315a41774179882a125a0b3c007188a081a0b2c29b0235056e2d586b082a312840d486b482971b0c03b83f2800f2cc4003401f8f4200a400f805907b201c4639413780de30d2093c6cf185504960fc811b994e2e7c25041198806064a087cccf1a5503de5528b6507fe11945cc40e9910a108c4c5409981322cf45c982aa81b3334402f40d5833606ca05dca790555024e5fa85350e2d01e63ff805d86c61fe2026c1c319290116088813c800f2974003401d80ee32aa003c007003a0352011c023180100760038015003a01746078617008a085c03c835f01b2013203cc00700ba007460782170ffe005430b804513ca1fe41b1804d8ff21ffc40187ed0f2a0ac429a8691096216ac36481ef063d011602e853d0176007400384ed01d601e41a5804d07b100962d08ba4803b024c00e835706960114282800713ca0092049c01d0126001a022c007003a0d2c4f2853d042e009606582db016a1fe437f84850d3e011200ec217000e03a400e82d50b4e195200ec05d06b603ac10b8007069a2794087800f002a03dc00e80cb070e017a00ec40708c20fbc3ff87f91006) (q (ReplayFast.packedGroup 6 0x1fe4078c48101e102fe05f85bb000213d424785cb0a82046c2dd8033017e123c27a8001012a172c2a080f508c6033409180d11456332c277802908820b5c28a834d169e146c203852b02b5048e2dd8015057e08040ed812303a205a417a415b817e13d400085bb091e172c2a080f5064200cc04a80d1019a118c2d584ef14560604665844100520b641af86cb0d9219bc2f382b70ecd025624785bb0b96150423180f5049211242d3841f083a023c07f8095001a080458382f505360cf412b8b2106b60ab41364095945600ac013827104de02540a24159923a165c25540f186c62fb432f863b074502fe59880b9800201ae3ba85490f7100ce598803301e202e400080bf091a1784000806b0276055e24087f882770aa44d3822111260d144d9406b8ace17ec3b4848100d502fe15480bf0c1a178409d829f108e0b4c2d58b9482771e3c3278790817f159c48080be80d716ac3b4806b06c61da205cc0330b76000427a848f0b96150408d803309ea16ec24785cb0002150407a84c3055203c409d84a902ae133c4d480b903c5055e25482a9134e1db40cc413b806616ec24785cb01e204ec0a6c47b0ff502e605c8345136904ee27a80010a82118c15485ab1096269c2b389b3068a101c44984ef051208841008a370bf6066a08dc41903b608da07ac48f08c6106c5ce8b8d14e6076c66583c7095d00ce07a811b029a13d4307813b02ae00cc0ac805d04c105665b8878f066e0d8c35041578dc61bd414f836309f9053608d80010dbe1da41b18bed0cbe1a140ad411b81ea046c00087750dfe13d430782b50b7600cc3ca829f0b221ab4357868d0c5a13e411184db03d234b209dc48709021bd208dc0f501ee000437f82a9060600cc3c2829f134a343444740f780021dd207acb3101e300040ee40bf8f02193c3be40b99352088444a403f807e1974204888a807f086c108821f1131000601f80b9017e000400387b8800300fc00080f103fa29346408571034e11dc16785dd18f2201407a84890ca61fe207ac10b08d103c616685db100a200c1fc8be1174d02fe00387ac817302e401f8001000e02fc15e8b5d16f2091c1998091000603c464c409183fa293429e809109d611745c340f182b2149402880f4817f001c3d6803e817300fc00382d2812702e41b2406981ae0fd4223403f80d2024c07880bf034a001c01f856700d2024c07885bb000216ac27a848908321104270825306be043c1a3837910020d4469a8cd50fd902fe034803f012603c4000800709ea0b9c07b8803017e1c2a07bcce906be0d1c38c40f1949a11dc24480c18ff203c41b180de812700fc03480c1012606942ec85bb0002001c244841919d2094c1af810f01ee14d434686ad09660fe4409410f89c20a240ce86eb03ea2f3c17a82f91986069c0298711158e11e2049c0c1021e000404983630e15043e0008ce906be024e2ec80930d1a1ab440183f90e3103062dd84f503fa293429e8489021e0d54185811b02ae117c060410f83fa0af42b88c810666117c298857b10f6324c5a5814d100d01a6034813b021d05460fe811b034205442dd85a30b4e07ca087c10f0ff104ee00080bb02ca00fc09d41658a7a046a09dc8050ff6029c40140bb834206a405d411b83fa32045dd82f303a205941c7403f807e000409d811b023206963fc8363100606e434986630d0e056e24284b106cd046e01f85bb03fa293429e84eb09122e1c297838d08ba117c2b9857f057a0bcc08d822f06aa1fa414e856702b504ee01f8001000e04ec08c88030e16159c05fc6f106c602fa08cc4890832079c22080ef09c20d0c292820f069604645f3413b8b76000400381fd149a14f42758489170e0874297845d08be114c18f857f057a0bcc5488ca70a962c3409d80e108da08cc57d83e10c22262c499890f0daa26c201fc10f0ff200fc034c5ab0ffa159c0c387fa807f000404885bb09ea00fc40187f306fe0d843498663034a01a411541a5944a1c3207bc4b30fe100fe20d80f716ea2dfc2d285230342292c17b803f14f9024629e81fd09d602445b4411b8e222cb40e8811a833b0a2434e836f01ae11220cdca651249043e1b1810e810715bc04140f18ace192a041c1e103b10006041800100b9029e05383f8810703c4000800705a609543fc85db010503c608780f08297104c2d88202821f12c42b385ab01be1ae433a86c90d22313c2cb827881e300043fc406b80d6164c2ca875909f5037e2c98595081609e2060c5311522067205fc481096202fc29a8595070a1a4a05fc5ab02c60b4403540a78d2e10a2041c20d0bba06dc5f68bd30902197c34286ad09a60e8c26c85910106062c54240998182327a000c09901e2064c05f80df17a20f240688001000e083416e848f0b760a2427783930dd607240fa82f905ea03fc096822d053a0b1456383e30246090c2498b9d0a3e0ec4137835f09b602342b38c99061213dc34686ad014e0d1c18480a7038e163a053c0a70b1e043c3358285184a188c5598665047a0eac4ed410f93920a1461286231566199411e83ab13b9037e5e88397029610741ac40bf8002026407880d109ea02fc15e848f0b76043c09182c314561b3c22040bf80020264078819301be16ec05f8015005102fe068827f017e06365e7807c81bf030c06883970296037c15e8b5d04b6) (ReplayFast.packedGroup 6 0x1aa443085e902de072c0f2861b0c3a2a6c2f581ed00c600d2007cb4900ca04d4011809518da11dc00f8033006e01541968739080e003c029873700b62d5403782050a55016e13486a880a71fa41af8096801f014c1a7803309ce003c5a4801f0046019401b8055065a15841f9807100b6101c03b40538fd22d24636801f004600cc032803700aa29ac196835f0e72101c2dd8053085600ac134852b00ee025e2f8877d02f2247203bc11305ba13941f98b0f00ee01c4156873710c208ec12f4095889e04cc102854e80ab007c011803300aa0192047c80f0cf603a42198277036101562dd808f00aa0454025405580aa015c13883e1051a2cba025c6eb0095023e1b480b906e2012a01bc037091e0924220836b04fd0196011806a80af332414340538dd60ddc664804b802e03f425f88a905ed00de2d187091455008e011803307d2007c0118033006e170429f8c8f05d633442818ce50b96139c23b848901c60ddc128802b054a187c025818317961eca025c1c1080e326402582f10b0a089405e8cfd124d012e19481c10e72101c0258cfd107d012e67e8bb4806f007c0118033009e14ec2e0853f191e0bac01b85cb0a662d641af837108ee041404a86e1007a0cd428581c50e4a015c07081210ac629dc64c804b0abe1bf2025c6e90d7219d404e86f4806f170420c848919d203bc52681e709c22f4408c810f01b9008e019853b004616ec29f8c8f05d6140c67a85cb06be136c23b805317f200dc025823280a711dc26d835f0a6612fc025c1e90ff6200c02585b100ca1a640294065882616b43398873086a175416583ce80a716c41c185108097207c05388208047007c01980650b7614fc647805302fe140c67285cb06f6139c2d180e3092211a4011837317b2054c025833c80cb0194019801f080e14ec2dd853f191e0bac0bf85030b9616045a684e709220a941b98b55002e187c18a828f0a16130c13a40658066014e2dd853f191e172c1b68490805b0f5c1a58506803f00b4019801f0bc200b200fc01f0b76123c052873119e21fba016c03300ca007c02980b7091a040c186850706be023c05a802d01ea033c24081890bee025c3ec856b06362e52067c085019d03d62dd842116460d2c23840cf85521e54067829f027627a410f83451155033e2fd832102c61da205bc053006601946838085016d02ee240847b0fe902de194879505520b4c3fd88030eea0e0c053829f126a2014341884c80a700cc00f85bb091e172c29c8bd1014a014c042c56b0f29014e0a680530109029620d8b9d09c20dac37581b2810b0b4c3fd81870ff9019600f80330a7e33d468383e900ca12c440f881716be029c3044065806614fc00f8cf51a0e0fa4032855f0ad602143d4879d02aa0e0c594835f070102165af879e80cb00cc29f801f19ea0ca400f803307d214fc68385bb0b9611dc0528065041a044c40182dd010a215c4dd885107061fea042cbb50d8a2e54492818b010a09ec2bb83070c8e17f2032c259064a2e0c03240a5898602942d787c710b9029616980a5105e061c41440a5814a1b2c492867f0ae615d465a8217100902465ca883710a60e744274053898616bc3e3885a803f007c03540238a86089a00fc01f0b7600cc29f8d07004602441758053012a140c5b385090a66084c01381f8812b002c0098105084a0cac3704091803e00cc01185bb0a7e0bea011c5bb0a7e172c04a822706e60db4071802303f100ce00087fe803f00cc683806b0066070429f888d0122122428180e109ca007c05b80f51251007e019801f0b760af429f80910a0613942d184a3111a12241858477064a070467e84e5108602ec0af8533080e31c205dca7717690246019853f111a02ec248853f012a13940488798817700cc29f888d0922007c15e80330a7e223423b83250b7602542d184e5094602ec0af829516cd02ee53b80ba803f00cc29f888d0382007c24480e1019e02dc49482eb01eb157c0df40cf99fa00cc29f888d003e122418580e108ee0c940e085bb019e0a9c5f984b909aa1a1c42186cb066220e2067c0330a7e223400f848908ee0c940e082eb01ea16042d680cf108903d63f4830b0d9619e4185850906be02743fc401f806614fc446832501ea007c24840b78ad61b4a00fc53f183a025427280b70f320db400f83ea81eb14fc44684910a7e223423b809509ca1fb405b80bb8e6233f426181c1176a16bc3e38840816f168c05d8bd9024a328a04ac53f111a02dc280409186da1422019c3250b76000463a860f055e03d408d8a4d03fa11dc01982bd1902024424c8095057a05fc0d0824e806700041578a4d08ee03d463a85d1006602562448095176900ce00085d1055e293423b853d01ea31d40e08151098600cc4208bdc8237000407a860f18ea0c940e08123029204a404a80e10db620e408d4149857a000407a8c75038216ec08e814902b6000408d415b907a200c1c18826829316bc41d87cb07061f12094c48904a5048e30780010ba231d419287cd0b5e03d408dc2a1176903d625a8732817f169c0b040b986d20dc437540b78b760dcc21d836b0fa102562d685af0f8100ce3e385f30e9202dc3a487eb105a1c5441381b50291000659880bf09621fe40008033017e02e425a84f50e6e29d40668094817f2cc405f80f481ef1a4409440f581ee)))) (q (q (ReplayFast.packedGroup 6 0xd44096822d0006155419282b10e7e00ac050849900522492023c0050912106400c85b9006233b40618265002a3164021812d03aa08b2015c347100900160188ce906be12242dc8ced0832099400c80c301a2005c000829d015e335c2418099005600540218d45179e11ac336845901360ac41ee83a50ffe0c943f68005008e071c25a874e808f16ac2c781710d5a1a340dc8046805700c46768099053a33a41af841904ca006419280d1002e0de466683510aaa1cfc15186ab000a028401486b08033006424480010b72034c0778055083233a41a58067098d00666748489000216e406980ef00aa106406380db074d005e01580170b72122400084190031019e03a8a9518b100ae244802a802f341c20c826500f616e42448ce900ce13841b580c3002e12240008ce906d6106403385b918b20fa4303812d055200fc3ba4017831a005a03bc993131e12544b24071873a220202bc057088501be25087fc808312943fe4025804a186200ac0150081015e20d87fc805f00bc5bb40478e961a243d3403b893e1ff2019c03316cd00de3678bfc806300943ba402f848a0d5a014c40710b10096014802f004a083400081d2805300ec18086ff005e0b540128299000200bc0b385a50052324429c86a50a0100a601780d300521fe2012c02f004a000401b402580de01c401280d30f7100963fc8025005303c43ff402580de1ee41068071004a14e40148057149209c401d880303d600c2014c2a915c6011c014813f183d00c6018820d00760aa43ca829f127e0b844dc407180760c0437f4057806200ec02b82e305c201c2018c0310002083411c803f075214aa014c0d301da297406582db136e00a2038c89b044226e2018c2db005f01bc3dc40258076009416f8211041a248c07c89af051a0cea012c02500622482012c06f0f7200ec000802f004a0004538818f17590096450803b06020834000896b00e2342411c8981125a05ac37f8737026a00942e5407180760004017c037005d01be17e803a80d315040c7406588aa256a004c24708ae00240d18558809700ec17f87b880930d2c5fe401f99d229d40778001083216e424481910696031453d804b00d2005c0328bcf19860124683801e809729d4000841914e203bc06b80c502ee12242dc8ce908e20d2c025801680cb005c4ac8d2880a70c8c029406380de2b3202cc26b00b1018650589bb1425016e5028a170a1a272202bc057042a086443b405790ea088449f405588320642029c4dd0105007e6748281003d003e09a800e80a3000465e404b979e09ba024cd0f17f9010e1448516808316f4049403b80021f4a01bca5d067100d61ea811e8007160414c8a29000500ce2d185a5016500be1fd81de805b124c261402b8b6e33da011c4e502ba091c0588117007607ba00fc419091216e400ccce908860dac1ef8190801f010c020806d00160422004cb790b4a0182002c5ab02e5000659880050b82008c00085cb091a01aa000c0050066170400f8001004614e4032848d020603cc00c800912c6032401686ea800b00cc6838033000a142400280650066008c5c18001001e00ac017828d055a06ec38882bb0592332a017c01f0066001403285bb0b96123c2e180008057003c01980050b76339417a400f803e008c0454005800a019400f80330002008c2dd85c9001e00ac14682ad165e0cec0388395039d00ae03285bb0046001400f8033000217240078cc9115212fc28382b904e1003e27f808b05ae12fc007828d055a050c19e835b0376148c15e812705761142007c37d04e209ac028829306ea0cf415e8243001e2ce2002c01f0066008c02b80330b76019400f800100460d7c24d808b05ae159432082f305ea315413282bf017200ac2e481450192296405d85bb080e022c17a82bf05e603fc320826518aa2154002829d15c62ddc31e81750d6a0d5429582d90be20242002c03f12020012015c265026602ec0d7840704ca022c42a852b05b20c3c25e877a801f0dac1b9804a8003000400f80330046003c00cc5c1057e334429c808b10620be417a8243047e041c19e400f8066341c00082bf003e00cc27480230b76022c41881f305f20bd4121823f177900060198d0700ca007c0198023006e00042e0810312c603cc16080e50013258c15e82c10b4e09cc2468a49010e0062002c7710ed2190c3b540018b76007c0118033000200142e5800f00123154199802b14920cec138402b80aa00042dd800500120af408e810c803302c431e400f97aa33ec13540058b76008c00482bd00320be400485bb00460af400f801918aa0ccc019811d00ca00140008055080e095407e8135025e003c01780490a160ab41f1808f0e6d00665ea88a90625002601185bb000200cc00480f30a0d002600f802300660194000857d01fe16ec28380b10b4a002412680a8801f2d9c6704005889e04cc04a8205195d000602a85bb003e008c0198065006e0cb400085cb05ae051435980888003007c011803300ca00dc02a8a6b0b76001415e8b39011600ac0138c550a2609bc5e18000800b008c0198065006e01541968095000a04f41768942800b008c0328095006600dc02a8a6b026a2d24007801916aa00ac0028523064d00665a480ff14d616ec00f8033004609a400080bf033d0006196811304aa000416e80190e6e) (ReplayFast.packedGroup 5 0x13401b8003007616d40288057028200b411487fb0cd2113448b40518b6a03340e1404d800200dc52680030ff60e0c3ef4037800605345268037008601d40008049008e1f4a024c00301a9011e4aa82e105c627c44e38297067d010e64a8014807706f4021847b007600b425d8a1c8077172c2cf81bd149a00ec0fd8a0c8077295c5cc803a808b2c34585840d07e200ea021c1bd0ff500d629f867d0b9500862d687f8802b00840208045091a1fec0038043006a01040108045091a1fec021848f0ff2178423b880307060054503835f039a1402010c041008a123c3fc848d0bc211dc00bc7fb0826001c0288021100a14ec00b87fe804314f4023857316be1ffc1b1856700421632023c4eb169e295c0754045800e01145268050808b00c40228855000e200c3dc8a150a7e1ffc02387fb0706281424d803700ba2802023c0030ff20d8c2b385e100520b3c0ac4045829a000c0ab404388ee123c3fc85e10ffe0d8c43986770cc228844014041803e1bfa01ec0a31a06000c085806d0d7d00de001849b065d00d629f805080570d0448f402986c61922012c05f029e2dca00fc0070095006e104820700e600440884019961a01340224007800e00c200bc36303e100564398cb314410026208803a800703bc00b85b909120004001805519d20124001801900d6106424484e10512110400085b90006015400c8017001211bc6298a9501ba01cc0368075003e1a74155803d098e07dc29e82308013122414480010b72000c02a8a4d07fd00160368a9300b209c2001c003032600c2001c00304aa030c068841904ca006400b85b909120004002801506323164080812b025a010c03481bd03922f3c027826f04d6075401a808d058a120c1f1845901ce01040048b09013e006c0128a0f12ee12544ca8a1f13ee27844e5897101020a0c2f640259106009445b401b8036220403b896912da25d44bc8971010209f42f6401b803601dc0408029092a286c4fa89df0a8a18c2014c4d11421009624a88a7113e0094457401b916a125445d40098b72122420c846b17520024014801b073a227445680251149006e4f789c5004a2762004c05b1005001600b8069080e000c12a80c301a2106413281130032005c2dc8489000208340c68ce914b2012401b849d001211c42c08101025604b403e8005062228a41488267058a0f8c00d891312220e74435401b8056011c00d839d110a227445688bf00fe05b41428a96803722cc00d816d1319011e45c801b02da2642015c977005301c44b94005873e01f2001c0d10832099400c80170b721224000803119da33a41af8005008e01241bc8ccd08e2)) (q (ReplayFast.packedGroup 4 0x5c088802f00e601d42c4400580122d7c2e3802309ca0bac00b800700ca16a405582c7006a042400683170009006e00b8033003600b4084401b8066341c00b8009091a044401f8073003614fc38f40339a0e005c00480110076123401f80330a7e006a01fc22d007e157c3b9403b800e00ec11a806a8077001c29f806a807304d468040339a0e08d410340178062005c29f8d0719a2142402f8033008611b2019c031002e14fc28185091a0e334402f80270b4600ec225800908ee04e401c8033028e00541e88044808704dc1054017802e00ee3fd8009003f12340204017802e002423b8007003e1f4c40187b90ffe1bfc15984dd091e17843fc841306c610c40a586770cea175c2e980f6802f005c01d85e1001211dc06087fe807700242478040802f00c42ee800908ee001c02586ff0326123400b87f8806f1724004403583ae0652016cb0d002900a61d4801480130024018401d880e0052004c001002a002401a8a4d000e007400187f90bc2101c40187ff0f7212041b1802901be02d40cb805317561e5200eca4d10061fec1c18015161a2c2c3fd8a4d13761f4c23d8061008e12ec5d68d1300dd0026004801d006a01e2004c02d008600742f081af002a2c041f887f916da1a143398c33001210c2016c157003b00040248043003a) (q (ReplayFast.packedGroup 3 0xe00b8003052e160a001c009002e0104099812f175a00140be800300320052001c01700120104097800d0b6e2eb4099817d000e00440058013015602b407d8a550b5231b427587ed002a2c2c03780090082123c01080030bc211dc0c287fa801b005c01681110022082c0318014800b00dc00b8009026a29c4003803d02622bec0bd8017001204d457d813114e2001c01e804b00561b5a001c629010a005c0048005001e04d401c8c8f05d2000c0138c3509ce013c1bb4005800e0014006806b1a0e14fc06c400d9a0e002424780290a7e0092002cd07010a005c004801b09ca02c45af85c7000a123400e83710efe) (ReplayFast.packedGroup 0 0x2002400f80090b9200c400180050465))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19633 : (runProg 6 (evenMask 217) (s19633,get4 s19633 0) p19633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h52 h63 h64 h82 h94 h96 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u124 Z3291 124) 126) 128)
  have u120 := (R u128 (R u126 (R u124 Z3301 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u3 := (R (R (R (R Z4465 u32 32) u63 63) u96 96) u127 127)
  have u67 := (R (R (R (R Z4466 u32 32) u63 63) u96 96) u127 127)
  have u5 := (R (R (R (R Z4467 u32 32) u63 63) u96 96) u127 127)
  have u69 := (R (R (R (R Z4468 u32 32) u63 63) u96 96) u127 127)
  have u36 := (R (R (R (R (R Z5597 u32 32) u63 63) u96 96) u100 100) u127 127)
  have u48 := (R (R (R (R (R Z5637 u32 32) u63 63) u96 96) u112 112) u127 127)
  have u56 := (R (R (R (R (R Z5651 u32 32) u63 63) u96 96) u120 120) u127 127)
  have u40 := (R u56 (R u48 (R u36 Z2047 36) 48) 56)
  have good : Claims4 f s19633 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5643 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,(R Z7808 u40 40),Z958,Z958⟩,(R u71 Z2022 71),Z3413⟩,⟨⟨(R u7 Z339 7),(R Z6774 u40 40),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1145 7),(R u48 (R u36 Z2253 36) 48),Z3754⟩,⟨⟨Z526,Z6978,Z526,Z526⟩,(R u28 Z1402 28),(R (R Z2607 u118 118) u122 122),Z4849⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z7421 u52 52),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u36 Z1771 36),(R (R Z2872 u120 120) u127 127),(R (R Z5164 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5785 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u28 Z987 28),(R u121 Z2121 121),Z3498⟩,⟨⟨(R u1 Z398 1),(R Z6816 u52 52),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1203 u32 32),(R (R Z2344 u110 110) u125 125),Z3806⟩,⟨⟨(R u28 Z558 28),(R Z7068 u82 82),(R u28 Z558 28),(R u28 Z558 28)⟩,(R u62 Z1510 62),Z2652,(R (R Z4939 u32 32) u96 96)⟩,⟨⟨(R u71 Z742 71),(R (R Z7510 u52 52) u82 82),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R (R u36 Z1839 36) u40 40) u52 52),(R u121 Z2957 121),(R (R Z5284 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z6337,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,Z1053,(R (R Z2183 u110 110) u122 122),Z3566⟩,⟨⟨Z469,Z6884,Z469,Z469⟩,(R u121 Z1277 121),Z2440,Z3868⟩,⟨⟨(R Z596 u92 92),Z7223,(R Z596 u92 92),(R Z596 u92 92)⟩,(R Z1605 u127 127),(R (R Z2715 u100 100) u120 120),Z5013⟩,⟨⟨(R (R Z807 u96 96) u112 112),(R Z7603 u52 52),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,(R Z1920 u69 69),(R u121 Z3060 121),Z5376⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6715,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1087,Z2226,Z3656⟩,⟨⟨Z489,(R Z6903 u82 82),Z489,Z489⟩,(R u28 Z1347 28),(R u57 Z2518 57),Z4768⟩,⟨⟨(R Z646 u69 69),Z7294,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u36 Z1724 36),(R u62 Z2777 62),(R (R Z5089 u32 32) u96 96)⟩,⟨⟨Z882,Z7682,Z882,Z882⟩,(R (R Z1976 u110 110) u118 118),Z3318,(R (R Z5505 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5713,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z968 u67 67),(R Z7826 u40 40),(R Z968 u67 67),(R Z968 u67 67)⟩,(R (R Z2078 u100 100) u112 112),Z3427⟩,⟨⟨(R u71 Z362 71),(R Z6791 u52 52),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1158 71),(R u124 Z2271 124),Z3763⟩,⟨⟨(R Z540 u67 67),(R Z6990 u52 52),(R Z540 u67 67),(R Z540 u67 67)⟩,Z1447,(R (R (R Z2612 u82 82) u118 118) u122 122),Z4862⟩,⟨⟨(R u7 Z713 7),(R Z7456 u40 40),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1803,(R (R Z2876 u120 120) u127 127),(R (R Z5207 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5810 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1006,(R u121 Z2128 121),Z3505⟩,⟨⟨(R u65 Z424 65),(R Z6834 u40 40),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1230 u96 96) u120 120),(R u62 (R u48 Z2351 48) 62),Z3824⟩,⟨⟨(R u28 Z566 28),(R Z7080 u52 52),(R u28 Z566 28),(R u28 Z566 28)⟩,Z1553,Z2658,Z4955⟩,⟨⟨(R u71 Z749 71),(R Z7519 u82 82),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1894 u5 5),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5306 u63 63) u127 127)⟩⟩,⟨⟨⟨Z285,(R (R Z6383 u40 40) u82 82),Z285,Z285⟩,Z1060,(R (R Z2188 u110 110) u122 122),Z3606⟩,⟨⟨Z477,Z6888,Z477,Z477⟩,Z1288,(R (R Z2451 u112 112) u127 127),Z3876⟩,⟨⟨Z609,(R Z7260 u40 40),Z609,Z609⟩,(R u1 Z1672 1),Z2741,(R (R Z5046 u63 63) u127 127)⟩,⟨⟨Z811,(R Z7623 u40 40),Z811,Z811⟩,Z1924,(R u128 (R u124 Z3114 124) 128),(R (R Z5396 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6720,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1123 u82 82) u94 94),Z2235,Z3666⟩,⟨⟨Z493,(R Z6918 u82 82),Z493,Z493⟩,Z1381,(R u121 Z2542 121),Z4789⟩,⟨⟨Z652,(R Z7327 u40 40),Z652,Z652⟩,Z1744,(R u62 (R u56 Z2786 56) 62),(R (R Z5117 u32 32) u96 96)⟩,⟨⟨Z917,(R Z7723 u40 40),Z917,Z917⟩,(R u7 Z1993 7),Z3351,(R (R Z5565 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5739,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z972 28),(R Z7834 u40 40),(R u28 Z972 28),(R u28 Z972 28)⟩,Z2083,Z3446⟩,⟨⟨(R u71 Z366 71),(R (R Z6801 u40 40) u82 82),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1167 71),(R (R Z2290 u100 100) u112 112),Z3780⟩,⟨⟨(R Z545 u67 67),(R Z7017 u40 40),(R Z545 u67 67),(R Z545 u67 67)⟩,Z1490,(R Z2637 u52 52),(R (R Z4882 u63 63) u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z7479 u40 40),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1814 u67 67) u100 100),(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64),(R (R Z5238 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z5834 u63 63) u127 127),Z141,Z141⟩,(R Z1019 u82 82),Z2157,Z3519⟩,⟨⟨(R u65 Z431 65),(R Z6858 u40 40),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1235,(R u62 (R u48 Z2360 48) 62),Z3829⟩,⟨⟨Z577,Z7125,Z577,Z577⟩,(R Z1579 u63 63),Z2662,(R (R Z4983 u32 32) u96 96)⟩,⟨⟨(R u48 Z762 48),(R (R Z7541 u40 40) u82 82),(R u48 Z762 48),(R u48 Z762 48)⟩,Z1899,(R u57 Z3032 57),(R (R Z5342 u32 32) u96 96)⟩⟩,⟨⟨⟨Z290,(R Z6647 u52 52),Z290,Z290⟩,(R Z1074 u69 69),Z2207,Z3613⟩,⟨⟨Z481,Z6893,Z481,Z481⟩,(R u28 Z1302 28),(R u48 Z2461 48),Z3881⟩,⟨⟨(R Z625 u5 5),(R Z7267 u40 40),(R Z625 u5 5),(R Z625 u5 5)⟩,(R u65 Z1695 65),Z2761,(R (R Z5060 u32 32) u96 96)⟩,⟨⟨(R u65 Z849 65),(R Z7655 u40 40),(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1950 u40 40),(R u62 (R u57 Z3131 57) 62),(R (R Z5414 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6733,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R Z1128 u82 82) u94 94) u118 118),Z2239,Z3707⟩,⟨⟨(R Z514 u3 3),(R Z6932 u82 82),(R Z514 u3 3),(R Z514 u3 3)⟩,Z1387,(R u121 Z2550 121),(R (R Z4798 u63 63) u127 127)⟩,⟨⟨Z663,Z7367,Z663,Z663⟩,Z1757,(R u62 Z2792 62),(R (R Z5122 u32 32) u96 96)⟩,⟨⟨(R Z942 u3 3),Z7778,(R Z942 u3 3),(R Z942 u3 3)⟩,(R u71 Z2007 71),Z3357,(R (R Z5603 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5764,Z35,Z35⟩,⟨(R u28 Z978 28),(R (R Z7846 u40 40) u52 52),(R u28 Z978 28),(R u28 Z978 28)⟩,(R u121 Z2112 121),Z3471⟩,⟨⟨(R u71 Z370 71),Z6807,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1174 71),Z2318,Z3786⟩,⟨⟨(R u28 Z552 28),(R Z7054 u82 82),(R u28 Z552 28),(R u28 Z552 28)⟩,(R (R Z1498 u94 94) u125 125),Z2645,(R (R Z4900 u63 63) u127 127)⟩,⟨⟨(R u71 Z733 71),(R (R Z7496 u40 40) u82 82),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u36 Z1820 36),(R u57 Z2946 57),Z5264⟩⟩,⟨⟨⟨Z184,Z6111,Z184,Z184⟩,(R Z1044 u5 5),Z2162,Z3545⟩,⟨⟨Z453,(R Z6874 u40 40),Z453,Z453⟩,(R u121 Z1270 121),Z2401,Z3840⟩,⟨⟨Z587,(R Z7200 u52 52),Z587,Z587⟩,(R (R Z1601 u96 96) u127 127),(R u124 Z2694 124),Z5002⟩,⟨⟨(R Z779 u32 32),Z7579,(R Z779 u32 32),(R Z779 u32 32)⟩,Z1908,(R u124 (R u121 Z3047 121) 124),(R (R (R (R Z5351 u32 32) u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6685 u40 40),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1078,Z2221,Z3647⟩,⟨⟨Z485,Z6897,Z485,Z485⟩,(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R u48 (R Z2480 u40 40) 48) u64 64),Z4743⟩,⟨⟨Z631,(R Z7283 u40 40),Z631,Z631⟩,(R u65 Z1703 65),(R (R Z2769 u118 118) u125 125),(R (R Z5072 u63 63) u127 127)⟩,⟨⟨(R u65 Z856 65),(R Z7668 u40 40),(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z1971 u110 110) u118 118),(R u62 Z3191 62),(R (R Z5463 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z6759 u40 40),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u7 Z1137 7),(R u36 Z2244 36),Z3713⟩,⟨⟨(R Z519 u3 3),(R Z6950 u82 82),(R Z519 u3 3),(R Z519 u3 3)⟩,(R Z1391 u92 92),(R Z2582 u52 52),(R (R Z4832 u32 32) u96 96)⟩,⟨⟨Z689,(R Z7391 u40 40),Z689,Z689⟩,(R Z1761 u100 100),Z2838,Z5144⟩,⟨⟨Z948,(R Z7794 u52 52),Z948,Z948⟩,(R u71 Z2016 71),Z3385,(R (R (R (R Z5616 u32 32) u63 63) u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R Z5646 u32 32) u63 63) u96 96) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z964 u67 67),(R (R Z7810 u40 40) u52 52),(R Z964 u67 67),(R Z964 u67 67)⟩,(R u71 Z2023 71),Z3422⟩,⟨⟨(R u7 Z340 7),Z6775,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1146 7),(R u48 Z2255 48),Z3756⟩,⟨⟨Z529,(R Z6980 u52 52),Z529,Z529⟩,(R u28 Z1408 28),(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R Z4858 u63 63) u127 127)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z7433,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u36 Z1773 36),(R (R Z2873 u120 120) u127 127),(R (R Z5171 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5792,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z993 u52 52),(R u121 Z2123 121),Z3500⟩,⟨⟨(R u65 Z415 65),Z6818,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1209,(R (R Z2345 u110 110) u125 125),Z3809⟩,⟨⟨(R u28 Z560 28),Z7069,(R u28 Z560 28),(R u28 Z560 28)⟩,(R u62 Z1518 62),Z2655,Z4944⟩,⟨⟨(R u71 Z745 71),(R Z7513 u82 82),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R (R u36 Z1844 36) u40 40) u52 52),(R u121 Z2961 121),(R (R Z5291 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),(R Z6341 u52 52),(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,Z1054,(R (R Z2185 u110 110) u122 122),Z3570⟩,⟨⟨Z470,Z6885,Z470,Z470⟩,(R u121 Z1279 121),(R (R Z2448 u112 112) u127 127),Z3873⟩,⟨⟨(R Z597 u92 92),Z7224,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1659,Z2719,Z5015⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z7607 u40 40),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,(R Z1921 u69 69),(R u128 (R u124 Z3102 124) 128),(R (R Z5381 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6716,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1088,Z2230,Z3658⟩,⟨⟨Z490,Z6905,Z490,Z490⟩,(R u28 Z1349 28),(R u121 Z2535 121),(R (R Z4771 u32 32) u96 96)⟩,⟨⟨(R Z647 u69 69),Z7298,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u36 Z1726 36),(R u62 Z2780 62),(R (R Z5102 u32 32) u96 96)⟩,⟨⟨Z885,Z7704,Z885,Z885⟩,Z1977,Z3322,(R (R Z5510 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5716 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z969 u67 67),Z7827,(R Z969 u67 67),(R Z969 u67 67)⟩,(R (R Z2079 u100 100) u120 120),Z3428⟩,⟨⟨(R u71 Z363 71),(R Z6793 u82 82),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1161 71),Z2272,Z3775⟩,⟨⟨(R Z541 u67 67),Z6991,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1461,Z2613,(R (R Z4867 u63 63) u127 127)⟩,⟨⟨(R u7 Z714 7),(R Z7463 u40 40),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1805,(R Z2877 u127 127),(R (R Z5209 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5813 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1015,Z2131,Z3506⟩,⟨⟨(R u65 Z427 65),Z6835,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1232 u96 96) u120 120),(R u62 Z2354 62),Z3826⟩,⟨⟨Z573,(R Z7092 u82 82),Z573,Z573⟩,(R Z1574 u32 32),Z2659,(R (R Z4966 u32 32) u96 96)⟩,⟨⟨(R u71 Z751 71),(R (R Z7520 u52 52) u82 82),(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1895 u5 5),(R u62 (R u57 Z2970 57) 62),(R (R Z5309 u63 63) u127 127)⟩⟩,⟨⟨⟨Z287,(R Z6387 u82 82),Z287,Z287⟩,Z1067,Z2189,Z3609⟩,⟨⟨Z478,Z6889,Z478,Z478⟩,(R u28 Z1291 28),(R (R Z2452 u112 112) u127 127),Z3877⟩,⟨⟨Z615,Z7261,Z615,Z615⟩,(R u65 Z1689 65),Z2744,Z5047⟩,⟨⟨(R u1 Z814 1),Z7627,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1931,(R u124 (R (R Z3121 u92 92) u122 122) 124),Z5403⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z6726 u40 40),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R (R (R Z1124 u82 82) u94 94) u118 118),Z2236,Z3670⟩,⟨⟨Z499,Z6919,Z499,Z499⟩,Z1384,(R u121 Z2544 121),Z4790⟩,⟨⟨Z653,(R Z7330 u52 52),Z653,Z653⟩,Z1746,(R u62 (R u56 Z2787 56) 62),(R (R Z5118 u32 32) u96 96)⟩,⟨⟨Z926,Z7727,Z926,Z926⟩,(R u7 Z1995 7),Z3352,(R (R Z5576 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5749 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,(R Z7843 u40 40),Z973,Z973⟩,(R u57 Z2086 57),Z3447⟩,⟨⟨(R u71 Z367 71),(R Z6802 u82 82),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1169 71),Z2295,Z3782⟩,⟨⟨Z546,(R Z7027 u40 40),Z546,Z546⟩,(R (R Z1495 u94 94) u125 125),Z2640,Z4890⟩,⟨⟨(R u7 Z722 7),(R Z7480 u40 40),(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1815 u67 67) u100 100),(R u57 Z2942 57),(R (R Z5243 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z5856 u63 63) u127 127),(R u36 Z161 36),(R u36 Z161 36)⟩,(R (R Z1020 u82 82) u92 92),Z2159,Z3522⟩,⟨⟨Z436,(R Z6864 u40 40),Z436,Z436⟩,(R u57 Z1239 57),(R u62 (R u48 Z2362 48) 62),Z3830⟩,⟨⟨Z579,(R Z7147 u40 40),Z579,Z579⟩,Z1590,Z2663,(R (R Z4985 u32 32) u96 96)⟩,⟨⟨Z769,(R (R Z7557 u40 40) u82 82),Z769,Z769⟩,Z1902,(R u57 Z3033 57),(R (R Z5344 u32 32) u96 96)⟩⟩,⟨⟨⟨Z291,(R Z6673 u40 40),Z291,Z291⟩,(R Z1075 u69 69),Z2217,Z3620⟩,⟨⟨Z482,Z6894,Z482,Z482⟩,Z1313,(R (R u48 (R Z2475 u40 40) 48) u64 64),Z4734⟩,⟨⟨Z626,(R Z7273 u40 40),Z626,Z626⟩,(R u65 Z1698 65),Z2764,Z5063⟩,⟨⟨(R u65 Z851 65),Z7657,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1951,(R u62 Z3181 62),(R (R (R (R Z5442 u32 32) u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6749,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1129,Z2240,Z3708⟩,⟨⟨(R Z515 u3 3),Z6933,(R Z515 u3 3),(R Z515 u3 3)⟩,(R Z1388 u92 92),(R u121 Z2551 121),(R (R Z4800 u32 32) u96 96)⟩,⟨⟨Z675,(R Z7378 u40 40),Z675,Z675⟩,Z1758,Z2825,(R (R Z5123 u32 32) u96 96)⟩,⟨⟨(R Z943 u3 3),(R Z7785 u52 52),(R Z943 u3 3),(R Z943 u3 3)⟩,(R u71 Z2010 71),Z3375,(R (R (R (R Z5607 u32 32) u63 63) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5767 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z981 28),(R Z7847 u40 40),(R u28 Z981 28),(R u28 Z981 28)⟩,(R u121 Z2115 121),Z3488⟩,⟨⟨Z386,Z6809,Z386,Z386⟩,(R u71 Z1175 71),Z2320,Z3801⟩,⟨⟨(R u28 Z554 28),Z7055,(R u28 Z554 28),(R u28 Z554 28)⟩,(R Z1499 u125 125),Z2646,Z4921⟩,⟨⟨(R u71 Z736 71),(R (R Z7499 u52 52) u82 82),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u36 Z1822 36),(R u57 Z2948 57),(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z6321,(R Z188 u67 67),(R Z188 u67 67)⟩,(R Z1046 u5 5),Z2164,Z3546⟩,⟨⟨Z456,(R Z6875 u40 40),Z456,Z456⟩,(R u121 Z1271 121),(R u48 Z2402 48),Z3854⟩,⟨⟨Z590,(R Z7203 u82 82),Z590,Z590⟩,(R (R Z1602 u96 96) u127 127),Z2696,Z5004⟩,⟨⟨Z795,(R Z7586 u52 52),Z795,Z795⟩,Z1909,(R u124 (R u121 Z3048 121) 124),Z5365⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6689,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1079,Z2222,Z3649⟩,⟨⟨Z486,Z6898,Z486,Z486⟩,(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),Z2507,Z4745⟩,⟨⟨Z632,(R Z7284 u40 40),Z632,Z632⟩,(R u65 Z1704 65),(R (R Z2770 u118 118) u125 125),(R (R Z5075 u32 32) u96 96)⟩,⟨⟨(R Z859 u82 82),(R Z7673 u40 40),(R Z859 u82 82),(R Z859 u82 82)⟩,(R Z1973 u118 118),(R u62 Z3192 62),(R (R Z5472 u63 63) u127 127)⟩⟩,⟨⟨⟨Z334,Z6760,Z334,Z334⟩,(R u7 Z1139 7),(R u48 (R u36 Z2247 36) 48),Z3733⟩,⟨⟨Z520,(R (R Z6954 u40 40) u82 82),Z520,Z520⟩,(R Z1392 u92 92),Z2585,(R (R Z4833 u32 32) u96 96)⟩,⟨⟨(R Z699 u94 94),(R Z7398 u82 82),(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1762 u100 100),(R Z2851 u63 63),(R (R Z5147 u63 63) u127 127)⟩,⟨⟨Z950,(R Z7796 u52 52),Z950,Z950⟩,(R u71 Z2018 71),Z3386,(R (R (R (R Z5624 u32 32) u63 63) u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z5649 u32 32) u63 63) u96 96) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z966 u67 67),(R Z7823 u40 40),(R Z966 u67 67),(R Z966 u67 67)⟩,Z2024,Z3424⟩,⟨⟨(R u7 Z342 7),(R Z6788 u40 40),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1148 7),(R u36 Z2257 36),Z3759⟩,⟨⟨Z535,Z6983,Z535,Z535⟩,(R (R u28 Z1418 28) u60 60),(R (R Z2610 u82 82) u122 122),Z4859⟩,⟨⟨(R u7 Z707 7),(R Z7439 u40 40),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1791 u3 3),(R Z2874 u120 120),(R (R Z5195 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5795 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1002,(R u121 Z2125 121),Z3501⟩,⟨⟨(R u65 Z418 65),(R Z6824 u40 40),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1220,(R (R Z2346 u110 110) u125 125),Z3822⟩,⟨⟨(R u28 Z563 28),Z7073,(R u28 Z563 28),(R u28 Z563 28)⟩,(R u62 Z1519 62),Z2656,Z4946⟩,⟨⟨(R u71 Z746 71),(R (R Z7517 u40 40) u82 82),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1871,(R u121 Z2962 121),Z5299⟩⟩,⟨⟨⟨Z247,Z6345,Z247,Z247⟩,Z1056,(R Z2186 u122 122),Z3582⟩,⟨⟨Z473,Z6886,Z473,Z473⟩,(R u121 Z1280 121),(R Z2449 u112 112),Z3874⟩,⟨⟨(R Z598 u92 92),(R Z7225 u52 52),(R Z598 u92 92),(R Z598 u92 92)⟩,(R u1 Z1663 1),Z2735,(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z7613 u40 40),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,(R Z1922 u69 69),(R u128 (R u124 Z3103 124) 128),Z5384⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z6717 u82 82),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1101,Z2232,Z3663⟩,⟨⟨Z491,Z6906,Z491,Z491⟩,Z1358,(R u121 Z2538 121),Z4774⟩,⟨⟨(R Z650 u69 69),(R Z7302 u40 40),(R Z650 u69 69),(R Z650 u69 69)⟩,Z1729,(R u62 Z2781 62),Z5111⟩,⟨⟨Z887,(R Z7707 u40 40),Z887,Z887⟩,(R u7 Z1990 7),Z3326,(R (R Z5517 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5724 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,(R Z7828 u52 52),Z970,Z970⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3443⟩,⟨⟨(R u71 Z364 71),(R Z6794 u82 82),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1163 71),(R u124 Z2278 124),Z3776⟩,⟨⟨(R Z543 u67 67),(R Z7004 u40 40),(R Z543 u67 67),(R Z543 u67 67)⟩,Z1484,Z2632,(R (R Z4875 u63 63) u127 127)⟩,⟨⟨(R u7 Z716 7),(R Z7469 u40 40),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1808,(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),(R (R Z5222 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5827 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1017 u82 82) u92 92),Z2136,Z3510⟩,⟨⟨(R u65 Z428 65),(R Z6851 u40 40),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1233 u96 96) u120 120),(R u62 Z2356 62),Z3827⟩,⟨⟨Z574,(R Z7105 u52 52),Z574,Z574⟩,(R (R Z1575 u32 32) u63 63),Z2660,(R (R Z4980 u32 32) u96 96)⟩,⟨⟨Z754,(R (R Z7534 u40 40) u82 82),Z754,Z754⟩,(R Z1897 u5 5),(R u62 (R u57 Z2971 57) 62),(R (R Z5327 u32 32) u96 96)⟩⟩,⟨⟨⟨Z288,Z6507,Z288,Z288⟩,(R Z1070 u69 69),Z2194,Z3610⟩,⟨⟨Z479,Z6890,Z479,Z479⟩,(R u28 Z1299 28),(R Z2453 u127 127),Z3878⟩,⟨⟨(R Z620 u5 5),Z7262,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u65 Z1692 65),Z2757,(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R u1 Z817 1),Z7639,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1945 u40 40),(R u62 (R u57 Z3129 57) 62),(R (R Z5407 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6731,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1126 u94 94) u118 118),Z2237,Z3675⟩,⟨⟨Z500,Z6923,Z500,Z500⟩,Z1385,(R u121 Z2547 121),Z4791⟩,⟨⟨Z654,(R Z7338 u40 40),Z654,Z654⟩,Z1755,(R u62 Z2789 62),(R (R Z5119 u32 32) u96 96)⟩,⟨⟨(R Z938 u3 3),(R Z7771 u40 40),(R Z938 u3 3),(R Z938 u3 3)⟩,(R u7 Z1996 7),Z3353,(R (R Z5583 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5757,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z975 28),(R (R Z7844 u40 40) u52 52),(R u28 Z975 28),(R u28 Z975 28)⟩,(R u57 Z2089 57),Z3452⟩,⟨⟨(R u71 Z368 71),(R Z6803 u82 82),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1171 71),Z2310,Z3783⟩,⟨⟨(R u28 Z549 28),Z7031,(R u28 Z549 28),(R u28 Z549 28)⟩,(R (R Z1496 u94 94) u125 125),Z2643,(R (R Z4893 u63 63) u127 127)⟩,⟨⟨(R u7 Z723 7),Z7483,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1816 u67 67) u100 100),(R u57 Z2943 57),(R (R (R (R Z5246 u32 32) u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z162 u3 3),(R (R Z5859 u63 63) u127 127),(R Z162 u3 3),(R Z162 u3 3)⟩,(R (R Z1022 u82 82) u92 92),Z2160,Z3524⟩,⟨⟨Z440,(R Z6869 u40 40),Z440,Z440⟩,(R u121 Z1265 121),(R u62 (R u48 Z2364 48) 62),Z3833⟩,⟨⟨Z581,(R Z7164 u40 40),Z581,Z581⟩,Z1591,Z2664,(R (R Z4987 u32 32) u96 96)⟩,⟨⟨(R u48 Z771 48),(R (R Z7558 u40 40) u82 82),(R u48 Z771 48),(R u48 Z771 48)⟩,Z1903,(R u57 Z3034 57),(R (R Z5346 u32 32) u96 96)⟩⟩,⟨⟨⟨Z292,(R Z6675 u40 40),Z292,Z292⟩,Z1076,Z2219,Z3644⟩,⟨⟨Z483,Z6895,Z483,Z483⟩,(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R u48 Z2477 48) u64 64),Z4735⟩,⟨⟨Z628,Z7274,Z628,Z628⟩,(R u65 Z1700 65),(R (R Z2766 u118 118) u125 125),Z5064⟩,⟨⟨(R u65 Z853 65),(R Z7658 u52 52),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1957,(R u62 Z3182 62),Z5454⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6751,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1132 7),Z2241,Z3710⟩,⟨⟨(R Z517 u3 3),Z6937,(R Z517 u3 3),(R Z517 u3 3)⟩,(R Z1389 u92 92),Z2560,(R (R Z4828 u32 32) u96 96)⟩,⟨⟨Z680,(R Z7383 u40 40),Z680,Z680⟩,(R Z1759 u100 100),(R u56 Z2826 56),(R (R (R (R Z5126 u32 32) u63 63) u96 96) u127 127)⟩,⟨⟨Z945,(R Z7788 u40 40),Z945,Z945⟩,(R u71 Z2012 71),Z3382,(R (R Z5608 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5778 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z982,(R Z7849 u52 52),Z982,Z982⟩,(R u121 Z2117 121),Z3489⟩,⟨⟨Z387,(R Z6813 u40 40),Z387,Z387⟩,Z1182,Z2336,Z3803⟩,⟨⟨Z555,Z7059,Z555,Z555⟩,(R u62 Z1507 62),Z2649,(R (R Z4924 u32 32) u96 96)⟩,⟨⟨(R u71 Z739 71),(R (R Z7507 u40 40) u82 82),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u36 Z1827 36),(R u121 Z2955 121),(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z6323,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,(R Z1049 u5 5),Z2171,Z3547⟩,⟨⟨Z459,(R (R Z6876 u40 40) u52 52),Z459,Z459⟩,(R u121 Z1274 121),(R Z2427 u63 63),Z3861⟩,⟨⟨(R Z593 u92 92),(R Z7204 u82 82),(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R Z1603 u96 96) u127 127),(R u124 Z2701 124),Z5008⟩,⟨⟨(R Z805 u96 96),Z7601,(R Z805 u96 96),(R Z805 u96 96)⟩,Z1914,(R u121 Z3058 121),(R (R Z5372 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z6701 u52 52),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1081,Z2223,Z3651⟩,⟨⟨Z487,(R Z6899 u52 52),Z487,Z487⟩,Z1341,(R u57 Z2509 57),(R (R Z4750 u63 63) u127 127)⟩,⟨⟨Z635,(R (R Z7285 u40 40) u52 52),Z635,Z635⟩,Z1706,(R Z2771 u125 125),Z5078⟩,⟨⟨Z877,Z7674,Z877,Z877⟩,(R (R Z1974 u110 110) u118 118),(R u62 Z3193 62),(R (R Z5487 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6762 u52 52),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1141 7),(R u48 Z2249 48),Z3735⟩,⟨⟨Z522,(R Z6955 u82 82),Z522,Z522⟩,(R u28 Z1396 28),(R Z2586 u52 52),(R (R Z4834 u32 32) u96 96)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z7410 u82 82),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R Z1764 u100 100),Z2863,(R (R Z5156 u63 63) u127 127)⟩,⟨⟨Z952,(R Z7798 u40 40),Z952,Z952⟩,(R u71 Z2019 71),Z3388,(R (R (R (R Z5631 u32 32) u63 63) u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5709,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z967 u67 67),(R (R Z7825 u40 40) u52 52),(R Z967 u67 67),(R Z967 u67 67)⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3425⟩,⟨⟨(R u71 Z361 71),Z6789,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1149 7),(R u48 (R u36 Z2260 36) 48),Z3762⟩,⟨⟨Z538,Z6988,Z538,Z538⟩,(R (R (R u28 Z1419 28) u32 32) u60 60),(R (R (R Z2611 u82 82) u118 118) u122 122),Z4860⟩,⟨⟨(R u7 Z710 7),Z7443,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1802,(R (R Z2875 u120 120) u127 127),Z5198⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5806 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1003,(R u121 Z2126 121),Z3503⟩,⟨⟨(R u65 Z421 65),Z6826,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1229 u96 96),(R Z2347 u125 125),Z3823⟩,⟨⟨(R u28 Z565 28),(R Z7077 u40 40),(R u28 Z565 28),(R u28 Z565 28)⟩,(R u62 Z1520 62),Z2657,(R (R Z4951 u63 63) u127 127)⟩,⟨⟨(R u71 Z748 71),(R Z7518 u82 82),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1879,(R u121 Z2963 121),Z5303⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6359 u82 82),(R Z268 u5 5),(R Z268 u5 5)⟩,Z1058,(R (R Z2187 u110 110) u122 122),Z3586⟩,⟨⟨Z476,(R Z6887 u82 82),Z476,Z476⟩,Z1282,(R (R Z2450 u112 112) u127 127),Z3875⟩,⟨⟨Z599,Z7227,Z599,Z599⟩,(R u1 Z1666 1),Z2740,Z5031⟩,⟨⟨(R (R Z810 u96 96) u112 112),Z7614,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,(R Z1923 u69 69),(R u124 Z3105 124),(R (R Z5389 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z6719,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1105,Z2233,Z3665⟩,⟨⟨Z492,(R Z6912 u40 40),Z492,Z492⟩,Z1379,(R u121 Z2541 121),(R (R Z4783 u63 63) u127 127)⟩,⟨⟨(R Z651 u69 69),(R Z7305 u52 52),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1743,(R u62 (R u56 Z2783 56) 62),(R (R Z5116 u32 32) u96 96)⟩,⟨⟨Z890,(R Z7713 u40 40),Z890,Z890⟩,(R u7 Z1992 7),Z3335,(R (R (R (R Z5520 u32 32) u63 63) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5731 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z971,(R Z7833 u40 40),Z971,Z971⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3445⟩,⟨⟨(R u71 Z365 71),(R Z6795 u82 82),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1165 71),(R u124 Z2284 124),Z3778⟩,⟨⟨(R Z544 u67 67),(R Z7011 u40 40),(R Z544 u67 67),(R Z544 u67 67)⟩,Z1487,(R Z2634 u52 52),Z4878⟩,⟨⟨(R u7 Z719 7),(R Z7474 u40 40),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1813 u67 67) u100 100),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R Z5237 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z5831 u63 63) u127 127),(R Z87 u82 82),(R Z87 u82 82)⟩,(R (R Z1018 u82 82) u92 92),Z2145,Z3517⟩,⟨⟨(R u65 Z430 65),Z6853,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1234 u96 96) u120 120),(R u62 Z2358 62),Z3828⟩,⟨⟨Z576,Z7106,Z576,Z576⟩,(R (R Z1578 u32 32) u63 63),Z2661,(R (R Z4981 u32 32) u96 96)⟩,⟨⟨Z758,(R (R Z7537 u52 52) u82 82),Z758,Z758⟩,Z1898,(R u62 (R u57 Z2972 57) 62),(R (R Z5341 u32 32) u96 96)⟩⟩,⟨⟨⟨Z289,(R Z6633 u40 40),Z289,Z289⟩,(R Z1072 u69 69),Z2198,Z3611⟩,⟨⟨Z480,Z6892,Z480,Z480⟩,(R u28 Z1300 28),(R u48 Z2455 48),Z3879⟩,⟨⟨(R Z621 u5 5),(R Z7263 u52 52),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u65 Z1694 65),Z2758,(R (R Z5053 u63 63) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z7641 u52 52),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1949,(R u62 (R u57 Z3130 57) 62),(R (R Z5411 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6732,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1127 u82 82) u94 94) u118 118),Z2238,Z3677⟩,⟨⟨Z503,(R Z6930 u52 52),Z503,Z503⟩,Z1386,(R u121 Z2548 121),Z4793⟩,⟨⟨Z657,Z7352,Z657,Z657⟩,Z1756,(R u62 Z2790 62),(R (R Z5121 u32 32) u96 96)⟩,⟨⟨(R Z940 u3 3),(R Z7777 u40 40),(R Z940 u3 3),(R Z940 u3 3)⟩,(R u7 Z1997 7),Z3355,(R (R Z5600 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5760 u63 63) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z976,(R Z7845 u40 40),Z976,Z976⟩,(R u57 Z2095 57),Z3469⟩,⟨⟨(R u71 Z369 71),(R (R Z6804 u52 52) u82 82),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1172 71),Z2316,Z3784⟩,⟨⟨Z551,Z7038,Z551,Z551⟩,(R (R Z1497 u94 94) u125 125),Z2644,Z4894⟩,⟨⟨(R u7 Z725 7),(R Z7490 u82 82),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1817 u67 67),(R u57 Z2945 57),Z5262⟩⟩,⟨⟨⟨Z181,(R Z6009 u40 40),Z181,Z181⟩,Z1023,Z2161,Z3534⟩,⟨⟨Z452,Z6870,Z452,Z452⟩,(R u121 Z1268 121),(R u62 Z2365 62),Z3835⟩,⟨⟨Z585,Z7198,Z585,Z585⟩,(R Z1600 u96 96),Z2665,(R (R (R (R Z4990 u32 32) u63 63) u96 96) u127 127)⟩,⟨⟨(R u48 Z773 48),(R Z7561 u82 82),(R u48 Z773 48),(R u48 Z773 48)⟩,Z1905,(R u124 (R u121 Z3046 121) 124),(R (R Z5348 u32 32) u96 96)⟩⟩,⟨⟨⟨Z293,(R (R Z6683 u40 40) u52 52),Z293,Z293⟩,Z1077,Z2220,Z3645⟩,⟨⟨Z484,(R Z6896 u40 40),Z484,Z484⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R u48 (R Z2478 u40 40) 48) u64 64),(R (R Z4738 u32 32) u96 96)⟩,⟨⟨Z629,(R Z7278 u40 40),Z629,Z629⟩,(R u65 Z1701 65),(R (R Z2767 u118 118) u125 125),Z5065⟩,⟨⟨(R u65 Z854 65),(R Z7662 u40 40),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1963,(R u62 Z3183 62),Z5458⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6753,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1135 7),Z2242,Z3712⟩,⟨⟨(R Z518 u3 3),(R Z6944 u52 52),(R Z518 u3 3),(R Z518 u3 3)⟩,(R Z1390 u92 92),(R Z2581 u52 52),(R (R Z4829 u32 32) u96 96)⟩,⟨⟨Z683,(R Z7388 u40 40),Z683,Z683⟩,(R Z1760 u100 100),(R u56 Z2831 56),Z5142⟩,⟨⟨Z947,Z7791,Z947,Z947⟩,(R u71 Z2013 71),Z3384,(R (R Z5609 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5782 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z984 28),Z7850,(R u28 Z984 28),(R u28 Z984 28)⟩,(R u121 Z2119 121),Z3495⟩,⟨⟨(R u1 Z389 1),Z6815,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u56 Z1195 56),(R (R Z2342 u110 110) u125 125),Z3805⟩,⟨⟨(R u28 Z556 28),(R Z7066 u52 52),(R u28 Z556 28),(R u28 Z556 28)⟩,(R u62 Z1509 62),Z2651,Z4927⟩,⟨⟨(R u71 Z740 71),(R Z7508 u82 82),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u36 Z1833 36),(R u121 Z2956 121),Z5281⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),(R Z6331 u40 40),(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,Z1050,Z2177,Z3550⟩,⟨⟨Z466,(R Z6877 u40 40),Z466,Z466⟩,(R u121 Z1276 121),Z2438,Z3866⟩,⟨⟨(R Z595 u92 92),Z7216,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z1604 u96 96) u127 127),(R u124 Z2707 124),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R Z806 u112 112),Z7602,(R Z806 u112 112),(R Z806 u112 112)⟩,(R Z1919 u69 69),(R u121 Z3059 121),Z5374⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6713,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1082,Z2224,Z3653⟩,⟨⟨Z488,Z6900,Z488,Z488⟩,(R u28 Z1346 28),(R u57 Z2512 57),(R (R Z4755 u32 32) u96 96)⟩,⟨⟨Z644,(R Z7293 u82 82),Z644,Z644⟩,Z1712,(R u62 (R u56 Z2774 56) 62),(R (R Z5087 u63 63) u127 127)⟩,⟨⟨Z879,(R Z7679 u40 40),Z879,Z879⟩,(R (R Z1975 u110 110) u118 118),(R (R u62 Z3194 62) u64 64),(R (R Z5502 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6764,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1143 7),(R u36 Z2251 36),Z3739⟩,⟨⟨Z525,(R (R Z6957 u52 52) u82 82),Z525,Z525⟩,(R u28 Z1397 28),Z2589,(R (R (R (R Z4837 u32 32) u63 63) u96 96) u127 127)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z7411,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1765,Z2864,Z5157⟩,⟨⟨Z954,(R Z7801 u52 52),Z954,Z954⟩,(R u71 Z2021 71),Z3390,(R (R (R (R Z5642 u32 32) u63 63) u96 96) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19633 ok19633)
