import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s33226 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10469212171) (lf 792723699068698660) (lf 90117)) (node (lf 126456052375714) (lf 16107601972) (lf 126456052375714) (lf 126456052375714)) (node (lf 98531217821735768159698950) (lf 137998776188950) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098570) (lf 6051198665889813790732) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112710479093893) (lf 8486313007608072929308) (lf 7674728341350577111096) (lf 112710479093893)) (node (lf 103915460010125) (lf 1117018064396517434) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849485) (lf 137999849930790) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986798647) (lf 972854491232124940) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972877333) (lf 12080021544) (lf 5972877333) (lf 5972877333)) (node (lf 34638307680279) (lf 8634103163766457532500) (lf 34638307680279) (lf 34638307680279)) (node (lf 121510330671253) (lf 138003608223814) (lf 121510330671253) (lf 121510330671253)) (node (lf 3440925) (lf 7453205264187376533526) (lf 3440925) (lf 3440925))) (node (node (lf 8117414157133615890572) (lf 8633886968994110799916) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 34638576148527) (lf 1130491476527284232) (lf 34638576148527) (lf 34638576148527)) (node (lf 995415378645057692) (lf 7231844327605877866504) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3375437) (lf 7231862355198526914592) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597603) (lf 1026919677798285323) (lf 6789167522324991524902) (lf 1597603)) (node (lf 57727112224777) (lf 112162400469046) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166948361) (lf 1130517866014703642) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726061) (lf 6051207673089068548108) (lf 15906726061) (lf 15906726061))) (node (node (lf 5435957257) (lf 1144016570402947100) (lf 104460584534078) (lf 5435957257)) (node (lf 7449468967) (lf 119860189937736) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 1130534359763107882) (lf 7449747535) (lf 7449747535)) (node (lf 1941693) (lf 7010456383720266088468) (lf 1941693) (lf 1941693))) (node (node (lf 5973155849) (lf 918844280247222312) (lf 5973155849) (lf 5973155849)) (node (lf 105015642841239) (lf 1144039664039788630) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610110882003) (lf 5460866824533992112136) (lf 122610110882003) (lf 122610110882003)) (node (lf 3244331) (lf 792716002487304214) (lf 3244331) (lf 3244331))) (node (node (lf 1335331) (lf 1117009267363840044) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 1103496267042521096) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 6789149491433807593480) (lf 15772459235) (lf 15772459235)) (node (lf 3408215) (lf 7969759139746015428640) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221601413) (lf 15435874315) (lf 882796793409601574) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 17047142454) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362699776136) (lf 137999447277600) (lf 114362699776136) (lf 114362699776136)) (node (lf 131957436268774) (lf 7969687071156861091852) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 14161240211) (lf 1144030864054321180) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 136355549610056) (lf 12282405043) (lf 12282405043)) (node (lf 131955422757064) (lf 134702523007032) (lf 131955422757064) (lf 131955422757064)) (node (lf 3514795) (lf 7969714097152671875092) (lf 3514795) (lf 3514795))) (node (node (lf 120409073885339) (lf 14227767336) (lf 120409073885339) (lf 120409073885339)) (node (lf 466985) (lf 128658162139236) (lf 466985) (lf 466985)) (node (lf 136903762026697) (lf 6493920521460625080328) (lf 136903762026697) (lf 136903762026697)) (node (lf 3522869) (lf 8191264178321450680342) (lf 3522869) (lf 3522869))) (node (node (lf 1351717) (lf 1117021361991925804) (lf 1351717) (lf 1351717)) (node (lf 42336097181701) (lf 1130496974353940492) (lf 42336097181701) (lf 42336097181701)) (node (lf 125909316706469) (lf 792708305905909768) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539301) (lf 7674701306558673305632) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13422895236) (lf 136349911154716) (lf 7969822198936891752496) (lf 13422895236)) (node (lf 1351106279510458404) (lf 1117009268303364154) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 128657491853515) (lf 1130514568150859812) (lf 128657491853515) (lf 128657491853515)) (node (lf 2056437) (lf 7453232280287582666764) (lf 2056437) (lf 2056437))) (node (node (lf 954848892909928580) (lf 1117018062383251484) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916265447603) (lf 17047322700) (lf 103916265447603) (lf 103916265447603)) (node (lf 14698569923) (lf 1130525565012131902) (lf 14698569923) (lf 14698569923)) (node (lf 3244303) (lf 7969822183543728963604) (lf 3244303) (lf 3244303))) (node (node (lf 86322065875085) (lf 1966120) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911276699) (lf 1117019166726733924) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733373595) (lf 7231799291609604079624) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178821) (lf 6789149501329412243482) (lf 3178821) (lf 3178821))) (node (node (lf 1026915284114751620) (lf 8043735278220454035508) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 1130496974890811412) (lf 125908377247941) (lf 125908377247941)) (node (lf 15973802210) (lf 7674728314962298044424) (lf 15973802210) (lf 15973802210)) (node (lf 3285391) (lf 1071944679627227168) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 100059182333963) (lf 828752496087728164) (lf 155659)) (node (lf 57727112241189) (lf 1117018063993864244) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259987013) (lf 137998776467478) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407411962059) (lf 6789068428839538032652) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112160656171140) (lf 1144013271868014620) (lf 972878680487936056) (lf 112160656171140)) (node (lf 8707655931444491223180) (lf 1144040761672384570) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301325) (lf 1130534359494672422) (lf 121510062301325) (lf 121510062301325)) (node (lf 136905573990584) (lf 5682272796012252938260) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 3825393673) (lf 954863182198259752) (lf 3825393673) (lf 3825393673)) (node (lf 93694038668630720082395158) (lf 136355549708372) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002017000365523092) (lf 1130517869235929162) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178789) (lf 6272631657866327261206) (lf 3178789) (lf 3178789))) (node (node (lf 1826977) (lf 1144014372453400620) (lf 1826977) (lf 1826977)) (node (lf 17114325179) (lf 1130496974085505032) (lf 17114325179) (lf 17114325179)) (node (lf 192420910907470) (lf 720650714149552136) (lf 192420910907470) (lf 192420910907470)) (node (lf 3539277) (lf 7969732118148251156512) (lf 3539277) (lf 3539277)))) (node (node (node (lf 2483101701) (lf 1053944574500093959) (lf 7969786164642314584102) (lf 2483101701)) (node (lf 57728185999369) (lf 8634031089679745056822) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874249) (lf 1130534358689366042) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676941) (lf 675616914617319436) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 112160655638556) (lf 107759119417412) (lf 1204243)) (node (lf 3288703017) (lf 125357748158536) (lf 3288703017) (lf 3288703017)) (node (lf 6375989319) (lf 1130507971886301232) (lf 6375989319) (lf 6375989319)) (node (lf 140204511707358) (lf 7969687075554907602964) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 1269787) (lf 13422362664) (lf 1269787) (lf 1269787)) (node (lf 855785096552530070) (lf 125358956118106) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 999917878962176150) (lf 6272523563778688778248) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3375405) (lf 7453313350578433622038) (lf 3375405) (lf 3375405))) (node (node (lf 3422871587) (lf 119858310889516) (lf 3422871587) (lf 3422871587)) (node (lf 5570650179) (lf 1130525561388253192) (lf 5570650179) (lf 5570650179)) (node (lf 15504007363) (lf 7453232278088559411208) (lf 15504007363) (lf 15504007363)) (node (lf 3440987) (lf 7231916398394055458848) (lf 3440987) (lf 3440987)))) (node (node (node (lf 7231862348606289805445) (lf 2080775) (lf 972868785957175334) (lf 7231862348606289805445)) (node (lf 129205167022243) (lf 1117021362663014454) (lf 129205167022243) (lf 129205167022243)) (node (lf 50032947060803) (lf 1130525562998865952) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507192107185) (lf 7231844329804901122060) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3557007381) (lf 119857237147676) (lf 3557007381) (lf 3557007381)) (node (lf 12550856883) (lf 8412670172889455689804) (lf 12550856883) (lf 12550856883)) (node (lf 5839167571) (lf 1103500668310323256) (lf 5839167571) (lf 5839167571)) (node (lf 3211529) (lf 6789140490831622602772) (lf 3211529) (lf 3211529))) (node (node (lf 120409073868947) (lf 14362001448) (lf 120409073868947) (lf 120409073868947)) (node (lf 136351858475188) (lf 128658296356966) (lf 136351858475188) (lf 136351858475188)) (node (lf 136354006221000) (lf 666607516339306504) (lf 136354006221000) (lf 136354006221000)) (node (lf 3359035) (lf 6272613645666841002010) (lf 3359035) (lf 3359035))) (node (node (lf 55528894341157) (lf 100067638165556) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 1130511268005314572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099004218327990436) (lf 7231952413996934955016) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457383) (lf 7453367399271520305184) (lf 3457383) (lf 3457383)))) (node (node (node (lf 221195) (lf 7527046286976412385308) (lf 7453367408067613327408) (lf 221195)) (node (lf 97318390292645) (lf 1144031965579231290) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 1130525563267301412) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056419) (lf 8191120057635816423436) (lf 2056419) (lf 2056419))) (node (node (lf 954862087519248516) (lf 1117021360918183964) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 99517816152213) (lf 1117021364139409484) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531272257522516036) (lf 134703328313412) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3211543) (lf 7674728321559367811092) (lf 3211543) (lf 3211543))) (node (node (lf 88521223348365) (lf 1053967664244621352) (lf 88521223348365) (lf 88521223348365)) (node (lf 9224227824150619963546) (lf 139654084722788) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 120410684874907) (lf 675614717875765256) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211591) (lf 7453250302382673575962) (lf 3211591) (lf 3211591))) (node (node (lf 1368103) (lf 8634031088580233429044) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 1130511268542185492) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130857387704486) (lf 936823494653034504) (lf 130857387704486) (lf 130857387704486)) (node (lf 3359091) (lf 7453232293481722200100) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548883) (lf 16106455051) (lf 855774093852000292) (lf 548883)) (node (lf 31338833174537) (lf 102266795671606) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453641) (lf 1130494776270176282) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234498250) (lf 7453151215494289850380) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 385041) (lf 8486322014807327686684) (lf 7969930289725995352120) (lf 385041)) (node (lf 3288719403) (lf 139654621249594) (lf 3288719403) (lf 3288719403)) (node (lf 8117504253868195217548) (lf 1130507971483648042) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056379) (lf 6789077440436839301140) (lf 2056379) (lf 2056379))) (node (node (lf 3825475605) (lf 136351656099880) (lf 3825475605) (lf 3825475605)) (node (lf 93696104730989123407757334) (lf 1144034166481567830) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232775720983) (lf 1130525566220091472) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260711) (lf 6494001593950499291158) (lf 3260711) (lf 3260711))) (node (node (lf 1564823) (lf 1116994973712465964) (lf 1564823) (lf 1564823)) (node (lf 4228325409) (lf 1130504670667014152) (lf 4228325409) (lf 4228325409)) (node (lf 17114587355) (lf 6789140484234552836104) (lf 17114587355) (lf 17114587355)) (node (lf 3342673) (lf 6494001599448057430048) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630618117) (lf 1053954470104891403) (lf 828753595599355942) (lf 4630618117)) (node (lf 89464347826477860678565896) (lf 8486484158687564480566) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99135754527527676485877768) (lf 1130496975696117792) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1957999) (lf 6125012663782550487052) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 1144026466007744540) (lf 972888576092618822) (lf 10134659219)) (node (lf 16107577516) (lf 16644636744) (lf 16107577516) (lf 16107577516)) (node (lf 44535388905489) (lf 1130514568956166192) (lf 44535388905489) (lf 44535388905489)) (node (lf 3162371) (lf 6272613642368306118676) (lf 3162371) (lf 3162371))) (node (node (lf 10404368996933625331722) (lf 136352864206888) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1515577) (lf 16644784218) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 7453115184498247565320) (lf 1777753) (lf 1777753)) (node (lf 3178801) (lf 7453367393773962166294) (lf 3178801) (lf 3178801))) (node (node (lf 12013838499) (lf 125355869110316) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 1103463281961631756) (lf 15235326147) (lf 15235326147)) (node (lf 8634112179769926238370) (lf 8781397851398063046664) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277151) (lf 792721502327144480) (lf 3277151) (lf 3277151)))) (node (node (node (lf 581639) (lf 17047617547) (lf 855777392386883626) (lf 581639)) (node (lf 1053944578930204834) (lf 7896107285733515526202) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 99739700883462732043010058) (lf 1130496975964553252) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507124990128) (lf 7969714092754625363980) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 99516339626131) (lf 125354795368476) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824083) (lf 1117010369022967884) (lf 12550824083) (lf 12550824083)) (node (lf 6107586579) (lf 1130534360702631992) (lf 6107586579) (lf 6107586579)) (node (lf 3178765) (lf 747678908983590932) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236557) (lf 14630469672) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 16108044394) (lf 1531963) (lf 1531963)) (node (lf 1558297154224275530) (lf 5682272789415183171592) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522875) (lf 7231844337501482516506) (lf 3522875) (lf 3522875))) (node (node (lf 125905692565667) (lf 109963242962996) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 1130525561656688652) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616135) (lf 828737105206640648) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342697) (lf 909815090625691680) (lf 3342697) (lf 3342697)))) (node (node (node (lf 42333143965709) (lf 8633850931400998748188) (lf 972874282441424944) (lf 42333143965709)) (node (lf 95119232770189) (lf 1144034164602519610) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495239061920104516) (lf 1130496976098770982) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1859763) (lf 7969786150348663422988) (lf 1859763) (lf 1859763))) (node (node (lf 10256777044238822162438) (lf 954857684640038952) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 103915996881045) (lf 119860995244116) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510599237843) (lf 1103500669115629636) (lf 121510599237843) (lf 121510599237843)) (node (lf 3326231) (lf 7453178242589612261398) (lf 3326231) (lf 3326231))) (node (node (lf 121506840682637) (lf 136354877718568) (lf 121506840682637) (lf 121506840682637)) (node (lf 12685107373) (lf 139654084739174) (lf 12685107373) (lf 12685107373)) (node (lf 9224362949183415074970) (lf 7674539163777948139528) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3342663) (lf 855768598575562778) (lf 3342663) (lf 3342663))) (node (node (lf 88859811120682653817520134) (lf 117659824472116) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172895966150788) (lf 1130493676490096662) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139051561) (lf 7674755336560062316552) (lf 57731139051561) (lf 57731139051561)) (node (lf 3506547) (lf 6789167521225479897124) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1335429) (lf 1026915279751708683) (lf 972867685371658276) (lf 1335429)) (node (lf 26940786647049) (lf 1144016572147777590) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933703852101) (lf 1130507970409906202) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224444022773874507946) (lf 666609717644263436) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 3288473613) (lf 7527109337371195686940) (lf 882809985267433534) (lf 3288473613)) (node (lf 3154468903) (lf 116561655005256) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898083468) (lf 1130517867088445482) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007277) (lf 7969669061156398088212) (lf 2007277) (lf 2007277))) (node (node (lf 5973155861) (lf 1026922976333217832) (lf 5973155861) (lf 5973155861)) (node (lf 105015777091751) (lf 16107880534) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 134704670769240) (lf 65426780905495) (lf 65426780905495)) (node (lf 3408169) (lf 747680008495218710) (lf 3408169) (lf 3408169))) (node (node (lf 1318945) (lf 112161729380396) (lf 1318945) (lf 1318945)) (node (lf 3825606689) (lf 1130511267736879112) (lf 3825606689) (lf 3825606689)) (node (lf 6913040483) (lf 7969732104954111623176) (lf 6913040483) (lf 6913040483)) (node (lf 3473749) (lf 7010528447911373914144) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074084997) (lf 14362001419) (lf 8191183122324250886182) (lf 11074084997)) (node (lf 58827831861283) (lf 126456051843126) (lf 58827831861283) (lf 58827831861283)) (node (lf 119310502109321) (lf 1130504672277626912) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192090855) (lf 7231817308207136849932) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10403111059) (lf 8486457122796149047324) (lf 972891875701358672) (lf 10403111059)) (node (lf 1466419) (lf 1080990367828721736) (lf 1466419) (lf 1466419)) (node (lf 1513254010252492816) (lf 1130534360165761072) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3252619) (lf 7231844334202947633172) (lf 3252619) (lf 3252619))) (node (node (lf 12550643867) (lf 13690830888) (lf 12550643867) (lf 12550643867)) (node (lf 3825655849) (lf 1144040763819868250) (lf 3825655849) (lf 3825655849)) (node (lf 5973385289) (lf 5903624711100845686792) (lf 5973385289) (lf 5973385289)) (node (lf 3391797) (lf 999881586957139990) (lf 3391797) (lf 3391797))) (node (node (lf 15235080355) (lf 17047060524) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 1130491476795719692) (lf 1613893) (lf 1613893)) (node (lf 1603338648727339044) (lf 7674611221371986198536) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3391845) (lf 7453313356075991760928) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4899282953) (lf 954848888546983964) (lf 972870984980430890) (lf 4899282953)) (node (lf 26941055131661) (lf 112162668904506) (lf 26941055131661) (lf 26941055131661)) (node (lf 129207314784459) (lf 1103486373316771876) (lf 129207314784459) (lf 129207314784459)) (node (lf 811091) (lf 7453223273088327909388) (lf 811091) (lf 811091))) (node (node (lf 117108525670533) (lf 16644276252) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387139475112869908) (lf 126457528238156) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14295916691) (lf 138001460543550) (lf 14295916691) (lf 14295916691)) (node (lf 3293453) (lf 765693307493105684) (lf 3293453) (lf 3293453))) (node (node (lf 1279039888305635340) (lf 136354072313896) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1414162721943142426) (lf 2081008) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610379350227) (lf 6272568599774962565128) (lf 122610379350227) (lf 122610379350227)) (node (lf 3350935) (lf 7969714100451206758426) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565637) (lf 112162266251316) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713432342661) (lf 1130491477332590612) (lf 112713432342661) (lf 112713432342661)) (node (lf 108203214782563847118798918) (lf 7969849198544423469064) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457387) (lf 7674755349754201849888) (lf 3457387) (lf 3457387)))) (node (node (node (lf 81000833945388945089052676) (lf 7822230220953321111580) (lf 1071953475720249392) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 16107651130) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301387) (lf 1130504672680280102) (lf 121510062301387) (lf 121510062301387)) (node (lf 2007269) (lf 7674674273965792755724) (lf 2007269) (lf 2007269))) (node (node (lf 117659959222418) (lf 136350984929320) (lf 117659959222418) (lf 117659959222418)) (node (lf 9002857884217955877012) (lf 128657088397396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 117112149942421) (lf 138002265882694) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162395) (lf 6493974572352735019030) (lf 3162395) (lf 3162395))) (node (node (lf 8117288054694580748428) (lf 16644964392) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12684992669) (lf 1103463281693196296) (lf 12684992669) (lf 12684992669)) (node (lf 14832853149) (lf 6272613635771236352008) (lf 14832853149) (lf 14832853149)) (node (lf 3162443) (lf 6125057710773940551712) (lf 3162443) (lf 3162443))) (node (node (lf 12215181474) (lf 1117012566435643444) (lf 12215181474) (lf 12215181474)) (node (lf 98530627489893313900199942) (lf 1103483073842315286) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1621353597059530792) (lf 972852293282758664) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3187075) (lf 7969759141945038684196) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 131951864545291) (lf 7969786163542802956324) (lf 155653)) (node (lf 26940786663461) (lf 16644472884) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 1130514567211335702) (lf 1646665) (lf 1646665)) (node (lf 1630363545429098538) (lf 6124985642184786214924) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112711552835717) (lf 8633886960198017777692) (lf 7969876246530466807864) (lf 112711552835717)) (node (lf 130303739076749) (lf 1144039662160740410) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301381) (lf 1130514568285077542) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986667575) (lf 76972793839628) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214780937) (lf 136351521865768) (lf 2214780937) (lf 2214780937)) (node (lf 30239992635415) (lf 1117018066141347924) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834406084) (lf 16442523718) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3473693) (lf 7674566193072293806102) (lf 3473693) (lf 3473693))) (node (node (lf 1319067) (lf 1116991675177533484) (lf 1319067) (lf 1319067)) (node (lf 1432179320012849198) (lf 1103472077786349576) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1826911) (lf 720650711867850760) (lf 1826911) (lf 1826911)) (node (lf 3440973) (lf 738678304516898848) (lf 3440973) (lf 3440973)))) (node (node (node (lf 106663500726404) (lf 131953475354635) (lf 765703203097755686) (lf 106663500726404)) (node (lf 31339370061833) (lf 8412634131997808754742) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729259970569) (lf 1130522264061280282) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177957) (lf 6272568601973985820684) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288604689) (lf 109961632350236) (lf 1071961172301365310) (lf 3288604689)) (node (lf 7449600047) (lf 8486484168583169130568) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 1103483075587145776) (lf 5302214727) (lf 5302214727)) (node (lf 1810621) (lf 7231817312605183361044) (lf 1810621) (lf 1810621))) (node (node (lf 10330573028833030750228) (lf 954873077803057192) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 100617327796375) (lf 1117019165787209814) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 5682227753418909384712) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260715) (lf 7453277321781414592534) (lf 3260715) (lf 3260715))) (node (node (lf 2617548835) (lf 8043744281021662281772) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 1130517864806744072) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 7010510420318724866056) (lf 15369789635) (lf 15369789635)) (node (lf 3424599) (lf 8191120068630932701216) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074183301) (lf 15704342539) (lf 936839987327451174) (lf 11074183301)) (node (lf 102815948431523) (lf 1144039661892304950) (lf 102815948431523) (lf 102815948431523)) (node (lf 118760746287240) (lf 1130514567882424352) (lf 118760746287240) (lf 118760746287240)) (node (lf 139654084813034) (lf 6125039685380314759180) (lf 139654084813034) (lf 139654084813034))) (node (node (lf 7748434236364146507923) (lf 117658213859356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 139654084493384) (lf 12550840499) (lf 12550840499)) (node (lf 16107839692) (lf 138001057890360) (lf 16107839692) (lf 16107839692)) (node (lf 3547567) (lf 720657311219318804) (lf 3547567) (lf 3547567))) (node (node (lf 12550627475) (lf 1026937269984591912) (lf 12550627475) (lf 12550627475)) (node (lf 136901614297269) (lf 16107995236) (lf 136901614297269) (lf 136901614297269)) (node (lf 1117012018962530504) (lf 6789068426640514777096) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3359031) (lf 936831192845123606) (lf 3359031) (lf 3359031))) (node (node (lf 29140078370853) (lf 1144042959756148780) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042054213) (lf 1130500272888872972) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497435301) (lf 7969786148149640167432) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359079) (lf 7969849211738563002400) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13422895236) (lf 139648446038044) (lf 828759095439196208) (lf 13422895236)) (node (lf 11068262641749675245580) (lf 8043744288718243676218) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1053962173263995074) (lf 1103496268921569316) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 2007267) (lf 765688907164893196) (lf 2007267) (lf 2007267))) (node (node (lf 954862087519248530) (lf 1144039660147474460) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101716973740197) (lf 8486529206778466173004) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569875) (lf 134702925938750) (lf 14698569875) (lf 14698569875)) (node (lf 3260687) (lf 7969849205141493235732) (lf 3260687) (lf 3260687))) (node (node (lf 121506572230805) (lf 2031656) (lf 121506572230805) (lf 121506572230805)) (node (lf 105015911211163) (lf 1117021365750022244) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066955) (lf 675614715594063880) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195205) (lf 7453232287984164061210) (lf 3195205) (lf 3195205))) (node (node (lf 1026919682161262724) (lf 116560312827956) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747289221) (lf 1103483073708097556) (lf 117111747289221) (lf 117111747289221)) (node (lf 130857387704486) (lf 7969876220142187741192) (lf 130857387704486) (lf 130857387704486)) (node (lf 3309935) (lf 6494001601647080685604) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286731) (lf 327691) (lf 7453313358275015016484) (lf 286731)) (node (lf 31339370061863) (lf 8634112153373526245428) (lf 31339370061863) (lf 31339370061863)) (node (lf 40136939708425) (lf 1130534358420930582) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962027) (lf 7010429357724455305228) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112161729912964) (lf 7379517370382741323804) (lf 101162049650744) (lf 112161729912964)) (node (lf 8707709976289488486540) (lf 1117021362931449914) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323533) (lf 1103478677137915946) (lf 130306155323533) (lf 130306155323533)) (node (lf 2089211) (lf 5903633724897170210836) (lf 2089211) (lf 2089211))) (node (node (lf 5972877321) (lf 981884780365135912) (lf 5972877321) (lf 5972877321)) (node (lf 93696104730989123407855654) (lf 119861129461846) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834291348) (lf 1130525565817438282) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3309861) (lf 6493992586751244533782) (lf 3309861) (lf 3309861))) (node (node (lf 1269911) (lf 7379535393577343860780) (lf 1269911) (lf 1269911)) (node (lf 17114325175) (lf 1103478674856214536) (lf 17114325175) (lf 17114325175)) (node (lf 1576312102422495310) (lf 6125057697579801018376) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3178833) (lf 738678306798600224) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630585349) (lf 131953878056971) (lf 792724800862027814) (lf 4630585349)) (node (lf 89464347826477860678582308) (lf 1117010367546572854) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 57730333745161) (lf 1103472079396962336) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676909) (lf 7453160222693544607756) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 8412634117704157593628) (lf 7969930296323065118788) (lf 1543675923)) (node (lf 3288670225) (lf 126457259802696) (lf 3288670225) (lf 3288670225)) (node (lf 7449731143) (lf 1103489672657010736) (lf 7449731143) (lf 7449731143)) (node (lf 140204511707326) (lf 693635713455046676) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 32437539397651) (lf 1026930672914726952) (lf 32437539397651) (lf 32437539397651)) (node (lf 828762948696850582) (lf 126458467762266) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 118761685926038) (lf 6493884492663606050824) (lf 118761685926038) (lf 118761685926038)) (node (lf 3457325) (lf 7969822184643240591382) (lf 3457325) (lf 3457325))) (node (node (lf 6644097059) (lf 8486484153190006341676) (lf 6644097059) (lf 6644097059)) (node (lf 6644392003) (lf 134699302060040) (lf 6644392003) (lf 6644392003)) (node (lf 15504007331) (lf 7674593206973476683784) (lf 15504007331) (lf 15504007331)) (node (lf 3473755) (lf 792721500045443104) (lf 3473755) (lf 3473755)))) (node (node (node (lf 73735) (lf 2080779) (lf 792726997603581994) (lf 73735)) (node (lf 102266125508770) (lf 1144042960427237430) (lf 102266125508770) (lf 102266125508770)) (node (lf 58829040083011) (lf 137999447556128) (lf 58829040083011) (lf 58829040083011)) (node (lf 132507191877809) (lf 720652910891106316) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5704491029) (lf 8486484144393913319452) (lf 5704491029) (lf 5704491029)) (node (lf 12282388643) (lf 8634031101774372962380) (lf 12282388643) (lf 12282388643)) (node (lf 6107603027) (lf 1130525564609478712) (lf 6107603027) (lf 6107603027)) (node (lf 3227913) (lf 738671709728833556) (lf 3227913) (lf 3227913))) (node (node (lf 981886983818403986) (lf 1026938369496236072) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 136351858475188) (lf 16108011622) (lf 136351858475188) (lf 136351858475188)) (node (lf 136354006204616) (lf 7674512142180183867400) (lf 136354006204616) (lf 136354006204616)) (node (lf 3391803) (lf 6493974574551758274586) (lf 3391803) (lf 3391803))) (node (node (lf 88255274378863047984037892) (lf 102266661453876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111478853827) (lf 137998105100300) (lf 117111478853827) (lf 117111478853827)) (node (lf 9003074083391570215076) (lf 828737102924939272) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539303) (lf 7674728328156437577760) (lf 3539303) (lf 3539303)))) (node (node (node (lf 352267) (lf 7822194192156302082076) (lf 882802290967740464) (lf 352267)) (node (lf 103915728511147) (lf 119859250413626) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388921869) (lf 134701181108260) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056403) (lf 765688909446594572) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 1144042958682406940) (lf 1237015) (lf 1237015)) (node (lf 103916265447589) (lf 136355549642828) (lf 103916265447589) (lf 103916265447589)) (node (lf 1531272257522515988) (lf 138001863196740) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227927) (lf 882786897804951572) (lf 3227927) (lf 3227927))) (node (node (lf 103914654638229) (lf 131956696973352) (lf 103914654638229) (lf 103914654638229)) (node (lf 9224218816401005428890) (lf 1080992568865276006) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029675210) (lf 5903651732698609958920) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227975) (lf 792718201510559770) (lf 3227975) (lf 3227975))) (node (node (lf 56628540153895) (lf 1080980470881746996) (lf 56628540153895) (lf 56628540153895)) (node (lf 7822338331541218279556) (lf 1130534358286712852) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273498697) (lf 972852292208869384) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391859) (lf 7969741127546529169444) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548899) (lf 17045979147) (lf 7453367401470543560740) (lf 548899)) (node (lf 57728185999399) (lf 8486340043499488362550) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745223) (lf 1130496975293464602) (lf 57730333745223) (lf 57730333745223)) (node (lf 9224444023324234498218) (lf 7674512144379207122956) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 9961593105863934033926) (lf 8633895967397272535068) (lf 936849884542795832) (lf 9961593105863934033926)) (node (lf 3288719399) (lf 112163608428616) (lf 3288719399) (lf 3288719399)) (node (lf 8707800064226900869260) (lf 1130511270018580522) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056429) (lf 7231799298206673846292) (lf 2056429) (lf 2056429))) (node (node (lf 5972959253) (lf 139650190983208) (lf 5972959253) (lf 5972959253)) (node (lf 105015777091763) (lf 125358687682646) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106488855) (lf 134704133898320) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309863) (lf 6789149499130388987926) (lf 3309863) (lf 3309863))) (node (node (lf 1826967) (lf 1144016571476688940) (lf 1826967) (lf 1826967)) (node (lf 4228259873) (lf 1103486371437723656) (lf 4228259873) (lf 4228259873)) (node (lf 17114587351) (lf 7010501413119470108680) (lf 17114587351) (lf 17114587351)) (node (lf 3375445) (lf 6789149504627947126816) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630814725) (lf 131955086163979) (lf 7453313359374526644262) (lf 4630814725)) (node (lf 1400875) (lf 1117012566569861174) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485861384) (lf 1103478676466827296) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13503516619794991923246) (lf 6272586616372495335436) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10403094675) (lf 8043735265026314502172) (lf 972891874627551302) (lf 10403094675)) (node (lf 16107577516) (lf 17047289928) (lf 16107577516) (lf 16107577516)) (node (lf 12396576851988690042896) (lf 1103503966308384816) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3187075) (lf 6493974571253223391252) (lf 3187075) (lf 3187075))) (node (node (lf 10404369013426366930954) (lf 954875276826345512) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 3825655861) (lf 17047437402) (lf 3825655861) (lf 3825655861)) (node (lf 48934106603593) (lf 7674476113383164837896) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211569) (lf 7674728322658879438870) (lf 3211569) (lf 3211569))) (node (node (lf 15235063971) (lf 128654404042796) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 1130484879725854732) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 6494019600652427411464) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 7010591498306157215776) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 774704900767809564) (lf 972870983906541610) (lf 1122313)) (node (lf 128655344099490) (lf 109963645616186) (lf 128655344099490) (lf 128655344099490)) (node (lf 99740291179273090748661770) (lf 1103478676735262756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1085498367919390896) (lf 8191075021639542636556) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 117108525670547) (lf 126454307012636) (lf 117108525670547) (lf 117108525670547)) (node (lf 6863008549520194945170) (lf 119860458373196) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430150867) (lf 1103489673596534846) (lf 14430150867) (lf 14430150867)) (node (lf 3195149) (lf 6494019607249497178132) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 1026940568519524392) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 16644915306) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275482) (lf 5903633718300100444168) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211583) (lf 720660607472500762) (lf 3211583) (lf 3211583))) (node (node (lf 125906229436579) (lf 8486403092794760036404) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182403) (lf 1130534357749841932) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616103) (lf 7231979435594699227144) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359083) (lf 936836688792567840) (lf 3359083) (lf 3359083)))) (node (node (node (lf 42333143932933) (lf 1080958479038251036) (lf 96764003139632) (lf 42333143932933)) (node (lf 130303739125925) (lf 125356808634426) (lf 130303739125925) (lf 130303739125925)) (node (lf 1495239061920104460) (lf 1103478676869480486) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1728691) (lf 792710507210866700) (lf 1728691) (lf 1728691))) (node (node (lf 12282159251) (lf 981879282806915112) (lf 12282159251) (lf 12282159251)) (node (lf 9002857885867424759972) (lf 1117012568583127124) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307530437) (lf 1130525565414785092) (lf 119311307530437) (lf 119311307530437)) (node (lf 3408153) (lf 6051252714582900473878) (lf 3408153) (lf 3408153))) (node (node (lf 103914386137229) (lf 139653412601896) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685107357) (lf 17047683312) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956382669815962) (lf 693629116385280008) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3408201) (lf 882790196339834906) (lf 3408201) (lf 3408201))) (node (node (lf 88859811120685952419553286) (lf 8634040095779488186420) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8412670172896167501956) (lf 1130494776001740822) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1621353597059760200) (lf 909801898499457032) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3539315) (lf 7010528450110397169700) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1597573) (lf 131952938418187) (lf 90166933372964) (lf 1597573)) (node (lf 57727649128485) (lf 109963377180726) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874309) (lf 1130511268944838682) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175177963) (lf 8781316788803793485836) (lf 16175177963) (lf 16175177963))) (node (node (lf 5435957261) (lf 8043618171436002656284) (lf 882809987549134910) (lf 5435957261)) (node (lf 4228243499) (lf 1080980472223924296) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 1130522265135022122) (lf 5436465227) (lf 5436465227)) (node (lf 2007261) (lf 675621314945531924) (lf 2007261) (lf 2007261))) (node (node (lf 3825475593) (lf 131953878057000) (lf 3825475593) (lf 3825475593)) (node (lf 105015777091735) (lf 16644751446) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151174) (lf 138003608305758) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3457321) (lf 6494019608349008805910) (lf 3457321) (lf 3457321))) (node (node (lf 270365) (lf 1117004869317263404) (lf 270365) (lf 270365)) (node (lf 401441) (lf 134699301781512) (lf 401441) (lf 401441)) (node (lf 7181475939) (lf 738665112659066888) (lf 7181475939) (lf 7181475939)) (node (lf 3490133) (lf 765699902281170976) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221568645) (lf 139652338728971) (lf 828753597881057318) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 128655075131446) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311039013001) (lf 1130507970812559392) (lf 119311039013001) (lf 119311039013001)) (node (lf 140203907735787) (lf 693631313126834188) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013723795) (lf 8634031075386093895708) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 1117019164847685704) (lf 3691421747) (lf 3691421747)) (node (lf 132505178579145) (lf 1103486374658949176) (lf 132505178579145) (lf 132505178579145)) (node (lf 3293443) (lf 720657308937617428) (lf 3293443) (lf 3293443))) (node (node (lf 14698127515) (lf 1026932871938015272) (lf 14698127515) (lf 14698127515)) (node (lf 466999) (lf 1117021365078933594) (lf 466999) (lf 466999)) (node (lf 119311441764553) (lf 6051198663690790535176) (lf 119311441764553) (lf 119311441764553)) (node (lf 3424565) (lf 82470351978518) (lf 3424565) (lf 3424565))) (node (node (lf 12013887651) (lf 8486529189186280128556) (lf 12013887651) (lf 12013887651)) (node (lf 42336097181763) (lf 1103472078054785036) (lf 42336097181763) (lf 42336097181763)) (node (lf 13134550210374361710628) (lf 765686710423339016) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3424613) (lf 7969822190140798730272) (lf 3424613) (lf 3424613)))) (node (node (node (lf 79791760605864921497911300) (lf 10469310492) (lf 7231952435987167510576) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 8633995063081749282874) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314768067) (lf 1130507971080994852) (lf 129207314768067) (lf 129207314768067)) (node (lf 811059) (lf 7969732107153134878732) (lf 811059) (lf 811059))) (node (node (lf 117110136348821) (lf 17046929436) (lf 117110136348821) (lf 117110136348821)) (node (lf 11363446580124630417428) (lf 128656551526476) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14698602707) (lf 1130514569895690302) (lf 14698602707) (lf 14698602707)) (node (lf 3326221) (lf 7969786154746709934100) (lf 3326221) (lf 3326221))) (node (node (lf 1279038238836817932) (lf 15301640232) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 103916399648939) (lf 2081016) (lf 103916399648939) (lf 103916399648939)) (node (lf 122610379350219) (lf 6493929528659879837704) (lf 122610379350219) (lf 122610379350219)) (node (lf 3408193) (lf 720660609754202138) (lf 3408193) (lf 3408193))) (node (node (lf 125906229436549) (lf 8412634130898297126964) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377215173) (lf 1103472078591655956) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214782563847118798886) (lf 855758702970912776) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506539) (lf 909815092638990368) (lf 3506539) (lf 3506539)))) (node (node (node (lf 81000834017446539126980612) (lf 8043591149838238384156) (lf 855785091249979448) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 16644522042) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 1103486373450989606) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007253) (lf 7969822179145682452492) (lf 2007253) (lf 2007253))) (node (node (lf 2214780949) (lf 139649519812648) (lf 2214780949) (lf 2214780949)) (node (lf 9002857885867424645268) (lf 16107864148) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510599237829) (lf 134704133701702) (lf 121510599237829) (lf 121510599237829)) (node (lf 3195163) (lf 6789122477532624715798) (lf 3195163) (lf 3195163))) (node (node (lf 8117414157133615939732) (lf 7822230229749414133804) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 851282596235411612) (lf 1130485978969063432) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 14832804045) (lf 6493974564656153624584) (lf 14832804045) (lf 14832804045)) (node (lf 3195211) (lf 6493992592248802672672) (lf 3195211) (lf 3195211))) (node (node (lf 15436406946) (lf 125356405981236) (lf 15436406946) (lf 15436406946)) (node (lf 98531217785703672605851654) (lf 1130504671606538262) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1621353596925313064) (lf 5534689831825006821388) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3219847) (lf 765702103586127908) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 94560953106443) (lf 792723701350400036) (lf 286725)) (node (lf 31338833174565) (lf 17047126068) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120453701) (lf 1130517865746268182) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545428901930) (lf 6272559594774731063308) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112711552966797) (lf 1080962877084827676) (lf 882806689014251576) (lf 112711552966797)) (node (lf 6936768500368374268044) (lf 8634112156672061128762) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 1130525563401519142) (lf 130306155323589) (lf 130306155323589)) (node (lf 16712106200) (lf 909804097522712588) (lf 16712106200) (lf 16712106200))) (node (node (lf 3825475607) (lf 900819985864507432) (lf 3825475607) (lf 3825475607)) (node (lf 34638307581975) (lf 1117019165652992084) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834406036) (lf 16845176902) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3490077) (lf 7969714098252183502870) (lf 3490077) (lf 3490077))) (node (node (lf 1319063) (lf 7896026213243641315372) (lf 1319063) (lf 1319063)) (node (lf 12819325111) (lf 1130493675550572552) (lf 12819325111) (lf 12819325111)) (node (lf 52232909938767) (lf 7674566185375712411656) (lf 52232909938767) (lf 52232909938767)) (node (lf 3457357) (lf 7453223284083444187168) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1089541) (lf 12214255627) (lf 6789194543922755797030) (lf 1089541)) (node (lf 57728186064937) (lf 1117004869988352054) (lf 57728186064937) (lf 57728186064937)) (node (lf 57730333810761) (lf 1130525562596212762) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175177933) (lf 6493929530858903093260) (lf 16175177933) (lf 16175177933))) (node (node (lf 5436088337) (lf 8486403079600620503068) (lf 936856480001867844) (lf 5436088337)) (node (lf 1450033) (lf 1080983770758856776) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 1130504673351368752) (lf 6375989323) (lf 6375989323)) (node (lf 1126034063100707004) (lf 693635711173345300) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 10330573028833030750216) (lf 963880277192015912) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 105015642742935) (lf 136355549724758) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881943) (lf 5903588682303826657288) (lf 122610110881943) (lf 122610110881943)) (node (lf 3309867) (lf 792716004769005590) (lf 3309867) (lf 3309867))) (node (node (lf 2885984291) (lf 117659287601196) (lf 2885984291) (lf 2885984291)) (node (lf 5570601027) (lf 1103500665089097736) (lf 5570601027) (lf 5570601027)) (node (lf 15369789603) (lf 7231871349203642138632) (lf 15369789603) (lf 15369789603)) (node (lf 3490135) (lf 765699904562872352) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221666949) (lf 1966091) (lf 91266445000742) (lf 13221666949)) (node (lf 129204227498147) (lf 1117019163639726134) (lf 129204227498147) (lf 129204227498147)) (node (lf 118761216090248) (lf 1130517866417356832) (lf 118761216090248) (lf 118761216090248)) (node (lf 139654017663206) (lf 6789122472035066576908) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1220629) (lf 8412679153700431380508) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 139654621364296) (lf 12148170915) (lf 12148170915)) (node (lf 16107839688) (lf 1103496270263746616) (lf 16107839688) (lf 16107839688)) (node (lf 3383707) (lf 6272631656766815633428) (lf 3383707) (lf 3383707))) (node (node (lf 14698111123) (lf 136353669611560) (lf 14698111123) (lf 14698111123)) (node (lf 12416630964) (lf 16644866148) (lf 12416630964) (lf 12416630964)) (node (lf 119311374647496) (lf 7010429355525432049672) (lf 119311374647496) (lf 119311374647496)) (node (lf 3408183) (lf 972859989864153110) (lf 3408183) (lf 3408183))) (node (node (lf 55528357437477) (lf 136355549380652) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042086981) (lf 1103483073171226636) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820260036) (lf 792708308187611144) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3408231) (lf 855771897110446112) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1638537) (lf 6641602571436743295004) (lf 855780690921766960) (lf 1638537)) (node (lf 1351104630041640972) (lf 117660227125306) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 128657491845314) (lf 1130517866685792292) (lf 128657491845314) (lf 128657491845314)) (node (lf 2007251) (lf 7453250294686092181516) (lf 2007251) (lf 2007251))) (node (node (lf 954862087049461892) (lf 8634112140179386712092) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973740181) (lf 1117018065604477004) (lf 101716973740181) (lf 101716973740181)) (node (lf 8043744303020015894674) (lf 138001460822078) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293455) (lf 855765300040679444) (lf 3293455) (lf 3293455))) (node (node (lf 103914386186381) (lf 2080808) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227824150620029098) (lf 1144042963514245220) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245066907) (lf 7674521149379438624776) (lf 122610245066907) (lf 122610245066907)) (node (lf 3342661) (lf 6494019610548032061466) (lf 3342661) (lf 3342661))) (node (node (lf 8412526040113556504708) (lf 8412670159695316156468) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 1130504671472320532) (lf 125907840311429) (lf 125907840311429)) (node (lf 15503999142) (lf 882780300735184904) (lf 15503999142) (lf 15503999142)) (node (lf 3342703) (lf 6789149506826970382372) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548875) (lf 125351036780551) (lf 7969822192339821985828) (lf 548875)) (node (lf 26940786663433) (lf 1117021362528796724) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933703852103) (lf 1130491477735243802) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411765419) (lf 7231790286609372577804) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112161730035853) (lf 7822239228152575868956) (lf 1071957873766481976) (lf 112161730035853)) (node (lf 8707709974640019669132) (lf 1144042960695672890) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 1130500274902138922) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056427) (lf 6051207677487115059220) (lf 2056427) (lf 2056427))) (node (node (lf 5973155863) (lf 12214255656) (lf 5973155863) (lf 5973155863)) (node (lf 93696104730989123407855638) (lf 8634058128869695373398) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 138002266128458) (lf 1761367) (lf 1761367)) (node (lf 3162407) (lf 6789140491931134230550) (lf 3162407) (lf 3162407))) (node (node (lf 1564827) (lf 8043618180232095678508) (lf 1564827) (lf 1564827)) (node (lf 139650796044470) (lf 1130500272620437512) (lf 139650796044470) (lf 139650796044470)) (node (lf 140202699612375) (lf 6272631650169745866760) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211601) (lf 8781388857392947822624) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409392645) (lf 13422362635) (lf 7010591501604692099110) (lf 1409392645)) (node (lf 89464347826474012186542088) (lf 1144031965310795830) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 99135754527527676485877828) (lf 1130493677161185312) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906480301) (lf 7674521151578461880332) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812111379) (lf 8633995046589074866204) (lf 936856481612562500) (lf 1812111379)) (node (lf 11215841098488869093392) (lf 128656283091016) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 7449862223) (lf 134701986136112) (lf 7449862223) (lf 7449862223)) (node (lf 140204511576254) (lf 6051252713483388846100) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 50031738724379) (lf 1035937872303685672) (lf 50031738724379) (lf 50031738724379)) (node (lf 855785096552431766) (lf 128657491050586) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122060287959190) (lf 7231754255613330292744) (lf 122060287959190) (lf 122060287959190)) (node (lf 3506477) (lf 828744801788035094) (lf 3506477) (lf 3506477))) (node (node (lf 11208532131) (lf 8634058105779951190060) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 137997836943368) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 7969741112153366380552) (lf 15772442819) (lf 15772442819)) (node (lf 3490139) (lf 7969786161343779700768) (lf 3490139) (lf 3490139)))) (node (node (node (lf 188423) (lf 131956696973323) (lf 7969786166841337839658) (lf 188423)) (node (lf 128654404575394) (lf 136355549462582) (lf 128654404575394) (lf 128654404575394)) (node (lf 58829979623499) (lf 1130534359092019232) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507057660081) (lf 7453205258689818394636) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5704687637) (lf 1117012564825030684) (lf 5704687637) (lf 5704687637)) (node (lf 12282388627) (lf 1117009269511323724) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 134702523285560) (lf 6107619411) (lf 6107619411)) (node (lf 3293449) (lf 6494001592850987663380) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 1053959967663112232) (lf 1286173) (lf 1286173)) (node (lf 16644513974) (lf 16644882534) (lf 16644513974) (lf 16644513974)) (node (lf 1794139) (lf 7969660047360073564168) (lf 1794139) (lf 1794139)) (node (lf 3473723) (lf 6789122479731647971354) (lf 3473723) (lf 3473723))) (node (node (lf 88255274414891845003001860) (lf 1116994974249336884) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907571876035) (lf 1130514566540247052) (lf 125907571876035) (lf 125907571876035)) (node (lf 1099008066820014244) (lf 7674674271766769500168) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3228009) (lf 882793494874718240) (lf 3228009) (lf 3228009)))) (node (node (node (lf 614411) (lf 94568469331996) (lf 909823886718713904) (lf 614411)) (node (lf 97318390292621) (lf 8634058113476532584506) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 137999715991588) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056371) (lf 6789194529629104635916) (lf 2056371) (lf 2056371))) (node (node (lf 5838659603) (lf 139654621003804) (lf 5838659603) (lf 5838659603)) (node (lf 103916265447573) (lf 117661971955796) (lf 103916265447573) (lf 103916265447573)) (node (lf 1531270608053633044) (lf 1130514570298343492) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3277079) (lf 7674755343157132083220) (lf 3277079) (lf 3277079))) (node (node (lf 121506840682645) (lf 136354743484456) (lf 121506840682645) (lf 121506840682645)) (node (lf 9224227823600260169882) (lf 1117021365884239974) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675162) (lf 693629114103578632) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260743) (lf 7453277323980437848090) (lf 3260743) (lf 3260743))) (node (node (lf 88858040197222780681601030) (lf 1117009267900710964) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412634141899923931268) (lf 1130488178931875862) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498665) (lf 74773770584072) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424627) (lf 747687705076613156) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 77978150488493595035746308) (lf 918828887084204043) (lf 882795693897973796) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 8633913996089433210934) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964745) (lf 1130500273828397082) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444023324234301610) (lf 7969660049559096819724) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140957193) (lf 1144014371379658780) (lf 972878681561825336) (lf 1140957193)) (node (lf 4228259887) (lf 1080976074177347656) (lf 4228259887) (lf 4228259887)) (node (lf 8707854109071898132620) (lf 138000118366250) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056413) (lf 7453160227091591118868) (lf 2056413) (lf 2056413))) (node (node (lf 3825377289) (lf 981886979388424232) (lf 3825377289) (lf 3825377289)) (node (lf 101717107957927) (lf 126458199326806) (lf 101717107957927) (lf 101717107957927)) (node (lf 47834326425623) (lf 138002668781648) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326247) (lf 7453232285785140805654) (lf 3326247) (lf 3326247))) (node (node (lf 1827007) (lf 109962706092076) (lf 1827007) (lf 1827007)) (node (lf 516145) (lf 1130507969201946632) (lf 516145) (lf 516145)) (node (lf 139652943790294) (lf 7231862342004387381256) (lf 139652943790294) (lf 139652943790294)) (node (lf 3391829) (lf 747685503771656224) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9463472261) (lf 14227767307) (lf 7674674288259443916838) (lf 9463472261)) (node (lf 58827831877675) (lf 1144034164334084150) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311039013061) (lf 1130500274231050272) (lf 119311039013061) (lf 119311039013061)) (node (lf 1648378493627121710) (lf 6789095450437302304780) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 12013707411) (lf 116558702215196) (lf 114356189265990) (lf 12013707411)) (node (lf 16107577516) (lf 1080989268317077576) (lf 16107577516) (lf 16107577516)) (node (lf 12396576851988690042896) (lf 1130525564072607792) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3195139) (lf 6789122476433113088020) (lf 3195139) (lf 3195139))) (node (node (lf 10404369013426299748362) (lf 963882476215304232) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 31339772813353) (lf 1117018066544001114) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973401685) (lf 5534689829625983565832) (lf 5973401685) (lf 5973401685)) (node (lf 3244337) (lf 909809593067552790) (lf 3244337) (lf 3244337))) (node (node (lf 11476983971) (lf 16107536428) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 1130485979237498892) (lf 15235375299) (lf 15235375299)) (node (lf 57731139018789) (lf 765686708141637640) (lf 57731139018789) (lf 57731139018789)) (node (lf 3514795) (lf 7231952427191074488352) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134925950981) (lf 810733698323644444) (lf 93465468256298) (lf 40134925950981)) (node (lf 1417261) (lf 1144024268997722170) (lf 1417261) (lf 1417261)) (node (lf 99740291233317385788735498) (lf 1130500274499485732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132506990543024) (lf 6272631652368769122316) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 117110136283283) (lf 128653330300956) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 8486484170782192386124) (lf 1482805) (lf 1482805)) (node (lf 14698586323) (lf 1130511271360757822) (lf 14698586323) (lf 14698586323)) (node (lf 3244301) (lf 7453250299084138692628) (lf 3244301) (lf 3244301))) (node (node (lf 18143888187405) (lf 1035947767908483112) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814629418) (lf 17047568490) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224209946) (lf 6051207670890045292552) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244351) (lf 7453205266386399789082) (lf 3244351) (lf 3244351))) (node (node (lf 99517413499013) (lf 8633977045384704884788) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747322053) (lf 1130485979774369812) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273252903) (lf 855758700689211400) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391851) (lf 87967910117408) (lf 3391851) (lf 3391851)))) (node (node (node (lf 42334217805837) (lf 1116987276057215004) (lf 1071953475719970864) (lf 42334217805837)) (node (lf 130303739125901) (lf 126456320278586) (lf 130303739125901) (lf 130303739125901)) (node (lf 1495237412451287052) (lf 1130500274633703462) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1126034062429536434) (lf 7231952416195958210572) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 118209782145171) (lf 11543085096) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857885867424759956) (lf 125358553464916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311307530389) (lf 134703328591940) (lf 119311307530389) (lf 119311307530389)) (node (lf 3490073) (lf 6125039690877872898070) (lf 3490073) (lf 3490073))) (node (node (lf 121506572181645) (lf 131957099675688) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058221) (lf 1103458883646619656) (lf 12685058221) (lf 12685058221)) (node (lf 14832853205) (lf 6051252706886319079432) (lf 14832853205) (lf 14832853205)) (node (lf 3424585) (lf 909811792090808346) (lf 3424585) (lf 3424585))) (node (node (lf 88859811120685952352403462) (lf 119858847760436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630151028807) (lf 1130496975025029142) (lf 56630151028807) (lf 56630151028807)) (node (lf 13282128667113555558440) (lf 7969930263337716285448) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3252619) (lf 7231889378995314442276) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335443) (lf 136350984929287) (lf 909817291662245924) (lf 1335443)) (node (lf 31338833158153) (lf 1144024268729286710) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 137999044624410) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726117) (lf 5682272791614206427148) (lf 15906726117) (lf 15906726117))) (node (node (lf 2214731785) (lf 102265050841116) (lf 909831583300108350) (lf 2214731785)) (node (lf 7449468971) (lf 1117009269242888264) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 1130525563669954602) (lf 5436465223) (lf 5436465223)) (node (lf 2007229) (lf 6125012668180596998164) (lf 2007229) (lf 2007229))) (node (node (lf 5972959241) (lf 136351924568104) (lf 5972959241) (lf 5972959241)) (node (lf 101717107859607) (lf 17047404630) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 1130534363252768862) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3522857) (lf 765694404723032086) (lf 3522857) (lf 3522857))) (node (node (lf 270353) (lf 116559775957036) (lf 270353) (lf 270353)) (node (lf 1441185969377509408) (lf 137997836664840) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 7181492323) (lf 6272640657369000624136) (lf 7181492323) (lf 7181492323)) (node (lf 3539285) (lf 7453250305681208459296) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10000375941) (lf 14630469643) (lf 8781478932684030279718) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 16107618358) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118761216090308) (lf 1130511269347491872) (lf 118761216090308) (lf 118761216090308)) (node (lf 140203907735783) (lf 7453178237092054122508) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161207443) (lf 1080980469271134236) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 1080992566852010056) (lf 3959857203) (lf 3959857203)) (node (lf 131955422757064) (lf 1130507972423172152) (lf 131955422757064) (lf 131955422757064)) (node (lf 3318163) (lf 7453205263087864905748) (lf 3318163) (lf 3318163))) (node (node (lf 102814874558611) (lf 136353132675112) (lf 102814874558611) (lf 102814874558611)) (node (lf 3825639465) (lf 1144042962843156570) (lf 3825639465) (lf 3825639465)) (node (lf 136903762043093) (lf 6124985639985762959368) (lf 136903762043093) (lf 136903762043093)) (node (lf 3473717) (lf 1071939182068809750) (lf 3473717) (lf 3473717))) (node (node (lf 15235113123) (lf 1117018063456993324) (lf 15235113123) (lf 15235113123)) (node (lf 46734412161093) (lf 1130493675819008012) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603336999258325028) (lf 6789194527430081380360) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457381) (lf 828750299346173984) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1122436) (lf 1026906483658653724) (lf 828759093157494832) (lf 1122436)) (node (lf 26941055082509) (lf 1117004870256787514) (lf 26941055082509) (lf 26941055082509)) (node (lf 119860459299010) (lf 1103489671851704356) (lf 119860459299010) (lf 119860459299010)) (node (lf 679987) (lf 738667311682322444) (lf 679987) (lf 679987))) (node (node (lf 117110136283269) (lf 8486529180390187106332) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387137825643986964) (lf 16107798604) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430134467) (lf 1130517868430622782) (lf 14430134467) (lf 14430134467)) (node (lf 3162383) (lf 792714905257377812) (lf 3162383) (lf 3162383))) (node (node (lf 88521223397517) (lf 15435874344) (lf 88521223397517) (lf 88521223397517)) (node (lf 103916399583387) (lf 8634112179761805312100) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610379350171) (lf 6789077433839769534472) (lf 122610379350171) (lf 122610379350171)) (node (lf 3440961) (lf 6789140494130157486106) (lf 3440961) (lf 3440961))) (node (node (lf 810742502000967812) (lf 8633995059783214399540) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111478853765) (lf 1130493676355878932) (lf 117111478853765) (lf 117111478853765)) (node (lf 108203214755541699262988326) (lf 882780298453483528) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3539307) (lf 936836690403262496) (lf 3539307) (lf 3539307)))) (node (node (node (lf 81000834017453136398098442) (lf 98966515908636) (lf 8781505964177399201848) (lf 81000834017453136398098442)) (node (lf 103915728511117) (lf 17047175226) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793849541) (lf 1130507971215212582) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007221) (lf 855760899712466956) (lf 2007221) (lf 2007221))) (node (node (lf 1543675913) (lf 954862082686615592) (lf 1543675913) (lf 1543675913)) (node (lf 1499191) (lf 16644735060) (lf 1499191) (lf 1499191)) (node (lf 121510599237781) (lf 138002668585030) (lf 121510599237781) (lf 121510599237781)) (node (lf 3277083) (lf 7231844335302459260950) (lf 3277083) (lf 3277083))) (node (node (lf 8117414157133615939724) (lf 8043591158634331406380) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564735) (lf 1130488177992351752) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 6789122469836043321352) (lf 14832803997) (lf 14832803997)) (node (lf 3244363) (lf 6789140497428692369440) (lf 3244363) (lf 3244363))) (node (node (lf 126456052375714) (lf 126455917625396) (lf 126456052375714) (lf 126456052375714)) (node (lf 98531217821732469624815622) (lf 1130507970141470742) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 5682263784414951669772) (lf 1925227) (lf 1925227)) (node (lf 3416479) (lf 6789194542823244169252) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548869) (lf 98959536488459) (lf 7010591500505180471332) (lf 548869)) (node (lf 22542605918217) (lf 8634103146174271488052) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964805) (lf 1130525562327777302) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630361895557480490) (lf 6493920523659648335884) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 94568470126724) (lf 1116991674103791644) (lf 936849882932101176) (lf 94568470126724)) (node (lf 8707709976289488486564) (lf 1117019163908161594) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 137999850209318) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712106168) (lf 8781559983183671934988) (lf 16712106168) (lf 16712106168))) (node (node (lf 5972959255) (lf 918834384642424872) (lf 5972959255) (lf 5972959255)) (node (lf 65424633159703) (lf 1117021364676280404) (lf 65424633159703) (lf 65424633159703)) (node (lf 9002984002601856041108) (lf 138004682096710) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3522845) (lf 720658410730946582) (lf 3522845) (lf 3522845))) (node (node (lf 1564833) (lf 8412535047308448284716) (lf 1564833) (lf 1564833)) (node (lf 140200551866551) (lf 1130494775062216712) (lf 140200551866551) (lf 140200551866551)) (node (lf 192420910940238) (lf 7969714090555602108424) (lf 192420910940238) (lf 192420910940238)) (node (lf 3490125) (lf 7674584212968361459744) (lf 3490125) (lf 3490125)))) (node (node (node (lf 872488965) (lf 12482723847) (lf 792724798580326438) (lf 872488965)) (node (lf 57727649128457) (lf 116560447045686) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933703852041) (lf 137999044902938) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177901) (lf 7231799293808627335180) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436219409) (lf 1117002669220233244) (lf 972885277557702724) (lf 5436219409)) (node (lf 3288719401) (lf 1117012567777820744) (lf 3288719401) (lf 3288719401)) (node (lf 7449731147) (lf 1103486374122078256) (lf 7449731147) (lf 7449731147)) (node (lf 140203773386943) (lf 7674539170375017906196) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10330573028833030733832) (lf 981894675969933352) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 855785096552530086) (lf 139654084608086) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 122060287959250) (lf 6051162634893771505672) (lf 122060287959250) (lf 122060287959250)) (node (lf 3326251) (lf 7231952421693516349462) (lf 3326251) (lf 3326251))) (node (node (lf 2886000675) (lf 1144031964639707180) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 1103503963624030216) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 747672309632122888) (lf 15772475619) (lf 15772475619)) (node (lf 3359067) (lf 7010555469509138186272) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221798021) (lf 2031627) (lf 909818391173873702) (lf 13221798021)) (node (lf 129205167038635) (lf 1144040761403949110) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 1103503965234642976) (lf 1663051) (lf 1663051)) (node (lf 132507192107217) (lf 7010483400919983849484) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1946329107) (lf 1117010365801742364) (lf 1946329107) (lf 1946329107)) (node (lf 12148170899) (lf 116561923440716) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 1130517868027969592) (lf 1728595) (lf 1728595)) (node (lf 3178761) (lf 6493992585651732906004) (lf 3178761) (lf 3178761))) (node (node (lf 14698373275) (lf 981902372551442472) (lf 14698373275) (lf 14698373275)) (node (lf 136351858475188) (lf 17047519332) (lf 136351858475188) (lf 136351858475188)) (node (lf 136354006221012) (lf 7231790284410349322248) (lf 136354006221012) (lf 136354006221012)) (node (lf 3522871) (lf 6125039693076896153626) (lf 3522871) (lf 3522871))) (node (node (lf 55528894308389) (lf 7379517383576880857140) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926090784102505085681668) (lf 1130507969470382092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099008066820260004) (lf 7010591485112017682440) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3424615) (lf 882793492593016864) (lf 3424615) (lf 3424615)))) (node (node (node (lf 106507) (lf 7379472334386467536924) (lf 855780693203468336) (lf 106507)) (node (lf 1351106279510409228) (lf 1117010367815008314) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1679437) (lf 1103500666968145956) (lf 1679437) (lf 1679437)) (node (lf 2007219) (lf 7969759128750899150860) (lf 2007219) (lf 2007219))) (node (node (lf 7822230220957683957892) (lf 1144040759659118620) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103915996995749) (lf 1117019165116121164) (lf 103915996995749) (lf 103915996995749)) (node (lf 1744981) (lf 1130534361105285182) (lf 1744981) (lf 1744981)) (node (lf 3326223) (lf 7453367392674450538516) (lf 3326223) (lf 3326223))) (node (node (lf 121506572230797) (lf 1035953265466703912) (lf 121506572230797) (lf 121506572230797)) (node (lf 9224227824150620029082) (lf 136355549839460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245001371) (lf 7969669054559328321544) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162439) (lf 7010528444612839030810) (lf 3162439) (lf 3162439))) (node (node (lf 1026919682631049348) (lf 8486457135990288580660) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125908377182341) (lf 1130507970007253012) (lf 125908377182341) (lf 125908377182341)) (node (lf 15973802150) (lf 909801896486158344) (lf 15973802150) (lf 15973802150)) (node (lf 3482023) (lf 747687702794911780) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286739) (lf 125351036780555) (lf 828752498369429540) (lf 286739)) (node (lf 57727649128487) (lf 1144042960293019700) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874311) (lf 1130493676758532122) (lf 57729796874311) (lf 57729796874311)) (node (lf 129207851638955) (lf 666609715362562060) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 918828892453707908) (lf 100066027552796) (lf 7674755362948341383224) (lf 918828892453707908)) (node (lf 8707709976289488437388) (lf 139654084378682) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132676) (lf 1130504672948715562) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056411) (lf 6493929535256949604372) (lf 2056411) (lf 2056411))) (node (node (lf 2214764553) (lf 1026920777309929512) (lf 2214764553) (lf 2214764553)) (node (lf 93696104703966975552176150) (lf 1117012568717344854) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52232775721031) (lf 1130534361910591562) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227943) (lf 738672806958759958) (lf 3227943) (lf 3227943))) (node (node (lf 1826971) (lf 102266124582956) (lf 1826971) (lf 1826971)) (node (lf 4228325425) (lf 1103483072902791176) (lf 4228325425) (lf 4228325425)) (node (lf 14967070935) (lf 6493992579054663139336) (lf 14967070935) (lf 14967070935)) (node (lf 3244369) (lf 6272640670563140157472) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483134469) (lf 1026932871938015243) (lf 7231952430489609371686) (lf 2483134469)) (node (lf 89464347826477860678582280) (lf 119858981978166) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99135754527523827993837576) (lf 1130494776672829472) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 8855504637150434525356) (lf 5903651734897633214476) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1812127763) (lf 1117004868243521564) (lf 972885278631592004) (lf 1812127763)) (node (lf 1450156) (lf 16107765832) (lf 1450156) (lf 1450156)) (node (lf 1712209) (lf 138000521019440) (lf 1712209) (lf 1712209)) (node (lf 1148555359906676926) (lf 6125039689778361270292) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10404224881745549475850) (lf 131954817695784) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 855784546461073558) (lf 16107913306) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122060220809366) (lf 630578719320277000) (lf 122060220809366) (lf 122060220809366)) (node (lf 3522861) (lf 855766399552307222) (lf 3522861) (lf 3522861))) (node (node (lf 11476967587) (lf 1117012565898772524) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 1130534357481406472) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 747672311913824264) (lf 15772442787) (lf 15772442787)) (node (lf 3539291) (lf 8191147090228696973344) (lf 3539291) (lf 3539291)))) (node (node (node (lf 319495) (lf 131957099675659) (lf 792726999885283370) (lf 319495)) (node (lf 128655344107691) (lf 139654621216822) (lf 128655344107691) (lf 128655344107691)) (node (lf 58829979639883) (lf 1130494776941264932) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507124990160) (lf 7674566187574735667212) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 46732801187861) (lf 1144034162589253660) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 117661435084876) (lf 12550824099) (lf 12550824099)) (node (lf 6107586627) (lf 138001058168888) (lf 6107586627) (lf 6107586627)) (node (lf 3326217) (lf 6789149498030877360148) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236565) (lf 136353803845672) (lf 18143888236565) (lf 18143888236565)) (node (lf 16644513972) (lf 17047535718) (lf 16644513972) (lf 16644513972)) (node (lf 52232909840411) (lf 666607518621007880) (lf 52232909840411) (lf 52232909840411)) (node (lf 3506491) (lf 7010483408616565243930) (lf 3506491) (lf 3506491))) (node (node (lf 99517413499043) (lf 8043681235024925491252) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747289283) (lf 1130517865075179532) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 7969822176946659196936) (lf 1892455) (lf 1892455)) (node (lf 3309929) (lf 8781532972581023940640) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1155085) (lf 8412490002516081475612) (lf 936845484885590064) (lf 1155085)) (node (lf 103915460059301) (lf 1117012566838296634) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388872717) (lf 1130534359360454692) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 7453277316283856453644) (lf 1859795) (lf 1859795))) (node (node (lf 5838921751) (lf 837764092583575592) (lf 5838921751) (lf 5838921751)) (node (lf 101716973625493) (lf 1117010369559838804) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531272257522401300) (lf 1103496271069052996) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293463) (lf 972858890352525332) (lf 3293463) (lf 3293463))) (node (node (lf 103914654638221) (lf 131956831207464) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107381) (lf 136355549855846) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029609626) (lf 7453178234893030866952) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293511) (lf 792718203792261146) (lf 3293511) (lf 3293511))) (node (node (lf 88859811084653856798556166) (lf 1144030865664933940) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 1130491477466808342) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273269289) (lf 1071931485487415304) (lf 57731273269289) (lf 57731273269289)) (node (lf 3473779) (lf 6494019616045590200356) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1204357) (lf 11543085067) (lf 936838887815823396) (lf 1204357)) (node (lf 31339370061861) (lf 1116994974383554614) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729259986953) (lf 1130504671874973722) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224435015574619766954) (lf 8191020978444014092300) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 2214731789) (lf 7379535384781250838556) (lf 1071957873766760504) (lf 2214731789)) (node (lf 7449485359) (lf 1117004871196311624) (lf 7449485359) (lf 7449485359)) (node (lf 8707854107422429315212) (lf 1130514568553513002) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056381) (lf 7674521155976508391444) (lf 2056381) (lf 2056381))) (node (node (lf 5972860937) (lf 12482723880) (lf 5972860937) (lf 5972860937)) (node (lf 101717107957911) (lf 128657222615126) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641372183) (lf 1130534362313244752) (lf 52232641372183) (lf 52232641372183)) (node (lf 3375401) (lf 7969741119849947774998) (lf 3375401) (lf 3375401))) (node (node (lf 999903581619568790) (lf 7822338316140471222316) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 516129) (lf 1103489669972656136) (lf 516129) (lf 516129)) (node (lf 1859683) (lf 738665110377365512) (lf 1859683) (lf 1859683)) (node (lf 3424597) (lf 747685506053357600) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10000343173) (lf 131955623100427) (lf 7969822193439333613606) (lf 10000343173)) (node (lf 58827831894059) (lf 125356540198966) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912455598217) (lf 1103483074513403936) (lf 114912455598217) (lf 114912455598217)) (node (lf 1648378493358686254) (lf 7010456379322219577356) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 14161191059) (lf 8412670146501176623132) (lf 118754235842630) (lf 14161191059)) (node (lf 1966257) (lf 1117018065336041544) (lf 1966257) (lf 1966257)) (node (lf 1513254010252525584) (lf 138000521297968) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3227907) (lf 7010483405318030360596) (lf 3227907) (lf 3227907))) (node (node (lf 10537361555) (lf 981896874993221672) (lf 10537361555) (lf 10537361555)) (node (lf 3825655861) (lf 8634112174264247173210) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 5682263782215928414216) (lf 5973401673) (lf 5973401673)) (node (lf 3375413) (lf 936831191234428950) (lf 3375413) (lf 3375413))) (node (node (lf 12013854883) (lf 16644407340) (lf 12013854883) (lf 12013854883)) (node (lf 1017928978064244931) (lf 1130488178260787212) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1603338648727339076) (lf 7453250292487068925960) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3375461) (lf 828750297064472608) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4899086345) (lf 900805692213231644) (lf 909820590197129258) (lf 4899086345)) (node (lf 26941055131685) (lf 8043699252721969889338) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410282221763) (lf 1103483074781839396) (lf 120410282221763) (lf 120410282221763)) (node (lf 974899) (lf 6789140486433576091660) (lf 974899) (lf 974899))) (node (node (lf 99516339626117) (lf 16107405340) (lf 99516339626117) (lf 99516339626117)) (node (lf 1387139475112869924) (lf 125358016593996) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14295916739) (lf 134702925660222) (lf 14295916739) (lf 14295916739)) (node (lf 3260685) (lf 7969759133148945661972) (lf 3260685) (lf 3260685))) (node (node (lf 1279039888305635348) (lf 1053962166686400552) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1414164371814629402) (lf 2031856) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558295504352788506) (lf 6124994647185017716744) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277119) (lf 7674566195271317061658) (lf 3277119) (lf 3277119))) (node (node (lf 125906229502117) (lf 1117002670830846004) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 1130488178797658132) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808136231) (lf 7674701293364533772296) (lf 61029808136231) (lf 61029808136231)) (node (lf 3441003) (lf 1071944679626948640) (lf 3441003) (lf 3441003)))) (node (node (node (lf 80999653353768227677749252) (lf 1144008873821437980) (lf 972874283515314224) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 128655343566906) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082885) (lf 1103483074916057126) (lf 114912724082885) (lf 114912724082885)) (node (lf 2040053) (lf 7453313345080875483148) (lf 2040053) (lf 2040053))) (node (node (lf 14429905047) (lf 1035922479140667432) (lf 14429905047) (lf 14429905047)) (node (lf 9002839869819446395028) (lf 126458065109076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330785941) (lf 1130534361507938372) (lf 121510330785941) (lf 121510330785941)) (node (lf 3522841) (lf 6272613643467817746454) (lf 3522841) (lf 3522841))) (node (node (lf 6936696433977169445004) (lf 136355146186792) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685058205) (lf 1130480481410842632) (lf 12685058205) (lf 12685058205)) (node (lf 14832853197) (lf 6125039683181291503624) (lf 14832853197) (lf 14832853197)) (node (lf 3490121) (lf 909811794104107034) (lf 3490121) (lf 3490121))) (node (node (lf 127005875298467) (lf 8486484157588052852788) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687899719) (lf 1130500273559961622) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282128667113555558440) (lf 936823496263729160) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3449251) (lf 7453250307880231714852) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597587) (lf 12080021515) (lf 972867686445547556) (lf 1597587)) (node (lf 57728185999397) (lf 7822338321638029361206) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745221) (lf 1130514567479771162) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726093) (lf 5903633720499123699724) (lf 15906726093) (lf 15906726093))) (node (node (lf 3288473609) (lf 8633913981795782049820) (lf 936853181466984510) (lf 3288473609)) (node (lf 4228243495) (lf 117661166649416) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 138000118644778) (lf 6376005711) (lf 6376005711)) (node (lf 1941725) (lf 6789095454835348815892) (lf 1941725) (lf 1941725))) (node (node (lf 5973155873) (lf 139650459451432) (lf 5973155873) (lf 5973155873)) (node (lf 105015642841255) (lf 1117018066275565654) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511405016791359471638) (lf 138004682096744) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195179) (lf 7453250300183650320406) (lf 3195179) (lf 3195179))) (node (node (lf 1319068) (lf 8634031084182186917932) (lf 1319068) (lf 1319068)) (node (lf 1597507) (lf 1130514566271811592) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 6494001586253917896712) (lf 15504023779) (lf 15504023779)) (node (lf 3359063) (lf 7674611234566125731872) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074117765) (lf 15301640203) (lf 855775195645329446) (lf 11074117765)) (node (lf 90068884532267570048622602) (lf 16644489270) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 972891882211803272) (lf 134700912394272) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 140203773485287) (lf 7674539165976971395084) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 12013756563) (lf 1117009266290098204) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 1117021363870974024) (lf 3959873587) (lf 3959873587)) (node (lf 14027423944) (lf 1103489673193881656) (lf 14027423944) (lf 14027423944)) (node (lf 3350935) (lf 7674566191972782178324) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 963886874261880872) (lf 120407060603027) (lf 120407060603027)) (node (lf 466997) (lf 126459138850916) (lf 466997) (lf 466997)) (node (lf 136903762043081) (lf 6272559592575707807752) (lf 136903762043081) (lf 136903762043081)) (node (lf 3506485) (lf 7674755344256643710998) (lf 3506485) (lf 3506485))) (node (node (lf 8338730055520019054755) (lf 1144040760732860460) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505183301) (lf 1130494775330652172) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603338648727093284) (lf 7231916385199915925512) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3506533) (lf 855771894828744736) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13422895236) (lf 1035913683047612444) (lf 7453313364872084783152) (lf 13422895236)) (node (lf 11068262641749675245580) (lf 116560715481146) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 128656552321218) (lf 1130511269615927332) (lf 128656552321218) (lf 128656552321218)) (node (lf 1666396739890462770) (lf 6789149493632830849036) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 810733704834072708) (lf 8634103132980131954716) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1387139475112755220) (lf 16644669516) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14430134419) (lf 1103503967247908926) (lf 14430134419) (lf 14430134419)) (node (lf 3211535) (lf 7010591491709087449108) (lf 3211535) (lf 3211535))) (node (node (lf 121506840682651) (lf 15704342568) (lf 121506840682651) (lf 121506840682651)) (node (lf 105015911276715) (lf 1080990369707769956) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733439179) (lf 7010438362724686807048) (lf 121510733439179) (lf 121510733439179)) (node (lf 3547567) (lf 7453223280784909303834) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682631049378) (lf 1117004869854134324) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907571875973) (lf 1130494775867523092) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526567) (lf 7453367386077380771848) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244399) (lf 972865487422292000) (lf 3244399) (lf 3244399)))) (node (node (node (lf 95118293049477) (lf 8412526031313100505116) (lf 7453367412465659838520) (lf 95118293049477)) (node (lf 130304007577741) (lf 8486529196882861523002) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 1130511269750145062) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798679) (lf 7453340366678639755276) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825393685) (lf 981883680853491752) (lf 3825393685) (lf 3825393685)) (node (lf 31339772698647) (lf 17047388244) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307415701) (lf 134704670638150) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293467) (lf 720658408449245206) (lf 3293467) (lf 3293467))) (node (node (lf 8117414155484147122316) (lf 98967589650476) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228341815) (lf 1103469878763061256) (lf 4228341815) (lf 4228341815)) (node (lf 14832738461) (lf 7010483398720960593928) (lf 14832738461) (lf 14832738461)) (node (lf 3260747) (lf 7010501426313609642016) (lf 3260747) (lf 3260747))) (node (node (lf 15436529831) (lf 128654940913716) (lf 15436529831) (lf 15436529831)) (node (lf 98531217821735768226848774) (lf 1130511268676403222) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076604459) (lf 5903624713299868942348) (lf 61030076604459) (lf 61030076604459)) (node (lf 3383707) (lf 7010555471708161441828) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p33226 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fb28e6c68f0d1a129c2568465032a342a8e5d1cd2396474625591cf820630028e6c06b2391472e10680a3238e47260818bf4a38f069c8b651bb97be2fac192868b0cd246ec0c38b81041a17a462085d712e54716348868d04a606848b651c38d1e1a3423091b108ce009c03c51c18fea1c3a8d9d1b318c146fe101820d170946f612e825918a146ee0c3805d23731a5c34a8035007200dc0c6916b177205f46168bd9181a054c12e820310a546de8a28bb88d971fd43654bdfa2860c945f98bdf030e30ba5efc10301f62e1c8c58bde8dd7013404986eb01e11d263ff8748a36b174c2eb8d04a367095412b914d192d46c6347868d08c22f2c23d8cfc96d717445b551af8146027c5c047338e3e1ccc15651ad829a04c28d5c257177946a664185d719f11b4e3fd86d28e631cc415651a7982246962eb8c1ca2a3197c8a887b6a34700fc04351a18ff61c7a8c1d1830e1d26fe34589bea33f05440498079233b1b743fc86d0a33700d404351998d2e1a5401a803702fd1c3625384ab19f11afe3b880930d7e1b9a35ec70d0e261acc35e86c70ede45fa8cbc6e101251ae604986dd0dc21acc35c86c70ed645fe8bf805aa32b024c1fd86e123271fd43b551918e261ecc3b7518f809e014464051898342094a8c3c1a703dd4526347868d229132961d3851708012f962558cae92eb17fc1d3854f08a90c968a786910d1632940c3838d064a25d45fd8c39230e03ec02e803717c925d64ba839917dd25d607f810517b2462c8c4491b92ea08d448d47338ff61cca652d14f030e32928c6c50d0b29462e01b805c994b3294348868b186a0e34192810517ed46260848b80a30f30e40818b90998731041cc8cc2a30b31241cc8cca8dd71bac8c1c7f50dc146060d6917c999f333c5c882251759333e1118227199d45fe00383faa2fb19a42f081faa2f701a40358c12a2f305a489e5177863207e28bac7e10df945ce34588faa2e31a443468cd1836a094a5f5c6910d160e345f5914f19a20c946058187020a31328acc5cf0801453e348868b06320e325f5d15918de2fac644914f040e45d28a7cc8922e632e48bb914f17d609b4650829900d6013c348868b032a347489d80930dc21ae43879170a2ef2fac0c38c4d013a45d68a28baea2e745646378c8903460634614806922e645b40518187189945ce89d81951a3945b6149804f0d221a2c04986e10d720e3438782fd03d945665f5914f0d221a2c1388279007e328465c806b052206540c881871a3a302c626913b009a028c04986e10d721c3c8b68c8922b245c68a082fd071945661069158a2db06446058187189a06b40fc8319020a33428aad1550e192fae8a78187189a1a5c349916d051a0644605810301f62fac5d7804300b945be3fd86faa2db2f4c8a7916b030e313404b806704aa1a44347868d04d2094c6378021005e0634614815100ee1b4435986f9032a06442328d1d1816343c057854f026145ae34b86930d221a341459169851e459e0d78252a2cb1fe43b35163893a01448b0c0930dba1acc3c584b2a2bf1bec8adc7fb0dbd1dfe37e87e10efd453e0c3914f055e32e28a7d14d1942453c12b8c6f04b22f4c626915b175e06448aec1031815456e01f805ca2b301745d751578dda1c463f08710a2ab1fe43635153807201728a8c7ff0fd1453e345866b032a064468e8c0b1a0e14bc28b89a6a29b1a44346824ea297029468b514988f611828a3c6bd0e25451601a805c8fab1ff43ea41e78e26024c35e86e483bf077c00c81e6a2871a44345831b071945060d381ec8e63024c39887f90db944fe0a6814f02a22fac5e9913d807a021a89dc4a91a0d44e6348868b071944de0d681f8a26b06b40fd51338d2619a433080390076172a898c01b00420772897c03b21a11d1e346868b0c891aae31e86aa8d871b0c3a35121a2421d22344c67b0a7a1a22896c1b7037219d2895c6770a821a12894c12d02ad1ce63fe8738a24f19f4893451b8cfe0fdc28d512785820bd2892d0e70045448e33b84d30a7a036c28247438ffe1d0a890c7ff0e6d447e26584eaa23b15dc352511b81de0c323f6c7ed0cbd446638087978fee1e5a88bc68b0d551e9e33b86868deb1cfc09386c18d821bd2362c6c50f4e15423d6c55306ae1d3e3d687b50e9d44563c991138ffe1e9a888c6770d09443e32f87a90fee1fb23cfc7ff0f3d4436348836706d20b3c126510b8e021cee3fb873aa21313342a95107803a007c2d85105837a0932881c57b0c520f8424751018a6643fe26484e8a1fb005c00f83eaa1f706c40d790eaa1f343ac87bc1af049943d60d7826f049543ce17480b501bd43c68788df5081e37aa878c4251bee104c6f450ef81be00740f150ed855a1c343fc873086d71a441b8836aa1d71a441b54425884a10346f650e986de0b0c17950e7836206cc33a50e58d1a1192871c2ef01bd017e21d805ea1c302dc27244b7893612da86fc43900bd43760c490d2a1b702c407050d98cee1a2286bc68b0d1a1a4454650d58ff21e2a869cb9f0a9e2ea2867c3ad219d434621b805ea19f11dc22e50cd83b6074c01150cb8c5a19ac33290c98afe0de435250c78afe1a92862c1b504951ee63fe87b8a18711342ab50c18cde07e42f250bf89ae136401150bd857e0dfc1aa50bb899a1542115c1eb067208aa216c3f70859) (ReplayFast.packedGroup 6 0x486438987b30dde03c428b8c408e231a3c346869108ca3104010851704a603c461886ed05321c448a0521d99c2061c6245211a41603ac336837d065e484290bcc2503123032908c3050d162902905c10301d602a4347866d0d161a34348866b182230bc0c38189065e31f464292030a9e320c2328c810a5e008428b825318e20d4c53452038d1e1a2c348921106fe29c2871c04321c51cd63658734a3c30094013802b178e478466a50d78d1a1a440d081a721ad47862438088a3b3121c25f4bd9804e2f628d7c5cf0c892f660a880769433191465c40a9830602a450c920b1432060c0c7818d03161a2c3469171242e45645ec84ad093e12a489d86431882336467e864b072632ba8acc66b00d6325428b852f10712f668b88a190306480c50c8183031a062c025868f0d22456408491d9020630e461d921d17b20a6c01380b30126052c36e814d0ff21b4403b825504b6478461651598306014c04e91af012a456461a521f85360a44654521d9772317c5ec5159a376060c345868d013a02846228bb92292456462151e1835a47845de521b8536336290bca190306063c90b520b820630ba904c2a3194145662ff91bd18990806347868d19b6119466c8021073e145c8ac8200a40f145c5345203820630c2636c219044e31b28e3c40b07f528660c5818f180e48140c68bfd01522fcc8b88bf50536060c5f7809d009601ac04986e50f661f8c37087f50ed61b743fc86c723761a3c3468a1922fe302c2ff8c0308ca008431b91898b9e07ea8bfc04b0d161a3432285cf1802302420b917e9433062c8e3818b031e301c902818d17fa02a45f9917117ea0a6c0c18bef013a012c03580930dca1ecc3f186dd0ff21e2c345868d14322fc40d681fb0b9e18dc60586431812192c6008c05082e12e250cc18b04423022054d1bb0306063c0c6818b00961a3c336868b0d2207a4197920324162fbc5fe8c07013a0a7c902921b240e48240498bb50dba1b7c37080270ff21fec3fa86d10d6a1c3c8c4820717e247ac5fa81a70152052c0a68077046a28628c4c68d0d2245040f6918917e9486e0c5818d24162ff40c18bef07262fda90cc68d0d2245040f691891861485e0818c48a42b12b489d520ba416480c0c5818d0cda07a419789138d16244a8c1d18303e5484e2f28644a4231a3c3458a34a4170854905520f8dc61f843ab520d986247ac616520b8306040c6255203a406060c0c6818b17de2ff4905839323fd482e0c5818f180e48140c68bfd053e060c5f7809d2376012c347868b0d1a1a4490380930dba1fe43689209176a009c8ec8bd50166052c0a6807900ee119c12a8461229a300c5fa846b0bfe30148de8c0a8897095415740a98316060c5f7868f0d1a007c05480b308ca00545ea8c030896055403c52098316060c5f78c5f021e2f52903c06b00ce2fd48fa8bb4a40b12a460052038306063418281031875480628b8cd8a3ff32a41828bf6a2b70054049915b0d691c963d9872498ab1a343488c5522ce32328fed1fd185147ae0d791eaa3fb0d4c65051fb88ca32c28fcc1af051547de37383ff0ee31d643b851f58d1a1a44136824ea33b467404951f3835e07728f8c6df0125457e1a9809322be04ba86ac0930972435436e51ef991a0d4c65451ed879a43328f5c68d0d2209a412851d981fa47628bbc1ad22ed47a604e8095186a30b48e68bb8a3cf1b2c36a51e586a608ea8f1c06b0475478634b86950d1e1a4400b8043007e052c8efc1830301477634b86930d1a1a448edc25305191d2e3fe874a8e471f8439151d9821e2fba8ebcc4b020630228eac7910eb21b6a36cc7250f661b628e9c279055d473613c91a293d300ec0314883a39a27a40658882a39b032406688baa3971c9400a87b30d751c6e3f3871aa38f2fdc1138c08a38b06040a551bf8fc21b8a8dec64b0c8546ee345868d16a946e637280928f2b1ff43ca51b3857a0b628c2c2bd06ad45ce2328cdaa1af094c6484a4ba1ae0dfc345868d1495434e15e82d6998746c466d4c5f8d1e1a44059816102952f7e243808a91e3304c2ff8c1e8557434c5be42a791e245343458691031a06440ca818722f60e3417e8cc3230a23ec25482a705562f7c5fd8c170a2e02bc3754bdf844a0e646254bdd82062e22478c2a511e22f7a5ebc1ad177926fe4df8bd71766053c5db4bd782aa05445eb49bf97b230340a98bb891e326fc14b8187054a1a5c34a86610cd6017401a8037007200ec8dc818d032205f428480a317ba080c4784bdd97ba03ec5f848f1a29a317c42988f101962f828b6c6550c8526fe0c8914d052e061c8d7916d137e317a8b6cb8921db47246184c5f8526013c345868d0c8a173c8769186977b0bbc0ee49bf841a46fa14bc2a5052d1ace049915b0e3d0a5e5f58bdf009e0a5c8dd80a322da47144df806d01261b7435986d12366009401a8039007645ac8a691ab22e6080c5de8c5f08da01ea8d5d1bd23562f028d9c05d22d926fe8b68bdf064a19a42f48beb0d1e1a3402e801b006a00e48b591b5137e11948d951c5895a12ac0ca8d00a2db46ec5f58bdf228647148b684ab173945b65f58bdf228646ec8e280a322da2e2403591c7237f083c5d6516d8d221a34127825322d609c40d091bf031a45b40348b7ca38b028c348868d041a472c1298021031a47348e280690206)) (q (ReplayFast.packedGroup 6 0x128c642873098ab1a4c02a86550d2e45c4667828b2292219c0cc829118aa065465e4c5580aa02a48b8917b009631546808d0b09461cc2667c867054e32f61c98c6d99c2064c49bc10317f9219e0cc805522e202a434b86950d1e1a4c3468c6d093e12942548937192a195467c8d0508c2452486791b1097605f41458ceb02a20964211886698db1a4c636865098df32f462d4c6d8b060664054805522e245ec0258c5518da065c6428c6f07260e6465eccbd191f0c7489b4c85a43e0a546484c6f8e620e4c648825718b531b602a914f00aa160c0c8819918aa45c463682910732323a636c0a900aa45c48bd804b01261b7437087f90fea1b1c3b5810322fd315602a80a900a631b46679137063a0c640cb4bd3a2f6304c0d3875a926f12a460e47fd813e028461a864b188901561d4805485ff12a466c405585fe064402a86bb8d760a841518c7c8d77322414f8ce680ab1ff417f818503221aec054804b0d1a1a4402a8c89185231346738d1d227601a404986dd0ff21b1c38489371942094c12781a1035e0954637820700521d6c02d81cb0bd6347a49bc0a9185201a4025913b01261b7c3fd871f0df61a3c3468353034e08ec12a913f025e04cc001854f1a1e11842328d0708ce0eb48cf8cf717a6102c8a491631a2d01563fe82ff03221aec0548055190a33846128937193a0d4c62a84ab1a01315649b8c9d034e02a4612806900961a3c34680930dbe1b843fd87f50e3e1dac12085ff1a161194680839f075a175c5ecd1c719e524de0548c2500d2012c347868d0d22094c01081a1035e11946348d0b040e129c3ad85d71a0101563fe82ff030a064402584ad17b201548c3806901261b843fa876b126e31546178c7d072631d262ad1d1234e08341038c54a3a306440c2868d0d2206840d190d704a631548e1c3931861469e256804b00d2024c37087f50e1e06440c2875b03da175c17e8cd9234e310c2a79202a34f0e4c90191a58a9e32c28c3c2ff03220614054918680ab0bfc0c8818517b202a402a9187983230341c98c1497b312b43fe80a900961a3c3468bd9237630448c3917b11e2024c23286e1234e30741cf83ad0fea306c3b591c6a30f02a4025868d0d22094c8fa91eb03422edc6078067040e46943ad4bd9895a1ff417f818500961a34348806901261b8437187f50fc21dac38787b100aa24dc5ec8c2f188630c4906854f04a6081c2c5801d2432143417e80f897b312b43fe804b00d2024c37087f50ed6015449b86e30fc21ec436e87f90da21a3434885870a9e325c12791f504aa2f645e64c7f8a9e161a5e5c68f0d16325c2a78b38926f012c347868d0d221194010839f075a094c6498c7123c2325202ac4ad0ffa012c03480930dc21fd4387876b0dba1fe436882ff030a0644347868d126e11842328467073e47441d684af229247fc63f8055179605448e14c7f80d231fc5df802b02a201e202ac0690096175c8c383fb00aa102c8cf8bc8a3ff012c6178c41187a47862eb91c6a3a30bfc0c2868d0d1e0644256804b00d2024c49b846108ce1b743fc878b0d161a448e8835314f9474666e8cd9082212ca49bc68f0d161a343898397120e336a389c68f0d1a1a443898c3a8ffb0bfc0c281910d7602a4347868d0d22027404f80950142303461d8c49189a30d45dc8c4523ea4524618871398860d4c2ff854f14d90bfe17f80a917da1aec603868f0d1a1a443898bf504a600842328c030a9e2fcc0d78bf1040e25423adc1e703dd1c4e17f86bb180e48145f9871101522fb4034804b0d161a3414c87fd1816191432185cf0eb607bc38987b30dca024c48fc09f01422fdc3258c048ffb0bfc5f982990d76301c90280a917da1a3c345868d0ffa300c483c54f0bfe2cf23fec71101522fb4034804b0d1e1a3423084651802119c00f801b073e0eb42eb8bff0056102c1fd87670ed21dac3fc87fb0fea1d8435a86e1078e005404984e7015a027404a8bd517de2ed40b480e08d770bfc0c98bf30d761d6e10a8c088d770bfc0c98bf3032a2ff40c48bef0cd21a2c34686bb0e2202a45f68069053e0274025875b0e261ecc37291d101251d6e14f868b0d2207b41bf891e8e231a3434881a1034e094c5fa46bba426302a1d5d20f01250ea6346868b0c8a0c1e33485e485ff040c054921106060bfc60c818718190c0e0c4819518750bfe908920b02060bfc10a8ce5030e312a17fc0eb0206484490e920b0d2a1a3c336868b0d261a343488711065e241c17f829305320a848ff8c9119ce094c8fa864300422f1c325846519ba125466d846b0a9e24da17fd0d700d2012c345868d05fe3374050849f01261b843fa870f075607ba17fc90705fe0c1c18190d7015e012c35d81ef0e261ecc3b7875b19b612942a783a88eb71a3c346846519b20e7c28b84a908011aee345868d0757173c3228ce70ba633921d4c06900961b9435d86ff012604c404f814d23c20e7400a875b07520eac3f5c7fd0fd6197a483d0d7015e012c48381ed0e261ecc377920101e1241e34a868f0d161a4c346869105260a641508ca91922339c12991f50c8600845e3864b08ca337424a8cdb08d6241a388c0af2416040c02586950d1e1a2c349868d0d22061c1c682fd0e22310c2a7922105260a641508c35186231348fa86431772192c622849508d624da910c04b015e) (ReplayFast.packedGroup 6 0x173c0fd81a1089608ea5eec66b0b0614bc347868b0d2229c4534854f0a2e300a5ecc05522e202a4478d1bb11e230a25e4c91b18fe327248dc05522e2246a546c68f0d16153c467458b830a06245fa8c9d0a2e153c2c5490785364822376c395070202a402a917122f6012c347868d088e118423284772292119c3768ca119260a8c44b80928ddb0e7c00d801f00420e54054805522e245ec025829b01261bb444b8c1b17920d4c0138907233e061461e49078b061a2c348866b0a5e481c5ff48978dc21fd43b5839f0042012c205918907f51bb6054805522e245ec1ca804b0536024c37087f50ed61bb40c49189120d1bb6054805522e245ec1ca804b0536024c36e87f90ec21b4434b869502fa1bb461e8bb90056102c1e3807909ce03844df46ed85360e54054805522e245ec02588970326309467986ed17a1225e14d8395015201548b8917b0096040c5ff8bb517da1bb6015919e872b0e0425584a91a3a06240c9915d18990e0617f868b0d1a190c3258381095212746888189032631140818c0487030bfc346868b0c86192c32285cf00aa02a48b8917b00961a3c44b8381193e345414d841101262a3437084b50fea119c3b5846107f60e9c6864381912e0bfc346868b0c86192c32285cf015201548b8917b00961a3c20b8a8d072a2f641c083ff07f6145c1cf83a708ca300c0c28c42870345ec347868b0d1a1a443b5876d0fea1f8437086ed01260a6c6188c131932061425a8bf508ce02bc28b846101e2325c1c0854f14e12f66025805522e202a48bd868b0d1a19142e78897082e2f740c48bd919392f761ca804b00aa45c4054917b0d161a3432285cf112e105c6188bd98536024c373877117b10e56025805522e202a48bd868b0d1a19142e78897082e0e545ec876b0fea1b84049829b17b92f66025868f0d160ffc1fd850d074e165448343958332012c02a9171015245ec345868d0c8a173c44b8417151a0df417f86430c96160c0cb84b919320a6c1ca8221045231946478cc6951b1a3c346878f0f221fd43ac876b0dce0fec049839f074e0a6c2328c96912f1a3434586450b9e0154054917122f61a443358897237630646098c27229e06440ca8417182e14bc5f68c250452145c1ca823714c9225e44b8ce5030e06448eb489785fe1a3434586430c9619142e780a900aa45c48bd804b0d1e105c44b898b151a30ec66e818517fa02bc28b83ff0ece1da43fc87fb0f161bec25a846708c2336c2a791ad033d2a3602a914f030e28660c88993987204245f7498b8606487244bc8970b0606546364897882e0bfc346868b0c86192c32285cf0096262c0c88103112d262e347868d19ba12e43c787f50ed60fec1cf83a722e5225e0cc80550152065c398d14f0733046c5fd42ff85fe0e646548187032230d40818bf6873301548b882ff191a02a460a86970d2a1a3c34586930d1a1a441a9839917ca32e43218655196e32bc20b84a9094632d4658818908c2452461a84bb02fa2f0c0a8889687330bfc1cc8cae8d7317fc5464399815201548b8917b05fe323414d804b01261b843fa876b0d1e1a3465b841707320fec1cf83a723f50e66345868d0b9e174450c4325804207e217fc0a900aa45c48bd804b0d1e1a2c349868d07320bfc32286430b9e19542578325052a264c0c281890d72024c37087f50ed61cc44c58d1b1812329428b8d0d08020e7c232498b844e105c1ca4731815201548b8917b052a012c04986df0ff61bec60e8d01192a30046828353015e089c09a87310a9e09648d88cf88d731a4c32a84af00aa45c405486970d1e1a3434886b9183a340464a8d05094a0d4c67c84612362452486784bb04b20a2c675842313151ae6349865500aa45c405486970d1e1a3434884a90946485c64e8d1b1a160d4c20b8461229212ec5e8828b0d71264e19282950d1a1a2c17f86430d26015432a86450b9e0e64054917122f61a5c3478691181a30c46258c4106a6089c20b83950946310c230914909760a2c5dc86b984b2262a1cac04b0d710c9617f80550d161a3432285cf073202a48b8917b00960c0c1928c311876312c6208c490522064420b84a917de024c28b91f6864b0e6418182ff00aa1a2c34686450b9e02a48b8917b009606140c38bfd190a339466c8ce1082e145c25486bf07fd0bfe02580a900aa0e641929171190a0e5417f490780961a3c3468d0b08ca34041cf83ad17b121ce12b899285ff45c48bd868f0d161a341818c3b1832339c6488ce1030a2ff4057890704030bfc04986e10fea1dac10082fd19b2145c375486780aa45c464880a922f6012c347868d0052069400a823d073e17fc8b9439980aa219c19288730731246e0c991c890e745c4346869107260aa448d8c90873301548b8868d0d16219c3218325190a1a5c0cc80a90d2a1a4c1c98399183201bc0a8817d051621ca1ccc39319ce0e6425084a70956330a1ccc399072602a402a917122f6012c398821918de24da386c70d1a0e128c6874bd799c2064c5fe486790ce315412a8cbd04ae09645eb4cf78dba024a5ebc05502362f5c0c98c69191e332a667d14919b52f5e081810f02362ed45f88bd517f600fc5eb4cbd80aa219c8b88bdd80a632740c98bdd17e9315634980550caa219c054917122f6012c34b8ccf0516452462a8c9d193e325464b8195044e))) (q (q (ReplayFast.packedGroup 6 0x6242a78d00812308ec0c48187030a04ac050809500aa45c4347868b0d220e0404882ff040211261a98a70840319ac297868f0d1a33845fe8ce719ba2f1c28b914904022c3217fc66b0a5e1a3c345858a812319ac11d8189030a14bc0c3812b0142025404f805522e21124376871306a61ff417f854f012232d23fec7fd17a2452468847fd8d161a4490342ff97ba342a048c05522e204ac04a80a10476062422481870e260d4c0c286ed015e0e0404880a922f60e9c2a78d1d17a217fc17f91d318d11c4e6708cdd178e153c66746ed90ce2ed48a48c04889332745e08c990a9e452464b43818cd608ec0c481850a5e061c09580a1013e01548b8868f0d161a343488643123e0e0422486ed0c9647bc3718cb48ddb1a3c3488cdd1a220d4c371c51714c5112602a91710256027c050868d0d16190c1c0823b0312061c04a86e319ba0d4c22446e38c962f0c65a91492349112611d818502561a343458643123e19ac0c4852f01420254029868f0d2234445e78d150a9e145c20b8d0914a2118423f8440870332343258c98847704ac04e80550476453c50c423b8256027404a8bb9014231148a48c4300aa45c4618823b189a17fc347868d0d2230ec1c08353074629b461e8449090e296a1c0c12b013a02545dc80a1188a4524621805522e230c411d8c4d0bfe027c61a8091015245ec34b86950cda30ec38983531892064c5f780af05fe47a4616817b035a09e401f9137177a0ca217fc04b005206948e58240847704ac04e868b0d1a1ff4321412b815204ac60e812b05fe02a402a917122f6012c371823b030a061c0c486ed0702024c36f87fb0df61d5e6008c9519b202bc1a981348e630d4c66c46e78dce024a371c12b05fe02a402a917122f6012c11d818703123364376838101261b8c3f087570e61225e1a9868b0d1a1a4435c4867980e153c6014731a2e232541a9868f0d1a34042a78cf90706119417e83248ddb486c35bd17119290e663fa86b6847708ec0c98398872b241c48d423b825608ec1ca439982560e568e78c408477015417f812b070245c464a80a922f6012c0c88cd906a60a6c049823b0dbe1fec37d871f17f50e0618192151a010c0e345868d0c86192c680849f19f908ee095819b188104ae054805522e245ec0258381072a04ac6148c1317d20a7404942018bfe336a095c68f040204ac348823b0d1629c211dc39904761bb40ca893706051bb61008399072a0e04054805522e245ec02586ed112e024a376c86704030e6411d838100aa45c4347868d0cd606640c3818913163244673820117fa14bc28b8cdb0bfe153c586412b82560e6411d8395070202a402a917122f6012c4c98731012625d4347868b0cd614bc0cb86ed17d51cc61cc823b015201548b8917b0dbe1fec37d8131015e2ff43988bee93270e6411d8395070202a402a917122f6012c4338093112e25d60ca891b99220a74673489780aa45c4054819717d60a7487648678476219c2c1819518da0c0a433c39900aa02a40cb914f1326040c1cc839500aa1a3c3468c070a9e300c2328897075a2ffa1ccc23b072a0e04054805522e245ec02580eb03222f5c6488ce7053a024c36f87fb0ef608044ba8cda840302a402a917122f60e54025823b0702339c648829d01261a3c3468465112e0eb466a412b84760e04054805522e245ec025868f0d1a19ac096812b073206640c281870312262c5fe852f1922339c28b829d161a17fc10046ed853a162e5fa8c9d0a2e2c421ccc58b032201548a7899302060e622c5c14d04760e541c082ff015201548b8917b009632446738c3b053a053c0a8809317ce2f1c36f91cd227a1fec62d82550d6a1c7c433423b872a0e04054805522e245ec025890701261b7c37086e30ff61fd43f086fb0e3e1dac3d886ed17d2246c0c28189184a162c0978bf7001e02b4057823b17aa09548c0917917e2096c5da458b8312061402a917100961a3c34683530b1632645fa8c9d192e104428b8465073e0fe2612c14d184930e627f8544984b02a402a917122f60e540258381120e024c5f4819f12352fde335852f0d161a445fa920719392fa61ca838100aa02a4347868d17b2119444b83ad1835246e054805522e245ec1ca804b0702241c04986e30fc21ec45f48c3117ee246c2c38c9c97d32fa4054805522e245ec1ca804b0702241c04986df0ff61c7c37d835317f72fec0974c1789fe152a5fbc6ed015201548b8917b072a012c1c0890701261b743fc878b0d1e1a3464c8c310822246c64e854f192e12cc233846097d302a402a917122f60e540258381120e024c36f87fb0e3e1bec17f814d182e30944df8c3906a62fdc09a800f015a08ec5f4825518ab01040434c399862053c5f04c25982e02a402a917122f60e540258381120e024c36f87fb0e3e1bec6128353026a2fee0078bfa984b053437680a900aa45c48bd839500960e0448380930dba1fe43c58c99186210440a88bc1007a022423384b2982f04b4345869114f92f261d684648ddb02a402a917122f60e540258381120e024c37187e10f621bb45ec8c17192e162c5e48c30982f0e043768bd9015201548b8917b072a012c48380930dbe1fec38f8353182e2fee11d825517f5305e1c08055034245f25fdc2af05fd2fde02580930dc21fd43b586df0ff61c7c20583a107f6) (ReplayFast.packedGroup 6 0x325c6218055173e1a5c34a868b0d2645148a98bcd02fa0a34630815104b621da100c05f0402112433485e1072331b40fd43038d660902100c05f22e245ec330868f0d22286410086bb0606209c15782550e621a1c1c88757014a30c462483530a9e29ba1c8cc450722331a3abc0930dbe1fec38f86fb0dba1fe43c5875718920e4466547578a9e21cc64a8beb193d1cc6157825522e2209c35d873101261b7436f87f90ff61e2c37d871f0eae344464c854f10e70d4c8f2800f02691d5e8b88757193a346c680835323ca103c11f800f096a113409a4757a2e2153c901831d0eae29c41a98a6c904f0a6c64e87fd8a9e298a181c4a306051cc63988c45012e45145e74731814a026c8db46bb8d22014464a8353104d161e34b915322e21a4c1598399a28a0a32100c05517120d4c1cc405f8402017c6088c1500aa2df434b868b0d26454c2c38c0f18260a1c101825711f5080602f820119b61aec0c48c7d19c2153c6548055172a454c62d82030b0e32a462d86970d1e1a4c648828704ae23ca35dc20100be30ec1cd8ca88d7310ec2ca81930a551ade01c8060840308040c4805f00aa1ae45cf858700aa2e7c8a986b68b0f1a3434891530b0e017235bcc6119621a5c34586930d22325c143835310e5161e00c803523ba0942100c05f04020ea665883931885080602f83a90cda1a34348820103260cbc2c3824f0d7609c41cb8c2f186a2fbc61683050406244a2c3c66d065e1a343488587072630bc6188c4d17de0c143fe458797ca292a100c05f07521adc1008c75186a2c4465a804f0b0d080602f86bb228a0802376c6e10fea1dac030840307f51aee34b86930d1a1a448b4824e8b0f1cc4034854f033a161c04991bf0f61080602a82008d6f017c28891450d2e1a54349828b02fa162c1a986b70d76153c1c98c488d771a3c348898d072609645dc46b78d1e1a4461a8bc3196a05442a7889a8b17470c646451180aa2e34100c3931701017e02a866d0d161a34348866b0402306460f8b7d182201b4027829f0b1623c461491eb23ea093c12984a7181e2edc12a8019005e1adc634809b012e308490b8c0d0b06061402f832f17da308c29483050a2228b235bc05516fa11b42358c1b21a230822c5cc11053e013c60f806d0d161a343488a190c8a309c61085cf09361adc8f591f504a6303c5db81a10412162a35bcc1f1432308424d868b0d1a19142e78c27182201545be86b7013645145db46b7853e013c02a8b7d17a608248a98c0e8b17026c3ad444980aa1a5c34a82ab17522e042248b8923ea05f450a8b76873301543478691055629aa100c069231e0ea438686bb0402336c63e838119b2435c1d385d707322ff4057858b0bfe324448f91eb18b600bc00a86b50ff61b7c3b48093194a025c4c5458b98fa0ea41c08cd90bae01545ca86690bd21a5c34a868d0d222efc542854f025a33844728189231605ea1cccc7d07520e0466c85d70cd217a434b86950d1e03ac0c28bd71876153c5df85ff1922247c8fa815102fa232a100c3a90cd217a4336868b0732320c68791a917aa0ea468791a90cd217a434b86950d1e1a2c0c2820116720d4c0968c9711ce47d40be439987521aec33485e90e1a463c03486970d2a19b43468691151a0cbc35c818918061adc11991eb23ea093c129817d04aa06842c586ed19022fcc6178937189e0e9c0578151005e025c00a839900ed1bb61828c0117de2fc45da85d7012e3024104875a8b171bb42c591b50ddb1a3c3488a13146204b444846b78cd217a4346869117961adc6408c71190e0d4c2ff86ec980719a42f486970d2a1a3c3488c891816341c1828d1f0baa284c51891fd025a47d40be88908d730ea434686910d712f561978c03060a291a35bc3050d6e0d4c5fa4bcb8d1a1a445ea87fd86a61ff2546c3a90d1a1a440c986b9951a1ae46378bcb193931be6368252951b19a42f480550d1e1a2c5c38baf173a0aac546439987321b52636c01900b931a68ce807a8d6f1a3434883051802302c5ec86b697ab19a43458c950bd22f5452346b986a61a2c34686910d7234742a78448987b34240528c42984b33740528c3a97f701545c080a517452f2e3348c950bd22f545e54bf7a28a2f025f5c40f09712fa62518cd897b32f646054be5996232342ff8cb897bb487c6428c8c97b317fc5fa4bd59942175c6384bd1a2ca1b1a5dfcc7d07021a3c334868d0bd233642eb8b3696232f9465c4b0d8bb21fac3e24a8d8bae2ce2224c68f0d161a442244a718d1e1a2c3488a7094db19ac297868f17ea145c5854a638d1e1a2c5994a5ba306024a528c29922812866345868d237928560a88a8c93271da43bdc7fb0ef525d602580930dba1fe4363805b000a1d6a49bcc7123ea2efa48fcbc723ea324248dc68b0d261a348b649078d1e43923fec5ff14291c4e03487128e630a5414f8c748e2702bc18286ea8ddb174454246b78bae2a122c5cc810ba2321a1c0cbeb19cd08ee013807a8403343c334868b0d2217a48d48a8881230244049412ba33a01da054c6910d1a094c010868f08c9024637086cb00b50156345868d015204ac04f80950142015460a8bb7184245248de8bd880ab0804347868b0d2229c411d818701221cc402a80910d6d0bfe345868d0c8632bc3258cfc840302440958095014246c467c80910476)) (q (ReplayFast.packedGroup 6 0x5e43518176855714fc342419d80d60d4c0ce812e840316141d58382833b067412041e78c761aba0cec7230df904c614f835322820e0c38787f50ea9025e02f818d00be1a2c348838d00be19b404b81910655025e17e805f030e01b40ca819d012e080409841358976123a098c2fd0262017c345819500aa1a3c34682ab167904c60ce805f032a061c0368135012f47ac8fa914d0732095400c805d00aa2df45c082ab170a2ddc057802f02a2025c03b81310da21fe437c413580be061c1008055170e2e2414c85ff026a2eba0cec05f0d1606540c3914307021a3c3468bf317da2fbc3888c0710ce12940f3819d1679079e02f91430d1606545f68867030e2fbc34b86950d1e47d40be8bb502a2233a0cec06d0d161a345fa8bd9053228643228c050b9e02940f381f48127019c04c825d005e01da02fc05f0306017c02a839500be024c1c785108127017c0c1805f00aa0e5402f838f05fe45c402f818b00aa2e7c5c08b7b171201b4026829b07522ebc25385ff0c6a1f8c3d986e5033a024a1d4c06d22e21a2c3468a19235e1a1a17fc05f03060bfa1ccc68d0d22094a17fc05f05fe01541cac38f17290bfe02f818b0cda0cbc17f838f8d2e1a54347869100ba451400b803723890e06026804f17e50bfe8dd818b00aa1a3c3458b87173e2e045bd804f053e01b41828135175e129c2ff8b89229a47ac8fa8255170a2ddc04b802f18d2113451a413580da013c02a868d0d2228645d18bfb0936024c37087f50e1e04d40fa81a1034e094c5c4413580aa2eb42ea8b9c80bf017c09a8c1f183a014425182ff182a306402a8b7d22e2304c14d917b22a601746078025006a00ec12b8bb7183602642368c6885ff04d402f8055072a2df209ac13500be0e046548055172a45c46488cdb0d2e1a54349915300ba316c1438037006a466401d825717ce2f1c17f8cd4870301541ca8b9484031a5c3498398826b04d4100805d2332067a100c38106a6080409a805f22e2015434b868f0d261a445c684b7122a0aa41c7898d17220a1c0d683a8896f015486e43a980aa2e7434786910cd607e418e818916f60aac5d4852f0dc50e06100805f22e201545c48c97191a1a5c34a869322a601741438037006a466401d8be1178246ac64982ff892e054c23688688403017c8b886970d26080417f83810733454c1cc82ae870301545cf8897175d0bfe02f917100aa2e248a2805f00aa45c41c08b888403017c02a8201072a2e7a100c05f026a080417f8395a28a45c41c0c6970d26454c14682ae85ff0d4c50c873100aa2e7417f83a700aa2e7450c8ba3175a103c028829b22e245ec345868d055e474c12a8b85034a479439087f50ed646bc1fd42ff80aa28645d186950d1e1a4c3488b77092a11ac52b81890555080650c805f22e2015434a8693171232641008037007200d48cc913300762f8462884951782324c2358153193e16d4455420180aa45c402e8b88826b017c8b8917b026a080466d8c9105fe0e042ff83810cd21a4c346865119ca17845b58cd885ff32a461d80a300aa2e548b88bdd0d161a345f48cd900a20e9c04986e10fea1dac48d86450b9e33941fd8409225e3352100c13504020ea211fc1ad03c1080602f81350a2245c42c5835300ba1a5434786930d1a1a4401b8035233200ec4df84971136227c2268898826b017c8b880550cc219a4349868d026a08045ca8cdb19220e042ff823f19b2178467281fb0ba200640d690d118b6171c66a85b516b908fe100805f026a015417f8b94840304d402f917100aa198433486930d2208045cf8c971a1e0d4c11f8cf90bc234340fd85d1003206b48688c610b8e33b42da8a7e847f080402a8b9f00be04d417f4201826a080402f868f0cd21a2c335823f072a12dc2c385e103f6006435c80608b0f225c8a58c4c896f45c433086690cd6328461880a5012e32645e08035192a01840c9843b17ea327c2f08685193614ac2e8851316450e5602f917122f604d411f83950b0e0d4c25b86df0ff61c7c8be81a1089647922c3d171072a45c464f8ca1094e19a464a85e100a20e9c2e881fb0126006437644b78d1a1a44386809300a220a42ff8d0685ff1a4c3278586847f45c402a8baf112e2e2209ac68b0d1a286432285cf026a336c5f48cdd184a33646728051074e103c1fd87670ff21e2c25c413580be1a2c34682010c8a173c50c917122f61a3c09a8c971a1230f467c8d0d0536014424e840f01261b843fa876b231a0ffa09ac05f0d161a3410086450b9e28648b8917b0d0e1cc415782550d660a6c36e8135047e31146208c4b01360e9c2078bb907f6474c3b48c2d0ff6069438f91e4847f0a6c12a8a190e621a2c34686450b9e0a9405280970eae0bfc4138035074e069403091e508061c9c3b883fa826b0d4c14d82550e62024c36f87fb0df61c7c11f91e5001e00140d28135089a31a425b882798ca09e45e746dd809a01440c98c00896f0d4c14d873101261b7436f87f90ff61e2c37d871f047e47940078135089a12da359c73122e230c43598c988ffb00ec86f4757814a025c5e747318946126c67e46bb98da07e2359cc9f192a02942078051074e0fec3b387f90f1612d42358bf68d0f01545c48bfb17462e745d6829b093601441d3840f232908061008cdb0ffa3382224c03b00b90806100805f22e2) (q (ReplayFast.packedGroup 6 0x3a840aa8e369847053c0a88e0a9843054c72846bf8d7e0fe260ec1b503f5306e21182210b6a24aa499c0410115248e4a18933077e248a60cc1bb037a19d260ac675037a43aa608c08b06f20222607c45f08ca15dc0744c0d844e088c81d4c0b853e465a604c09901463492603c03d04da022a602c269180706bc1254c01803e2fa485f80e08447088c6e282112055088e112820b044636ba5fec4db170d2fee2cd85bc97ef011c3fb465788d611a470643119c2a042c6fd43098612195c1884bf3804e11ac03c4bf18a9e11425f6c25917d92fbe02180e497db01dc36c91e2815702ac0578dfc97d7011c0114be98b5219d25f3c4ab0ba20fea5f2c2c106ee0bd25f0c34321b12f762cc85b897b31c9c3db40e989b615b2071c0e9002e038a5ebc3d50a152f561a1832897a7186c3524bcf8b6e2f363c287d69797188c32a43f38b4a07442e343e987d2006c1f94bc7875a0faa5e1c74105ad2efe33885ca977b15d426a85048f2b1e543dc85b70cb213a25dcc4d50a112ede0eb82f8976b05040bf4baf89a6141a5d6c66f0b8e171402383af07d52ea6269850497470b0417b4b9f8e561ca25cec3e10b952e6689091b2972b091c1b54b918b4218425c6c57708b215aa5c4c579170f05042b64b858b4a008a3c6c3c90df21e325c0c0d90a112df62d285a300452dee26a856a96ef0dc43524b6b81b60be25aec0cf02b52cf639782649673091c3094b118b42171a546c24706c92a1615e835894ff01b40358a718b36181a536c4cb0aad298e027876f2326451c8cb800b03dd296e00b81dc94af15dc2b84a51808202221c1c3530705292e177804303c528d61fd8bd100b528c633e867903c52866015809f044e108c02d4a158b4e1842509ce4d08de3f224dfc0350111263631684969317077c1bb81df03c20b1417a4937813600c4237807a8feb18743fa423d84ae069411e42418532069c1a983050481247e21d80649237192c26243998b5e0e62489c64b056d23ee2d8867491e31a8432748e78afa1a9213ec27d0d490c0e035829b06061b9c009877107f1233e0b4819e919701ac14d915e91570ddc179430380d60a6c1a98302913f45540f7489b8fc60d523f9c3a907d51c863c887a90aa10906390824083e31fcc0f8489985820bca44bd1e700f1224630f861690e7005c02e48698b421712433c61b0c761852326c64d0d4920a63fc82b4904f0d4c09747ff81c203a405a82f28ff70e841fc47f98c4a1a923fbc3a907dd1fd62d086168fe746441ff47f1857a0d523f7c46f00f11fb62bd85048eef05d424480888d8f00841f640078eee1b9c3638771000d1fa687381e0800f016c00383f88fcf19dc35245f783de1c5438f85f68fcb145c07847e38ea2197a3f0d0fb03b91f662bd86a48fa700740ee46e380b6455437147d18d96016a3e7c67d0cee0d223e6c6b50e6d1cce24e8fd08e431f3439042898baa0e841fd428585121a8414243b18976195211ec2910e6608f20b8c6c30cbd05be0b781710d490ea61d883af0ce90a0e14183a88f9b470437147c983e61f1e8c883fa8f8712b431b47bd80ce31a23adc04f0eb51eee0278a5a8d7b014435e419d85360672098c04f02611ed603591e48f67127c25c47b18b064562389c29f0e251e962528ca48f47010c877423b80ce08ea3cdc04317791096213842480b7012c02d412f80d204ba0f6c04f03d901ee033807a847b01ac11e43fd80a20ff21fdc05107f501de033807688a701b422943f980a20fe2200c05108010ffe02883fe826701a409941f1809e07c20fac04f03e907be02781ee83e7013c0f940f1809a03c2228c06d08a101e6033807880fb019c03e424180d6090222ac06d08a90aae33b82aa83cf1a2c0f347918fee1fb23c5c7f70f8d1e1e3fb87a28eeb1fdc3ba47858fee1eea3bcc7f50f991dde3fc8cf68d631fe4358475f8ff21de23a8c75f0ea11d063af87408e5f1d7c397471d8ebe1c72383c75f0e0d1bde3af86f68ed71ed43d247678f6a1e6a3b2c7b50f0d1d8e3da87768e0b1ed438247598fce1f623abc7e70f911d563f387848e631f9c3de46b58ffe1ad2395c7ff0fa51c9e3ff87c28e471d643f2471f8eb21f42388c7590f211c3e3ac87648e1b1ecc3f1470b8f661f3a37ec7b30e151bee3f087b0802b1fec00a46f98ff61d8a32fc7f30cbd1bb63f8865e8dcb1fbc32f46b58fd2197a00ac6b500291ac635880148dc7013c52846e18afa448a355c68b0d551b7e02190f28b8f19e42e342f78cfa0bda17cc67d05f1184e34686128d5f1a2c35743678d220d9a354c68b0d511ab634586ac8a0b19ec282456d8d1e15b230bc68d0c2d15be347856e8ae31a3c2b8456b8d1e15aa2e2c6790b89173633c85cc8b9319e42e445cb8cf2172a285c67b0a15141e33d85068a0719ec28145098cf6142230ac68d0c29186634686188c231a3430842f58cfa0bd217dc67d05f50bce33e82f286db1a441b643698d220da21b2c69106c915ce3478572812f111c04b46dd8cfa43a235cc05517451ace02a8b9e8d0f01545ce468580aa2e62335c0551721198602a8b8c8c6b01545c445ff80aa2e1a2c5c0551709161e02a8b7a8a2301545bb44b780aa2df2253c05517290eae02a8bac87530a0435243998b5a008a1cac61f0d490e3e39e83818fce1caa17fc61b0ca905e631486a482ef) (ReplayFast.packedGroup 6 0x5740b080351f3a3b5459ec10f1b6d20c640f882d234a20cc4228623167a20c40ef91d29063019c03691a51cc219247428e87049a174c0de8830a3a7019c0368e591cc2188c737820310692cf640a884f88ce210e045883f8032093241ac80f03922012419c81f102a20b4233806900ce01ac22f84610042006c2b3824d011638ca418c5e910812046033806b070209940e18810905b189c4224729902a1a7c036806700d6210c310861d102e20fc0e482650e521cb4889876508ea0ee41df83c5106a20c4281882d108d20c6034806d098e13542ab883c905f05048d5482d907e20b41e285411069205640a86230c5220ca40ac815105e1894426481580ce01ac8e988150c4a187c427881b14fe072459e87dc902b474c033806b1066205430d81c9106209945cf8a7ea3a7189c31688329883033462051d18a76140a8e7c36f06c930962f68c24a3971ee438c51c9803a005c0f151c786ce0db41b89104a38b0c540fe51c38b4218742e351bf85860dbc1b343fd87420ff235ec60d0c81001600286bc99d7069c67551bd89b6163429351bb8b1a03a27acc04301cd39061e28bfa984339046108f58a36f046469a51b588224502878c59f0bc106ae0d590f0884b06ac6fb84251bf146c66c48d6901f6353a490c3c5078624828d7cb05078a2b9a0f6c1a3053e07b28d6c1af03c146ae26a856ca35319d41d491a78b56008a8d2c1b504993456019841b0b6a0f2243fc3751a2921be8d2887f10ca071c437487f8386071443f51a590a621740e48854a33f06b40fe51999a9a042474c51958a6a2bf28c8c49d08de00c43de4d098bae34228c7c57f0301463633d91898cee152a8c3c57b0a11460e332852ea303132c274517f8c72179a8bec1dd0b9545b68b691f09cc3019c0368e60a2f7102c856517989ca19d2720c155029e39028bac673065d45068a0841d084642d28b9c577092945b603581a7002945a62e291638cde14228afc57b09a614228aecd811b0a10146c1513b881e44ea03dc25d00f545068a090a4a2b3188c65a50bd846a42f28aac79d0e820b7a8a5c6730a5d06ae8a581aa883f104c20f8ddca123104484850b7884e421a854d0b7214e10ac85450b7884242da8a7c40b082e1054857514b882a105c20890b8a29337b42038de487eb0a4c0d1825d0f7a01ec1fa86d5238207ba89fd13f1bd5450e04b86b29a6737c42368d32a28310a48544fcb9f8e10447e5513f9bc610246fc50b7884642da0d5c1ab084e10a485b41aba16610ac85a41a9835606a435a513b88123782899c59f0b8d448e337852a9b8b37146d74e518cfa3942890c73905bd446e2bd8ba89e4f3c9c0818fb49c7738ec7a981531c9538ee0aa814f1c7509f6246827c88a30e9c22850f3838e434a877ca351a7234840a88d36946b28d469281531ad528d60aa814f1a4500160098005146943b602c85ef07ee37b2874c73b05ad439631185c4a1bf16642db50dd8c561a926e1c0cd09dd1cd610182071b850ab639a82aca1af354c0868d7ca1a3041469a50c781f63572811d0230236040c0878e90a047408c75a81091d15408e07e81151df503c60fa915701e13f266b28d4b81f6352a7a7c4fd0d4937161018dc49e671ce416c4edd860a3f1274bc103021e3a5a750c4231fb93a7e1078d8e9d130dbc3524e5186ee431a71fcd77041e35ea71bc215044e3e42716c269055d389e2bc86a49b3b03348d9873f0ece310268fcedd1a8208547664d1d986246ca68dc0591af9345e10682071ff9345631581d7177e0bca688c62b0b99343e2cf85e49a1b183430785e08d7b1af40f74d0b86e20d9a684c2a103dd341e07280df0afa140a3e8c7d10f1d341601a80609a033ec41068f9697db169c2f046a78d4e191237fc47f0daf0eb422e412fa25a07e2001c35304b21b5c0978003001e2fb236bc6ff22ea1c9436b87b5000a01da67ec087011633e61b990c697db0a445f64cf7815e03c2679c4dd19db0ed433a4ceb853207d2673c341067e240a672c67519c3182466ec3b508bd336e3ac87aa99b31cac39b49e593ca032406688b693cb21fc06589e495c7166c2ce8ae299ab18f43544ccf89a619d2665c03700c50b6e1e184ef0f321e7439887410b7a196c16d4cc78786330e2cd85b6997b136c2974cb98d421a7c0be817b007a022a65bc459092d32d62cf85c499631d943df4bc78b8e17140238bc6979f166c5e78600995f0b1c06a82f89953166c3db872b0c0132961bc862d010a0a2a650c3cd07be008a64fc1c50552099a64dc041011d32666d08c97a05e102c8184c958b3616e45e1cbc30f81324e31581d70519227e44f805a9923032c6204c8d86fa445a644cc891c5a11a47134c8988d611b47994c878cde171a642c6ed19071d9c2744c818ece1bb263fc6230d4931f62bf849498eb18e43284c719d6a3a7c0a88e08985b30b439f4c6f8e621cf2634c2bb01920b62632c2bb05b1318631b870d2371316e6ce8221204531462cd85b8989f18ac0f14c4d8b3608d43014c4b889a1542624c53d222131167448dfb02a23a2a621c68322353106264853509d530f67578d39042a3b0a61dc59b046a11343034c3585b230c63a0879c985f1cc42db4c25838a2f72611cc2518463adc0a98e468e971d2c3a24c25984a3d3a616c76709d530a626d8570984f05540a78e3e984b))))) (q (q (q (ReplayFast.packedGroup 6 0xf146054c0988be210e010801b181120fe8be883f1086481a906c56d241719943525209854a12bc32a520786e60504072817ea40b131c2754833890220ca8bec01d049930261da83ad22f912061b8869104de120460492050fce15848758671059e117c00d83ad01120a342e281e2a40b2bf45a98481088e2d6c72c8a0311b233540678b4d147e1674199920118c9480e2ce92018e7a1d648ffc6010c621aa28fbd1f705b947f6143828b23f700fc04451f78cba13b2672c631095e193a658c76709dd302e7208cb108e93026137837118122bf46728afe981309bc2408371181633948fd8b55140a236c2238233168e29c43eb87970e76033c88887a70a623022640c2c91901302e5a98c0b04de47dc240844704662d6c5018e5911b2033c5a68a3f0b3a0aec19991fd0c0d302e1198481088e2d6c72c8b531406302c51f8b4505760ccc53891fd99b20b628fdd1f723ce09a466e85c6a3ef167c2e291f5875a117a8f7c1c717b9479e322865099cb1a4433b86ad0fce1aa41af855f19c939661c386ac97030f1487f44818af2050472c426f84de47bc5c08389090219e45bb847908fa32d487dc6450c9d120613791ef17020dc48f3848121f60a328f3c26f23de2e041c4837123cd2e061b883650cce19c45bb848108fa0a342e28b80a3df09bc2bb8371028e20d287dc18d08ca43ec8e74b8186ca0b3c5c081e2a3d70b241c2836496ef1a445bb51e98d1619d272ac02301be39525c0c01b08c918162bd83e317010fd604c83f484df09bc30290a906b215fc1bc91e78d221a948f1c67716b5181685491e315fe181457e51e38466478c1ac8b5516b60dc434884470fce11f459988db0996033c888853109d61e643ac8a710c0e2d1c2cb85c4a3cb14c488851e3940a181450151e1803e006c07251cf8036078a8e3c66f0bc147161a78c56a36b0e1c357514f8ece1efa89dc465222b0ed4882c3ad0b89440612981bd035e171a854c2530042119282bc3d7196933ce67984649d0b0cf48aa84ea990319dc34886748c0b19dc23283b3076a18125b8d0e10ce92da601182d1084b137c33a41ab83561092593c4cb14da44542744a8f89be03d429747f180ba1102302c6910cea0d7c356435987121ab2137c26f027615dc865856c84df0d641378e85088e2bfc11986ad0d520df43188af913c618143ee87510fe2297a44dc3f70bb109be1ac8e8519a215dc2b6866f0cca131c0748447113609bc50290570c862da412981af0b960ee41eb85e9164e2a3c5618b71057a44042ce867f19012da61198a8f164e2da415e85e30b362dc4303867f19f9415e347857719a21a9413592130ca109be742826f088e1a3c2bb80e90ada131c332905704661ab4354837d0c6218143ee87510fe229e282bc2330d4a1ab4354826b06fa18c430287d70fba1e5c3a887f114ca227406784eb076214cc529426f888e1a3c2bb80e90ada1994337826f140132de1e1910084df335435286a904d609bc31885c7046618143eb87850f2e27ec65b83b113a1226e1ac8e850aee15b40748b5513fe19bc33284c70aee1a3c11986a50d5a1aa4137837d16a218f42e38b1714ee2d245a082bd0cfe166444d4e858aee39662b686650d1e2dda71bc33318c936de02384989a2f07642e54d0189760f5c2204cfd8f221f5a1acc5770d1e051c0c683590cf21a94135826f0d5a2d6432a84770b990d660c68cd1031604a4119844706b2333c5aa8b470b36181c3ee8751150a29f2667c18d0d5932de1e18cc7220217ac58a4359939627ec4ff859b0c0e1f743a8835905720afc19789c8983f033c277911902ad304e8aa84ee981b30641294c0b819e2362604c4eb0662197416c4003852a000a5fec69119f92e460298c0c962338dc6804851809e302a1c1c29b0705213e33891c6909b12bc8da407b805e01ea41bc2111a2d20c620b913a905f453c854482d8aee32da415c67b199d1fbe04d87ee876318941d847b585361ed23d9c0a50f651ec607587b08f4b01443d2481f8af2415a40dc575105d20660db91c4902b027c60448118af22ff2401c623162108ee04a823a8fb701a40368c1f00d602a460947778d1e1a440a5801f0d1a11940c6805e8e9b0b0c8e747298c3a2e42381c03d0eed182e305910484e709cc40f85fd0e5109ce40f806900da019c03588310e52213c3818e651c7a200c139881b10221d34730882b06c61ab4428427380ce01ac0368e65102a18ac139884d1cb229fc3ed876508ea16d47424803909e1c0c033806d0c4e188c40f880303be3962401c6230c4e2062381c81f10622054233869f105a36dc40d88110e061d34730882b106e200c5c391d308c120de034806702b6033c06288371fef118422f84d51cab0eb42844b8788c2117c01083b3170e09426dbcdb7109e019c035881f105a188c0ef88191ca936de40f882d102a119c419484f903e47843948ff7102a119c045803d006a0234034806d00d6213c7b48db71daa05740878f9ca0af05042b74ff7902a1a7c34c869300da019c035862b0c4e0a0c13a884d1fee29fc3ed876508ea16d482b51e1903e2054233882d23af022c00d845ea3a71a8434f8e87828220d62b6867321d5206641a81c703862062730c06900d62a12419c24d0042117a418c81f106620c440a882d08ce019c035806d1cca01a47b4808d0116) (ReplayFast.packedGroup 6 0x43e42e352378cf2167c33a523595c20ef4559521d8b4a168c90e52338b1a2042918c539156148be33885a5181148b659884cb15f948ae2768afca45300742729210a44f48641b2453395fa2ac42998b1a85b30dcc91383d307ce0b6416180db05f2074c90e52278afa0dcc91382d98afa1a441b98c7f05b22802913c2c301b6142417c922589ae488e26c90cca4430dcc1b39217830e05ea16cc2d907ce0f4c90b92092422487290fd21906cd48761b99219004604f4604521b827246f290cc2cf05a2008a90bc3730d2215f463f8b56a427119424b520fa426396216cc37305b2206e40d8141240546d61998a3e85b30b641b98f29831e480a16cc69106e615f49078c7f0cf23ca42818509236a031451e833316ae28f4356853d05760df416c87370e86310c58c4f298d220dcc2be920f18fe0b5426b8e5916a248042318a3d0666136426980f915ba2cbc58c844d01de0d147945215868a4362909c373031e46f28dac691059246d41c383650c1619d263fc67918fd484633c8691059e169433a520f8afa0dcc33c86910d4a188c5ac520d8c461f9a904c4f32221265e2e289970b99481e269853d0a05480e0ca910ca0af18a482b52018cf218a442151f7a1ce07728e9c13906cd46f6164838706cd45f61198e8785920e1c1b24e55a336110267cc3ad08c532c62698cb099db1e1c3d44b778c4e2dda672d11508bd2d966378bdc84df09bc5b284610cf618942bd884308ca008400f801b076639525aec1c916b932c629e85269907071c4b14c358b3a2d8260fc01f0036037a604c24d21d523ce0e488f2978719c41b24b859372070c4b24b6584de15d426a81470ad92c3e5558cd5156512062408bfa960307244dc4ae38aea1354565c04714e3010c284426f84de0d6457f4a238c46193a329c631054a194a507c2c906d9281e5038cc2941b0f0c6638a0799061efa3c0c4c9161d1d5641982d684df0d64137470d8eaa1d64720878108e90d86386876e84df0d84137862508c10e0606684ea84df2d6c33b826f0702210c46d4893866a0b5a421c69119f11e5602383ee8e0f0f143ca426f96aa09bc1b0870710861192383c381112609be1b0826f08c10e06230836187021a6434f862506c21c1c57f49c38a2e385a475c69f170e474a383c70707021a7c34c862506c31a4435686a908be33841d9856d06c219d241fc23314e11c1e1c086250c4e111c41f8a0711d6189434f8a0f138628343838ada941b188c5b249c38c4e270a503ca05140e283451181c9078a39043df87c10ece1d0406691f6945330d42774a238702188c5a34a1f8e161dba506c3810c4a2b82505ccb10f7d281e1c08627137120fe34f883f23a50e061ac838093ab16744ea49f38d020aec3e68e3693bb0aec4eac6810d6926062e685c707ca2e121c0c38115fd237e15d82d6890331bc16f43818702120446f898111b60dcc2bb81410ada19bc33990f906ce172c23f818702f9265e33890f8930312041c0857711be05344c08996933f261c5ad499796b62814067814d1566261c0749111025214c4071819f0336307c76184091d75261e2a2911093030f5c25d84992336340246fc3810aee237c4c088da930b28fc45689b693031a441b981412419237e5aa84810702224e5028b47019e111c4dc81c90b36259419e82df0e7a1cc43ac8bfb0c020f0c3188892917730d462048938c9e12ec559488d8f3a1bdc093487981de1e7437b812290e319cc1b6478184b629c23b2c4bb0c9d11ce26d852687031204223876519aa39644c08c090f020e0443588bb1172223445b8879039216744ee438189021d9460487811cb2111c4388893133e2b2c5148b01039201d4472873d07021d54133920908e5224e72c844715ea224c4ce81c900ea237c39e8a2711cb0aec19982d691bf166c3aa875913aa11ca456c2bb0666072416b48938b36265c4f98a1e90e3120460489e30f0312043b289811cb233543c08987130a22b443888e51126237c1e281c90b320aec1998bc30b79261650380cd1309281e4c088d093e707244eec2bb0666480416b498790fa26062bc8b8719d91e063b284810f0226042238e59019e2d0456d83c5136601d423a878314761cec71b4707878a01d4383498189021d943c080cf1302261672c8447130e0f144ee873d0f3213bc27685310cba13248de82d905ba0ccc0e4898493bb166c3aa87591d0d27566728600930f166c34884471332072456f867708be1aa41d983b50c6219d430082b90fae1cec16e4981888e1d9466a8e5909021e040678981130e01d40a6845f0042007c00d81e5011e039c70089bb8386256a4c3c9bb2406261a4c0cae324022602471c75911c5261e71b8986930338dc511478199aa111c3c089dd1302281c50583c500ea166423a87830f0a1e5c2db85eb141a275488882ab0a6243fc4f94781888e27ec2cd89d9078a25fc03a84750f021cac8ff48e38c621802458c4af0c62194a419c3310f4d1e2601f808e8ecb2bfc4198ced0f1223ac2408c09090220cc67687891112111c43b88b111c6166c0e483c51c821edc3df872b0eca3a1e3008ce508e133b62bc83731d0d1e263c48b5498170ecc6764789890230243c48447140a2b8403a8c0b168d2d760e388f48f1312044dc4707819e11d43c187890f2e1c1c2768b5d098e04a42b64c0b8392)) (q (ReplayFast.packedGroup 6 0x14e441f4a21889a07145108a99078a390480987b721f204a48f64a21877e016480991531bbd269656389391526132c1e1853924f1238e4a8929915420cec0e282a917f617c402c91ca861b0b0c1b9830d2442036c903818b05f2238c58b8a3b12be03bc8958aad0be22692471c37305860c3406d82f90382181416c86910cee15f4352862f2442050409488e315c22c7459989b90b2a259422684cd0aae1ea43c28bfb184a0efc8958b0e91c70dcc161830d01b6181416c86910cee15f4352862f05f2481c910818b028204a4794912b247214c451088e3159e2a7c4a48ad3161528861b982c3240e44ac9108141145e28844869295247d2b4e2f8923e91c71a0c2cd80ef15a61334676927d0b06430c22686a911c61eaa569c95115424a544d2c05922a635a2186c3730c0a26945aa89b315f22b6c58b920f23ca0f142648a3b12be13a419d868301de07143cc87930e621d0c79485bd06fa196c18649a5858618141b98bd7134a2c7457f8535253926961b982c30c0a2f5c4d2928f0cee483c2309229251204a493991e515a6132c41f8acf144249f649c868301de33b42c18cd503fe2b642f681eb1e3133b6676855295a72c2c569895109920f1493e5273958e2bc45768941144e1134791c2a901de0abc7914bd78c0a265a503c3c315251d568f2883e8c0b0dcc348857f25022d645a8920f147a281c50089b503922394888873d0e622fec3028c490a7e2bec1e18aae8c0b1a441b9857f2502281c50089b503922d649078a3d16a2166c58c92970eaa181457d47558576166c26486830cbe1d043aa4a078d220dcc2bf928116b2483c51e89b5140e1b845eb8b1925122abc077896105620aa42f88f24940f1a441b9857f250249cc5978b5115f6132c95182ab155e0f0c29c8a070be22582951c69106e615fc940928fa4e64a3c5ac527d838a13a48a78bfaa4e726d41618b59241e28f41b98141102243e458c928912c20ac407781c505523c2a240c68906621202302c57d0282135493985710c0a49f2362c6c50f6d4a861dc8a06a51f04e494752078686481a794cf290d5949b6226926ca53f0f0c29c8a06a53b2ccc570883f15fd1f3659989b90b36290458e87cd140926964d48999133a269494dc535107d4a6656983bf15414a5e51e8b2f14022c643e6c1c90576133434187cd11c94a562f685f1032a2c3a949c68325230aec3e6518f8102463a910c57d0586036c910528f8cee0dcc91482c324c120462c7881091e7071c479528d85761a0c3c8528b878a4602944c18b01f200741688c08a50f15fc940528586861e9a903c0db05e9120629e920717520ee40628480a5070ee42de52818c4a1f9a5c3c59b0c0509960e48265071e0b7a4cbc9970ce62e1a60ac691182a30225c3c14106e62e1a93fc72f0f8149f622b9218a4f723946378c50a397472c11852798be2281a93bc7390de52f5e2bf854101b62f5a93ac1eb0bb549ce1b9838906cd49c600c801d01c933b6676851ca4df302c232526d94da496666d8600a4ab0084272525389da453c66152518bd62f72926c1c911bd48fe2cd82c306e615f406d82f92442070409485b923da1eda41fc44d078a4604593879902521d6441f90eaa47315f406d850b05f248d602383a907d948a63488c0921d60074914522fa2a61102914c02109ca30628f6d1130e56494a4eac3c52302453c2df48eb878a281a16cc8eb05b22d6a3f0c3b921c90b66475920105b20dcc3488b5516b22bfc906857916662b8422689d50fc204a491a91e5164d1f868f688eb16b2188c1b9922f0fc147b64ea920124b127564758b5913aa47b493449d591d62d64926923e91d70dcc47589d505861a445ab8c7f2472058c9078add869a0bd2475c8eb05b22bec900920f24aa49a2475d261245223ac90082d906e649541618b51165e2b7455783bd089a4444928853102522c9a914d20f0f4e48a41a2526b807a0392914c2d911d60aac9148373058604e46045229804248a2475d2010d2219e41b985790d4a16444755269868a1e9a933c0cd145149962e2804703b9498e2648c84a4c31e9c9078344a40714e429a8a9e970f43ac9018579170e15ba475c579028223ac2b7525586e60b0c91c813d0d2247b492a52398c4648e292fc53913a1497631885830d51491e05e80f8a43b13748f451ed86e60b0c92b921d0c46491c87285c7027a47b292dc4dd0ce949661b982c305b204e4928525781ae076c17c52558cf248343118163175a0be433a85a32199224e15d81c31125494e22690c30aaa19648745251a45e302487c801900420fac2e4524f99421712926c59f05920dcc3d385e5234a0c641b2523f8c8a48fa925c3df0b9122ee06688ba932f0dcc0a0920317111f864cb87e10b8d49260d685e4a47f188c8ffc2af0ca127564ea8b570af20dcc3488c7e93ab275450150e98b0647fa4ead20113aa2d6c9078a3f057626dc16c837316ae46d4923812921d248fa923c6232472265c16782d1194149162cf85c8a487188c89952418c4617324eaca032482480490d82d9147e2b7c558922d16622d4c15d83bd16b627549189180a1d3258c3d481c321d1275656f844d0f26444c2a8858316ae33544ea8b4c8fc3011c3f0524185b22bf291fcadf245a2cc48618b52a47b022c0bf523b803200841f5521b86e6486c5ad5239a45e) (ReplayFast.packedGroup 6 0x44a488591b2a233132c06584eb223244a295fc1151dc2373c07e8f2aa57b01040228176a27f20bc89f52bba436109295cc5a307a6171295bc09900054a0e94185cc9ab7043c07d8d5aa56b063c2b8520187ce4802959c0630cd54ac602280e4a55f061c0bb52ad8b4a4532955c023027a487a954c13d01854a9e80f8df9040e4122952c9e3230227d2548c1db15214a8e0c391bea53b0b045f44261846a0982863c04303b933668118d7d218e350a288c235247e336430142a78cc20a9c288504d831e05da7fcc3d309ae1422738c6390c25399e0ca83669c831a3c7204e5b9cb64134738825b2005396e72d825704ba399a72dce5b04b23fe2720d21b253504fe09f8e40a537136c33a52998b42188c8998639180a184a1aac23506a948a62d085c7252a48a263ac62318e9453631185c6854f453415382590c691fbe01887eea52f06bc12852658ce206c4932519985860bd208ad199022a03fc6b34a5b803a296a94ac0470b894a4e0be818124fe02cc0c6804500be4a3e1d680229d3319c42e34d4da51e3b046a681031d314a464a081eb15ed4a3e9448d67021e3c12944c0fb01fa361a941c3eb0b46171a93fc021031a49f6483805ea4f30ecc22e5261865606441934a9186ee4982527ca9106fe293a579c2c10ce91e0618281308aa7154c3c08af2827704ec2b65261a19a48849305273a43619d2936c2af0ca9498606882f49b7b0a7c8b048379b7a364441b8fe4a47f070c8695239881e10a46e552318496185a916c5c70ce2168c2d282f92457034401152298b42185c8f985c6a4430b141638022a4030ddc1e99200a4370b2c90d4bdf80822f7a8dac5230ce936f68da8dbca4370b340115067897e195281fd0671bb6083481f520181b6474a8f6c2fb05f20b041a651d5a4622bf28e9ccaf05f20b1401151cb95c2113459951b58432080c6d051a781b60bea8becdd120c6083481d4fb3826e05da76fc19503260cba63ec08518f9371e6e38edf021e3eca6ded025106e36f2882c33b0682244287cc0f70a5d088e1118229044a084c6cf50e9816a02dc33a50698c421a343524ced99da409410a8dbca03b06240bd50138afe2632791c2bd05762842786c96303d62d32720c4e30ad933b610782271b4120d61bc824719da05042bc8835032a0da2676d2010b4218841238617220a117266dc1670d49327e29581930a4d30560a0857097af07240e388f88e1b16643864b138b361802577cd911e1a040c7be4a718bd62dba51dc3870d55206e1e2881a93ab033416d4267a4fe099a4cccc2524fe327a4c2c3730712474a40dc3c3152d1c3634192911159154e26584cd15dd0b6616c870c861b336c86142d9861a0b645a9434993320b5a16cc30d10362cc44ea82c3140626dc0e485530afa0b2416786670ce60b648da898516ae1cf44d2873115be11841a48bfb089a402c1dc8a7103c9206e40d8552940f180466d855490370dcc40d49d5861a2d4c2cd855314762c4c2be867b061a0dcc4db81c916622d6c5ab89a515be11344ea84d3241e30548da8129140d2756598859b1636486c26689d4970b19d458bc5a9234d04d631283d502692c4e2a9830d14060dcc06d82f9027243e2587c3cf0a112b6e01081e0940f2b6c3d487d7140d2b6e3c2873b05be0b5c062865b25061422569c0ef1df528ee0a083730cf6135460a4a218a762ea2503d0e90aa9154e186855316b5265e1e28a0b1c81154e2a9870d85b20c345a244b3a3aa12ca2a9c99724660c3457e8b31245a1c341868b530b360dcc5038a03222e1ab43188583221a04a42a987a90f561cec3ac898522fa180a503c67d237e04a45ab9117134a18c49368ade8e1b0c345a9859b132e48cc9168387147e1c34501898505761cdc35a868116ae1d7c5a6470d861a2d4c2cd8afd132e48cc59889b706e619f45ab89a515be11341e28a07025229b43d487ab0f0a1c32503c2c3245a2d4c87590f904660be430380c50fae1e5c915475f832a3352368c75f0da1265e186899716a62bf4501859b241e2c6c26489d5947e4a4c4c24997861a0dcc33e82c3132e2d4c5ab89a515be2bf4598929b163526963128842932f0b0c1b9830d028243e48de88e3869a1b72408c68316391f3661884ec8eab13242cd8c848c5f0aec19b88ba8c0b453c720430d8c0a312418682d9168618141558aa90d220dcc9438ad715ea0ef41f48b4110222ca422684611362256c15482af20d1181616c830d168e0dcc302869116864a1c56b8b41165211342308b13241e28dc4d892891e46256a302c30d05b21a441b98b43250e265a240c63d0bc10c3616c8605061a18bc40888e316aa2ccc50282ab16ba1d542be84808eab2b845ac8b5515fe0fa426583c5089a2fec3db91130aa2160c13783c5089a077c809462f861a181433b82d906e61a443aa857d0d4a18bc471899716aa2b845998595140a1134137912b03be2e144b287cd156526666378bfa8f9b17c480e4755861a18141b988e3132e2d5457f8ae116661f34164875491c70c34930483f878a281a186c60506e60b0c18688110dc220fc5aa8aff253a0aac29c8ab2907f0c3437088110c0a0b641b9920f107e26cc57c8adb165a257c15581c5155a14e42f889d4907f0b0c15583e911c626a44cc899d107e2652471c461134a238c51749a5934a28844a08929107f))) (q (q (ReplayFast.packedGroup 6 0x193c31c81891b0602b46d3937509fe35240c9819d81f6358a056c61b26ba195432786391bd206246c18351031e17f46b6855d08b233843068db5034e1dfc27f8d49032a02b40a7819d1ba91dfe5e383e88abb15c461492090a890d4605285fd09f64de49ba8de71b4e126c9be854d0af215dc2ae83e91ada470c3fa8047239a30141f58d2f06a20e7c0a884550efe04ca9bec595032a064c0c7850d1baa358c3898d6ca6f706242148fd30326040c79b537988fa156c36b537784ee0aba9bac68d226a470c33b87a703f6206400c87f69d5319bc2404c2198423aa292cc3db23a148fe32086a8a283113492c85508ecb18943b24ecd842a089c76650c984b60964763471f8c5a43222fdc0270bf6089438f86ce9fc7105c8a04ea5833603247594e43833603247564e3b842a089c1108fe2871f48fc1c782609bdf17546f74d8f9b0617546bb4d2b82a6390a694ce3b1d49349e6948d8f1a4e095c6954d8f84b2096c6c74e9f8b3e179489b91329b4738042da8e0c9b27368c1048d929b673a7c6c54d8da2560fc2001c151000534a66948d8d04ba36ca9a7c5a7269d260631489809a0318a468053738042007c16953718c5217129b7c6270fcd4a36266844d251a1f5c30051638af60f848b18098a6db007c12382d10fea0dac0a4845c9a2f18ac1f38d16a6d7022414653698b4a074404c4b5d8b1a1aa24ddcbab1a26104468149b1920227ec0e2897e90c32d744dd89b08f97071c430465b8cb60b5a361c6c30f9504660898101023219dc33e834f26cf2fe40c28c36a2a345442db53659532033c4514445888611149b1c48714a14d86137856a917f22fc0668886940f1134503535f848e09240f052758d0249d29aec63b26614d6e33d837911cd4d660e38335057632529abc3b30ac611929aad0e900454d4e0c7856a991b18c4646431fa25a0c7a9a8c24306d54d3e31f85e08d8f0064363431f863e07e29a6c03d011d4d2e2f38319025d4d2616282f2a68f18ac0eb9132a68b18ac2e353438af60f8428152bba576008a40fc459103d4d062c986ac9ccf063c733533f8c7e178a99ec1eb057e0c2a6e2d33d1b8a366a99ed33d041a081c802533d9fda0864815533ba3da0d3a99cc04b009a01446b153378a4604ba525c1ad14954cd626a930aa66719ec34785750d494cc6354932f832a445a680c3d71a02454c2e6532d806a022a995c03f01154ca693e83ad00bd1b16265859b078a16dc22686c4a0c701142814c4b899a312a738c5a71ce138d68318e3502a63d32993c6290b994c9605980b70ad94c8e2be8508a3a3134c8e852d58c722852831c1551c6938c60aa814f1c612c16591853516091f262ea829f0f91089604a805a842f1a040f592d48417085c112820b20c6080c81d4225844a086c1049024844b3ff41078fe4842f085c112821f04263f8a10bc20b040a085c8154837844620da105d0051fda082c80753218af6142a7a8c3bf0b6d38e671c8153029e392271cce3902aa3d42752cea51c1d3a7674e8e029d53385475481511d813cae75181511d713a9675d81511d493a7674e81511d5d1f1e7068e031c1e12ac0d183a1080e1f1a71ace45029e38d25b7cb6f12f123e64b68903039223e2504c1c3038a28225b7cb670bda2dba6b3cf2b1ace041c0828dce9acf3cac6ae811f1acd3cae08e811b02063caa98fd12d03f54c760138076a63743a406f5319a1ce292a74dc1031d354c5660c824aa1a308542ea80049d1f01646a74d5b802e4c521abc2bf06ad044608890d09a833a3c6ad8d40a1a3066481190d119b14c5e03580691c654c5600f83eca627008400f82d307514c4607d81051c111c3e38786daa61f18ac2e24a63836a07e23adc03701c9003653183fb001a004c3ad4cdd8336236a319ccdd0ae247d42e443618ba210041b08632a5d31874974530d8d421952985c45914ad4c2605880f89e6703347995307819e3192982c57523754c0e04f82ad00b54c0624d84b4a5ff07dc0ee52fd86de0be297dc5a90bc92f9606d8be499bb19bc66e8570a5f31a3c2bc87e6911b2234277529d8cfa4a72903c2c1240d4bde351850488b7116c2b552f5808e4a3a979c47b098502e690f80b900454bc62eb85d32115447605384b48123012c04840a9815218349788b9d223a199434d856ca23b19243068b9d04a6093c010826b223a117a978d1bf04dd4bbe89681fca5db11a468a43a789460e9c1fc41bd849e092c0de8610a5d710ec25f4e8f821e040c7474faf9f5e3eac28b8ef8a5d3168430952e78c761942972c63b0c2546ae2ba91aa8693071c1a44b398b4e2ce2971c1410ce60d9a970d10b02ad4b7e1b98366a5bb183422f52db96ee0b6296cc3db21c94b5e07e80fb1b111ad615e86b4a5ab0afc1bf830aa5a703bc78c52d18cf619d427a82f8a59f19c41974a8d86e22a323a6c2470e99495e8b185caa3332ce41238bc29673188459c4e718c3639c2809c085202530562bc8c14826b15ec09a519186ee495a854c68b18fd2e7630690a8813318a45ce407b813201ea416c61f105904fe2bc813e87e718ac1f94d0986de4662600c02118011f0e026919087eb01441fa449385461f0a248c4930d3e12423e3c5d70f8e3422966c03922494b2e02290fd01c14b260cd9118a58f1ee42df475f8ebe1aaa962c0cf23654b0e1ba86a4a583) (ReplayFast.packedGroup 6 0x22e45d0c0fd030a2fe2588c6770cfa0d3c6738bc496030d3c6738cbe94d319dc33e834f19ce315a51ac03d01cd26ee02280e692eb26ec4ba49d388d24c024ddc1ed0cee19f44dd811b238926ee33d867d021e2fbc45c49758cee19f41a78ce7186d1eee150821512e907b633b867d069e19f433b8ce70f7619f433c91c918ae00a44dd80b117f20074333867b04aa040c0718c37029a061c0b4832919762f140fc809500ee31dc36a8207060a47040f649bb8f7625ce33e867719ce0d3c45c80fd021e4d9a45cc6770cfa0d3c6738be28f77005c3dd48a5914a19dc33e8a02914b19e433b888999062d123ddc05d11011eb620187ad0f7622246898cef19f6105c4f48ba091131eec4448cf519d2104c20b8cf1123e2e5a444c6770cfa44bc1a786770cfa339c6608ccd082e2e3a3ddc6770cfa0d3c3dd84230cee19f46738ccc8f771eec440c6770cfa0d3c6738b8e8f77100c03247ad88061eb420d841d00ca2eaa3d6c4030f5a341425789bb081e10a45cd47ad8c4e12bc32784030d3619e4333869d0cf619f43dd83e90f5a1254146860d075a0fbc00c82531cce09ba3ddc40319ea10a40328b968f5b1a6c33c867b07d2011c24a83ad07dd14660a391be88031004807903b040e3742200c401042a08246c844019fca08846d0422983fe298c738421d843a3fb41148d8a843b087410f8dae84d70dac0c68364844722e406688808223088c676917c8007186c34680ad0802000c88887a713a61514292818904d6194428c8111114a247c3d682ef0e2d1eb6071871785b6175c3dd91b10f5a083438b47bb8f76085411380fb1e211eee6a0820f01f6355a2ebcb111c7e36222aec0cd019622221b0d26503bd0446056861b04d6194428c91110222090648f8350822302b425f9111123e02b4346861b0cee000c352818f04d6194428c9111080215142908525032a157414784790222274c0c487a70bfa209c1a291bf262a0d847d28f5b1e0e3e5c1208fc486c302b4346861b0cee000c352818f04d619440ca8519222210042a285210a4a1574147847902221e9c1a291bf09060d822aec489097d0d86346861b015a19dc001935d2222274c413826b0ca214640c484010a8a149429085fd262a2acc2ae87bb08463f1a135c68d0c364d74056800313a6062433b911108021a942a285250a4214342fe864b00ca12fc241847910d24b543088615032a09ac338832f1cce301451a882706c225cc5808fe114d2175c7ea4b019b1e306c7e785d11f8d0d867c08f791f063e141d184a31f1a3e2c1508360946b28d45204a699f2e36bc0818f18946b337451a89e593ca3de410a8d74946b3c1c76e8f9693cb08841048d7693a74a1c25f4003800622969ae8964904f066c42d47bb882e102c7e6455d9aee35fc6b58d790482354a28cd11108021a3431c851904d719dc98f4003a222100430d868d0cee000c13586510c724c7c28cc5210a8909ae3468677055e09ac2a28e710a424c7a001c0ad22221e9c48f84010c36000c32585450a4a0abc13583750c260d143388195065d000e3d3835100060bac1a242db9a3e14646a7820d1da1000e3d3835105d6186c32882db015a444420085450a42149425f86390c36063c1a8930b03123b7c0ca8671059243d430b90cf08f621a40bb800313ca15743dd82270be217b451a88a48f7746c4588820d0f5b03ec78c455d8aba3ec438bc0fb1e4915762f885ed13a63a9445240039a3e205428c903f1d86386476c80031d551466766820f1a790b6e3d380ad22221a8c200935d0c361a3433b82ed0a8a038c290837906e605cc66582db0a3221a498c855d0cea0c5498a86130c9625941a8cdc506a238ec6d9455d8aba12fa377c1fb065d157630d84970c1247fa28cc68d008a4ac400f851885b71e9c176840101c60dcc346867705b6011495893130a3343a42d083ee85b7186c43491110f4e100417680e306f20314198853126ba2acc57f8b47140a2c0416d451594d20dfc5164401815a4d74888853d0b2a12fc0c7933486a3371410d82210412367a0d4c12d0f590446967861b0d1a19dc33a8c81059648c2056c0ad035103fe8118cd9022234e407f8d5283534d7455940ad904e27a40568351104e062428a81a9082e103c6c2840109fe352a200c61b0c9e18e405681950a2a06a420b840f1bae0d44413818f1ae21514286853d26ea36ac2ea829f060a33dc37786f1228e1dc467581f51b72004c3068401094637c228ac193015a145420b840f1ac914560c980ad1a5e10446b441a9815a34bc20881a9032a376a0d4c61b0c9e18e40568d2f0822209c1a881a9060a15746d741a98f4e186c32a864f0c7202b41a88331104e062469784111b12029424e82a50aba36bc0d4818f1ae506a614f805100d21c4c8cb83f70a2a14648e087bb03ea068c0d48717046134be0c48df71fba064c0818f42904f02b403288310dfe42b42058df68dff10442028de486a306ac030803b06a2104c204840f21550d461a890ad080e42e21a8c405081a42ba056c0ad00ca37b40c9818906a23cea2aec68d0cee4dd4279931e86a3040c7ea40ad80ca186c32781890c724d740d5937b1bd2360c20d8ddd015a02942ca81950326063c286853d1baa358c6b69375015e369c9be8305093633dc6f386e90c1a1bfc8b78db51a5e054441340ad8c36)) (q (ReplayFast.packedGroup 6 0x37f470580a10e25002e0008e03001a348470c8bbb001a34840058dff0156385400981071bf5004e0068d21002638640008e030322454c7058e01053e068c07881ee8157003448f8d2080271c543b880ab1c32003469080011c06100c21d84371c2a383c70685d507fa143c28980131c2d03c62ea8e0e8157003402bc0651a41004e0c98dfa801b38640008e030156003404e8dff030a37ec0c48e17030e382c7078305042a175420b85170f92004c0f8400d8156000470182151c1e175420b800d053e382c0c3819100ad02ae0558e170952383a055c1930312015e6fd81031bfd00060788001030a37fc02b8d210d760c74704805d003207ec2e7805d0076383403284030072047c70a891f1c26383c70c849d0742368c50f4057800206146ff8bb31762015c08d8e09063a4cdc10f400180021aec63683fa800302ac70d80011a4102ae6fd81b703f20bf470783fb1a42040c6ff81830312061c6fe80ab1c2e382c0d087e4836f006402e8d21037237fc0db87ba837306e46fd41b7835a380401481b51c0a01ac0db80f11bfe060c0c38dfd06da382c1a9829b03e6244c70c8e130852028424f809083e738147008e07050a095c47741a18dd21bc48d0877103e606840d681b51c0238143da825504ae0abc70341f383f6173c7078e190952105c2fb41b982063482078c1f31bf606e4690805d003200e40fc8e01063a03c470441b983e637ec0c28dff0236382464781b883e70c4417e81f31a42040c02c8dff0372060c0c491350156385c2e78e0f0fca145c25486f10ee20ffa188c1f9003206b402e81b91a410a860c786ac83e70e440fb80eb07f506e670082211c31015e70a8311023a06146ff40019c32015c6ff81851bf6042400040578236000670481f30c62000470180571bf60c740fc81ff037217820f9c4ab1c1d00062e98215054207cc6fd81851bfe027400084171c1d07ce15081031bfe06240c38e171c160c140f987150e46124a02bc1031bfe062470b84ad009a12e402b8e19087a114c3ef91931c1e17de28b83fe8973061c70582a30312385c25681831bfa01a437387231c32114e0c38e0b0546062470b84ad0c6e10f62e88e0e87f707ec02e8dfb1c32006c01280390076368c21e83191c16114c7068e191c26106c0058dff014a0134707849d07420fec3b491930df2270c1e48e0508ce1f44686845e88a7002c6ff891f020e385221ecdfb00164c446ff441386ea449a10fc1f9003a03e20fac49b0746114a078c21f1c31002e0788e0f014e38640058e15087a384c897915300ba368c00c81851bf6144c0fd9245031214b44a540f1830a37ec70780a7030e38648a9805d01e238046d18019043612e47038e131226247c0c481fb1c2a14b435790f10a262c82078c7fd1c2a44bc21e8e12814f380c70c80a71c36454c02e8e010076082400587c71c29029e70180a71c0e383c70c820f0016385421e8e13225e104c2ea829322a638046d181a30bed002e70c891f22a6384c700800b1c1d029e70c82b70c96384c5e28e0e8017029c21e86bc801301341828009232e1bac8e0800f03e90026004800b01e12f8e0fa915719ed2c4624f90d4938701ac14d91968edf0ea45f543fb87f6173c2ea83911c0517d62ea8e18814f0e84588849d014e0fe40c28dfb0312270a053c5b500660e843b486f91a2a119c05344b98442086c6908bc51c0d029e3b886cf0ede1c2c588805b1a422f1470380a70be9016e050805a814f464c24e8051014e12e40c39197052a382a50fca1f07f52f1621e8e150ffa38348a98e0100662f140c48e1707422c4424e8051056e060c0c281871bfa37ec03480af0a2e0fe43b486f9002a4bb40d28e11015238125e2c43d1c2a1ff470683a11622386c2e88be70ede454c3858da30be510f62578531089210f40324b11882210342028d210d7b38543fe8e0c8973173c0348dfd00da38440358e05176212e42ea8e1b1c06183435e8cd108c246942b08b76943f287c2fa489f88ee47d23ddc1891c2d00062e987bb0002002c44f44b98972089c10d8b111a4112e6053840f093a2f143c784b8978b174420787790bf12eee1048b11a2a63802544ca891bc610448554a89880a102c6fa4a839c6a31c2523ca8906fe291a521ca4306fe2a0a564cac91b0e3eec0848f049593435c08581211df529a60858117023a3a2a4edcc6318ba11bc5dd426b86e209aa4bdc97b04b6095c712497b9c420964785486b83da0aba432c97b10d60334432497b8192032c4bd413b8af204ea4bac4cd22812206793811b02123bf232bc6571dd11f463e88eed08da384a3e8c46f08d23842148c2911fde0a547f9429185220a6c7ff47ad81421f444e941ed8f5a220433b867d069e07b434d86790cf619f4313897317c6454c62b897519921ff448f9145162229a46668cc5093216d42378ac9019a276a4bac1ed12e604645f141ed83da25d25d5c3a117cd2e868d78b6092eb19ec33e875a917319f433b834e8f5b19dc33e834f0f5a07b433b867b0cfa25d45d588b919ce2e825d5c169146925d63d681ed0cf619f44b98c3724d6043c45c49738cee19f467347ad8f5a25d401486770cf619f412a834f19ce2c4404a8ccd0442089436486d300ee053407189729603011c1f84a698cee19f4580497594d225d40f686770cf619f41a78ce717de) (q (ReplayFast.packedGroup 6 0x1e0c2b84bd3817e052a30cc5a70c311c3e3878bd281db15f407646ff881e1bfa10bc339042d1286250911c972308345c8445189461142009c49d0025143e316850e86230dd41884b0f8af62c3a153d16b054d33062d3933e844b009c1124cbf8c364b925bdc57516f521a630e886898fb186c96a4c7180ce4c5a632c68b2351318e1bb922c87eb080c1fa430380a20c0a62ec3732555315e31391da98971a5c9494b91854a2e42621c10125112bce33e8af2985f1a3c94d4bab8b220d62544c0432249182612c931c88ff01041d6847f07d9109e2b384648843183487b441988122eaa203c4191512105420684071bc110663048427084210646f44427a14a109c6ee46098c12429a3f0c4c70cde1f842744c1b8af24b6a5fcc62726b52fc619d837f17652f4e5e982d897d71634356819119792f9e0658ec097a718b44214bc986fa310a5e2c68126792efe0fd91350b4a171a5ddc57d23a12ede1bc936e97670afc6214bb18b3249d25b3c3c516ce2e025b5c3e122b12d9e6178798964316642f585d8962317bc0f590448c1318248594ac98d1e135457187e894e30bc40714a1f819e13ba509c0cf02ad02b605690fa93d716e4637889893cf164435449e18b1e04ea30cc63f142a186431090c492f7169c2d5825292d702ec169493b851e0a141b8825292570f5c8724923a4062a6429b8aec924315ec281406f80de25ec71141bf849206fa489c04509fe43f40724899857a0b72424d31f065520b67c98f13020636823fbc34311311f961bb92068fab134c64f470f8c3e210a055c61d01550c2e340830a878f00c41e3870f00f1196e0e487b90e72196c2dc421387f619bc985420584260812324c6490d4917ee11084230b6a17ea3d5c671059a0b2c3d0cca121c91e1e60f85b1220e006406f465f8b3219fc32f42718b420fec31480ab105a00fc13880868f0b0f5c9934783a6a6052a3bacde108d6377a361cc891e61155e2ab86c3127501be037897b1e12097478d476b8032007407046ed803a008491d898107dd1b0e4918557077a24aa303c0450fed17761778bee8b0b097412c8ff48aaf248449142238446032c06489e68a3f01043fb451b893215dc232849089630a6c14f8f8e88eb12945f84471808600fc0bf4431a67a1b0c93a442f96fa075c24943c186ea075c8e940ed96b603b429e8b1c81db15ec57080ed16b6150455940ed96aa143446d857509e215ec3518531080611c42a480ed16650eee0648337024649dc632429d8686449a076c44d099a11d42c28b4f0b3a0fdc33f80ed0aae04a40968a7d053a2904077851f0f421dac3ea8607046643ac15c86ec853b320466e819f0fca3f42076c67f07ee167442588490f521eac3ba87870f161d6428f86010c0e03b414e896500b217bc21784310bba0eec1e084b122d911d62668c4b0f521e1c28d8b4e88e32d5427d857b0aea1a7c65a91cb168e0efc3c1847108ea01bc0cf846119ba284a3c1c59b0f061e147a885f112c9144e0eb869f0d46144c5df82f881e319f407887a68803138c27090cc843b19f4910927d0ce9084e2008213043923be2f585ef12d508465608a7116cd0816200821d042208146cd4713838e1c4c16f48e788b2219a45ec01d002e0782133c2670b7122462ca81950d5522165be85c890f71884123837105191f961da84628fbf15ec94047c98c36200c02388688dd7035c3754349878a0d223e3c63b222d1eee3468bd28f5b0dd491082f88edb17242e686710d420be2391c3c50b6d0f8e1f191868e2b167c925471398de16ea37ec5c70d42226237dc1c719291be61ba8bb68de312645e484948dd707540e546bd8196033443e46bb8d76032c06688848d7722f406489ea8c6f18dc45980c913c118de06580cd10f50a261448e731cba095c7354117a32a2c6a08ad2bf022a18dc74881171ab918de08581011a8518ce33c90dc8c132a2420e8dea8bef359c56445f589a64d0a2c4cd1d09dd144e1e983e70a02474a287c68f0aee12e633e92c289570f5499044938c56172a229c37716d510f68e1863287ff152428243fd8c42091c30b43fb88b22242188c1d501ba0be2182c3730d2219ec47342b58c5a31f208ac115021a04848db42898512413c12d90048513097412c8ffa843f063495741f38c960ad20f8c47b23ad07be2bb849883970b0c97e41b9835a1dba0dbc02b083a1eb20d0c207034600a402d81cb0dfa1b32078c2e30ce902ae2d085ca814f183412940578c12013e232845f0aee15b2006c2531a160932005c1fb0013177c33a40059a1646941b640019c1e000470180091bf60644705829f0016384c0c28dff014a00346908411093a029c00282151c3100360068064802710143fd400d8016384c0048dfb031637f403480011c06013c0c28dff014a0644705829f0326385c2018b108013002c709849d0002380c027800d1c2a004c6ff80a50012145c70b8195031e382c6fe829f00d2465c8c981031a42019420184391c320a247064009814e002c70980091c16065470b849d00ae100c1ff876d0df6162202bc0131bfe040c02b40a7800217d470140098016384c0098dff093a02940008e03053e17d400440138016384c24e80011c06029c0c18189030e34846fe8e171c16028428b8712801b002c709849d0002380c28981071bfe029c0c181871a42) (ReplayFast.packedGroup 6 0x1a043f183569117215c44582bf0d0205c410b4ab9825a1c6a18fcab10cee0c7c55786250d16394438f8a53155227444ca81c90ebe2ae232fc2bd155624a432f8a9e95732aac4948599019a34d232fc6f10e82197a55bc6f118de309216ec4cb019a0b741c04ab58ce20b141258cbe954b1a2c0f6871e94270cfc0cd8a12953b18b4042828c863f0c7c5494261984a071415482610f812a6e34581bd24f24c5218fca9915620c7c554935d152b2a842a88aac8d8b219c7098cbe863f2a545528ab515820c7c54d8551889a0f1426591110a6246043cc87930eb2444c589925d0aa10c7e18f8abc8c3311341e286c524ba2f3a18fc31f0cde49e454e863f0c32178a54eca9515360c7c56084c7156a0f1455c91110a622a7427445e9803a495218fcac10bd2169c18f45e9952a2a6c5608ab5078a2adc552431f8d1619dc33a863f0bd20c7c88b4ab7957244442989181153b1e6439890df0bda24ba138c67904e125c60ca8b8c88e3091c5e183fc87f70dcc9718c14828315e41b7814108e22e2406b897084e3187440f85a11c2a0fec138481f86e6389a1fdc3fb07ca09241ad8d6490372a7440d8ab688b7322422d802288e3072c161836f0282207c2388b9524792ed61b98bb49c2f0e6433a4b398c7e2ce270ac5770729384e2d6845c9ad3186c97346d9879e248212dc02f04b6069403b86d90f6934b606b922a8eeb1dd4696411b9ad2046c7834e11821204146c44e0f83ae0a3a706c6250fb1382e06d84530ce64c8a704c0db08a619cc2824e078f760b62702c5ed21bd2ee62ba8bb89c0727947c58d89040e3e5a700c62b26b537fe0bd8c1102ed37f61bc82869b93036c1bb93230ce60bd2440c8811b9137ee6a9840b1dfd36b64408d61020a36025b0c62709712aee10c8dac92e319cc644824921d506a626681a8926324c44b88b610be22aea4b8c5ef0bda2ada498c93112da17ac4b846ff8dfe37dc8bd90b4909b19c43368673025e179237fc84d0dfe37b26fac2bf057a27226f8c63f21e137ae0c981910d59379e31483e10af645a26f1c3d726e13786060923c9bbf07ac6d74dd783d617bc6d7422b8bda08aa285c57d0a15371633c869124222da26dcc5a5035a171a6d9c38b268136ae1c387c693630654354838c90c321844d841539b56054c0a88ebe9b5700040a78e4e9b473f347b9814f1dd51cbe33d85331a31098639782609753367c5d4911b0d3e44cc1f64d9f87de0fac31491329b2321a49af4d8f80ce01b471e4d8b8ac649e26c3c37106c9271615489c49ae701ac033806d1cc935c685f85089adb496c95d4d6794560ce44a747539e0e3cbc1c98f2487070e0c79a84a51e710e0e25484a31e8104ce1c183530ea645bc0994d658d1e19d4644c4e309c2008a1d9c3b325391b0e64486c31c5611bc79f4d638b021a920afc15f0d4933c62468a50997b13fc07146138c4216bc1228612996b052427180c2855b027c11382ad1431228665e88a08ec716640e387628fb319ec3ec4c95806e4d5262ac0011dae096476d4b65a19200024c9c1890d59114603580671cc50e9e2288993074d230631588c107e63282133c2a9038a099a590c49518aa123a4f6c1c70de217b45b248b18bd616647a847638bda16ea393c5ed192910b62f583f70cfe1a843db87bf0e4e1d8c59088b108591bc619e90f283d30de446c40e986f207a446c80e903d21bc41ba837114f6339c0648b31025a46cc39b873f0e921c148c28397225107a6074837906e20dd40f48c490de227b4595895111922bc4067819f01c6066c65a82ab154127b662489ed14ea227452f80cf033e038c0cd8917055632d452949ed93da22d4066833f19e214e415588a293db04b4064833f13d934d62f689ea9a5f497c4f14cb58bde3b0a378c37906ea1bc463ec19b10f91c6e1ab874b042d1bc669a80e906ea0de41b89111189214c44e5887d13ea44644f145f58a7a17d2277c6a30d421bc20f4cd6309de07a463e871b196a34bc19f91b29a5f1cfc382819b225132d60f480c90e3531f61b88b2794f229c63af8a7c8e370dd41b889cb05560dd44e8837506f207a4277871b05561a8448089fb2266312413b8a710d6e067c697819b1a3d1c6e8f28c49120217c409689e309960f0c5068b2713fe111c63e8a0089df0aac0f480e906ea0dc441989f50192066c5358aa112a246cc02c873f0d82479409341e986f20dd41b886a1113a21f446c82ab1146216c19f805903d223448998cb5189244440e083b9116a14c435e84ee83d30af40e385f121a6325439e88d50e3608b40f4917f11ad358e5ad8d5d8ebe2d5a6a5c3d710d134d61ba8a029a5f1af44f149ef831e43e2083c1071a69230669785c48abb157446080c913dd350e00d921281cf007c00d80e6942704b4962910b142534be5be81d90b9934861f9924e9a3b49e42954cf19a3a447a4f6d1b303364b8245fc8bf019603244f640e999e203a45ad435786fe0d5a65ec37f112903a688886a301d2163c65e4d1f9d8634e41138eb29a2b3b0c96b8f068df70af437d4d13857a3252686c3170a5533ee48f849899e3136c351858d2376062c2974cef83362272676c4db0b1a46ec0c5852885370a7c14d90209133066c46a44ef89de30c444c42dd98620b72292ccbd01d314940c580e899d718ec5ae4cd98cce19b43398c0c998b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bb633d8ac8876b00643764057876a015a78ac61d24512a465488f149fe74214845840521251ffe02287fe9fdf42846ed840b21353f3e33982e51f9d3fb622f8e1a9fc70ea478dc04507e138663458e1898cb0f741e58caf0cfa3c6c8e984f918c90f561ea85489c332c5c70c4fe186ee469a7e7cb0f058a2ab41f192209f67061c3564de18d3e1a4c33a90e91bc13e3e90286749f1b036c705922526453e1613c808a9f0700848604f818a762eba7b9c3db24813d4614993029e870b0c79c49eb8d2227aa0cbc19f032d3d0633786711bd6030a79fc5930d5138ae0a38e2a9e77051c2b84f3984d209aa0a1c371003e005c0a1921e9d3b09bc2b7484d8cce21320a2c4e30b2205142b94e319a521754695ce9d1c6234ac7a34f358c4612ec3c283d712560ec48e685a30a353cc61c493409e5f06bc3b14f278ce20b1416387a09cab189425d857b07aa395424c4cb585a232d2792c0db06ee372417a8f1b87ba0f2c91047d58a761f5278ac37711560bec06b92209e1734b417c4f0986ee34b491082f49e0b074c8668d2d1f653bb61a68d0898c312b463045e38c7a178a3b1c2c50ec53bae92490c09dd3006c0434a29819e28a276ed363051d3b6e8548b5a9c1315f406d8ff91c12488c2824ed98c5a1f626f4c59f1ced37761e982c515590cf633d833c90633f8c4188ddd083637a276bd2391b9a105c8434e65889a08d403a8e649d9b137c8664e859d0a022c0c04eab8b3e17142f281f71a6539ae33c85c11cd53a461e8937095a70e1c1b78e87183a2b4a745d0e901c13a1601f8043030139e618d86ac9a670f4c6994e7787c24dc273ac0b72561383e3158e0e9a4318ac6904d338b3e0f9c69943c1955a0f02739cca116fa1712738c19b11a539ae27986749cc712fc87d4e5d87ce2df271fc6711c7d396e33c8b7d0ede4392429ce5b10a5394635b89e90b9938fe93285c69c7b16748a04e3ba20e43a271ac5910d5938ae64485729c4b008400d81e09c43134c29747878f0e4c6a4f0c4db13c1185628284350a1106f60de86149c3713542ba8cc5016615c270cd0bf0ce9385607b81969c2723cc47f4e078cf61a3c26a8674854f450c1534d35958a008a699c67b217e49ca1ecc3d901061242698c00121923ac2600c019180133b645e84e499d71a843284c0186ea075417c803d18ad2f86074828c97131a6432a4b8580363002569c2c106760cba556c0dd1559147e064819b1d690d5e14383570515123e247851f09292b168318504955b03540114aa983ee1792551c37123312a6e26e8b8494ab02cc0704a3b863e2b1250dc4cb0f9a46ca4e7c129025a46ac55049c786f202142bf817c932b1894728492d94aa0dfc50e4357807e078a128cc1904a10c7e5578357063e249e1c38e590f8e24961648193031e0014197490583160cba38dc38717120cee0c591be863f2ac418f8c4906ae2abc18f868b0e3637ac4f5819f068a0cec56988a28e372b041ab43bb83360eea32fc44d1e290d5e5578ab106ae197c554935d0e3618f435587a70632179a38dc90514a50d5e5589269063e1c6c1ab490592522654555826115590d5e18f8aa9155e0d5c5588c49063d0d5e529875f124a228c1ab8aab120a2a82492c57d06ee036c42bca3b031e4072362c63b0c361b121abc857124e04b41ab465f8d160c7c5578ab117f22aa43af865f0aea2d8452988a3155624a449289d08e371644356818d2355197e3458bf90e361d7c52988a30cbe249c55189cf124b071c2cc85ed138d197e6248a9f13a2133432f471b8d162fe45b0837514a61c6c14e84fd17c11c6e3af8aa1114604b45558a1b0e3624a2482cab914350d5e4828925125a13341ab430d825a133418649eb97f219ec2be89ea9123224466a430d861a30ea4f5c3731c0d1b1654d86c4938f03244f546418c82445a395c7b70e562e1a19ec4d317090cee19e833b138d2b4e54f8a1b03362b4a637c4d909ae07540e780229883356c3b74bd58c7e1aba5e7c18f199d0e9e2a783a697872f0c5e7846b08d239d25e7d07f08de39da3bac7751a6611a42378d30978739e4847846d210105fe8ef817e953b06349a0450b8a12142c2698548952b036c684433d86660cf251dc83f0d59287e31f824e93e70de454e48e5843e1ab241fc18d242d1d8e3b582f8863f0c7c54c426780ea099a2c6cc6f0ec50c7e55891e5063d08ae0e28c2505521f0438e822a863f2ac433b8aaf063e2f0c41f870f155227443af93651556287c2c6859913a24d9455088e509961e644f9873114360e1c3e38929155a071c2f68c50943f2a7c49484c9038e3a122c6c58d0aee33ac26d936091cb27445509365223d20fe5e18ab1155e0c7c55489d1152620fc4728a3b2466163445193651cb2287c50d879d0e8238da51dca951551239654f89291702071c3cc879d0e621d0470288e514752f0e560831e952b4d7454a8a929477286c51d8aaa971b0f145c0914f1c092e26161838717a92b06161836f0712399c3564abd98820cfc8aa4a138b5a48724f3c62d09710c7e18f8beb130e2ac2292c58d0a49239e31d89e69117189431d8459037a239a292c52519d91f8e33e83770f750c7e54c831f0fc6294c55088a3142627421abc59906ad0cf619e89048fc70c7c5588aaf14a64a143af8aa115522aac2658599111604b450d8357857e) (ReplayFast.packedGroup 6 0x23647e580751c89381e06e80d516fa381a61dd18b08852e860e28ba11f912f365e68c3a974330945d04ab9957226da6b8c339147d2f9e4db8963157329ec55c8b5296db101c55847a196fa1e8256ec63b25d2300c956824a95732d341308b4491cf0fdc5884513855e35a2186c30d16890ffe4b188d914f62cc451f8ab916990f5628982f885eb2b741a682f505ee1a8c0e08b57033e0ffc45e8e2511ce2d145b683d517cd2db670d84d508be33121ffc2f505ee067c35183ff17cd05560cf8e7b206e3b847dd882702aa223c0f588d295bb35c456e497796da17b44bb430d936e2c6c53d8b3116a623641868ade9ae30d3417b819f17ce0d343518ff916ae4d7488283ff117a052c6b891550a9210544989094a2ab119409a4d71833e1e2454188d887ff074c0ed8d71217e0f6c1ff4ff99ff2389228cc3890a310cf606e833c9fdf3fbc0bf51499ffe2d5a8a3c63d16ad1d56341875498cb2ef45dc8c650a912c5e58b92d096e3422c3b58b709c2b43742e54b3b8b260e2c70a4b0791d22a2c59d92c9160d2f9e08b854715fa3f2c5f388d89c37045c8a34acd8dfe0c7a40dc81b0a66386c5a245b987ee16e240dcacd10352c265848aeaa28f44a470dcfc90f7e2bf43b390ff16352cd67f68c0b1c352c7e86883288fff0dd43ff4b03963e2cd429a8b029e571dac5534e399c723cac0004c63a386318c16c512995be0f1457e4fc98b7a2fec2cc8b6c9d2f3a5c7e4511f8002349407e8e1ea23b34a420b90eea2373ffc3138175051d446636383a90b61442e21690de9f6706247d950f5a1ea4b2a87ec45d0c2d2e5616181cb172a058443d413b8b2204ea6bdcd411d6635ec07e8ef8a1f303ec6b050f587a62ab2280c5010d4943ce0818e8c9d8b2d9476250dd875245e286dc54708854266221841f063d2dc62d88b70820b4254859819f0209424e2ad86a8a09f4bdc89345db8b32176a7f7c041021914962ba852482af066c0ab486d833621b25f6c63917d93f2e0cd88d89e0f17ac54d4ea18732381a55fd15d1f9610747504aa7849a0d9254bcabf152e113455341419cce05023bac69f0d42141433982f88caf195c3ba80fd0d850d961b2818d21d53bae1e58aac9dcb13fc7754dd580de03f46934b3596062cd454092c911c12a6e54d91b09ba7376c7e2810f1dc923766e98fee918b23141fb88dc9ba737546e984172131375621184091ba93bae8459092823f0f9c827410d811605fa082c105021a047c7834dfb9afa3bac7da45d99bf63bf22dcc5990bb22f642dc43b78ce60eda7a2ca7d06fe2902572c28d02ea12e2566cacd16060ef41e18ae4959b0efc1e18acc964b013c2b941059e8a041484a4a4d949a03bc59243958d1a0e52775c40b1f6d374652385eb148530d60c5819106cd2c4e5898c350c012c261e28b088237046c6e88fbd02063cb2082c1051fbd3b9e35b8ccb05f1327e3d38c9e9d9b075c6314ebb8d0a10241d54ea38df2075c33893449d3743244bb4d159fba10447ea4a9b9a2a043c74d482f8cfa47a490e8ecc883f44fc417841f1dd51f4669490ef081638e40008ebb02a23a8a212c4251536008a32bc7d10cae3b9a75dceb908163aea86bc68d0b4e20aa86ac01f07dd214e6108852a12315f42bf83e8a11b06440614feb9c1a0fb2488d0d512213c5e31185a50b95373e3b680dd110910362068dce9b3336646d04def808e0fb220ac4151561048691090d6821715ec24b4109821240dc0858f12821304840848f168ba317442e985d52119174681885d1207936c66f78da70ba236c26e7d0892122373a6ccd031082240d255dc4bd0dfd0cee0c8833a8e6b2aec39a8d99041a400a55dd02915763faa85bc0451d15424e02283ee91db30844764def8ba637ba708c47908bd046e708811a95b72b6c1f7508b803e006c0704f8f8cfa03141728f8e995309a487b48319952314237fc8310dfd3bae41791489b9b19bc77544158a6e2c6a206c4151b9a10346e54415882a42da76bced71ba2424c208908a876f19c41db50d7955a0bd286ac0ef129d43460c986aca19324f42268958998f032c505c3c31416331a85cc0ef147d42ce17982f50086436a84bd08d207a175484b4ff39dae3fca43fc71904611ffe43f81d70ffe0bea713c68f1c4d42be5be921b10550f565de83d517713b6e1bc8edaa15b196427650aba2c60f849b481d91ae1429e85e89b4a14b03a49994e278c5619e4713508f8d1e389a840c59f1ac9144e35186a124ad10be0e787ac84d7144c0eb842f0df23fe41f3922084870b3c121826aa0ff0b6452f5063808646b26eecddd10fd262e6e4898a91bf071c46f4edb8afe3b6a46bc19b11ad37766ee82f2993f152c64f4dc99b920f4c548504f87a6488281fc0d901a62df27f0c1eb20653d461068f5093173f8406d8dc9008e262a811ce3b01c126563458994a03b072c66c82f89fff1a2c5b04c638c56171c338919118c53fee3458bf8885f0dd4657842f092619c418843c18c564ae41f985cd07ce0f027fac19b11a124961c28924903f1a4440f4609812a182202bc66f00ad26066c789809d2348047c64e7589f239d2634c33718d12ed62bc8bb488e30dc42384c4b8d2a312a6c7c5a31d212da60348d8e961f135c587400780a2001a218c68108611f0e3488b6887eb026c3e1402f805e0fd2564c41721a1)) (q (ReplayFast.packedGroup 6 0xf768f6837507ba15242a38e5516ad10fe35186a1228a33ea1eec00b0a8e135426b810523da1a8464383750cde131c0aa90fd16ae0abc675863107ba25dc1c58b450b361ab41ea858322822cc21eec10523da0dd45ab843f033e0f7221fc91f055e4c321eeca9b071643421eac99b15ce2ba449e826114b9002e08288530015090e1c580f3065d002e00583dd0fda0f5433e868b020a0b0433a850521ce090c0ea915316ae1ca447d83a904d612ec21f47298b5a18ec3948022848707841f18039008e090a282c3dd00160f540aa91ed0d460dd428288e3022e0abc52683b11262244239ac2af022e067c39a882711ea3e247d082571f5929365b782b11223407c82c90772092095c10188f491c71a2c33e931e90cf44fc18f43dd820a0f74429cb57088b0e2c35543dd80160f5433e868b020a0b0433a815511c6439c22283dd03aa2d5c7ff858122a6185448890db04d5185631d909310cd111634581050cfa238c873800b07aa0b0433a8155209e2ef4283850505d60ea402383ed0d3e16c40f091530c2a111442948e38cfa1a2c08282c10cea0f5400591ed0d4614144718911149a16c400d8a8184d6017486d4a4d91c604148f6867d0d160b0433a83d500161a8c2828911003209ac02e844284d7018c135491187520fc400c85b091c704145ab87f987161f1a1eece2503c22c0401c90988017151c08282c10d1619f43fc912d07ba142435191270632002a429c2b705151fe608282c10f430e2c868832e8c2b16b422e886687bb1a2c33e861521ce15241ea84fb07ba45240f046158a9247b4351861523da0dd435082af0caa2d5a005c00b222d0f5633e868b020a0b0433a92370b4a07ec082867d0d160b0433a83d50f4217040ed805d0886107c55847a18eda1124082815505821a2c37c867d0cea0f543d087f923da1a8408b819f020a0b0437c8bcf055e19541a8936310a51fe608b82b112f2112439a47a18a0e14142e086a323d90f5608282c10cfa1a2c33a85470a920f6c1ea81db179e2d5c2d28f410f4105560aa8375020a1fe4470d1bd070e0a823fcc155020a0b041ba82f9035e094c0aa810505820dd417c82691ad22d5a394d117179e42320aac105058205541b78ad3070e46f40c5832f234a0c460c78bd482ab0c44127410582aa3cc4082451990ea0714470410582aa146408242f58d161fe20bcc57702f10416082815505862612121c44305e90416488815504862d5c345836f1c1a0b0c1b2872911c60bbc134896305860dbc1b28a630a8e045c8829061206e083c082472982aa2d5c1b782430d16383416189111e560c462898b5685eb1adc135c31f0a66150c89f424382aa0bd4394891104860c4413585811ffd09ae0aa82c312221ca452682ef05ea090c188867d0d1609ac7f191050a8e045c5a28b0921050c46161867d0622035470c426b8cfa18ac0eb859f04d643a470a472b8e563142394c2f502aa0b0c1b7891106ca1ca48318a4d91c60552394c1550e52238a488ceed02a91ca60aa913705860dbc0e98cc1154d18a6161836f06c90bd60aa82c306de0d3436e862906ca0bd4394826902aa0d34684930923160444488472982aa0d3436e82c306de34241b281af008646b455386230c761ca46c890cf0c9d0bd60aa834d1a124c2436e82f503ae2dbc8828a4d1e590bd60aa834d0dba3424161836f06ca010c8d681af154e0bd430e868b0cfa36447758d6285eb06bc02190f51b21055617a8155132a2d5a47dd0e711f51d5615f83c50ea91bb633e81cf03aa0b8c6b242f582aa0bd43768579229129be217802294c3188484746ed85ea05544f08a6f14c21bb42a38117069a441457e8b4515be26dc4b183c5038a420c8068e2516011bb617a815506ee036c3768c6494df055417a857914c22d5c3f18be694c3055417a857906ee42a45ab497792ee2d8a522cbcd1741222e01f8f84858f29745438a6114de2a041638a8a87ff3a446e48e091f1a0b8c73542f596ae1d7c17a815516ae26541a6910506ee18a4230896316a62b7c598844d147e3f845a6415582aa2fac0aa8b5707fe164c66a47ff9e5e094a3dbc68b1819186678d8b0105f10f060eb83c082ab357451f81550f6e186428783fe8c331ffc53d837f0c311ffe1a687fe8f6f05545ab8fff0aea0ffa314c1fd233e4d22135c37504d6075c1a68ddc8c330b9c15f8b4512c62bf43148adf078a2c142cc8e050f6e1d0c5e285ed0c324542314c9630c5217b45a6462985ce258c57e8adf22521c1c3a28b4d057e16645e28c850c3313246b342f5a6ba2d5a173c2e7145619fc52242e78d021a0c59142c78bda18620aac155156a2f9a0aac2f502aa0b1c1738b57215215dc1ff42c78c523a620aac68b0cfa0bd433992ef11161e2455a8b57058e0ba41718f270a66150c8828154858f188c17382c726661184866811f076d2ad617a8ab516ad222e17a82c70ce219cc8e18b570c46172c1ff91f5198a1a8c44582e51cf5222e1a682fa85eb0ffc55c8b5705ea222c5f342f585ea0d344b18d711c352ae655c834d05ea2d5c56e89631cf63cd46b885430a6642245588b4d07ee2c6a73dc9631ae24d344b188d9136e2b7c03a8a3f169a07ac0ff8e5e9c0f074c3d04ab987fe0d3417a930916ae381c8828e1b11162ae4488d105033e209c4888efa9c3726dc0cf934d15be) (ReplayFast.packedGroup 6 0x2c0e1a68deb0cfa1514904811f07ce13fc33a8b7d179e030a574cebf1b0a03f47814ae7833e2b76413911f10b623d403a893895a7067c54d89e50bde39c24ebd0ef02a61044694421184223ef228fc8a70a3e275a55ed031095240e2048cc991b4240b414d80909573111c418495390ba246496489528bc70f6c2f185c482a7054c7ab8153184e3a9a55ac3f3004607644c046c5a4361b140114aa78c5607641f385cc8b9718ac2d281d10b952a1e3378d17217d219e33b8866950345649218d0f008e4bfa530c8bf01c6315252ed21b1cd5293672e85e2948b17142e380471ad928560fd85e9263d0f461e883e524350cf606a833c906720cc1358978934326840678874942701946cd49f386820cfc47f49c586820cfc42a48f39c2623cc0e2897c92f7453c648497986820cfc480497780022d9412e8ed292e30cc46d64911825a27e2482c12d230923ae60f8b0e8c0b302c23140d381a60b1a2dcc1c90b7113b630284ec8b7317ac2dc48e398324daa46fc97b19a21792433c68b0e3d0ece34686210766285230fd1c91eb107b60f68b76810315fc0408db688b7187c2bf868d06e6482c433413f8af204fc22d48bd90a62a22433c4591829214e01091ce9037206c62e48498c763cfa40dc249244d11c622c83fd08e219bc4b841bf859e06fa1eec3dd23b513b61e284ec8fff002c50147f9819a2af23f6c5ed176106fe2d781be885f006421743338666237a121c2cd04851c6e38d800a8db30dd470744d789ae1b62138c68d04e11f8e1518c608e5f19dc3974637829a18da3e6c54719911cd622e83fc8e534dcc60546ed8d1e135493946c581ea212235ac2c9120a0d9a1eec03d07b9185626486b48bc719bc81f9322865b064c19645e187be0f3462e451986f2389a289c3db24891416315913289f3033c3e6930689ef307c7f644ab8a2a24b41fb8a46888b19d4295831b00bd0f76129936a87ab0ddc33885a30b4a3c2a1ccc3e707a642ba163c68d1c2d09ae0058b5a820b462c17c400b820a214c08287290015043637f8441063d035e0bf803f0219002e0828ad300160ddc08282c105f2114c345867d058e035c5ab8fff0c4e2b942bc816302da094c3db8b3b0bd1091630892790ce9035e00583770cfa0b1c530800b06ee041416082f901a2035c1638399095619f4310868b04d6284c6b6824513e643f2163c00b020a0b0422983dd16ae265422283d50cde04ec4db8adf12c60b1c5a98b31148a2d121eac67d00162d5c4ca8377020a0b0417c868b08a611147f184f7185e0f5227bcb57088a04146d9826a888b002c1bb8445020912ae0828b5700160ddc222c2c105f2035c0688b7d229910fe4e2897887bb002c33e8b57132a1f8c2bc86c487ab041400582c108a60ddc17c80d7150109ae082800b0582114c2a3837705f2035c068868b0cfa437461d826a865339ac5dc43118ffa10fa186c31f015712fc37f400b801636cc082400b8cfa1a2c082800b01560b045698b85070e0dbc8de818b065e07dc556832905de3a1c188824d07ba02cc0118045006e151c08b844310cd02ae005810501560bbc16083d481572d5c005830d0ed602ac0f7c75f03f502ae0828b57088a0c34005810516ae0b04345867d03de12ac28780ab26ba2dc2055c1ef16ae002c18684ab06ea3ffc2a3876b0d1619f43c280ab1996315c3818cf116d912ae08282c10ff2189c1ba87ff18024daa0f7c00b061a1dac0828b5705821a2c33e824b0956189427b84bb0f0a144c8118b71008a00f40f744f78a8e002c665873489570414005830d0ed6092c5ab84ab0ff2002c2a3868b0cfa408c01b873489570414160926116ae188c186800b0ed6092c84582ed2152160430a845f0b9a01140a280e0861b04145ab800b05821a2c1868e0d05da0f561c58b1e861b04145ab8445001619f43458b57061a07ec89684f509f23c5c8c59098861b04140058b57058212ac93082ed09ee19f43458b3507aa0c3227bc0dd0d1619f47ff862726d613dc60643d58cfa1a2c08282c101ba035485484f707a912ae06e80d50d1619f4750861b07321b1425c84f70ce90f76315859f216e172a055c5a1216e02aa1eacb7d0ce9055633e87e8801704140aa800b06de3a1a005c1050582002c33783d508260dd417c8b570bc6141489a851887ab002c5ab8ea907aa2d5c1ee8065082b0abc1d843dd820a002c5ab83d50bc210542558ba30bc60f7408b819f1a9912ae160867d1c4a22f489a84e524c215dc17582f4882b17841ea83dd033e4c8425589e9082a24c47ef8eef021e37e22f0c105058217843f645e3832639e228cc38b065d141635583190bc50f561ea8b571d52002a1eac00b0cde041416083d508260dd417c8c6f16ae3ffc376858087ab0f74005866f02aa141448883d509c22d5c65f851903822c04471881a8a331414488811707ba067c4b18fcb15fa3b047c480cb0a310f564888505001619bc263815516ae32fc08b8b03160e0f544b18b4d0bda23ac57e4911801619bc0aa8b57197e1354282830c91c7454c22145058016141420087ed96ae002c337914c8a0b002c3378105058214142c08b57229a42a489a82eb24c114161ee800b09ae1364866866f0a091dd67128cec8a0b1dd42e343dd801619bc28283dd020a1ca616085e1a26a1e821eec00b0cde0f74282d1470bc1))) (q (q (ReplayFast.packedGroup 6 0x274c1d1878c815b188c0564009a63e002418a884c8303066c049417d87522a22059c18102fa02cc3ad44078d461a7c15b828e820f041c29f806480df072c00587a7080e0dd43af841f228a1a84899934f05c21a2c1bb867d08a619d4255824f1bd6067c1588b4312c226d4144806f038a3b1407d8f7b041e3de2229cc6d2181107e203837505620ddc0cf8deb153635ec4b08227043635d46aa80fb1a75101e42682f887ff0d0c5d14325808e01048ed4081835e0c941da8625097602048d6892b0b4209321dacc0313d60c941ff91ad008600fc60183b5176a4d741b98039008e07045ad8b4715fe110c2988139043e46fc1b38a0505721e9c19882d70e7e1d9c570928b16650ffe19281af076a21a402383cd2656300c2f081871e0a07721dac2d9252d0c961928c0305b24d745ad40d581aa10242118d82864b38b40d7824b0cee0b644d2861b20cd09ee26983d307ce3712128c58d0de108fe1c6805e8367027c1498ac882ab17a4873410790e603e2078c67d0752186206ecd4d14d2037462181131aa5037653481071a71035e49a893f129625342a88946805f00bc06b86910d1619a41c6805f0bca0c9448340d7869a00bc06b815503660ffc2cf80f101b906ce06b834d02aa00bc249825104f6011c25c81e1047e06cc2f2427ba64619bc0784251909a114a11ec27b056105561a6802f047a0bac078866f0b3e16a42498251008e0fb476c815485ff0c7c3af8aba84a3035c1a6802f047a03c4337859f0926461c35b840681e33734078423d8f12035c017867d0926019411e876d1a1e13cc097423d89261e2406b802f109a0bfc27982f906ea072c33e86750b4e09442d5819f076a107c1588b591bd612ac1a88827047a23d49b18dd51a6112ae2ef9330883f0be41ba867d0cea16ac2d383b50ebe07e417c8375039619f4128819f055e4c341a89363104e107c0c588f5071a349c1448417223a22847df441f86a2047e47a811f00dd0ed649481f9055e0d4217fc2f906ea1a8c0cf81cb1772142458384d90296430437f8019010e1f4417f875f09890bfe1c6892e84ff254c4a140dd8eda343c1da81f881b7298c1b240d785da0bbc172802f0f12151465780dd162d03567e384171b0100be017866d0d2e3b9c348868b071a129c2558686805f0d3413f802f05d60bbc06a928709262fe42be80d681ab00bc17182eb069a09fc06a84930fbe12fc33e80db16c21eec87b862881b71a7c32a8e2d06c9035601782e305d609fc06a834d0cfa036c17f86b70a8a1f7c203c0ab160d036e01782e305d60d3413f80d50cfa036c17fcbf70fbe48d206dc02f0d6e0bac1a6827f01aa036c3ef8b07097e101a06dc02f05de1adc06a8923083e067c18f892d071a3f0c6ec810f1dc500be1a6827f092600bc1bb92871c16036c5fc857d1fdd08f654d8d7b11ea08f474b8f9f04ae3e1a11ec429081e36d412b8d96805f01942498b09069a09fc06a867d033e1e2429882ff0b9217641dc84fb26c613cc5b092ef097e119c3ef8fcf08ee08f46f5885f06a2209c88f811f1de63be477f802f1de908f633e86750c9a072c1c6867d25de067c0c580f9220e0abc2fe931506a2209c11e88a1148e1454521911d221508f67d38815047919360e5838d0cfa19d4977819f0c9a441c2fe82af262a0d444138a9b1af620546e8823d9f3208f47bf464d83961e0c1c6819f153644744508ae710c517662e482ff033e124c584827f01aa12fc8c381ff09b203e432685d910bf192c998464d8396067c1c688dd148e3c1c52145c985fe1e240cf8493161209fc06a867d26120bb427e8ee509ea193497785d885ff1e242498b0904fe035433e85c90dfe13ec2798b6125de0bfc312926c85ff1bfc0e5819f1ab6326c07c82ff179e275c0cf8a9b15a6217440cc5eb10bd0bfe37f8c9b1ab620646628ff7055e0bfa40cc19f0296275c46d45c99dca1bfa13fc0d5069a23bc581827f008e12e456d81e103662c3c88844b985c619f40e7871f188109fe47780d5160642444f4837716460be440c8b3b0972172413f817e96770ddc4f48b2305f2206415885c8966b0c7c5614b238cfa0b9406d8606961f13cc07848ef81aa2c2458189e9161e23ba58fc01721a923be4778b59033e37ac54d4b0f869a3b948884b0981aa2c1e18f8ab292df302c22e48ef92de23bc2f88b5e960b0f0c6d1496f91de25ba581c0d516b20c7c2628add80ca1bfa2ecc351104e176408fc90d01de252206ac11f01aa1e2461c8add0a892b9e02c8d9315352b7675183e1097e2a4a08fc0d50f1230e475180d50f120ac42a289e90cfa047c2798e6b25de17261a8896081ab03547c684938a8a1e2206ac5c9092603541a6878910d21db417581db16b2188c3f390e50b462a4c0438e110a8a042c25f4a93855e2f2a497c8a111b9141e85f85068b930bbc665867d0b9a172499392410c5619bc15892ef06a212f437f892e8f1344441a640d5869a07fc06a911089271be40eb8671092503563c480d515262b741779327248212f256eca930f1203546f5876d03ae076c2a283ff1bce021c99881f3033e1c5c56e4a9398721e2406a8deb0a8a0ffc1e0811f07c24d8c735933103e60d44573478999961adc4f4876c81ab2c0c37f854507fe1e2417780d51b9d1e261e088691bd6379c5dc876d08c21e2432bc6571525) (ReplayFast.packedGroup 6 0x14c0cc811d206e172481c810f1d9e20b4058809d20622af404c8f610322003c01284e709fe46ac8178c9900560e8404880df183e00f472f815107460f1c819846708b902460158191205a3d84034809d0096014c8df809105e618648e682af180a397c12a829b02a204aa048c2f106ea44f41578e5f204a0a540c040259ec201a405880e101c61dac8598025008601148df837504960abc41b8090801f0644058809d18ee31e40a680e5115602a4291817d001d03960c8814d0162027425c800f01530c9c07c400f80a63264817902d1ec22af481880b1009631dc63c850d0a4602a472f803d001e0b1c60c800c8133014c0cc818b105900460298199023a40dc2e4810f1d9e20b405880111cbe026417e832105920b2c16084b9205e03948188abd0266062c7b04133804e40e404e8151074640cc094902d004e40e40258201044a408414d8132844b019c12580a704aa40f403b82a32339039605884b9192d02660088e5f00a6066408e90370b9240e40878ecf105a02c404e819103164c248168f610a1a40c455e81510132278410080591b323264867804509fe40cc072854f0586242c1bf891484033d848169039015240bc02284ff01ca0ba416192211fca0e7c1d6825b07f240cc81087690a9e33643bd85fd08a902a67b0902d004e019c81c804b07461fec819876923261b4c4e1919700ee408414a82a304aa409481e80a905650266818805318ee31e436f8099205e32641d083f90ee21b3c1028224813319c427f90b6802319c40298199023a40dc2e4810f1d9e20b4058809d009631dc63c803d0322062c7b082012612004404486df1d16026427f853b1962326451d4011957a40c42868069205a00f463b8c79029a05d40b9800f0376008c1cf801107f2464c8cb8295204a301c13688288023100c6cc91d91931003e818806920420a6c46589c32372004400791930e4a1ed41fc82551b322f7c64c420183163d840348191205a00f481c80b105fa0b2416582c12436037c072839f029a13fc31f9021053604cc8188abd19321afa099c35300d20804099463fa05a092c136861987264092309c46f09661fba2fcc5cf0bf1178636585d9972208922e4c193105906060338da1009647c4369902503023f922d4cdb903f1169e1ea914c83cf002c31f8b39222e079c4d8458d8cee1c3a22dc45b05b115b661a852e8ad3216406488fc87af3b2c6a782071da106867568ebf1d5e34e4761842903410e5626385710aa50a9e33482b50c56363c9a285c507ae0a9c8e684871a0a2f2c35c83ab155e103c34342a793d21a3c346846500be0a9c8bb88330cd50ad63158679010a0ad438f86691896171215ac57f06f219e41ca82b48ac329241bf8a8a856b158415a86790e3e363c48345618afe0de43158edb26de4be40c38d8f08ca017a15ac2b520260f5c262435f8ce21f1c1af8cbe8abf45141a845498ece42b223ac2c306c90e8e1d1846d08ea1b4403c45158cde19c406144b989fe4ac2255c6271bf9129e6ea89771d8903ce07984a7082e103c6c244a79fa610a46c144739342260a21ec43d11f111a606c90be887b10f45048bd71305114e2a492d90a8d10f64b68a09137908fe00d86910d16018421e823f0036007c010928f1d761a1a21ec01b00c21a2c3489139125a129a209c84d0849100637087e5005e2a521f2c343005d0ece3d3800a843b0aa410e438f86e20fcc0fd86b4827f4a1409f437b8cf21a4469982c90fe50d862cf8d8f1bd24dc41f285e525fe367a10ec1c3071d079e1a185a70d1a19f41ba84130c260ecc3fb804326a904fe01787a6817f188c88a845d027e02fc5e541d187ee124a0cbc1d903a2008a079cd151b1102fe0cb80f30ad21a3c09f867903ce23c467080bf21c9079e07985610d1e31fa0cbc623027e4534670864e81e7188c0cb85c7032e4ddc07941978c46445422940f38c4644549998bc70cf2423c1b090e5008e487c44581e7043a34840eb819701e606140589153068a3d1461189c51b8d08761bd8623222a1a3c33c86490abe43940238401043a296a200c0470d1e19e4892437b8c4604fc32743618d1e159c6c5855b087a4ddc63f434ba4320db20d8c37b06c20db209fc62319ca21a48e186d708d212ac09f81b110d2470c0238679075a168472087ab25b210d43469111080219d46b284e30ad206b40d781d122ea4ba4325818517de045c0bb8c2114c221d20d8c62319ca21a425584350dae11a4239862319ca16848e188690dae0eb40238401069621a48e180470b421a340d84401880208720d8c4b9243206c225cc679248e19d20d8c1b112d50d2e255862319ca21a421a9111238611a436b813f0b424b6421b8047075a1a3433c84b906964bd46448d65196a087405f856d0a2a188c8e186a325d2192c14583608a2b4b7426ccc050ca10d2e43491c30972074c1a5811489730eb42d0868d0cf243a48668bee827f011c49991fb03a204fa255c62319ca21a433c868d0b42470c36b877f09aa11a405f91aa8927124c2558ded041e369a255c227041a4112249d0731b82085481340bf8cea439c05f92f488d321a436b85672386011c9bc85a10d1a362c0f386790312163c25f843525b231fc6089111008e439c97a90e91bfe045c47641e788d2079c43485910dad11a63118ce488a7168422f441f88d2)) (q (ReplayFast.packedGroup 6 0x6062bb868f00060544312816908b6077c63f82712262109c87b817d832a06c206ed1a3092d000e00182710006037400185770c4a1a3c0b48e9d229a0654427416d930e0d3a06ec1491301000e2bb8625000605f40b6868f02d209bc22b842701ba1a940a882af261a000c0be868f02da15dc312816904de115c21380dd032a283c1b682cf0ce2054416c82af0312064c23d834512f206044378f5d200e3fc47fe92b71cad06065418861192a2bba0b6c0030aee051c0b681950add05f60a3821282db051c4388f3a82d7135c69a40dd8d3a199c8754087869e0c9a001c5770c4a000c22c80dd010d05a633e8e8881bb1a3c1ae85670d4a19f4137408782a2000c22c85770c4a115c0439357049a06ec3478e670d3a3062043c68f164a09bc3328e888007054431285770d1e05a4352835b06ba15bc6148a5709aa13840439173092e12ec0c4860707de006401d8002810f15dc0a8862502d2207c34786a506ba15bc6148a5709c613541b7919b146a021c590801909760624001c24d0326000c2a180dc82d315dc3328f3a82a305441b886250aee1a3c35283710cce399a03bc077001d05460a885770d1e0dc4312920b0ad50546238850f04dd053e02383ed0a822c020a2c8c707ee229a099c02100360792095c36f1c5a11d208ecbb716b1044e7f587948213047457f8afd015244446d9854481532bec095813315ea289c084899d12822bdc08987450e720ccc054411395ee04cc57a8afb144e04244ce81450153278c08980a8828b04244ce894115ee085c52f85ed06720aec0e3927b028a2be41be8aff06be2a32099c133022604ac57d414595ee4a44185413395f604244ce8627144e250419c9133252207fc007834515fa04244ce91112482250476687fd116a067c0cd89e51f2d044e5138113233e4a440078109133a0d140eb81d50266047657d811d15f904ce4a08af715ea17b454c806300b236ba095c75f15fd042657e8afb0212289c12a8941055204ac57f875f03fe4a44157902a82572bec4a08aff01321d7c54c85ef15ed047604c8afe82270ce44a0410995f6042457c935d15fd042657e81091066250410e928513c504262fe8a5f01c22bfa04cc0990ebe2bda080cbf10e9642f204cd35d02022bd43118d0119ca2b1c2e78af905562bb404c899d11820fcc0fd8243028a289c6f58af1252203bc32f41018b9e0aac5768101250a25045138deb03fe17b494892d28203278c0728a5f13da2502072d26901c3249472c40a98b3225042f680a914be25041ba8aff15fa1fdc513833906fe10c43189330815325042f6867d0b9e02a45ca8af915fe002c433871b03fe2b1c513929115f6306c5788461089a411a054c9410bda173c57f88b506ea002c3fb81ff144e067c948819b1f2d02664a082ab15da2be412a87a70662026457b8aff0b3a4cc431880a9144e07fc6f580ef25220aa405bc2af1e2102a657c846704aa4a144f182a90386144483f88b501c6067c03a80c91d4a390c44580008133188c92191590b3e0f7c2f28e9f1b724a140ee40938ebe07fa03bc07716990246005834480f74c7c1a840798b4a07ea03bd2f1212d00d60c785150045009695a859480270de48344011890612fa007c0251b4200440078f93030a0422008c00f1f26067c0128da12076004420b9030802301dc0a68013207a40ec01a8e5f004a368404a804b00ce003c7c985d1030e40b43f18010802700d472f80251b42009c04a8013206a246c81284bf0bb2119c44b4077806a397c0128da1004e004c81a800f1f26100c21a8079097601dc3258187204a044481682952606095412c825d20420ed47f24077a05e40c481d8403029a00d472f80251b42009c04a903d08321da43b886d30d9e01dc2ec8255055e409203cc403029a00d472f80251b4201e42ec82b7204901e601a8e5f004a36840138095002640d436486d300f2119c2614025802640d448f802480b7152c2be850a804b009481b800f1f2604040484035a28a36840078f93030a3c4c07e88cf1d9d004e0078f93033e004c0078f9302d23b3c01a8da101fa024201ad1450027397c0078f9303063d840c49039206202a42578d9900f63c4c28b80992066004c8178da1021203f476784ff008a061c816805b006a013404d806718ee31e481d8093016e05ac0b68649056d02de8168f6101c603843b5908b237e02dc02780a70bfa0c0c81040a980261124817409988d60e9a049d03d0ba21f8a03dc00f030a3e4a02dc00f1f26024403d814d1cbe004c81784491b42009c812809b01fa3b3c022903b022210a402d86c90da6024c5f9860900ee3f94819902104aa0eb40d78f0923e501ee007819f1f2500c604d84b300f1004e0098403083a01946d040139cbe004c0078f93006a11bc04d82af04aa12cc49b4013802636848128e5f0bc211bc36a877d0f1e08ec03d84a104aa09647f2903d204206bc210824d206617f40fa40139cbe017401c8fe5207616d4818846f0062003c7c983a107921d840c491652072004c28b8091830a3c4a01ac49f0023062481c400f801e36840088f1301f60092008c18b002100968c58ece8023003c6d080111d9e044c81b88730ffa40bc7b08ecf029e064c0328403087640d481d8abd014a184c72f80350322454c7f288850b6a1ab45a34011801e462c6d0400f8022) (q (ReplayFast.packedGroup 6 0x1e7c2de851d0412160c1848cd51e8905f648b8a79027e29640d482ab14ca173c2cc85ed02fa042429a8b66816f29ec0ea898f122e0aa40e88a11035208ec1558a7514ca07ac0ff80ef14fa37ac05b41d5835218ac0eb83751d9a0fcc75191c30f0a0f720e8d28514f506a64198a7b03aa06a453c822d14ea490c0e88986845b294c11885cf14f208bc48b81a90c4607545298059045a39440e88d9a845f29e40e082711396092c11781a90c46075415a8379255a200c2e692830082315a138c24b038206a41ea914d14f1092e0e081a90496188c53c424b913a09c448b81d50212294c12583b901960164677888c84e30754084853914a5092e2e681a8846317bc48b422f931e070c48b42018af642aa0eaca7b14f206a43118c49028e3a7c0be41a994f62c9c5298a730352272c0ea883314ea16642f58917038e29f402c81e7131e219c44e8cef01921c4c1e1912102121bcc62481270a6e29920f3c1c70552196c43f41d594fa29ec5298a7314b20efc0d489cb0d16075448b88330be2071c2df87c10e3a1d0416f8059019a08c408482a90afa079c53c41d5835222745298a7314b20efc4e58833122e17c40e385bf0f821d0406482de8353294c53989170be20d0402c8a7b035228441598109078614e453c813f14b21c1c13887190ee629dc219824b0c3612bc53a81eb03aa194c11741a99066245c529834303522f940cf8cef00b235f435b820083530d0c529891714e617c44198109078606a4842420199960ffa0d4c343058220cc33e89e90cd6181c5fb82f68153284419a81eb0d02173c7918a6501de0c3c3a28f33015205f653a8a11225631245298a6507ee245c0ff8b10827f29c4508891714f604fc52982ab14ca03bc3b28a7503fe07ac2f68f19053637ac322413f8546272c48b8a7b080608044c781c5035204fc624817c8403245c2f8829b14ee0a8c4e5850f14d6080408484cb253d08061ba82008567312409f42a39422245c53d8f23066a0acc52985f105450ace155912b14ca22ec08442a3922e28449ac8a7705374d7453e42718f8a1d140848a1104b629d434081eb0bb618c45088a7503d629ec19c8a7d222e15441be8a6b06122d740778a6484b729ec2cd8109222214c40be8b6714a60aac532424b94f208a6114917e8477087453c41e7976e263a0bec7a70b66100c33b81090a7205f488881090786079c48b80590be2366c3fe901483cf04241e185311066079c4e58f2324cd079e08483c30a62245c02c85f1038a263c11d806f03ce03145058a7684773d141c6909b0ffa376a0beca5314e604241e1883303821adc4ea89cb05c6245c02c85f107562fdc6f2414794ca188c94289cb047644cc0a381c1044a05f4540423ba50a272c5328623045a44ac11281c1229a17342d28ca103f6090c53e422d94ea245c532862314a6394487642258ff204220e8c10903820aac88887a714a614c435b8833044a0d0c4e580cd18260ee41de915903a22962112c2ab14a6245c02c86b71422087453a919f1bad08763118e9e83a3245c02c8a750bde07441a18a11233e377a0e8c109139603346a780e30086177415a87d282fb245c1f9912b1892294c532821d1bd215ec0be8a7503f61adc0e8421d83ae49a48958a530c464ae448b81d703b2486c35b911100b20874347851909ee0ca210eca59257229dc5358463089a37cc35985ef1d5629d2100ced90d1629f20d4ca1114ea16642f781a90f7229e44588c2518a216ec52c898f14ee0f0c1ba868d01521f7c53d41a9867217bc0f5871900b208b209dcfa90b0a392209acfd51f9a102c6c441238a8204d4598854116b606a409d85410016280c09181c11ee62222091c54100160d3c2a08fcb033e20cc0058a030a7614c47be8ae311b2032416f8eb50e7e1b7c06f86c10162048c100832b0ebe44d209dc4d50275080685c8b1a835315045ab41358a822d5c2a0825b0a7615041008b1b099a04d4223854d0cf6087451f824b16a608ec5ad868b0ebe06a45a6863124de19fc30082b919f908762a08b5b0a76150458d80ef0af614c433d82f50ebe2d341dd88d903d208744db870d16890806112854d0a76150458d8b53099a08045a2824b147e09c4501833716b622445a6859913ba1cdc634924d11b23fec4db42718a8209aa125c5410496096e1358a02849715041008b450a7615345ad88911b562d3453d89ed12c5089629d854115be2c6c22684cd0476089451f826b14062d6c0d486310c7a25d43008b4d0b061d6433f8e590dca0af453d41a9a22e1aa41be83870b0629ec85d82bd03521ebc46c87511ff60d544db422596b6002c1128a02847715042cb859b25b22d12112c2bb066e1a0c266844d251a1c843f586310b061d145e486ae843b188c2f142178a820d34792421380061192100c5a125b107d63d381fb03fe0c646dc861d0c8107960cf8c7d1fa907563f68bd921bd03e618b80f883773ce432841b19ca6392c28b8e1e835f085411081fb1fd1066647488cd089a22ba0c3d2950b8d06067eb8393214505f613b82a70c6505a6348816882a3186c26c92e8828f4a6463a40dd807a00fc0e54077868e01da001c1510c4a15dc34781690006077c13880dd028e3a7206ec00302a21a3c2bb862502d2116c0ef8c7f0302037402381dd23e6077c33c81870aca05f20c3c68f21cd) (ReplayFast.packedGroup 6 0x4444013821705c60bac33e868b25f2026c33a809500fa09543ba409b804e0ecc175800b25f24d7433e83432222085c34582ab02aa1d7c01885b11c4a095403e809580160ecc177885f1f66444421d8deb073635ea03ec00b07660bbc013885f0686024c17592f91f66444421d8031055637ac9ae8217080600b44ca85d701ae35ec184893900fa03bc48483c5121d01f66a98ef500563d42018c3b31bd600b417780270c46171409b8236805b009c4ca83b305c6002c33e868b07520c2c8888435029e075c549402787660b8c175800b068619f434580d50752011c013802f0226170441740278d16002c1d980d503a619f417582f50aee11f42418625033e1f648a984670606011c17183a907720bbc0e0834308060aac9ae83b11a021d946f5815503f232a431e933903c235cc47d8255098e2f3c016819500620c8404a802700fa054c6948d2b096a0a643c78fa51f3a3e8c77b91931c621e9203ec403012a447c03e86db0e2212d45744031a22214c49ae8ff51132166c2de87bf0ece13a404c402d9ae64ce40cf830f005a0c0454d402d9ae60c8404a802709623adc7238fc1005a00c204ac0950142026c69240959b0a02547274027a2c20c446c280271c9d0c86190849b0e650c867e984a31fb10c468b087bd1c9d0c3e0a98d2921de34ac611849d014236f20e9c0470cfa0b8c1d482eb06164444895814f03a617049068d650b010c2e023822d07d50c0e06a867d07660bac8fd848d05e903561d982eb0cfa067c06a830323f6122417a4303833e03548a291cd245e0bde37f8bcb063d03565e780d4836306c47d782591f363e8c28b8ef681ab2b0400580d522220bdc48f922e8603209c7fa85ed11a50bde1d980d51bd60bbc2208301001603541d98deb22560bbc54d885f05ee3fd46bd8303116e250c11390ee8607256c46880cb1a3d0bde00583b305de03541a191111bd612ec9ae8a9b10be14c41558d7b05ee0c0c054888f118623543aa88a886133bf46c080fd1d710c0e71c90ef078a089c49c42f7801644ac04c40d58d6e0bdc1d982ef1bd6084c1808a9b0be23fd406a43018c46076c2e2851516f90bde1d982e305de1a2c18f862303a6076c6f585c50a2a396a178c97111010ba602c89508567363c42942a3838e0b7c38985490e7d0a6e0e392c684e315a406580cd10a904de09b85148427067c413813581aa04d2072c63901c903e6109845e817702ec07c42678b562aa2130c6a11bc1096e1bb8ae484970de488d42458d46399a11dc679210108e633d86ec846f076c70342358d22167c33c862b07e6061c21282c9082508c63708bf9005e262a116c343189200ba0a8c151238508a613491e683770e3432281ba83cb3c3451f40e1940201d603a80e10b9e079411889010bde17b44e889fb07e607ec1178a0483cb28140708a03045a219c0f289d1225631f40cf822883cb280c070822d10ce07946d98230845b28049ae8a03045a49a2118d269140508b64ff89d91402038431385cf120208b41f98ce51f6607ec11789d11ca201646f98d8918fa113428c89f4845f090c460422d93fe16744ec8a03140227ec11681090aa21c8c1e289f50f7e1d9c11789d1055644444f8853121fd08be08480e10c4e100c65b89f101d24be46978cc710f908b65018a0101c23fec8958c7d13a2067c116852503cb27c41fb81e4845b27fc4ec89f508c211347ed42298212038c35e8ec283ab19e434585a10c760912070ca0101c24d7450240e58c3647fa070ca0100e701cc03ac9fd0ebe2812039c0e113f628144808623140601cc07282d903aa27442f78075189204240718e510d7a3a3a03ac9d112fe276443e807513e20fdc0468e8283ab25fc4ec887d00ea280c895810901c61af4046800081cb280c8888531266218c4345890113fe16742e7897f0cee02a412782350c061f5c3ac87970f1603944f8867f03a22744895810909921f84372931f05721e846fa41d18cfe17bc44d40e59202188c15589d11ca217bc02c8dba80e7280c8888531266218c4480862313fe16744bf80731a0227442f780e50152093c11a860320aa1f5c1fb879713e217d49528e51081636ea070c0e113b2074405482d910fa27fc2ce897f120217b413341d193fe07444bf40e1940a27fc501897f01c216340ea40e193fe25fc07081d581520746130890081c30e2407089c90d02280c03989f513fe167488b86ad0c623ecc7988193031e27c488684cd03a2217c25d89d10bd60fdc3a98b0d060242820e8c6a30c4a2c842778ee9042501ce5f5868f0aee4a048888311120214c49ae89ff0ebe27f44f890ed13a244ac25d8d01013227ec26484410bda4a82038c44d025a46cc39e87370e7e1d6488987490e0a430c2aa8a8502b6196426784d1046e08e403980710c0212b48ad417d989a32341aa414795360c6c6e9405b80b6067a09fc00b16e502de6c78ab4815329e453d80a9122e051c05b89cb03520aac114821d2256299453b8a73021204fc0e380cd099213b452c40a9922e06a453a8a7b0556051c05b89cb015229ea0a3ca79016e272c0d4817d14f60aac48b8a65028e08940e38a7282fb06a48958a7a816f245c0d4883303a2284405b8a7314f629e4155813f14ca2964341817d14ea4444114912b0a6229dc0848b8104b6166c07783c509921e643c987310e86))))) (q (q (q (ReplayFast.packedGroup 6 0x2f843079111033e0d3c7e5800f1f6a3df46be8fb91c8a081c236893c834303d4346882b224603a433d84fd20d105fe0bf868d09a62bcc2d685af155905fe00580e9053a2d6a09dc34f183a24c410288271f7904de45f8eb4825f31241a7411f91d61192089c959128a247450d89028203167c24040d787be0f3490d86790b3e099c21240d59a7a082469d40c7a48e02ec33a408d83d60cd4007407d847e49f2037ce3d15bd00c61b888e0804f067c03e400b804e0adc005928501aa02340188027001637ac03781ff1f661e9c08080d7018e0d441778d7a818f1ff48c5876d03b60172037c00b00622b0406a80a90a621e9c06381091a1e002c0138df1268e167c3d3868b226e01bc7c7879316a21d248538a3c81ab02341d98deb01aa3ecc8a9811305de009c15b87168227002c1a1913681ab0ecc06a812f023e45147d9802d00160ecc1a180d503fe02347d98113020a009c46b411f80160d0c0ff811e825f0ecc005834301aa07fc04680272316026a06ac00b07660d0c037918b0766002c1a1806f0062031c0848ac10152023429880270d16035418f82ab023e4cc42ef8f8f0f261d0c51e8bf11631047e046802701350356005834300de0b9401880c7004e19f43458403005e181c0898351025e136c26280d48227009c15b41018db2075c2af40d7855226d206ac00b1f06438429f8acc81370adc1a8408d804e2582018d111001500b60bb818f11c9009e3af800b2222009c1d9834303fe03541b7802d0556047c018930d04820402018c09b055d00b6005911107660d0c06a836f1bd60b8404d935d049e0bb435186a103fe031c016819f0062009c33e868b005e0c7c5f58cf3011a035c42f80650dfe123c1f440d78a624c34120891f04fe129c54d85eb11ed023633e868b00160ecc1a1802f26ba035417086a317d633cc018831f22221a840ff80c7013600b40139145011a123c5ef885f0225035600583b3068607fc06a80d7023f026c01684150119035e04d802d227a451404d802d0cfa1a2c06b86a5011a122493640d7801644441d98deb018e026c018802d004e1894157813681ab002c1d9834303fe4444063802d013600c4013868b01ae4a0406a83e91bd60abc08f8065026f0fa40cf8351104e155c184411f80620c7c01680271996044e1a8821281ab002c1558ac100160ecc1a181ff005a067c04d935d0062009c12782af0202041443680d50511041608281131f22086c7cb41138412080c7d841059ef63de41078f8a8203002c9ae809b049e0ecc1a18deb004e047a06bc02d00160ecc88880c70136035c08084150b01040634f809b00164d740168027076644440638763049a0d0c0ff810124da002c6f5809b2222009c48f885f06a2129c47a41018062002c9ae809b0aee00b412680d707660d0c1558deb03fe4444063819f0a62009c33e868b018a0b948c5908b1fc616c4220867510be09042ac88f5104e06c4144813b159e253449f894b0b6a265a06bc00b07660d0c018831f0d3e07fc016809b004e0abc03290670caa0d442418212818f0d0c895853d005d026e005935d222200b4013867d0d160dd43138b611582026c14691db0f6e13c43b1409b80160dd4013875f0d162d849ae9111006200b433e809b09fa00f43b1908b0b623a2a04dc02d00161a2c5b0802726ba0ecc1ba834300621d7c04d8cf104da45145608deb1f66217c152809304aa0cc417c82b9018e380c54d80d59fea17b473840c79536209c18480d5018e3ab46ba80fd1de5031e03582d5006616d40d281cd10ba259c4878969101a068448c8709018e1674340837f0d620e741d287910eb903567588ef701fa35e204dc62706ea195414782870e064072018c03106ea009c311868b16c245342d285cd100600b46788ac123b500c61578030812b316c10482071b7501f6494882701e500c600583b30686009c31185cd2222195421a802f229a19bc6f585930a5d00b601385a7006200b41bb802700160ecc1a1868b0d3e186c888809505b201f4082802d132a4cb41bb83b305ca05fa04ac217046101f6013802d055e026c1a88377132a002c345809501e201f4155830c80fb002c30d802d07660d0c03e409b80160ecc1a1809280fb01f447a409587660b9434f837710ad01f64a480a9121a04044af403180160ecc1a18093004e4444018807d0482195203ec02d055d00c61bb800b25f24d7434589950cfa1a942be807c805b0ddc4ca80270766002c33e868b0c4e2d849ad92f90b4e00b417281751fc6096c125885f2316009c005867d26ba2b0462b87b7004243841558acc805b002c01383770c4e169c34583b30686024c3af92f9132a4d6c0e582f926ba4cc41628cd90c62476c6f582871f66451442f802d080600c403ec939001604244a8895b0aa2257a018ca9b08c2380c74b80310f66042403e80950f1e1de404d844d0aa206bc2f98a3703d636a2018c10900fa0254018809b968217b45a4409595b217b456b407d965217b45954031899638f42a88b3e805b3ecc013831f07d22a6c01683091c06155a016ce970852106c87c8d46804f009c4ca8031097e002c01383b3068600c401789e105c61adc01682ef132a0bdc37f888b063e188c0ea8ce51bd6195a018c02d245e009c4ca83b305de0bac7d980310d3e189c74240318062002c15583b30686) (ReplayFast.packedGroup 6 0x1044248b5680b70e241b440158a7a436400580150689010600a80410a7a002c90a404180822a747e5819f002a0d34419800b09a64c147a6805b012e3ad41f18f3108c23ee40cc80c900c5025e00c80e9008600f45ab8f3118ad018e48889cc80b719ec9828fcb033e00541a6883300161f540748d5d00b615ec47582f5042219ec074857b05ea1f5423284c52205016e7e5819f069a20cc2308fb9152e018c68d8e9a809b47e4147404980162d6201ccce7068e2d345e1893d13be02345124037804648649a84015802a14ec26981d4802b19ec26980370072025c00a80491892013447d826b10a5013649886b70755012626980390cf601245f48015012e01342bd8def09a603a404b8015009200e433d8be9009a15ec2be805b22a60bfc5d7803701d9016e33d90e700864c6409087a2809b00e4024867b002a134c87380971596078c026833d0a110136024867b002a134c87380971596078c01c8be913ce0fb2024c833002a134c34a80970d6e19ac1838a4b06324ca428440419ff62d5a00ac7d51892012404b8c4901d2005441984d300824c8c5d7805b1f962d1499d8fb51f7a16d47be4041808203a401c801505f2312441984d30cf6013434a857d09f62fa40cf8ba91f9600ec99d8fbb0a3e3ef42158d7c809b03a400a8c49106619ec055828f1a0a013435240ab81d2025c419867b0156341423f86a50cd6450c18c805e815703a402080370cf61a945f0869111bd013699d866a808303a40208ed9002a025c624804c8083005404b8c4909a602ac2848695147612fc02040ab802a025c6248039006e02ac026c931009902ae33d9119105501362698695075627a42844041812e00e401b867b1056446401c882b002a025c01b80e909a619ec99185090dfe1a7c030801b0081005600a86270c5a025c026831f097a332c08684ff0355013600a8c490c5a189c09f883319960d3c2608ed71585005600a801901d200f48ee80f70099005607b8039002a20ac074867b1e9e448a026c4d30cf63d3c295401581ee03a403080ab006e0bf428686910b161a142c38033009a037c010839f23b6317c3ed84b719ee02bc3748015034606942ff91710c69037e3478e2108ca065402f40ab89a613fc2954097812e02ac31580df01ea0e642e640df81d200e404b882b2246037c27d863281bf3444055c1d7025e00e404b882b0b4a134c91b85a30cf62a9c3624097906619a434a8d1724b24acc04b869524b219a468b80370156017c18c868b00c6450c3308645052d02ae153868f0c5600dc88a8462812f02ac34a92590cd2345c153868f189200e401b850d0b9e018c23088330cd61a4417e805f0d660c6c18c80970b0e17fc330829301be305c0c685cb096e094c5f181a70c69037e419866b0df20d3a055c69524b219a468b82a70d1e00e401b84d30a0633e441984d30cf64acc3348444808316c447d801911c500e601c80410ce24c3a01cc13b00820b3416582c9058200dc0b580390a763e045dd80ab01bd05ae09d8041059a0b2c16482c1006e134c29e80ab1a0e2eba01cc13b007219b4032816b05820d3a01cc17b0d6e010401c81b082f70b2401b8041059603a4269817b0a1201241ee417b90660b04164803700822ac401c82cb01d21a7c8ed8d05039904ee0208039059a0b2c16482c1006e134c09d915f01be27bc4e3416b97f220cc25e8ed71669010633680e90cf605fc3138501007203a426989ef008215f40bd404180820b2c166816b00460f3c044417f83c22d5a0b5c17f09a6010416582cd004614ac18b832303420b040b583cb097a06bc419885300ca10341028928835f0b34336839883430b343368399059600dc16480e918ae0b0402081e282d7134c2bd816a82ff19ec33680e909f6010429e82cb059200dc0bf86a505960b04627417f98ae2d5a020c2cb059200dc074813b008e01040558c570a7a2d5a09dc0e909a618b404183e30086476a055c0e909a62b1434f857d064a2ebc36f83dc807300e43138c4916ad01263138b56807319b49ad819e806f00dc09d82cd0c4205fc01c868d26b6037a01bcc490072010c06c883302fe011401e8037069e067c7e58f7d1f6a39146be85fb1f7900e609d81a10ce2345c26983e303c2012402380391f0202ac51d40498276068426983e303c206bc02489bf00823e0455884bf10663fcc18b852f03123f2c55f40498342074c0ed8f8100ca01220edc4d309f6075607b852a83a706bc0cf81a109a6142401d83e3027606bc0f081d314422ac4338801b0c4203a47e5845d0c22075407941d38c4242920d7c6210d1a4d6a0d0c6210d1a4d6c09d82cb059a03a431081a10046074c0f08671251e18440d7819f15623f2c0ed41e189a614f4686868883b718840ea806101e5075648d8edc83a704ec16582cd004606bc0bf883309a6141c991853d1562018c0cf81cd869e3f2c6fd41af87963e020d0c13b0ce205fc31081a10b8a0b2c0f141a182760b2c166817f0d1a0e640f1413b834214f429d813b09a606bc991805b00ca06c65588fcb026906be074867b09f641a20d0c0f70d1a448c415413b8d1a20ac86b817f106606840d7853b0a7a16b42d085af0c42008c0218037007a03645f0819f027506be0bf868d105616bc0d085a121ae188441984d30cf622f40fd82c7008a00dc01e80d91242)) (q (ReplayFast.packedGroup 6 0x112c05780531e420e0c12a80571e3a183421081f11e1e0974714405784aa096412b8e2900ae3c3a029c0af08961294254805320ba06140c880bb1f6d015e01f807e80a702bc22580530952129412a90b120e2015c740825d04b24064210905280af095403f81f1007e183480c825720a5014e057844b00a612942548583030a022c02b82550c163e6c7e88fab04b2338423d8e4a80af02ac0c58056815741b40c880ba8117034c02a8191030a12942548583187e3f447d5808b015646d418b834d0d5a14fc32284bf0c1a11ec7cd82591c9502ae0c2819109523efc2528fd10b06062c0558f5305fa0c740638f9502623e6a045c05501b2061461f8055236a0c5c1a6853f097e3f5423b808b1f8d0366055831d0bc902ee1c980bb2139034e0c884a50952034c83683932139034e0c884a901760e5c83240c78c1a1ab432240bb8726095405d8e7d00fe07c401f860d2022095c82840bb84aa097412c901108424142057c44b0952127c79b906f0322427c1c981851fa502ae3e780c68117286421186cd0e1617e2029c4a50952127c12a82a9011602ac02981f3210e3cdc80b90b5042a323c82140539e42014c830900320ee0854647902880a70154029905d200232b48368421015e148c0048492815f412c0c5819101763dac1b6906506a602a2055c4a9095a02561579074811712a424f84ad0442022c157907881170884045822120e5022e0f990b4810b002c4bc406d80160d12035c5ed23dd01a6071819f1f9604da033c4f701c5016e4ff89df110e27e44e68e651305013e2ad826e803f007c0278816803f01b40cd806d00d2019c0ac87010e76016c00f880900da204c0058c69100d016e02d81c301ba038202dc2a900da019c035825f033601b4396870500d2019c0ac401f80b6022c00f88230386258200fc08b00b60704423806d009e007c03580851006490c8a692412222067c2d28cbd0ffa09340fd8095100e209c0648eb0810b022c02d80850392070c407408ba50a211a042c80700ce0214420899910410216027884701ca4a144ff880710420aa406d405b80da01a4033806b00b6097c39687050336056202dc2a91015013e425804f00160382027c84b00b601b40348067010a1cfc382804f02b502160278e3680b7212c02d80a900622092036c01f1001016e00f88011096002c070804f106602ba027c00b0192038200fc847010a20f4027801f0116016c034806d102e20940708273060a042453687a90e76224c405401f809e0dcc02d82d901be036400f867705921a4460580850156092401180d3231e25ba069c0d3009e19dc348808b04e60dcc0af40d981be013c0698363011609cc02d83730d2219dc036806701b239fc076815f1c9903b6036806707260abc73740d9809e034c045827306e61a4433b8cda81a7013c164838525bd007e027805b05b20dcc00b801f070a206a055c05b009e0b6406f8249059219dc055846901b2034a055c05b009e0b6406f8249011620cc07690c706e61a4433b827301562da40b187e681570314034806d02c249ac15791451eda35bc7af90e90432168405540ed8cee013c1648691010a1c3c33b896e81bf013c1b991ea8117013c09c808a81bb002c425408b809e0dcc1618c3500b60b643488677237e4a8c8758249011634b48c5806900da302c7788d6f02063d52045c373107e087c34f80dd17f9021602d804f05b2021404540ab80ce01ac402880704ca203a045c04f0cee09cc40f408586e60b0c0a0407f88f6022a027c84b0cee1a2c005807f179e021435686a907161ca4055804f181e119426a810901c220943178838815718ec4224085979e01fc02d806900d602140ca80ab03123d22055c06b00d23d9c15783931ec90216127860d265d01fe005868b0cee01fc042805b001601a4036806b1ed2093c0558273037902ae036806900d63da402d90c51ec6287c420806900da3dd42ea8f76810b05940b380aa80ff2da4150818d16d1016e02d80ed00fe2da4667884a80ff03b403f805b010a31c4667806700d62f0406f80f51949037e035806718e2062c7118e691782037c2288517107503d61bc9287056d0216042807f173a03b4354884a81db021403f805b00d2019c035818f0312064c0ca8b691c66271c0bb8e2f1c3a2e7488b85951a3a14fc66581031a4502162c680ed00fe016c07a8085031a31c207ac05b00fe03b4230887b106a2a8c3a68ce110a61cd2076c05b02722da2055c2730d490216123846080ff0de433b807f001602aa03fc68f0af2047202dc3790cee212c00580ab00b6212c005807f0fb602141bc867700d201b403580ed0afa4d6c834827508c23da2076c06900da20f4054810901c229b43a78e6080b701fc4258bab06f2016c3ed80850cee01a4036806b08c23da413a816f01d9016e123805a81db01a4036806b08c23da47aa826d07363db206fc18b0cee452c4b7407f82ba05840b3807f010a0de433b801301be2edc352828304ea03b407a827305f60f944f0846081eb01b40358f9d00da01ac76a8d05167903b613a806d00d6062c13987ad01da3b547ce80fb1e3d03b697983ad0fe1037e3ed927f0d22094c3ed818b00d62fd43d8818f1939036e033806b038a29fc5cf8262815f2e6473040ab84e6423a04bc2c301b5018e2ea908880833a5c5744015802a) (ReplayFast.packedGroup 6 0x624224819300760d141a787ab24364ae44c3403b8ce21e9c22985f6802f2d6c3158671030e4c3c15587a7068a486c1e8831525f612fc0564005802e0014339867105920b449878345118209ec64f40058276001200bc371000a399c00281370b2a0fcc315867105920b442e3930f032a0d1497a819707f64ae43d38068800b00141b88017268a19bc338856c802f001409b803b046a18ac114800503b20dc41f9862b0cf20d9400b82d105662304833403b86e209a41b286730a5e06440c58368802f0d9433887c2800b005c01d80051a1e005c01d80050c5604dc02d807701724ae4934806399ce0d1c2a18533169a003c031909481730dc431581870b8e08a4913407780b600ec3158017030e171c09b864500ee48640dd4077856612fc511405b802e4c3c09b805b075e32045ad405b859218ac0c385c70d2219e40cb805b06d60304939405b8c5608a42e3400587e607ec1f981f90c56171c0c3930f0d220fcc33c8833059248dc699837b0ede030415a800522ee035a01dc62b002e061c98785c706e21a441f983cd0076016c90f92271182486406092371839016e0fd913722ee016a01dc0170bca005c98783cd0c56061c2e3813706e200ec4609219027a08a4875403b802e4b64495862b030e09bc09b83f31c5600ea00bc1370c5619c42cf80771b0e08a403b813f0ce2005c68588c1029204dc7b98785007703cc5ad40178b46167c09f867100ee0dc433781370d220fcc33c931f002e02e41979269169a2ac44b18b1b11ce28fa00bc62b03b2173401d83e7002e44445a68ab10a66258c2f792a6802f18ac0ec85cd07ce042400b89bb00760ee44bc80e1071e050458a84c901d9050629880e10282033c51482bb143a24342f783d68283228c42d88c311ce223a09fc67100ee342c09b813d118229344cf40778b3e04dc322862b177e0e144bc926900ed04de09b867106b204ee1b88e66826f0e2435683710c56061c98785c7031e487c1b482b3079a09a483340e78132339c073412f99ce467c073412181c2434c0544089a3fa094c00c80890099047e58a811f01523674084411f81522c5408f8121169e02547fd8aab1ce2234c4ae85370192016437a91b28243036c5a7411f85aa49a45a6411d8192049a089c22301c630f207bc91f0bad03d631585a126da091c3fa8d21178d0206134808081e70dc4348858126dd036606d800b068a1e9c06c875f12f20392076ca3909f2234a073c34701cb079400740df8d5a264c82640dd8212038405480cd0b11036e311800b01b238fc3d040d98c4636e40f7406999ce0d3c03440d78f4e01a2069c041153603cc214840f033a352200fc00b0d1647da003c01f000d02f600f8850811f007c3734071803e465a02dcd0f0b3e01c42e2808f0016016c98788690f4e439482b883303ee44c421f823d03ba416c01f8e6d017a117c82f40bd88da2baa047c07110d2167c872864321e101c63d383cd07be486c33c859f04ce016c41991530cd6035c91b85c31ce602f41ed854680b7007c92291330d260f3433c859f0e2a49cc90d86a123864d1437e85130f4e415c41982670bca32846b291a5018243a413086051812023c02d80d3103a266c4e0887508e626bc038899081a70ee441988bf1d92070c08940bd817a43a408a40798d42171c92180788177075c2e640afa50a09aa03ac0e100162902039c89f21f5004600882af002201cc00585b3017617ac03a897d03be23cc06988fe80eb002c00888f30f4e0cc403980bb0bd602bc597935d00ea1f043a090d30b66077c80282d705be197480d83f701b2251c15489a281b344442988b2f26ba0044039800b18922cb40548637141a0b6445940bb815e002c4fb80bb0022002c2d989ab0392077c4aa80d38552401205dc073017602be3d38b2f0d1619dc355863d238e4d2a041c67f0b7101d66288b37135a30944ab4011965e4d7403a8867119201d40088b2f10ce189c345867701064d8c13e8654810701cc2018b2f00ea219c3af80af00221a2c3ef828101062f3c7d9800b0b6619dc68280bb0f0e368c09a821318fa071c509840b203502be0088b2f00ea219c3af800b0d1616cc33b80af1c7628d2057cb2f179e3ecc3af8073021202ec582807280232cbc03a8867179e3ecc3138073001616cc00880af1192034c71c83c30211034e005862710ce02bc07392130a361a8c42f861f051d02be08f810a80232cbc03a8867179e3ecc039840300161a2c2d980af26de38340088b1f137627a44eb88c8815f2cbc03a84ef10be03a43af8073165a02bc05dc5eb165502be1dc8cc300e62cbc5958b0b23ca10b203ac0af165e01cc201800b112225443d389f3068a4d7403a8927038e02ec3e0874121a606a2057cdb3015d031e60685e904a502ee92880bb077e2b5205dcbfb24a22cda057cb330133002c9344073965e015e5998073063e015c598408d838e1c9a02bd12b0f4e0cc4155800b00ea2ca45858109044a18bc02b81c9145e02a401889a880e72a849ae808d1662002c039912b01321e9c19882ab00ae2c2c054862f124e28ba046c101001602540ff9269001627e45a689590122023451940ab8c46440204ac3f303f608ba045c63b02a101fe6a58f3480af3674585405380a6015c25484ad04aa06140c881810129015e02984a9095a3cf2029c4a90b06))) (q (q (ReplayFast.packedGroup 6 0x110c03c8677009a258c4528c53044e31aa047c08f12e6028c61b8079194606441c98cba81470614047d183016a19dc33d89730f9901463328051011e2e9429480b4811f19dc33d8547230601465d38079171602ac33b867b01622e942a3850d17360144254854b080610d45cb87fb03221dc45c98295011e028c0c28b7e816301e45c5869d0cee19ec34c867d02322de4058926b17de2dd41478b8304ba26da05ac6770cf6045a056c079017a01c414a8c728157021c03c8b88811701e433c869d0d3219f40d6808a810f22e404340958baa2d32045c35703bd013602380790cf21a7433d86990cfa077c4298a3107e2121c026408792e62e3c66680791946089c4b0407f8cee2baa03ec771011d01e643582b680ef10f45ed407395622c1c00b8aae80cf04245a980670f4e44440cf88990016220c0718b510a620cc433b89ff0b661a2c03982df1d5a1cfc42991c90ece1d7c275895f226a131c2f692cd022501ce0e3895e80cf002c4ff88d5019e2264071819f1d85018e005803b8076036a02fc5990b3a2d8a01cc02501b100d643081208037034c49440178036005c157402385de1e9a00dd111002e036431186550ca2006c21a91590071006e3118017006a195406c865100be006c031803908ee008a031c01706c1006e00b8a810c46005c00d8e3f01b2194433c86450e8e470c43487c900f21fca02fd269006b188c32a803500be018c21a854507c212fa031c6230b9a17143348c7f05d61e9a02fc623006a05a494285a90caa247c00b80d90a7e1e9c1c6807d18fe0ddc175819f06a224a47a288271afe3f1420b8fbe806b188c32892850caa005c06c80350a7e3a7c31180390906419a01ac6230ca24a142d48655123e005c06c821d006a044402f802e806b005c06c86230ca24a1410e8655006a017e21a803990d2191201ad2850d2a247c2a28231125213ec10940239e2a191200dc01b22624ae46c79282802f18ac02f8109006a02a400b85c7261e07040eb83b901c225e4869873f22221d9c2988dc2802f017c01a862b0b4202ac031801706ea075c2d380bb14a2324a00bc0630f4e0cc4888853100be00d405480e1002e03a41bc805b0071005e3d3805f006a49a42d0801701c20cc488885310b3e165c054810900462a3c2a2811f01ba0ee492081c121a61cdc03380951639019e33f86148047168c2d083f30c56065c01183250b99018e02f80350b4202ac3348d0100c6005c9348987151e02da031c62b06ea02ec5b0848d192500d6315867916ee018c33786710b42167c002800b03ae169c75180bb048a011452a803501e6120c87d40638c56171c98781d7000a03d423e83fc80bf18ac1e092b900be1a441b8800526661f7c2d0873480bf18ac95c83c10cf249a43d3911100c6167c5f691591a1e2dac0c3823909e60c5418c846300be19d2031c62b22560f04728883301c2312408f806312922a7c02c85ef075638040cf88c303363622031c3c1222220cc05480e1189201dc33485a11c02005c03380c500c5019e31585a10782005c03380730cd23804338866f225620cc0708c49257201fc3568bcf0322030c72e8197248101de62483c101c220cc08f912b0c5649a41f981fb1ca2444495c85c7261e061c73b891309f601e403b8bb700aa0eac3a38db080f31a3452e4077878249a431591110f4e005c03b868b0d5a0c4c735407780e644ac03b8a5100f101fe03b859f023e01e452891fb248101e60cf8ab307ee34a446d40778eee2f4c0a580c1246e398a039cb7b2356063405f40678c564ae415387df07c20804993857b016e0a04992921280c746cc39e87570a62016c89580631146216c46a88db19aa1aa408f86310b3a0742031d1b30e7e1c14360912b0336049c0ab92c10252273c8d582e880b7042426480cd185a46ca01cc2d50c5649a405488c30192066c9608b1d1616022c01c8cd519ca02545bd89868077005c1c586ac804b2d6c00b8cd5025e009201acb25222a15ca012c34719ce0fcc92181fd01c9005e00283f30c5619e400b803903260654012858f2276017c01a8ce70076293c1a381f9001e41ec02d859f030e109202dc645169a174c83e403b8cf22914043859f03f500d688887a70a420d1491b86ee804b00141f98193031e00e401280170c5619e42ca868f0076483497c81790ab200d40ec823b1cc6230403380c280772d6c01cc593020200141f9862b03f602ac01290a9002e16440c48193032a1e8489d803500760a2c02d85c12662192c24880990071016e1f981fb0d1619e4987876f0cea43a454380df0b0201fc02d403ba15218ac13c86550e0602641a3915301fd00d60c983f30c564d142e691db0b460c94678817500690096315803b268a1a8c07492430b9a19bc0128079002e1e8492180e6804b01cc012403b8c5609dc32880630b3e1914315803b0b2244ea01dc62b04ee1954031859f0076170414086a3131a12fa031c697002e19e498786750c5609dc074865103b21a5c00b83f30cf22a1c644876f0b2a18f40fd803b0486016e04c806280770fcc0fd822f013204ba00bc0170b26005c3af862b26621a9c1f9867103f600140c385c70326454c01d805b24360cb495c816c80b719c41a282d3013202d4229811480770fcc3af81fb045e02644608091016a062407f40178c5619c40c3930f002e) (ReplayFast.packedGroup 6 0x15e17e8057104e09c408c8eb11d5e010475680a100521b8a02bc8331c0631f444c8e71011a3fd2027c6ff00e500569ae82af002a000c01c885f0d162fe47d9800f10661d7c005838b1bd61ab42c18043222244ac03980650dfe13fc069404380222d345a28b5300be031c02180e70152280c15e812d0df6033c4a740438152344c501401980060e2c01c400f800603b401c400380061d7c01881ff010a002c934809101c9000e001800b01b2077c4bc89270ebe07f404c843d012240248078095001d001601080191b1a1b1a001c359071200143508002800b008400c818f243d000e936892701261d7c0058f310712000c3e38371000a010c4c280ab13d604e415c82c906d2445c119863101322d4c5a68b4500be0b9c2a98cfd170d010e00183710c4e1a2c02187d9097e217c0f6857500221a2c1b886270fb20e243e3800b000a3cc432886ad0c621d7c2c1912b169a2d4c02f8adf12ea2c6a021c00b0712000c3e381ed009e050c00283710c4e3cc43af868b222e1ab4318864b0312063c2c88e6706d2160433982cf04660ec42448483127601cc1db81c100fe3d643e8811501be019a001c38900061ab442f8d69124a0262001c0d90ebe3cc442f80610712000c32380830d4635a416c8bab0d5a2494173818f0312160c0088b4d16a61674318800b0d162d1421e806921ee468c099836d01f20d2c33982b90086011c02b84970aa603d43908e310331020e6b4811e80d30d444b140619ad20e243578ceb031e4432001c85f071235a416c919b0006444488b86ad179e10ec323859125d64434030912f0d46350a001cd6905b2466c0058f310ebe2d345a980690c4a0ec4001865100e6004431880d9168a17ac04183b9136e280c07f81c91572042a041c75f169a2d142f5859d001616dc50189b70f82020c4938741115a28aa08fc3891e5101a606c8d69071201a43518f2880d312fc21d843705b20e240058bab08c2047c356818f06da19cc2818068823f2d4c00590f7049a0b3c3d08085087a024410590c92015037e06f872a81e703cc008404f809e11e423041199aee354c6bc8d6b0f0235fa01cc00b24d200e208bc00b0d1603aa05fcff51e0e39c201ec03d02e602fa05ed35d002e1d7c005868b017a12e4220405b81c202a402d88c281d701c4075411590ba231424940df9032037c24940b18392434c39e87370eb21d2415e817c8073002c058935d007102c60058b4501622d143af8b4d022a1cf439880c717b904560058a03168a045c41983330229045e48e808521a504568698a1682270ee422040ff96b6002c07f410196b6002c50180a9057a1a2c482835511b226dc0438024818f17b44b140b19906280a012c14d15be2d6c0058b571ff602c457e801109964d745a980c702022d141c5802482032d6c0058ce715fa280c05482bd15be0d244b140ff8212132c1e188bf24a503d641880f3889a2b7a076c38b1c6903ae56581e281cf1f2c44340df8812105c6d2820f1b7d01460288e6a81b702f43ad40d7804210ba067c4cd221219fc88740c98196324429a88788067189401940c78d561ab488b8b4d0b0618c471e40b183d2189c05840c586ea073c3b1401f83064a8a003c007003d030e00380c6817f001c3c340bd800e38ea009c007002501ee003807a8013001c00440bb800e055205cc00717ed02de0038a14816b001c60540b1800e423a056c0071d1502ae0038c1a8147001c64a409f800e181a04ec0070371023e00392728117001c98f4087800e1c7a03fc007259901f6003884280f3001c1414077800e0ea2038c00721cd00ce00386a4805700ac0198d7480df15dc0084057800e2b2c3f44053a1220fa427f8fee80a30f4c1f3921a809b001c387402f815e00ba025c3c300e500465978b31002e2ca459880111665001e0039153009a001c03c869b0cf21a7433b86990cfa012c21d84390caa45141478499087a276c03f404b8096046400380790cf21a7433b86990cfa319c21e9145051d012e003918b0d3201e434e804b051e19e433b867d00ed0136032800680974514003400d82120334070400780a601f433380510d3a0d9c006800700963b7c026404ba6820144043804b0cc600342f28403000e160c34d86670d3a19dc33d8665015612ec029836723c61f1c88b8071169a0e5431885710f42015c045806f0ac1022e029807d8cee198c00685e5169a335c63d85d519c501c60298007010e012c05584bb0f8e16442304053832a001a028c18f000d013633b8a4e801b021c03c86990ca2021c0038667032a01340da8c1d031e18e4006404d800e065403c86790d3a19dc34c867d01160a1c0c4843d1856314c1c98c5880970134025918d1749012e025918d19fd012e33d8073082e462468c40078cee19ec3328051000e01cc02585270a6633fc20b872e809b19dc33d91d480974634003c08f00a202ac33b867b009a001c02591830a8d012e03c8cb30322337c1c98185188d001e03c84350a62100c19886770cf6151c286918301d606440038cab195a329c1d084a907f2464c025809d030a30ca025c04b00f2270c0568c8b063a298a003c04b013e014c254800719ea338c3fd829500f9001e2548227000e334c3fd8bd11431001e254809f052a001a029c09f009633a46818cd714320a5436582ad00a601c2026c0ab00a2)) (q (ReplayFast.packedGroup 6 0x24c011836f058630d400d81392545017e049836f058630d400f811b00ce0bc4030805f1066372a033c00f05860dbc17984010d2201dc54880b8805f003c049836f058630d420083e5003e15142fb402381021b74017800f0102072c011840105861a440338c63013e02340398207203601fc80a4073801e0234161808103961a44011840118c6027c0498ded1bca01cc6fb804d097d023603380810046024c10482151b2e01840464081812218a40118f4301020ac2046c00f0126100416186910396318c04f8d9480cf003c048802301261004057836f012e0b0c34880ab00ce369c04680610396318c04f8da480cf0244057836f012e0884033812b1fcd02ae0078daf208a01fc82082b7009a005c1f4408d8d22019c030808d1b49024604980af06de025c1a8811105de0b0c61a801f0e2d023605c85c300ee011c02685c1175a3712011c00f011a02bc1b7809705861a440118d09012608b40cf8091002e02e409585d702123fd4031804b20d637941069040814b399c297409186de067c0578097056e235c04840a19cce14b2011c023001d0236057836f012e002c0e58ccb011902663d3800e812b19bc27a80ac8127332c35b81ca812304148a985d6811b067c66e8e0281171a2c04340338afe00ca008c011092902160608052807718ac337803b1a422eb2041cc49001d01ee0428b4280d301a47e98fdd00ce3612034c06900f6020c6c440699b0601a47ea4089a222003a042c001168d01ce20280728107103c039407f881601ca03dc41100e501a6214807280cf105c039405980b201ca031c5f100e50186204807280bf108c039405b8a6e01ca02bc3f700e5014e2a684e48023116400840438ac60042020c591002100f62ac80108077138c008403990661bea012c001247d006641981e6802b005c0fa400f96b600045ab4005923e4442001c3bf00e500063af800326ba006400b8005002a003c0008067168100063af800326ba006400b8005002a003c00086270caa00ec888891f033e22648958073026a4d8c27d84f3022e0a1200ac00b13fe2d04020895e801f4d74007800300721a2c01e400580060064888801700024d743af800b000a00548b381df226a189c0128655033e3fd407b895a802b3ecc0028019002e256c00a8003007200643d391110002003c3af868b06a2022c18c831d0d5a148405b912b09e613d4039813511ba0e4c6a0402b826a01ca00ac0192222005c000800b123e3ecc32a930d0d3e014c00a8ff5020a256a00ad14500ca44ac05940058006006400b800126ba20cc3af800b0056093c0ef80151f66015c0218005228a016c029810480b721b473885ed0511014e3af8390800b000432a86250032005c3af835103f6001408640438006006400b802b22220004007883300ae195498686250086048c039805315b9015e0018019222220cc0158015001e010c09180730032000c01c91110ebe1e9c2f880170016077c0008241063a247c345807b09ea2a6a00ac00b002a0382021d1110a620044005802901c100ae001803926ba003c345802b007b3fec6d980c3004900ae001803900321e9c88880010c4e19547d9891f0ca218c400b935d001e00443af800b179e00ac0e08853239244d48718465007a209c02180571eaa3d2c6b58f47089e06cc7a94057802202a4096885a80870bf43958f5b1f2e04c40a3403d9066175c7388c7d0bda1bec677402b8002189c32a803b000600e400c91111f66247c12a801726ba003c3af800b0d160a1c14280e926c600f41c58deb0056090405b812300e602fc09a402b904e04d454d8d7b061216d40158d7505224c0a01dc00300724d746688cd90f4100960018039003200043138017001e002c34583791ff636cc25580bb06ad00669ae800310662d4c01d8b4500321ffc05480b1136d00660058a030002189c328863126ba2d4c3af8b4d0b3a003c0088003007200641be86ad0b06010c6d980a9057a009404481e9025a033c5038ad0804b000c0128043800600641be86ad000200ec5a2875f169a003c0088aa507622f3c0c480730bd602a4021812d11b1010e7b783931eb5006601d8b450ebe2d34000800f0022000c01c80190d5a36cc0c78043154a0ec403985eb21423dc41fb8145025a299a021c0010c4e1944318800326ba2d4c01d800f00221d7c0218b130fba1d440804043801e4d740798b528077000c01c935d00c500069ae80030072002c01d8001055d01060548b49156e26ca014c015038e02a408482bd05b9005648b80b111e900069ae800f000600e4419875f001636cc000838b1f661ab42c1818f0086271c0124001800600e488885311f660954005801526ba003c419875f0d1602dc42f838b1bd62f3c01480db228a1ff40bb80411a5238e40a98d2b18460a7c08480cb00020fd462240418016016a014c00300720e2c00780150d161d7c05b87a105960ae45e78deb10be44442a2840326ba030c7d9883305fa002c05e805f00ae271c23091110a8a100c298800b008200a41dc80dc8083380c54d8041021e03ec6aa82091aad010606a822121e500a60208a9b00c20294034807f02063a3474a8e930b6a00a420f407f9a7a34fc6a281311a6d01a608780fb1ab2355c6a881311abd018608c8309036e3af407e8f0080bf189c9ae8003001609dc0f183250881) (q (ReplayFast.packedGroup 6 0x240449145000e2fb4000803d087210ec00d8b47163a008c07080af000a2134022807515c203bc1e286c317fe02d422f4009802e000c00980090016007c00a800f003600140088b47163a2e34570400f801e004a00ac01300560022007c049001100160068003000a451431283b10eca462c8a9805d055e035c0e583d906ea029c146400d800600340708029000e000400d801f163a008c4b2400d800602bc16a8029002a001c5f68001011214c400d800d00aa007c03a8b1d16aa2044264859b001e0dbc00c86310c5208cc5c387d70f2e2e046488ae10066236a00ac0290026002401080af05aa005400e81fd00ea002400589650bda07ac66e819f1f2d005600180090016007c4b28027045621dc0cd801b002a269a013c0030012002c00f8965015e22544c4801b184a25ec51640218026002401080118006006c0084021802600240058b59002600241bb800b12ca17b42cc800d00aa00cc013800300362c745b38ae0802700845a7400d80260032008c01f0a6a002c58e400f9e8a02a415f81710021003600b807b003e000c0448007000200e458e8003004a022400380010072008c07080af00ea20440068625097600bc5a78bed16aa166c089800f24c6236c15f807d14f90036012802301c202bc03a800700022b841e28b810f321e4c3ce87310e861bdc7028017015e001c00080ef17e2003466e8b4f01520ddc4268691067600b46b0402f804a173c2f681eb03fe36ba007c0cb001d007600e80c4805b00740784009801200a600b807a8013002400f4027803a2bfa004c0e1019a0384012806b01c200940e387c10e820022012c96100022592007c19b001d005e00b8007800e2d6200fc01d0211000e0038002803b001c0178002803300642f34007800e007a00ac833019100464198bb2801f20cc446400d90660492004c83305bd001e0448db3001e001c3fe800d001215140088fb3003a1e141e6803706a2005402185052266021465c8024803b3ecc04c800f000e1ff40068009004e483c29880010d160adc5e78351257a0c540218077098e0fc4865801c804f02bc0cf80e3004d004601b8010804f000405786bb007e3b0c69c82211d59004604c800f000e1ff400683510632010435640098132001c279800d0ffa003c000868b0022445c004809a80230264000831901350036003868b015e003427984fb00a203aa006c00d000e011c34580af0a8a10d4013866f075e00a46f1862d2392078c029826700de01e400840299066001c2a28027001a00c41dc80af075e012c026803a804f011c34580af00e2078c2e083cd011d0036003868b015e009c52d867309e639d404e80af000e1ff400082b1001e003416d4007809e048c007802900020ac401280070882015c01686710f4100b6007804f000e000401482b108823ecc0918025228a1a2c01680af0069015e04c8fb3228a1a2c0578043063219bc356818f02ee00d693891e101450096057819f01c6009443688651d863acc01a821b1d5900a6014804f000e48ba01ad1531a3d00a60278123015e00a4071819f001e00d401b803f1d663ab410d8ec2807f000446b4035815e0032014c007009e048c2208379000202bc8a28fb30166454c2034007809e048c00780010d1602bc00380e3241e00a404384c2805302640579271006e14c43cd8241008607ec2639245003b02bc0708109006a30c41c04007813220cc01b804f1f66048c2988001015e001c18c80430d5a19bc00e920f031e05dc97984c32196122c6f18041218a185c03d8b510052280200ec04f0246003c00088d7015e00dc7d98005001a347a003c0050246003c05782db00ae007400782411f6600b4000803f0986022c00340578ce61e82027c001098a0194027404381321a2c18c8009222d00f60918108804b0074071803d0002005c021825510c20092021c2a912c900f601e82a912c100f612a82b1033e235c7594025833e09540ef8ec71d5a0ac40008cdc803b1aec000855c8023004400e8024804300045a5401d80420074029803d00861252008c06f0021013600680a901c2286c084403592f200d2007c00112c10016002800e802f005c0074015802a003a025c14f001d0116083800e807314fc007403780020ada015c00b12c9007e036809880370aac0074019815e0dbc04b4013a3ca003a001c00f16b2005c5a3800300c62592001c00f16b2005c5a3801f00062b84015857b01062c7400d80e112ca019402c8019137207b4054803916aa2fb40098b4f19ba067c02b8d82803f003c01580830036038419f8b59002e2d1c01b89650536007c02c86f3015227ac46d8cdd023900ae007801b01c22d6400b8b4702122594066802a803f003c00b8b4704a200e45a78bed16a9006e05780650036007c4b28f4500b2376a01bc05b163900be895800e805720cc02582a2804f011c0034023838e1fe200fc00b071a006e007801b07ca3424665801f004e00bc0118826804f009c015804d00d1006e013802f00460dbc1618c350126067c413802b009a006c0228036809b12142418168806f30d40508691012a0292013c4bf005e008c0498026805f013425f836f058630d4017803709ba029201bc02f06de0b0c61a805f0dd600dc53784df255100de37580d1027200da02fc05f015e0dbc04b82d900c20bbc0df8d2c80c3) (ReplayFast.packedGroup 0 0x940018017001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33226 : (runProg 6 (evenMask 217) (s33226,get4 s33226 0) p33226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h32 h64 h76 h79 h84 h87 h96 h99 h112 h116 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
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
  have u63 := (R u64 (R u62 (R u32 Z3268 32) 62) 64)
  have u60 := (R u64 (R u62 (R u32 Z3277 32) 62) 64)
  have u56 := (R u64 (R u62 (R u32 Z3279 32) 62) 64)
  have u48 := (R u64 (R u62 (R u32 Z3280 32) 62) 64)
  have good : Claims4 f s33226 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4095 u48 48) u112 112),(R Z7515 u99 99),(R u1 Z4 1)⟩,⟨(R (R Z969 u67 67) u87 87),(R (R (R Z5400 u48 48) u56 56) u112 112),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1791,(R Z6208 u99 99),Z1791,Z1791⟩,⟨(R (R Z2740 u54 54) u61 61),Z6887,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z291,Z4947,Z7743,Z291⟩,⟨Z1119,(R Z5575 u60 60),Z1119,Z1119⟩,⟨Z1959,(R Z6424 u99 99),Z1959,Z1959⟩,⟨(R u57 Z3033 57),(R Z7018 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z550 12),(R (R (R Z5081 u48 48) u84 84) u112 112),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1353,Z5775,Z1353,Z1353⟩,⟨Z2180,(R Z6644 u99 99),Z2180,Z2180⟩,⟨Z3454,Z7196,Z3454,Z3454⟩⟩,⟨⟨Z704,Z5204,Z704,Z704⟩,⟨Z1564,Z5972,Z1564,Z1564⟩,⟨(R Z2396 u112 112),Z6785,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3671,Z7403,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4291,Z7568,(R u65 Z33 65)⟩,⟨Z986,(R (R Z5457 u48 48) u112 112),Z986,Z986⟩,⟨Z1833,Z6276,Z1833,Z1833⟩,⟨(R u126 Z2807 126),Z6903,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4978 u63 63),(R (R Z7780 u99 99) u116 116),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),(R (R Z5680 u48 48) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),Z6492,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3208 126),Z7059,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z566 12),(R Z5127 u84 84),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1379,(R Z5806 u63 63),Z1379,Z1379⟩,⟨Z2216,Z6713,Z2216,Z2216⟩,⟨Z3521,(R Z7241 u99 99),Z3521,Z3521⟩⟩,⟨⟨Z811,(R Z5275 u60 60),Z811,Z811⟩,⟨(R u1 Z1663 1),Z6010,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),Z6808,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3718,Z7430,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4655 u48 48) u112 112),(R Z7610 u116 116),(R u65 Z68 65)⟩,⟨Z1049,(R (R (R Z5493 u48 48) u63 63) u112 112),Z1049,Z1049⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z6324 u99 99),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R (R Z2874 u87 87) u103 103),Z6928,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5020 u63 63),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),(R (R Z5705 u56 56) u60 60),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z6542 u99 99),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z3337,Z7078,Z3337,Z3337⟩⟩,⟨⟨Z635,(R (R (R Z5150 u48 48) u84 84) u112 112),Z635,Z635⟩,⟨(R u32 (R u12 Z1411 12) 32),(R (R Z5839 u48 48) u112 112),(R u32 (R u12 Z1411 12) 32),(R u32 (R u12 Z1411 12) 32)⟩,⟨Z2282,Z6737,Z2282,Z2282⟩,⟨Z3570,Z7280,Z3570,Z3570⟩⟩,⟨⟨Z864,(R Z5308 u60 60),Z864,Z864⟩,⟨Z1725,Z6056,Z1725,Z1725⟩,⟨Z2596,(R Z6832 u99 99),Z2596,Z2596⟩,⟨Z3783,Z7456,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z4919 u60 60) u84 84),Z7693,(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5549 u60 60),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1921 u69 69) u103 103),Z6380,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u121 Z2950 121),Z6965,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z5045 u60 60),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1315,(R (R (R Z5737 u48 48) u63 63) u112 112),Z1315,Z1315⟩,⟨(R u121 Z2126 121),Z6592,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3385,Z7133,Z3385,Z3385⟩⟩,⟨⟨Z683,(R (R (R (R Z5175 u48 48) u56 56) u84 84) u112 112),Z683,Z683⟩,⟨Z1485,(R Z5855 u60 60),Z1485,Z1485⟩,⟨Z2330,Z6756,Z2330,Z2330⟩,⟨Z3632,Z7322,Z3632,Z3632⟩⟩,⟨⟨(R Z913 u84 84),Z5374,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1755,Z6124,Z1755,Z1755⟩,⟨(R (R (R Z2660 u99 99) u116 116) u123 123),Z6858,(R (R (R Z2660 u99 99) u116 116) u123 123),(R (R (R Z2660 u99 99) u116 116) u123 123)⟩,⟨Z3823,(R Z7488 u116 116),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4131 u84 84),(R Z7524 u99 99),(R u1 Z12 1)⟩,⟨Z974,(R Z5406 u60 60),Z974,Z974⟩,⟨Z1821,(R Z6228 u116 116),Z1821,Z1821⟩,⟨Z2757,Z6891,Z2757,Z2757⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4951 u63 63),(R Z7750 u99 99),(R (R Z295 u69 69) u72 72)⟩,⟨Z1125,(R Z5580 u63 63),Z1125,Z1125⟩,⟨Z1965,Z6448,Z1965,Z1965⟩,⟨(R (R Z3120 u123 123) u128 128),Z7037,(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨(R u12 Z554 12),(R Z5092 u84 84),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1362,(R (R Z5786 u56 56) u60 60),Z1362,Z1362⟩,⟨Z2187,Z6656,Z2187,Z2187⟩,⟨Z3488,Z7203,Z3488,Z3488⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5221 u63 63),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u79 Z1595 79),Z5984,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R (R (R Z2426 u15 15) u48 48) u63 63),(R Z6791 u116 116),(R (R (R Z2426 u15 15) u48 48) u63 63),(R (R (R Z2426 u15 15) u48 48) u63 63)⟩,⟨Z3679,Z7407,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4405,Z7584,(R u1 Z38 1)⟩,⟨Z990,Z5469,Z990,Z990⟩,⟨Z1837,Z6292,Z1837,Z1837⟩,⟨(R u126 Z2815 126),(R Z6910 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z387,(R (R Z5005 u48 48) u112 112),(R (R Z7801 u99 99) u116 116),Z387⟩,⟨(R u32 Z1193 32),(R (R Z5687 u48 48) u112 112),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u7 Z1995 7),Z6500,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3258 u123 123) u128 128),Z7064,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨Z599,(R (R (R Z5131 u48 48) u84 84) u112 112),Z599,Z599⟩,⟨(R Z1390 u123 123),(R (R Z5817 u48 48) u112 112),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2238 u123 123),Z6719,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3527,Z7251,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5285 u48 48) u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1677 1),Z6020,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2547 121),Z6812,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3737,Z7436,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z4669 u48 48) u63 63) u112 112),(R Z7628 u116 116),Z87⟩,⟨Z1067,(R Z5504 u60 60),Z1067,Z1067⟩,⟨Z1876,Z6340,Z1876,Z1876⟩,⟨Z2908,Z6938,Z2908,Z2908⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z5029 u48 48) u112 112),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u121 Z1274 121),Z5711,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2086 57),Z6554,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3352,Z7085,Z3352,Z3352⟩⟩,⟨⟨Z644,(R (R (R Z5158 u48 48) u84 84) u112 112),Z644,Z644⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5843 u48 48) u112 112),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6741 u99 99),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3589,Z7295,Z3589,Z3589⟩⟩,⟨⟨Z882,(R (R Z5320 u48 48) u112 112),Z882,Z882⟩,⟨Z1735,Z6072,Z1735,Z1735⟩,⟨(R Z2610 u116 116),Z6840,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3789,Z7462,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4926,Z7706,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R Z5558 u63 63),Z1103,Z1103⟩,⟨Z1925,Z6392,Z1925,Z1925⟩,⟨(R u121 Z2958 121),Z6979,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z492 u76 76),(R Z5052 u60 60),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1322,(R Z5748 u60 60),Z1322,Z1322⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6602 u99 99),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3424,Z7147,Z3424,Z3424⟩⟩,⟨⟨Z689,(R Z5179 u84 84),Z689,Z689⟩,⟨Z1497,(R (R Z5861 u56 56) u63 63),Z1497,Z1497⟩,⟨Z2339,(R Z6762 u116 116),Z2339,Z2339⟩,⟨Z3644,Z7337,Z3644,Z3644⟩⟩,⟨⟨Z917,Z5378,Z917,Z917⟩,⟨Z1759,Z6140,Z1759,Z1759⟩,⟨(R (R Z2665 u99 99) u123 123),(R Z6864 u99 99),(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,⟨Z3833,Z7495,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4179 u56 56) u84 84),(R Z7532 u99 99),(R u1 Z16 1)⟩,⟨Z978,(R (R Z5424 u48 48) u112 112),Z978,Z978⟩,⟨Z1825,Z6244,Z1825,Z1825⟩,⟨Z2766,Z6895,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z305 7),Z4961,Z7759,(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R (R Z5586 u60 60) u63 63),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1972,Z6460,Z1972,Z1972⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7043,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u12 Z558 12),(R (R Z5100 u60 60) u84 84),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1366,(R Z5795 u63 63),Z1366,Z1366⟩,⟨Z2196,Z6680,Z2196,Z2196⟩,⟨Z3503,Z7216,Z3503,Z3503⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5233 u60 60),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u32 Z1612 32),Z5992,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u79 Z2443 79),Z6796,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3696,Z7412,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4539,(R Z7590 u99 99),(R u1 Z42 1)⟩,⟨Z996,Z5483,Z996,Z996⟩,⟨Z1843,Z6304,Z1843,Z1843⟩,⟨Z2825,Z6919,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z415 65),(R Z5011 u63 63),(R Z7819 u99 99),(R u65 Z415 65)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z5691 u48 48) u60 60) u112 112),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨Z2043,Z6512,Z2043,Z2043⟩,⟨Z3317,Z7070,Z3317,Z3317⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z5136 u60 60) u84 84),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1394,(R (R (R Z5821 u48 48) u60 60) u112 112),Z1394,Z1394⟩,⟨Z2242,Z6725,Z2242,Z2242⟩,⟨Z3545,Z7266,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5292 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),Z6030,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2556,Z6817,Z2556,Z2556⟩,⟨Z3754,(R Z7442 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4727 u56 56) u63 63),(R Z7653 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1074 u69 69),Z5523,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1893,Z6356,Z1893,Z1893⟩,⟨(R (R Z2926 u116 116) u128 128),Z6942,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z472,(R (R Z5036 u48 48) u112 112),Z472,Z472⟩,⟨(R u121 Z1280 121),(R Z5723 u60 60),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2102 57),Z6568,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3372,(R Z7105 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z654,(R (R (R Z5165 u48 48) u84 84) u112 112),Z654,Z654⟩,⟨Z1447,(R (R (R Z5847 u48 48) u56 56) u112 112),Z1447,Z1447⟩,⟨(R (R Z2316 u46 46) u61 61),Z6748,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3596,Z7299,Z3596,Z3596⟩⟩,⟨⟨Z897,(R (R Z5356 u48 48) u112 112),Z897,Z897⟩,⟨Z1744,Z6092,Z1744,Z1744⟩,⟨Z2619,(R Z6846 u116 116),Z2619,Z2619⟩,⟨Z3800,(R Z7468 u99 99),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z262,Z4933,(R Z7714 u99 99),Z262⟩,⟨Z1108,(R Z5565 u63 63),Z1108,Z1108⟩,⟨(R (R Z1945 u46 46) u54 54),Z6404,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),Z6988,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z519 u15 15),(R Z5063 u84 84),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1331,(R (R Z5761 u48 48) u112 112),Z1331,Z1331⟩,⟨Z2163,Z6614,Z2163,Z2163⟩,⟨Z3430,Z7182,Z3430,Z3430⟩⟩,⟨⟨Z693,(R (R Z5185 u60 60) u84 84),Z693,Z693⟩,⟨(R u126 Z1535 126),(R (R Z5867 u56 56) u63 63),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2346,Z6774,Z2346,Z2346⟩,⟨Z3651,(R Z7368 u116 116),Z3651,Z3651⟩⟩,⟨⟨Z941,(R (R Z5383 u48 48) u112 112),Z941,Z941⟩,⟨Z1763,Z6180,Z1763,Z1763⟩,⟨Z2682,Z6869,Z2682,Z2682⟩,⟨Z3840,Z7502,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4231,(R Z7548 u99 99),(R u65 Z22 65)⟩,⟨Z982,(R Z5430 u63 63),Z982,Z982⟩,⟨Z1829,Z6260,Z1829,Z1829⟩,⟨Z2771,(R Z6899 u116 116),Z2771,Z2771⟩⟩,⟨⟨(R u7 Z337 7),Z4968,(R Z7769 u99 99),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R (R Z5665 u48 48) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1976,Z6476,Z1976,Z1976⟩,⟨(R u126 Z3204 126),Z7049,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z562 12),(R Z5109 u84 84),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1372,(R (R (R Z5799 u48 48) u56 56) u112 112),Z1372,Z1372⟩,⟨Z2209,(R Z6694 u116 116),Z2209,Z2209⟩,⟨Z3509,(R Z7225 u116 116),Z3509,Z3509⟩⟩,⟨⟨Z758,(R (R Z5261 u48 48) u112 112),Z758,Z758⟩,⟨(R u32 Z1623 32),Z6000,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 Z2509 57),Z6802,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3712,Z7425,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4595 u48 48) u112 112),Z7594,(R u65 Z64 65)⟩,⟨Z1041,(R (R Z5489 u48 48) u112 112),Z1041,Z1041⟩,⟨Z1859,Z6312,Z1859,Z1859⟩,⟨Z2852,Z6924,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z424 65),Z5016,(R Z7844 u116 116),(R u65 Z424 65)⟩,⟨Z1235,(R Z5699 u56 56),Z1235,Z1235⟩,⟨(R (R Z2055 u48 48) u56 56),Z6532,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3322,Z7074,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z628 79),(R (R (R Z5141 u48 48) u84 84) u112 112),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u32 Z1399 32),(R Z5831 u63 63),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u12 Z2257 12),Z6733,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3564,(R Z7275 u99 99),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5297 u48 48) u63 63) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,Z6044,Z1712,Z1712⟩,⟨(R (R Z2582 u54 54) u58 58),Z6824,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3776,Z7447,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4911 u84 84),(R Z7683 u116 116),(R u12 Z161 12)⟩,⟨Z1079,(R (R Z5535 u48 48) u112 112),Z1079,Z1079⟩,⟨Z1905,Z6366,Z1905,Z1905⟩,⟨(R u57 Z2945 57),Z6953,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z484,(R (R (R Z5040 u48 48) u60 60) u112 112),Z484,Z484⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5733 u48 48) u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2119 121),(R Z6576 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3378,(R Z7116 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5170 u60 60) u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R (R Z5851 u48 48) u56 56) u63 63) u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2322,Z6752,Z2322,Z2322⟩,⟨Z3613,Z7303,Z3613,Z3613⟩⟩,⟨⟨Z909,(R (R Z5366 u48 48) u112 112),Z909,Z909⟩,⟨Z1751,Z6112,Z1751,Z1751⟩,⟨Z2634,Z6852,Z2634,Z2634⟩,⟨Z3806,Z7474,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z269,Z4942,(R Z7732 u116 116),Z269⟩,⟨Z1114,(R (R (R Z5569 u48 48) u56 56) u112 112),Z1114,Z1114⟩,⟨Z1952,Z6412,Z1952,Z1952⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6996,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5071 u60 60) u84 84),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1339,(R (R Z5770 u48 48) u112 112),Z1339,Z1339⟩,⟨Z2171,(R Z6632 u99 99),Z2171,Z2171⟩,⟨Z3441,Z7191,Z3441,Z3441⟩⟩,⟨⟨Z700,(R (R (R Z5190 u56 56) u60 60) u84 84),Z700,Z700⟩,⟨(R u126 Z1546 126),Z5958,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2384 126),Z6781,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3661,Z7398,Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5395 u60 60),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1787,Z6194,Z1787,Z1787⟩,⟨(R (R Z2691 u56 56) u60 60),(R Z6879 u116 116),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,⟨Z3866,Z7508,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4111 u56 56),Z7518,(R u1 Z5 1)⟩,⟨Z971,(R (R (R Z5401 u48 48) u60 60) u112 112),Z971,Z971⟩,⟨Z1818,Z6212,Z1818,Z1818⟩,⟨(R (R Z2741 u54 54) u61 61),Z6888,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z292,Z4948,Z7744,Z292⟩,⟨Z1121,(R Z5576 u63 63),Z1121,Z1121⟩,⟨Z1961,Z6428,Z1961,Z1961⟩,⟨(R u57 Z3034 57),(R (R Z7020 u99 99) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z5086 u60 60) u84 84),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1355,(R Z5777 u60 60),Z1355,Z1355⟩,⟨Z2183,(R (R Z6646 u99 99) u116 116),Z2183,Z2183⟩,⟨Z3455,Z7197,Z3455,Z3455⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5206 u60 60),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R (R Z1579 u15 15) u63 63),Z5974,(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,⟨Z2401,(R Z6786 u99 99),Z2401,Z2401⟩,⟨Z3674,(R Z7404 u99 99),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4303 u56 56),(R Z7576 u116 116),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z987,Z5458,Z987,Z987⟩,⟨Z1834,Z6280,Z1834,Z1834⟩,⟨(R u126 Z2809 126),Z6905,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4995 u48 48) u112 112),(R Z7781 u99 99),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),Z5682,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z6494,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3209 126),Z7060,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u12 Z569 12),(R Z5128 u84 84),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1381,(R Z5809 u60 60),Z1381,Z1381⟩,⟨Z2219,Z6715,Z2219,Z2219⟩,⟨Z3522,Z7242,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z814 1),Z5277,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),Z6012,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),Z6809,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3719,Z7431,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4659 u48 48) u112 112),(R Z7613 u99 99),(R u65 Z69 65)⟩,⟨Z1054,(R Z5498 u63 63),Z1054,Z1054⟩,⟨(R (R Z1868 u99 99) u116 116),Z6328,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R (R Z2875 u87 87) u103 103),Z6933,(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩⟩,⟨⟨Z436,(R (R Z5022 u48 48) u112 112),Z436,Z436⟩,⟨(R u121 Z1268 121),(R (R Z5706 u56 56) u63 63),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R Z6544 u99 99),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z3339,(R Z7080 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u79 Z637 79),(R Z5151 u84 84),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1424,(R (R (R Z5840 u48 48) u56 56) u112 112),Z1424,Z1424⟩,⟨(R Z2289 u112 112),Z6738,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3572,(R Z7285 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z875,(R Z5309 u63 63),Z875,Z875⟩,⟨Z1726,Z6060,Z1726,Z1726⟩,⟨Z2605,Z6835,Z2605,Z2605⟩,⟨Z3784,Z7457,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4920 u63 63) u84 84),(R Z7695 u116 116),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R Z1099 u54 54),Z5551,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z1922 u69 69),Z6382,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u121 Z2951 121),(R Z6975 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z489 u76 76),(R Z5046 u63 63),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1316,Z5738,Z1316,Z1316⟩,⟨(R u121 Z2128 121),(R Z6594 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3386,Z7141,Z3386,Z3386⟩⟩,⟨⟨Z685,(R (R (R (R Z5176 u48 48) u60 60) u84 84) u112 112),Z685,Z685⟩,⟨Z1487,(R Z5858 u60 60),Z1487,Z1487⟩,⟨Z2332,(R Z6757 u99 99),Z2332,Z2332⟩,⟨Z3633,Z7326,Z3633,Z3633⟩⟩,⟨⟨(R Z914 u84 84),(R (R Z5375 u48 48) u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1756,Z6130,Z1756,Z1756⟩,⟨(R (R Z2661 u116 116) u123 123),Z6859,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3824,Z7490,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4163 u48 48) u84 84) u112 112),Z7525,(R u1 Z13 1)⟩,⟨Z975,Z5408,Z975,Z975⟩,⟨Z1822,Z6232,Z1822,Z1822⟩,⟨Z2758,Z6892,Z2758,Z2758⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4954,(R (R Z7752 u99 99) u116 116),(R (R Z296 u69 69) u72 72)⟩,⟨Z1126,(R Z5582 u60 60),Z1126,Z1126⟩,⟨Z1966,Z6450,Z1966,Z1966⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7038,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u12 Z555 12),(R Z5094 u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1363,(R (R Z5789 u48 48) u112 112),Z1363,Z1363⟩,⟨Z2188,Z6664,Z2188,Z2188⟩,⟨Z3495,Z7204,Z3495,Z3495⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5223,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u79 Z1598 79),Z5986,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R (R Z2427 u15 15) u63 63),Z6793,(R (R Z2427 u15 15) u63 63),(R (R Z2427 u15 15) u63 63)⟩,⟨Z3689,(R Z7409 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4411 u56 56),(R Z7586 u116 116),(R u1 Z39 1)⟩,⟨Z992,(R Z5479 u60 60),Z992,Z992⟩,⟨Z1838,Z6294,Z1838,Z1838⟩,⟨(R u126 Z2816 126),Z6911,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z389 1),Z5006,Z7808,(R u1 Z389 1)⟩,⟨(R u32 Z1199 32),(R (R Z5688 u48 48) u112 112),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u7 Z1996 7),Z6502,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3259 u123 123) u128 128),(R Z7066 u116 116),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z605,(R Z5132 u84 84),Z605,Z605⟩,⟨(R Z1391 u123 123),(R (R Z5818 u48 48) u112 112),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R Z2239 u99 99) u123 123),Z6720,(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨Z3531,Z7253,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z827 1),Z5287,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1678 1),(R Z6022 u116 116),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2548 121),Z6813,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3738,(R Z7437 u99 99),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4671 u48 48) u63 63) u112 112),(R Z7636 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5505 u63 63),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1877,(R Z6344 u116 116),Z1877,Z1877⟩,⟨Z2914,(R Z6939 u99 99),Z2914,Z2914⟩⟩,⟨⟨(R u12 Z453 12),Z5031,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u121 Z1276 121),Z5713,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2089 57),Z6560,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3353,(R Z7093 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z650 u69 69),(R Z5159 u84 84),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R (R Z5844 u48 48) u56 56) u112 112),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6743,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3591,Z7296,Z3591,Z3591⟩⟩,⟨⟨Z887,(R (R Z5333 u48 48) u112 112),Z887,Z887⟩,⟨Z1740,(R Z6076 u99 99),Z1740,Z1740⟩,⟨Z2611,(R Z6841 u99 99),Z2611,Z2611⟩,⟨Z3792,Z7463,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4927,(R Z7710 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1104,(R (R Z5559 u48 48) u112 112),Z1104,Z1104⟩,⟨Z1928,(R Z6394 u116 116),Z1928,Z1928⟩,⟨(R u121 Z2959 121),(R Z6980 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z493,(R Z5053 u63 63),Z493,Z493⟩,⟨Z1325,(R (R Z5750 u56 56) u60 60),Z1325,Z1325⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6604 u99 99),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3425,(R Z7150 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z690,(R (R Z5180 u56 56) u84 84),Z690,Z690⟩,⟨Z1498,(R Z5863 u56 56),Z1498,Z1498⟩,⟨Z2342,Z6764,Z2342,Z2342⟩,⟨Z3645,(R Z7346 u99 99),Z3645,Z3645⟩⟩,⟨⟨Z926,(R Z5379 u56 56),Z926,Z926⟩,⟨Z1760,Z6168,Z1760,Z1760⟩,⟨Z2669,(R Z6865 u99 99),Z2669,Z2669⟩,⟨Z3835,Z7497,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4187 u63 63) u84 84),Z7540,(R u1 Z17 1)⟩,⟨Z979,Z5426,Z979,Z979⟩,⟨Z1826,Z6248,Z1826,Z1826⟩,⟨Z2767,Z6896,Z2767,Z2767⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4962,(R Z7761 u116 116),(R (R u7 Z317 7) u15 15)⟩,⟨(R u7 Z1135 7),(R (R Z5656 u48 48) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1973,Z6464,Z1973,Z1973⟩,⟨(R u126 Z3197 126),Z7045,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z5101 u63 63) u84 84),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1368,(R (R Z5796 u48 48) u112 112),Z1368,Z1368⟩,⟨Z2198,(R Z6682 u116 116),Z2198,Z2198⟩,⟨Z3505,Z7217,Z3505,Z3505⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5234 u63 63),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u32 Z1614 32),Z5994,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u79 Z2446 79),Z6797,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3707,Z7413,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4543 u56 56),Z7591,(R u1 Z45 1)⟩,⟨Z1023,(R Z5486 u60 60),Z1023,Z1023⟩,⟨Z1844,Z6306,Z1844,Z1844⟩,⟨(R Z2848 u56 56),Z6920,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u65 Z418 65),Z5013,(R Z7823 u99 99),(R u65 Z418 65)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z5692 u48 48) u63 63) u112 112),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨(R Z2052 u48 48),Z6522,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3318,Z7071,Z3318,Z3318⟩⟩,⟨⟨(R Z623 u15 15),(R Z5138 u84 84),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u32 Z1395 32),(R (R (R Z5822 u48 48) u63 63) u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2244,Z6726,Z2244,Z2244⟩,⟨Z3546,Z7267,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5294 u48 48) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),Z6032,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z6818,Z2560,Z2560⟩,⟨Z3756,Z7444,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z141,(R Z4904 u84 84),(R Z7669 u99 99),Z141⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R Z5525 u48 48) u112 112),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z1894,Z6358,Z1894,Z1894⟩,⟨(R Z2928 u128 128),Z6943,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z473,(R (R Z5037 u48 48) u112 112),Z473,Z473⟩,⟨Z1282,(R (R Z5725 u48 48) u112 112),Z1282,Z1282⟩,⟨(R u121 Z2112 121),Z6570,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3373,Z7107,Z3373,Z3373⟩⟩,⟨⟨Z657,(R Z5166 u84 84),Z657,Z657⟩,⟨Z1461,(R (R (R Z5848 u48 48) u60 60) u112 112),Z1461,Z1461⟩,⟨(R (R Z2318 u46 46) u61 61),Z6749,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3608,(R Z7300 u99 99),Z3608,Z3608⟩⟩,⟨⟨Z899,Z5358,Z899,Z899⟩,⟨Z1746,Z6100,Z1746,Z1746⟩,⟨Z2620,Z6848,Z2620,Z2620⟩,⟨Z3801,(R Z7469 u99 99),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z265,(R Z4934 u56 56),(R (R Z7716 u99 99) u116 116),Z265⟩,⟨Z1109,(R (R Z5566 u48 48) u112 112),Z1109,Z1109⟩,⟨(R (R Z1948 u46 46) u54 54),Z6406,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),(R Z6990 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u79 Z531 79),(R Z5065 u84 84),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1336,(R Z5766 u60 60),Z1336,Z1336⟩,⟨Z2164,Z6620,Z2164,Z2164⟩,⟨Z3433,Z7188,Z3433,Z3433⟩⟩,⟨⟨Z695,(R (R Z5186 u63 63) u84 84),Z695,Z695⟩,⟨(R u126 Z1536 126),(R (R (R Z5872 u56 56) u60 60) u63 63),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2347,(R Z6777 u116 116),Z2347,Z2347⟩,⟨Z3653,(R Z7375 u116 116),Z3653,Z3653⟩⟩,⟨⟨Z942,Z5386,Z942,Z942⟩,⟨Z1764,Z6184,Z1764,Z1764⟩,⟨(R (R Z2687 u56 56) u60 60),(R Z6872 u116 116),(R (R Z2687 u56 56) u60 60),(R (R Z2687 u56 56) u60 60)⟩,⟨Z3841,Z7503,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4243 u56 56),(R (R Z7550 u99 99) u116 116),(R u65 Z23 65)⟩,⟨Z983,(R (R Z5447 u48 48) u112 112),Z983,Z983⟩,⟨Z1830,Z6264,Z1830,Z1830⟩,⟨(R u126 Z2800 126),Z6900,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4971,(R Z7774 u116 116),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),(R Z5669 u56 56),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),Z6480,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3205 126),(R Z7051 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u12 Z563 12),(R (R Z5112 u56 56) u84 84),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1373,(R (R (R Z5800 u48 48) u60 60) u112 112),Z1373,Z1373⟩,⟨Z2210,(R Z6704 u116 116),Z2210,Z2210⟩,⟨Z3512,Z7227,Z3512,Z3512⟩⟩,⟨⟨(R u32 (R u12 Z770 12) 32),(R Z5266 u60 60),(R u32 (R u12 Z770 12) 32),(R u32 (R u12 Z770 12) 32)⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z6002 u99 99),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u57 Z2512 57),(R Z6804 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3713,(R Z7427 u99 99),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4619 u63 63),(R Z7595 u116 116),(R u65 Z65 65)⟩,⟨Z1044,(R (R Z5490 u48 48) u112 112),Z1044,Z1044⟩,⟨Z1862,Z6316,Z1862,Z1862⟩,⟨Z2853,(R Z6925 u99 99),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z427 65),Z5017,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R Z5700 u60 60),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2068,Z6534,Z2068,Z2068⟩,⟨Z3325,(R Z7075 u99 99),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z629 79),(R Z5142 u84 84),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u32 (R u12 Z1400 12) 32),(R Z5833 u60 60),(R u32 (R u12 Z1400 12) 32),(R u32 (R u12 Z1400 12) 32)⟩,⟨Z2270,Z6734,Z2270,Z2270⟩,⟨Z3566,(R (R Z7276 u99 99) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z854 65),Z5298,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1713,Z6046,Z1713,Z1713⟩,⟨(R Z2584 u58 58),(R Z6827 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3778,Z7449,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4914 u48 48) u84 84) u112 112),Z7689,Z164⟩,⟨Z1082,Z5538,Z1082,Z1082⟩,⟨Z1914,Z6368,Z1914,Z1914⟩,⟨(R u57 Z2946 57),Z6955,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z485,(R (R (R Z5041 u48 48) u63 63) u112 112),Z485,Z485⟩,⟨(R Z1312 u58 58),(R (R Z5734 u48 48) u112 112),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2121 121),Z6580,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3380,Z7124,Z3380,Z3380⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5172 u48 48) u84 84) u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1478,(R (R (R (R Z5852 u48 48) u60 60) u63 63) u112 112),Z1478,Z1478⟩,⟨Z2323,Z6753,Z2323,Z2323⟩,⟨Z3615,(R Z7305 u116 116),Z3615,Z3615⟩⟩,⟨⟨Z910,Z5367,Z910,Z910⟩,⟨Z1752,Z6114,Z1752,Z1752⟩,⟨Z2635,(R Z6854 u116 116),Z2635,Z2635⟩,⟨Z3808,(R Z7477 u116 116),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z270,Z4944,(R Z7739 u116 116),Z270⟩,⟨Z1115,(R (R (R Z5570 u48 48) u60 60) u112 112),Z1115,Z1115⟩,⟨Z1954,Z6414,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6997,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5072 u63 63) u84 84),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1340,(R (R (R Z5771 u48 48) u56 56) u112 112),Z1340,Z1340⟩,⟨Z2173,(R Z6634 u99 99),Z2173,Z2173⟩,⟨Z3443,Z7192,Z3443,Z3443⟩⟩,⟨⟨Z701,Z5198,Z701,Z701⟩,⟨(R Z1547 u96 96),Z5964,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u126 Z2391 126),Z6782,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3663,Z7400,Z3663,Z3663⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z5397 u48 48) u112 112),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1788,Z6196,Z1788,Z1788⟩,⟨(R (R Z2692 u56 56) u60 60),Z6884,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,⟨Z3868,(R Z7510 u116 116),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4123 u84 84),(R Z7520 u116 116),(R u1 Z6 1)⟩,⟨Z972,(R (R (R Z5402 u48 48) u63 63) u112 112),Z972,Z972⟩,⟨Z1819,Z6216,Z1819,Z1819⟩,⟨(R (R Z2743 u54 54) u61 61),Z6889,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z293,(R Z4949 u56 56),(R Z7746 u116 116),Z293⟩,⟨Z1123,Z5577,Z1123,Z1123⟩,⟨Z1962,Z6440,Z1962,Z1962⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),(R Z7025 u116 116),(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u12 Z552 12),(R Z5090 u84 84),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1358,(R Z5781 u60 60),Z1358,Z1358⟩,⟨Z2185,(R (R Z6648 u99 99) u116 116),Z2185,Z2185⟩,⟨Z3456,Z7198,Z3456,Z3456⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5213,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u79 Z1591 79),Z5976,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2412,Z6788,Z2412,Z2412⟩,⟨Z3675,Z7405,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4343 u48 48) u112 112),Z7578,Z35⟩,⟨Z988,(R Z5462 u60 60),Z988,Z988⟩,⟨Z1835,Z6284,Z1835,Z1835⟩,⟨(R u126 Z2812 126),Z6906,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4997,(R Z7798 u99 99),(R u7 Z343 7)⟩,⟨Z1182,(R Z5684 u56 56),Z1182,Z1182⟩,⟨(R u7 Z1992 7),Z6496,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7061 u99 99),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u12 Z571 12),(R Z5129 u84 84),(R u12 Z571 12),(R u12 Z571 12)⟩,⟨Z1384,(R (R Z5814 u56 56) u60 60),Z1384,Z1384⟩,⟨Z2222,Z6716,Z2222,Z2222⟩,⟨Z3524,(R Z7246 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5278 u48 48) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1668 1),Z6014,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2542 121),Z6810,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3722,(R Z7432 u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4663 u48 48) u56 56) u112 112),(R (R Z7616 u99 99) u116 116),(R u65 Z70 65)⟩,⟨Z1056,(R Z5501 u60 60),Z1056,Z1056⟩,⟨(R (R Z1869 u99 99) u116 116),Z6332,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R (R Z2877 u87 87) u103 103),Z6936,(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩⟩,⟨⟨Z440,Z5023,Z440,Z440⟩,⟨(R u121 Z1270 121),(R (R Z5707 u60 60) u63 63),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),Z6550,(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z3341,Z7083,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z5155 u60 60) u84 84),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z5841 u48 48) u60 60) u112 112),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6739,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3574,(R Z7288 u116 116),Z3574,Z3574⟩⟩,⟨⟨Z877,(R (R Z5310 u56 56) u60 60),Z877,Z877⟩,⟨Z1729,Z6062,Z1729,Z1729⟩,⟨(R Z2607 u116 116),(R Z6837 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3786,(R Z7459 u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),Z4921,(R Z7698 u99 99),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5552 u48 48) u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1923 u69 69) u103 103),Z6384,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u121 Z2952 121),Z6976,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z490 u76 76),Z5047,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1317,(R Z5741 u60 60),Z1317,Z1317⟩,⟨Z2131,(R Z6596 u116 116),Z2131,Z2131⟩,⟨Z3388,(R Z7143 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z686,(R (R (R (R Z5177 u48 48) u63 63) u84 84) u112 112),Z686,Z686⟩,⟨Z1495,(R Z5859 u63 63),Z1495,Z1495⟩,⟨Z2334,Z6759,Z2334,Z2334⟩,⟨Z3641,Z7332,Z3641,Z3641⟩⟩,⟨⟨Z915,Z5376,Z915,Z915⟩,⟨Z1757,Z6132,Z1757,Z1757⟩,⟨(R (R (R Z2663 u99 99) u116 116) u123 123),(R Z6861 u116 116),(R (R (R Z2663 u99 99) u116 116) u123 123),(R (R (R Z2663 u99 99) u116 116) u123 123)⟩,⟨Z3825,Z7491,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4165 u84 84),Z7527,(R u1 Z14 1)⟩,⟨Z976,(R Z5413 u60 60),Z976,Z976⟩,⟨Z1823,Z6236,Z1823,Z1823⟩,⟨Z2761,Z6893,Z2761,Z2761⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4956,(R Z7753 u99 99),(R (R Z297 u69 69) u72 72)⟩,⟨Z1127,(R Z5583 u63 63),Z1127,Z1127⟩,⟨Z1968,Z6452,Z1968,Z1968⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7039,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u12 Z556 12),(R (R (R Z5095 u48 48) u84 84) u112 112),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1364,Z5792,Z1364,Z1364⟩,⟨Z2189,(R Z6668 u116 116),Z2189,Z2189⟩,⟨Z3498,Z7205,Z3498,Z3498⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5227,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5988,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2439,Z6794,Z2439,Z2439⟩,⟨Z3690,Z7410,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4487 u48 48) u112 112),Z7588,(R u1 Z40 1)⟩,⟨Z994,(R Z5480 u63 63),Z994,Z994⟩,⟨Z1839,Z6296,Z1839,Z1839⟩,⟨(R u126 Z2818 126),Z6912,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z392 1),Z5008,(R Z7810 u116 116),(R u1 Z392 1)⟩,⟨(R Z1205 u56 56),(R (R Z5689 u48 48) u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u7 Z1997 7),(R Z6506 u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3260 u123 123) u128 128),Z7068,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨Z609,(R Z5133 u84 84),Z609,Z609⟩,⟨(R Z1392 u123 123),(R (R Z5819 u48 48) u112 112),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R (R Z2240 u99 99) u123 123),Z6723,(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,⟨Z3533,(R Z7255 u116 116),Z3533,Z3533⟩⟩,⟨⟨(R u65 Z840 65),Z5288,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R Z6024 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),Z6814,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3739,Z7440,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4683 u56 56),Z7639,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1072 u69 69) u87 87),(R (R Z5506 u56 56) u60 60),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z1879,Z6348,Z1879,Z1879⟩,⟨Z2920,Z6940,Z2920,Z2920⟩⟩,⟨⟨(R u12 Z456 12),(R Z5034 u60 60),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u121 Z1277 121),(R Z5715 u60 60),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),(R Z6562 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3357,Z7096,Z3357,Z3357⟩⟩,⟨⟨Z652,(R Z5161 u84 84),Z652,Z652⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z5845 u48 48) u60 60) u112 112),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2295,Z6744,Z2295,Z2295⟩,⟨Z3594,Z7297,Z3594,Z3594⟩⟩,⟨⟨Z888,(R Z5338 u60 60),Z888,Z888⟩,⟨Z1741,Z6080,Z1741,Z1741⟩,⟨(R Z2612 u116 116),Z6843,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3795,(R Z7466 u116 116),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4930 u48 48) u112 112),(R Z7712 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,Z5562,Z1105,Z1105⟩,⟨Z1931,(R Z6396 u116 116),Z1931,Z1931⟩,⟨(R u121 Z2960 121),Z6982,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z5056 u60 60) u63 63),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1326,(R (R Z5754 u48 48) u112 112),Z1326,Z1326⟩,⟨(R (R Z2161 u46 46) u58 58),Z6608,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3427,Z7158,Z3427,Z3427⟩⟩,⟨⟨Z691,(R (R Z5181 u60 60) u84 84),Z691,Z691⟩,⟨Z1499,(R Z5864 u60 60),Z1499,Z1499⟩,⟨Z2344,(R Z6772 u99 99),Z2344,Z2344⟩,⟨Z3647,Z7347,Z3647,Z3647⟩⟩,⟨⟨Z938,(R Z5380 u60 60),Z938,Z938⟩,⟨Z1761,Z6172,Z1761,Z1761⟩,⟨Z2670,(R (R Z6867 u99 99) u116 116),Z2670,Z2670⟩,⟨Z3837,(R Z7499 u116 116),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4211,(R Z7544 u116 116),(R u1 Z18 1)⟩,⟨Z980,Z5427,Z980,Z980⟩,⟨Z1827,Z6252,Z1827,Z1827⟩,⟨Z2769,Z6897,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z335 7),(R Z4965 u63 63),(R Z7764 u116 116),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),(R Z5660 u56 56),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1974,(R Z6468 u99 99),Z1974,Z1974⟩,⟨(R u126 Z3198 126),Z7047,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u12 Z560 12),(R Z5107 u84 84),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1369,(R (R Z5797 u48 48) u112 112),Z1369,Z1369⟩,⟨Z2204,(R Z6684 u116 116),Z2204,Z2204⟩,⟨Z3506,Z7221,Z3506,Z3506⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z5251 u48 48) u112 112),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z5996,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R (R Z2448 u103 103) u112 112),Z6798,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3708,(R Z7416 u99 99),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4563 u48 48) u112 112),Z7592,(R u65 Z62 65)⟩,⟨Z1032,(R Z5487 u63 63),Z1032,Z1032⟩,⟨Z1855,Z6308,Z1855,Z1855⟩,⟨(R (R Z2849 u56 56) u63 63),Z6922,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5014 u48 48) u112 112),(R (R Z7825 u99 99) u116 116),(R u65 Z421 65)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R Z5695 u56 56),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R Z2053 u56 56),Z6524,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3319,Z7072,Z3319,Z3319⟩⟩,⟨⟨(R Z625 u15 15),(R Z5139 u84 84),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1396,(R Z5826 u60 60),Z1396,Z1396⟩,⟨(R u12 Z2246 12),Z6731,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3547,(R Z7272 u99 99),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5295 u48 48) u56 56) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),Z6036,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2576,(R Z6822 u99 99),Z2576,Z2576⟩,⟨Z3763,Z7445,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z157,(R Z4905 u84 84),(R (R Z7671 u99 99) u116 116),Z157⟩,⟨Z1076,(R Z5531 u63 63),Z1076,Z1076⟩,⟨Z1897,Z6360,Z1897,Z1897⟩,⟨(R (R Z2930 u116 116) u128 128),Z6947,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z476,(R (R Z5038 u48 48) u112 112),Z476,Z476⟩,⟨Z1288,Z5727,Z1288,Z1288⟩,⟨(R u121 Z2115 121),Z6572,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3375,Z7112,Z3375,Z3375⟩⟩,⟨⟨Z663,(R Z5167 u84 84),Z663,Z663⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5849 u48 48) u63 63) u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6750,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3609,Z7301,Z3609,Z3609⟩⟩,⟨⟨Z907,Z5359,Z907,Z907⟩,⟨Z1749,Z6104,Z1749,Z1749⟩,⟨Z2623,(R Z6849 u99 99),Z2623,Z2623⟩,⟨Z3803,(R (R Z7472 u99 99) u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z267,(R Z4935 u60 60),(R Z7717 u99 99),Z267⟩,⟨Z1112,(R (R Z5567 u48 48) u112 112),Z1112,Z1112⟩,⟨(R (R Z1949 u46 46) u54 54),Z6408,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u121 Z2964 121) u123 123),Z6993,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨Z535,(R (R (R Z5066 u48 48) u84 84) u112 112),Z535,Z535⟩,⟨Z1337,(R (R Z5768 u48 48) u112 112),Z1337,Z1337⟩,⟨Z2166,(R Z6622 u116 116),Z2166,Z2166⟩,⟨Z3437,Z7189,Z3437,Z3437⟩⟩,⟨⟨Z696,(R (R Z5187 u56 56) u84 84),Z696,Z696⟩,⟨(R u126 Z1544 126),Z5954,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2380 126),Z6779,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3654,(R Z7377 u99 99),Z3654,Z3654⟩⟩,⟨⟨Z943,(R (R Z5390 u48 48) u112 112),Z943,Z943⟩,⟨Z1771,Z6188,Z1771,Z1771⟩,⟨(R Z2689 u56 56),Z6874,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3854,Z7504,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4245 u60 60),(R Z7555 u116 116),(R u65 Z31 65)⟩,⟨Z984,(R Z5453 u63 63),Z984,Z984⟩,⟨Z1831,(R Z6268 u99 99),Z1831,Z1831⟩,⟨(R u126 Z2803 126),Z6901,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4972 u48 48) u112 112),(R Z7776 u99 99),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),(R Z5670 u60 60),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),Z6484,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3206 126),Z7055,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z5113 u60 60) u84 84),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1375,(R (R (R Z5801 u48 48) u63 63) u112 112),Z1375,Z1375⟩,⟨Z2212,Z6708,Z2212,Z2212⟩,⟨Z3515,(R Z7231 u99 99),Z3515,Z3515⟩⟩,⟨⟨(R u32 (R u12 Z775 12) 32),(R (R Z5270 u48 48) u112 112),(R u32 (R u12 Z775 12) 32),(R u32 (R u12 Z775 12) 32)⟩,⟨(R u32 (R Z1627 u30 30) 32),(R Z6004 u99 99),(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨(R u57 Z2518 57),Z6806,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3715,Z7428,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4623 u48 48) u112 112),Z7596,(R u65 Z66 65)⟩,⟨Z1046,(R (R (R Z5491 u48 48) u56 56) u112 112),Z1046,Z1046⟩,⟨(R (R Z1865 u99 99) u116 116),Z6320,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨Z2856,Z6926,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z428 65),(R Z5018 u56 56),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R Z5702 u56 56),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2077 u103 103) u112 112),Z6536,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z3326,Z7076,Z3326,Z3326⟩⟩,⟨⟨Z631,(R (R Z5146 u60 60) u84 84),Z631,Z631⟩,⟨(R u32 Z1405 32),(R Z5834 u63 63),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2271,Z6735,Z2271,Z2271⟩,⟨Z3568,(R Z7277 u99 99),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z856 65),(R Z5301 u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1723,Z6048,Z1723,Z1723⟩,⟨(R (R Z2585 u54 54) u58 58),Z6829,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3780,(R Z7451 u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z4915 u84 84),(R Z7690 u99 99),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1088,(R Z5540 u60 60),Z1088,Z1088⟩,⟨(R (R Z1919 u69 69) u103 103),Z6370,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z2947 57),(R Z6957 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z486,Z5042,Z486,Z486⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R (R Z5735 u48 48) u56 56) u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2123 121),Z6584,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3382,(R Z7126 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z680,(R (R (R Z5173 u48 48) u84 84) u112 112),Z680,Z680⟩,⟨Z1481,Z5853,Z1481,Z1481⟩,⟨Z2325,Z6754,Z2325,Z2325⟩,⟨Z3616,Z7310,Z3616,Z3616⟩⟩,⟨⟨(R Z911 u84 84),Z5369,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1753,Z6116,Z1753,Z1753⟩,⟨Z2637,(R Z6856 u99 99),Z2637,Z2637⟩,⟨Z3809,(R Z7481 u116 116),Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z271,(R (R Z4945 u48 48) u112 112),Z7740,Z271⟩,⟨Z1116,(R (R (R Z5571 u48 48) u63 63) u112 112),Z1116,Z1116⟩,⟨Z1955,Z6416,Z1955,Z1955⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7002 u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u12 Z548 12),(R Z5078 u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1341,(R (R (R Z5772 u48 48) u60 60) u112 112),Z1341,Z1341⟩,⟨Z2175,(R Z6636 u99 99),Z2175,Z2175⟩,⟨Z3446,Z7194,Z3446,Z3446⟩⟩,⟨⟨Z702,Z5200,Z702,Z702⟩,⟨Z1553,Z5968,Z1553,Z1553⟩,⟨(R u126 Z2393 126),Z6783,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3665,Z7401,Z3665,Z3665⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5398 u48 48) u112 112),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1789,Z6200,Z1789,Z1789⟩,⟨Z2719,Z6885,Z2719,Z2719⟩,⟨Z3875,Z7512,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4127 u84 84),Z7522,(R u1 Z7 1)⟩,⟨Z973,Z5404,Z973,Z973⟩,⟨Z1820,Z6224,Z1820,Z1820⟩,⟨(R (R Z2744 u54 54) u61 61),Z6890,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4950 u60 60),(R Z7749 u99 99),(R (R Z294 u69 69) u72 72)⟩,⟨Z1124,(R Z5579 u60 60),Z1124,Z1124⟩,⟨Z1963,(R Z6444 u116 116),Z1963,Z1963⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),Z7026,(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u12 Z553 12),(R Z5091 u84 84),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1361,(R Z5784 u60 60),Z1361,Z1361⟩,⟨Z2186,(R Z6652 u99 99),Z2186,Z2186⟩,⟨Z3458,(R Z7200 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5216,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1592,Z5980,Z1592,Z1592⟩,⟨(R (R (R Z2425 u15 15) u48 48) u63 63),Z6789,(R (R (R Z2425 u15 15) u48 48) u63 63),(R (R (R Z2425 u15 15) u48 48) u63 63)⟩,⟨Z3677,Z7406,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4393 u48 48) u112 112),(R Z7581 u99 99),(R u1 Z36 1)⟩,⟨Z989,(R (R Z5466 u48 48) u112 112),Z989,Z989⟩,⟨Z1836,(R Z6288 u116 116),Z1836,Z1836⟩,⟨(R u126 Z2813 126),Z6909,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z5000 u60 60),(R Z7799 u99 99),(R u7 Z344 7)⟩,⟨(R u32 Z1187 32),(R Z5685 u60 60),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u7 Z1993 7),Z6498,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3257,Z7063,Z3257,Z3257⟩⟩,⟨⟨(R u12 Z572 12),(R Z5130 u84 84),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R Z1389 u123 123),(R (R Z5815 u56 56) u63 63),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R Z2236 u99 99) u123 123),Z6717,(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨Z3525,Z7249,Z3525,Z3525⟩⟩,⟨⟨(R u1 Z823 1),(R Z5284 u63 63),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),Z6018,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),(R Z6811 u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3733,Z7435,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4667 u48 48) u60 60) u112 112),(R Z7621 u116 116),(R u65 Z71 65)⟩,⟨Z1058,(R Z5502 u63 63),Z1058,Z1058⟩,⟨Z1871,Z6338,Z1871,Z1871⟩,⟨Z2907,Z6937,Z2907,Z2907⟩⟩,⟨⟨(R u12 Z441 12),(R Z5027 u60 60),(R u12 Z441 12),(R u12 Z441 12)⟩,⟨(R u121 Z1271 121),(R (R Z5710 u48 48) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,Z6552,Z2083,Z2083⟩,⟨Z3351,Z7084,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z641 79),(R Z5157 u84 84),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R (R Z5842 u48 48) u63 63) u112 112),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6740,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3579,Z7294,Z3579,Z3579⟩⟩,⟨⟨Z879,Z5315,Z879,Z879⟩,⟨Z1734,Z6068,Z1734,Z1734⟩,⟨(R Z2608 u116 116),Z6839,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3787,(R Z7461 u99 99),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4925,(R Z7703 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5557 u60 60),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1924,Z6386,Z1924,Z1924⟩,⟨(R u121 Z2953 121),Z6978,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z491,(R Z5050 u63 63),Z491,Z491⟩,⟨Z1319,(R Z5745 u60 60),Z1319,Z1319⟩,⟨Z2136,Z6600,Z2136,Z2136⟩,⟨Z3390,Z7146,Z3390,Z3390⟩⟩,⟨⟨Z687,(R Z5178 u84 84),Z687,Z687⟩,⟨Z1496,(R (R Z5860 u56 56) u60 60),Z1496,Z1496⟩,⟨Z2336,Z6760,Z2336,Z2336⟩,⟨Z3642,Z7334,Z3642,Z3642⟩⟩,⟨⟨(R Z916 u84 84),Z5377,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1758,Z6136,Z1758,Z1758⟩,⟨(R (R (R Z2664 u99 99) u116 116) u123 123),(R Z6863 u99 99),(R (R (R Z2664 u99 99) u116 116) u123 123),(R (R (R Z2664 u99 99) u116 116) u123 123)⟩,⟨Z3830,(R Z7494 u99 99),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4167 u84 84),(R Z7529 u116 116),(R u1 Z15 1)⟩,⟨Z977,(R Z5414 u63 63),Z977,Z977⟩,⟨Z1824,Z6240,Z1824,Z1824⟩,⟨Z2764,(R Z6894 u99 99),Z2764,Z2764⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4959 u48 48) u112 112),Z7754,(R Z298 u69 69)⟩,⟨Z1128,(R (R Z5585 u56 56) u63 63),Z1128,Z1128⟩,⟨Z1971,Z6456,Z1971,Z1971⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7042,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u12 Z557 12),(R Z5096 u84 84),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1365,(R Z5794 u60 60),Z1365,Z1365⟩,⟨Z2194,Z6672,Z2194,Z2194⟩,⟨Z3501,(R Z7208 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5228 u48 48) u112 112),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u32 Z1611 32),Z5990,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u79 Z2440 79),Z6795,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3691,Z7411,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4531,Z7589,(R u1 Z41 1)⟩,⟨Z995,(R (R Z5481 u48 48) u112 112),Z995,Z995⟩,⟨Z1842,Z6300,Z1842,Z1842⟩,⟨Z2821,Z6917,Z2821,Z2821⟩⟩,⟨⟨(R u1 Z398 1),(R Z5010 u60 60),(R Z7813 u116 116),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R Z5690 u48 48) u56 56) u112 112),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96)⟩,⟨Z2030,(R Z6508 u99 99),Z2030,Z2030⟩,⟨(R Z3261 u128 128),Z7069,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z5135 u56 56) u84 84),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1393 u123 123),(R (R (R Z5820 u48 48) u56 56) u112 112),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z2241 u99 99) u123 123),(R Z6724 u99 99),(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨Z3534,(R Z7263 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z843 65),(R Z5290 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),Z6028,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),(R Z6816 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3741,Z7441,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4711 u56 56),(R Z7641 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1073 u69 69) u87 87),(R (R Z5508 u60 60) u63 63),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z1885,Z6352,Z1885,Z1885⟩,⟨(R (R Z2925 u116 116) u128 128),Z6941,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z459,(R Z5035 u63 63),Z459,Z459⟩,⟨(R u121 Z1279 121),(R (R Z5718 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2100 57),(R Z6564 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3359,Z7097,Z3359,Z3359⟩⟩,⟨⟨Z653,(R (R Z5163 u60 60) u84 84),Z653,Z653⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z5846 u48 48) u63 63) u112 112),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2310,(R Z6746 u116 116),Z2310,Z2310⟩,⟨Z3595,Z7298,Z3595,Z3595⟩⟩,⟨⟨Z895,Z5355,Z895,Z895⟩,⟨Z1743,Z6084,Z1743,Z1743⟩,⟨Z2613,Z6844,Z2613,Z2613⟩,⟨Z3799,Z7467,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z247,Z4931,(R Z7713 u99 99),Z247⟩,⟨Z1107,(R Z5564 u60 60),Z1107,Z1107⟩,⟨Z1937,Z6400,Z1937,Z1937⟩,⟨(R u121 Z2961 121),Z6986,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z503 12),(R Z5059 u84 84),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1328,(R Z5759 u60 60),Z1328,Z1328⟩,⟨(R (R Z2162 u46 46) u58 58),Z6610,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3428,(R Z7168 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z692,(R (R Z5184 u56 56) u84 84),Z692,Z692⟩,⟨(R u126 Z1533 126),(R (R Z5866 u56 56) u60 60),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2345,Z6773,Z2345,Z2345⟩,⟨Z3649,(R Z7351 u116 116),Z3649,Z3649⟩⟩,⟨⟨Z940,(R Z5381 u63 63),Z940,Z940⟩,⟨Z1762,Z6176,Z1762,Z1762⟩,⟨Z2676,(R Z6868 u99 99),Z2676,Z2676⟩,⟨Z3839,Z7501,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4227 u48 48) u112 112),(R Z7547 u99 99),(R u65 Z21 65)⟩,⟨Z981,(R Z5429 u60 60),Z981,Z981⟩,⟨Z1828,Z6256,Z1828,Z1828⟩,⟨Z2770,Z6898,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z336 7),Z4967,(R Z7768 u116 116),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),(R Z5661 u60 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1975,Z6472,Z1975,Z1975⟩,⟨(R u126 Z3199 126),Z7048,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u12 Z561 12),(R (R (R Z5108 u48 48) u84 84) u112 112),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1370,(R (R Z5798 u48 48) u112 112),Z1370,Z1370⟩,⟨Z2207,Z6688,Z2207,Z2207⟩,⟨Z3508,Z7223,Z3508,Z3508⟩⟩,⟨⟨(R u79 Z754 79),Z5258,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u64 (R u32 Z1616 32) 64),Z5998,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2507,(R Z6799 u99 99),Z2507,Z2507⟩,⟨Z3710,(R Z7421 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4579 u56 56),Z7593,(R u65 Z63 65)⟩,⟨Z1038,(R (R Z5488 u48 48) u112 112),Z1038,Z1038⟩,⟨Z1857,Z6310,Z1857,Z1857⟩,⟨(R (R Z2850 u56 56) u63 63),Z6923,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u65 Z422 65),Z5015,(R (R Z7828 u99 99) u116 116),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R Z5696 u60 60),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z6528 u116 116),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z3321,Z7073,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z626 79),(R Z5140 u84 84),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u12 Z1397 12),Z5828,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u12 Z2251 12),Z6732,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3563,(R Z7273 u99 99),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5296 u48 48) u60 60) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1706 u99 99),Z6040,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6823,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3775,(R Z7446 u99 99),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4909 u84 84),(R Z7676 u116 116),(R u12 Z159 12)⟩,⟨Z1077,Z5534,Z1077,Z1077⟩,⟨Z1902,Z6362,Z1902,Z1902⟩,⟨(R u57 Z2941 57),Z6949,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z483,(R (R (R Z5039 u48 48) u56 56) u112 112),Z483,Z483⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5732 u48 48) u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2117 121),(R Z6574 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3376,Z7114,Z3376,Z3376⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5168 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R (R Z5850 u48 48) u56 56) u60 60) u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6751,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3610,Z7302,Z3610,Z3610⟩⟩,⟨⟨Z908,(R Z5361 u60 60),Z908,Z908⟩,⟨Z1750,Z6108,Z1750,Z1750⟩,⟨Z2632,Z6851,Z2632,Z2632⟩,⟨Z3805,(R Z7473 u99 99),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z268,(R Z4936 u63 63),(R Z7728 u116 116),Z268⟩,⟨Z1113,(R (R Z5568 u48 48) u112 112),Z1113,Z1113⟩,⟨Z1951,Z6410,Z1951,Z1951⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6995,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u79 Z538 79),(R Z5068 u84 84),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1338,(R (R Z5769 u48 48) u112 112),Z1338,Z1338⟩,⟨Z2169,Z6628,Z2169,Z2169⟩,⟨Z3439,Z7190,Z3439,Z3439⟩⟩,⟨⟨Z699,(R (R Z5188 u60 60) u84 84),Z699,Z699⟩,⟨(R u126 Z1545 126),Z5956,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2382 126),Z6780,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3658,(R Z7386 u116 116),Z3658,Z3658⟩⟩,⟨⟨Z958,Z5392,Z958,Z958⟩,⟨Z1773,Z6192,Z1773,Z1773⟩,⟨(R Z2690 u60 60),(R Z6876 u116 116),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3861,Z7506,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4287 u48 48) u112 112),(R Z7562 u116 116),(R u65 Z32 65)⟩,⟨Z985,Z5454,Z985,Z985⟩,⟨Z1832,Z6272,Z1832,Z1832⟩,⟨(R u126 Z2806 126),Z6902,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4975,(R Z7777 u99 99),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R (R Z5673 u48 48) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),(R Z6488 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3207 126),Z7058,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z565 12),(R (R Z5114 u63 63) u84 84),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1378,(R Z5805 u60 60),Z1378,Z1378⟩,⟨Z2213,(R Z6712 u116 116),Z2213,Z2213⟩,⟨Z3519,Z7232,Z3519,Z3519⟩⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),Z5273,(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112)⟩,⟨Z1659,Z6008,Z1659,Z1659⟩,⟨(R u121 Z2535 121),Z6807,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3716,Z7429,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4651 u48 48) u112 112),(R Z7603 u116 116),(R u65 Z67 65)⟩,⟨Z1047,(R (R (R Z5492 u48 48) u60 60) u112 112),Z1047,Z1047⟩,⟨(R Z1866 u99 99),(R Z6322 u99 99),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2862,Z6927,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z430 65),(R Z5019 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),(R Z5703 u60 60),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z6538,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z3328,Z7077,Z3328,Z3328⟩⟩,⟨⟨Z632,(R Z5148 u84 84),Z632,Z632⟩,⟨(R u32 (R u12 Z1406 12) 32),(R (R Z5838 u48 48) u112 112),(R u32 (R u12 Z1406 12) 32),(R u32 (R u12 Z1406 12) 32)⟩,⟨Z2276,Z6736,Z2276,Z2276⟩,⟨Z3569,Z7278,Z3569,Z3569⟩⟩,⟨⟨Z859,(R Z5306 u63 63),Z859,Z859⟩,⟨Z1724,Z6052,Z1724,Z1724⟩,⟨(R (R Z2586 u54 54) u58 58),Z6831,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3782,(R Z7454 u99 99),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z4916 u84 84),Z7691,(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R Z1097 u30 30),(R (R Z5544 u48 48) u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z1920 u69 69) u103 103),Z6372,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6961,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z487 u76 76),Z5043,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R (R Z5736 u48 48) u60 60) u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z6590,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3384,Z7128,Z3384,Z3384⟩⟩,⟨⟨Z682,(R (R (R Z5174 u48 48) u84 84) u112 112),Z682,Z682⟩,⟨Z1484,(R Z5854 u56 56),Z1484,Z1484⟩,⟨Z2326,Z6755,Z2326,Z2326⟩,⟨Z3620,Z7314,Z3620,Z3620⟩⟩,⟨⟨(R Z912 u84 84),(R Z5371 u60 60),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1754,Z6120,Z1754,Z1754⟩,⟨Z2652,Z6857,Z2652,Z2652⟩,⟨Z3821,(R Z7484 u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z290,Z4946,Z7742,Z290⟩,⟨Z1118,Z5572,Z1118,Z1118⟩,⟨Z1957,Z6420,Z1957,Z1957⟩,⟨(R u57 Z3032 57),Z7003,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z549 12),(R Z5080 u84 84),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1349,(R (R (R Z5773 u48 48) u63 63) u112 112),Z1349,Z1349⟩,⟨Z2177,(R Z6638 u99 99),Z2177,Z2177⟩,⟨Z3447,(R Z7195 u99 99),Z3447,Z3447⟩⟩,⟨⟨Z703,(R (R Z5201 u48 48) u112 112),Z703,Z703⟩,⟨(R u32 Z1554 32),Z5970,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u126 Z2394 126),Z6784,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3666,Z7402,Z3666,Z3666⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5399 u48 48) u112 112),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1790,Z6204,Z1790,Z1790⟩,⟨Z2735,Z6886,Z2735,Z2735⟩,⟨Z3881,Z7513,Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33226 ok33226)
