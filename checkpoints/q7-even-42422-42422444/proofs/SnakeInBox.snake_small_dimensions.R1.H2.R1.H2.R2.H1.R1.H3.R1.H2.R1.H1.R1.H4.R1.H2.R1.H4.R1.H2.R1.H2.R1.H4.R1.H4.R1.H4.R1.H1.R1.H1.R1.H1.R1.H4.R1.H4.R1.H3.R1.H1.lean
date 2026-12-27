import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s40880 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342667) (lf 90117) (lf 90117)) (node (lf 120409073868947) (lf 10200973336) (lf 120409073868947) (lf 120409073868947)) (node (lf 434221) (lf 119858981978166) (lf 434221) (lf 434221)) (node (lf 122610245066955) (lf 1044923084412551188) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 79791760605869320014209030) (lf 3473785) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 2886000675) (lf 7822239228152575868956) (lf 2886000675) (lf 2886000675)) (node (lf 47833655337027) (lf 125358016593996) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805726957799) (lf 972891878788300822) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 5435957261) (lf 94565516541963) (lf 5435957261) (lf 5435957261)) (node (lf 102816082665643) (lf 981896874993221672) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634004080183119200394) (lf 972859992011096072) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657386792661942320) (lf 1044928583044513828) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 47830836371475) (lf 13422878792) (lf 47830836371475) (lf 47830836371475)) (node (lf 97318457409680) (lf 126455380754476) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698586323) (lf 972858892767887372) (lf 14698586323) (lf 14698586323)) (node (lf 3227925) (lf 936849889374634032) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597573) (lf 3408215) (lf 1597573) (lf 1597573)) (node (lf 86322065875085) (lf 1026904285978066968) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819308721) (lf 918836586081779770) (lf 12819308721) (lf 12819308721)) (node (lf 1004422578034032798) (lf 891813891221798932) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1400971) (lf 963853892201398296) (lf 1400971) (lf 1400971)) (node (lf 29139809902597) (lf 918820093407363100) (lf 29139809902597) (lf 29139809902597)) (node (lf 127008023109831) (lf 128657088397396) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076843046387410583718) (lf 7305703371390492999706) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14027202705) (lf 128649974415371) (lf 14027202705) (lf 14027202705)) (node (lf 3288703019) (lf 15301640232) (lf 3288703019) (lf 3288703019)) (node (lf 1695823) (lf 972867688592605192) (lf 1695823) (lf 1695823)) (node (lf 135255098540210) (lf 1044949473765752868) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 7896026205551489900678) (lf 1035953267949748324) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 30239992635415) (lf 1035930175722176564) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564368533) (lf 7453205258689818394636) (lf 14564368533) (lf 14564368533)) (node (lf 3244321) (lf 1044957171152568368) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1409392645) (lf 3424613) (lf 1409392645) (lf 1409392645)) (node (lf 6375596055) (lf 1035913683047612444) (lf 6375596055) (lf 6375596055)) (node (lf 1630403) (lf 1053944575440011322) (lf 1630403) (lf 1630403)) (node (lf 7181459491) (lf 999917874464931860) (lf 7181459491) (lf 7181459491))) (node (node (lf 112711552835717) (lf 85769423388683) (lf 112711552835717) (lf 112711552835717)) (node (lf 30239724216359) (lf 10469900316) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455614601) (lf 128657491050586) (lf 114912455614601) (lf 114912455614601)) (node (lf 1630363545428901930) (lf 6494001599448057430048) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14161207443) (lf 1035927979182309430) (lf 14161207443) (lf 14161207443)) (node (lf 3288719399) (lf 1035922479140732972) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 855785093397463048) (lf 14966972619) (lf 14966972619)) (node (lf 3162371) (lf 936849888703545382) (lf 3162371) (lf 3162371))) (node (node (lf 101715094462601) (lf 1106032) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015642841239) (lf 13690830900) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804250415303) (lf 1044931879968833548) (lf 135804250415303) (lf 135804250415303)) (node (lf 3309867) (lf 127558248497246) (lf 3309867) (lf 3309867)))) (node (node (node (lf 319495) (lf 3342703) (lf 319495) (lf 319495)) (node (lf 2214830105) (lf 94568469331996) (lf 2214830105) (lf 2214830105)) (node (lf 15369609417) (lf 1053952272021405768) (lf 15369609417) (lf 15369609417)) (node (lf 23891583012) (lf 7674593214670058078230) (lf 23891583012) (lf 23891583012))) (node (node (lf 1433745) (lf 126453166161960) (lf 1433745) (lf 1433745)) (node (lf 1035927981531652230) (lf 126450682724392) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829174317131) (lf 828739306377019400) (lf 58829174317131) (lf 58829174317131)) (node (lf 61030076833839) (lf 1044939577892519968) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 117108525670547) (lf 1035930175722176519) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 7527172396562072010796) (lf 12819226791) (lf 12819226791)) (node (lf 101553901283135817486237712) (lf 127557845450760) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3293449) (lf 1044949473899970598) (lf 3293449) (lf 3293449))) (node (node (lf 7969822186296669536392) (lf 83566373699608) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4228341787) (lf 15435874356) (lf 4228341787) (lf 4228341787)) (node (lf 119311441764553) (lf 6493929535256949604372) (lf 119311441764553) (lf 119311441764553)) (node (lf 3350935) (lf 127557845958726) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3457357) (lf 155655) (lf 155655)) (node (lf 8043618171440365453450) (lf 102264782405656) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 34638576148527) (lf 128655075131446) (lf 34638576148527) (lf 34638576148527)) (node (lf 122060489244874) (lf 972867689397911572) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 684626317392527492) (lf 3219847) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12013838499) (lf 7822257242551085383708) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 13691125836) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805324288167) (lf 127557845565462) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3288604689) (lf 100064886702132) (lf 3288604689) (lf 3288604689)) (node (lf 129205167038635) (lf 116555749425192) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679437) (lf 7674539163777948139528) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 7674638258362913259556) (lf 974931) (lf 974931))) (node (node (lf 84023517546408279781031942) (lf 1053958868151468043) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959873587) (lf 837769590141796404) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 828744804203675660) (lf 14430134467) (lf 14430134467)) (node (lf 3227927) (lf 7305766433879904206896) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597575) (lf 3391835) (lf 1597575) (lf 1597575)) (node (lf 87971467575436) (lf 126454038577176) (lf 87971467575436) (lf 87971467575436)) (node (lf 1564849) (lf 8043735281518988918842) (lf 1564849) (lf 1564849)) (node (lf 1004422578034032798) (lf 127555698065428) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 80999653353768227677749252) (lf 774704900767711239) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 88255274378863047984037892) (lf 954848890426392604) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489772093574) (lf 981902374564741206) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108541542600) (lf 999900282681540634) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1812111379) (lf 9060679732) (lf 1812111379) (lf 1812111379)) (node (lf 3288702989) (lf 15704342568) (lf 3288702989) (lf 3288702989)) (node (lf 7449747535) (lf 7453232278088559411208) (lf 7449747535) (lf 7449747535)) (node (lf 8121147447) (lf 1044957170347261988) (lf 8121147447) (lf 8121147447))) (node (node (lf 13745439023113) (lf 1053968765970890854) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503578662) (lf 12482723892) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 47834326425623) (lf 972867688861040652) (lf 47834326425623) (lf 47834326425623)) (node (lf 3309861) (lf 127556101013566) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3408231) (lf 10000343173) (lf 10000343173)) (node (lf 12819112095) (lf 10469310492) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 7822338331533634011208) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 7305604289999667413014) (lf 15369789603) (lf 15369789603))) (node (node (lf 7527046280383705464964) (lf 10470121500) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 56628540203047) (lf 900814488306286632) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564335817) (lf 128658162139236) (lf 14564335817) (lf 14564335817)) (node (lf 131407411765419) (lf 1044926383752790048) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1220629) (lf 100064887177270) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 11543150636) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 999900281473581064) (lf 16040845519) (lf 16040845519)) (node (lf 3252619) (lf 1071957877524906022) (lf 3252619) (lf 3252619))) (node (node (lf 101715631349909) (lf 6346382606463792283672) (lf 101715631349909) (lf 101715631349909)) (node (lf 135802505322647) (lf 116556286296116) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976631447) (lf 127555697999884) (lf 122609976631447) (lf 122609976631447)) (node (lf 3309873) (lf 972886383914434622) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (node (lf 88521357631641) (lf 918820090991247388) (lf 88521357631641) (lf 88521357631641)) (node (lf 15369576581) (lf 13422755912) (lf 15369576581) (lf 15369576581)) (node (lf 15638241445) (lf 7674638250666331865110) (lf 15638241445) (lf 15638241445))) (node (node (lf 1695883) (lf 9329115176) (lf 1695883) (lf 1695883)) (node (lf 26940786663433) (lf 426024) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291179273090748661770) (lf 6051198663690790535176) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503516619794991923246) (lf 972891879459389472) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117108525670533) (lf 102262098051083) (lf 117108525670533) (lf 117108525670533)) (node (lf 1450033) (lf 112161729380396) (lf 1450033) (lf 1450033)) (node (lf 941365585509941392) (lf 5534689831825006821388) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3244301) (lf 1071984265803972646) (lf 3244301) (lf 3244301))) (node (node (lf 50031738740763) (lf 1053925882802274328) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911276715) (lf 917556) (lf 105015911276715) (lf 105015911276715)) (node (lf 119311374647496) (lf 972859992816402452) (lf 119311374647496) (lf 119311374647496)) (node (lf 3211591) (lf 1044949476315889738) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3293521) (lf 286739) (lf 286739)) (node (lf 18143888236557) (lf 918817894384107544) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325111) (lf 7822320309438543102010) (lf 12819325111) (lf 12819325111)) (node (lf 999919527894007962) (lf 7674593213570546450452) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 900803498022609030) (lf 9060024331) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 15235080355) (lf 8633913981795782049820) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821732469624815622) (lf 117661971955796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 127008828350631) (lf 7305631313796454940698) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10805715085) (lf 109960223064116) (lf 10805715085) (lf 10805715085)) (node (lf 129205167022243) (lf 117655261069352) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495239061920104460) (lf 828750301493461000) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 679987) (lf 118759605174308) (lf 679987) (lf 679987))) (node (node (lf 100615985504407) (lf 1053959969877868630) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550824099) (lf 1035927976698888244) (lf 12550824099) (lf 12550824099)) (node (lf 8043744303020015894674) (lf 828747003226963980) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3490073) (lf 972886382974910512) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 2214846491) (lf 774704900767809564) (lf 2214846491) (lf 2214846491)) (node (lf 1515681) (lf 117660227125306) (lf 1515681) (lf 1515681)) (node (lf 23622975520) (lf 8781505944386189901844) (lf 23622975520) (lf 23622975520))) (node (node (lf 81000834017453136196747268) (lf 85765396856843) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 125355869642914) (lf 963856089681149980) (lf 125355869642914) (lf 125355869642914)) (node (lf 180325276262470) (lf 126458199326806) (lf 180325276262470) (lf 180325276262470)) (node (lf 15638249672) (lf 1044943975536443418) (lf 15638249672) (lf 15638249672))) (node (node (lf 3422740499) (lf 425995) (lf 3422740499) (lf 3422740499)) (node (lf 97318390243469) (lf 819749693805723692) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 1044926382142177288) (lf 6375989319) (lf 6375989319)) (node (lf 16577781975) (lf 7305703377987562766374) (lf 16577781975) (lf 16577781975))) (node (node (lf 1261025489527668744) (lf 15436144742) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 101717107957927) (lf 109959216431156) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422856248672326) (lf 7674593209172499939340) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3260711) (lf 936859785516154954) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3441003) (lf 11074117765) (lf 11074117765)) (node (lf 14966579355) (lf 7527046286976412385308) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 954873079682203720) (lf 15235375299) (lf 15235375299)) (node (lf 15772442819) (lf 7674566193072293806102) (lf 15772442819) (lf 15772442819))) (node (node (lf 647185) (lf 9328558120) (lf 647185) (lf 647185)) (node (lf 88859811120685952419553286) (lf 94565516541992) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564270217) (lf 15436021862) (lf 14564270217) (lf 14564270217)) (node (lf 130857655943338) (lf 7674638256163890004000) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 29138736029701) (lf 12214255627) (lf 29138736029701) (lf 29138736029701)) (node (lf 7449600047) (lf 7822257251347178405932) (lf 7449600047) (lf 7449600047)) (node (lf 62127843434569) (lf 7674737322161552801800) (lf 62127843434569) (lf 62127843434569)) (node (lf 3350935) (lf 7453376409769309945894) (lf 3350935) (lf 3350935))) (node (node (lf 119309428007061) (lf 7822122132363240767512) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653869361651925142) (lf 14362001460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068439) (lf 972886380558991372) (lf 135804653068439) (lf 135804653068439)) (node (lf 3359031) (lf 127557845893182) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40133852209157) (lf 3424627) (lf 40133852209157) (lf 40133852209157)) (node (lf 10805813401) (lf 1026906483658752028) (lf 10805813401) (lf 10805813401)) (node (lf 15369674885) (lf 116561923440716) (lf 15369674885) (lf 15369674885)) (node (lf 56631493189671) (lf 118759605059606) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433759) (lf 94567060111404) (lf 1433759) (lf 1433759)) (node (lf 1333091880732508168) (lf 954865381221548072) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 129206509478091) (lf 7674512142180183867400) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407344877742) (lf 1044957170078826528) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 954846693886673028) (lf 12482723847) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 62125695639569) (lf 963864885774172204) (lf 62125695639569) (lf 62125695639569)) (node (lf 114912656949392) (lf 6124985642184786214924) (lf 114912656949392) (lf 114912656949392)) (node (lf 3162383) (lf 936849888971980842) (lf 3162383) (lf 3162383))) (node (node (lf 87421711769747) (lf 8412490000317058220056) (lf 87421711769747) (lf 87421711769747)) (node (lf 104466155454634) (lf 8486340043499488362550) (lf 104466155454634) (lf 104466155454634)) (node (lf 119311240331416) (lf 7453178241490100633620) (lf 119311240331416) (lf 119311240331416)) (node (lf 3342663) (lf 999917878491463760) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (node (lf 2214830101) (lf 954846691940007960) (lf 2214830101) (lf 2214830101)) (node (lf 12819292319) (lf 7896125300132025040954) (lf 12819292319) (lf 12819292319)) (node (lf 12913148743045081579550) (lf 828759098391920660) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 352267) (lf 83571943735320) (lf 352267) (lf 352267)) (node (lf 1351717) (lf 7527172387765978988572) (lf 1351717) (lf 1351717)) (node (lf 118211393167559) (lf 125358553464916) (lf 118211393167559) (lf 118211393167559)) (node (lf 135805189808295) (lf 828753601236353050) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879456905) (lf 119856096297012) (lf 11879456905) (lf 11879456905)) (node (lf 8633913990596238000266) (lf 119854284357672) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724082829) (lf 1044923083607244808) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023603) (lf 7674755351953225105444) (lf 2023603) (lf 2023603))) (node (node (lf 118209782210711) (lf 14630469639) (lf 118209782210711) (lf 118209782210711)) (node (lf 3557072917) (lf 918836583665713204) (lf 3557072917) (lf 3557072917)) (node (lf 186922681647124) (lf 972862191302819852) (lf 186922681647124) (lf 186922681647124)) (node (lf 3277083) (lf 972891880533131312) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3473761) (lf 1089541) (lf 1089541)) (node (lf 2080595991) (lf 900805692213231644) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 125356808634426) (lf 5033746499) (lf 5033746499)) (node (lf 6778806339) (lf 7674755343157132083220) (lf 6778806339) (lf 6778806339))) (node (node (lf 112710479126669) (lf 954848891969896476) (lf 112710479126669) (lf 112710479126669)) (node (lf 125355869642884) (lf 1035913683719208988) (lf 125355869642884) (lf 125355869642884)) (node (lf 15638012103) (lf 14362214486) (lf 15638012103) (lf 15638012103)) (node (lf 61030076604459) (lf 6493992592248802672672) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013707411) (lf 837769595577647158) (lf 12013707411) (lf 12013707411)) (node (lf 95119165653132) (lf 954857684640104492) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027448519) (lf 7453277314084833198088) (lf 14027448519) (lf 14027448519)) (node (lf 25233924214) (lf 1044931881713664038) (lf 25233924214) (lf 25233924214))) (node (node (lf 119307280507029) (lf 128652189499498) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107859607) (lf 981896874993221684) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 1044928581433901068) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162411) (lf 127557308973136) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1351813) (lf 3244399) (lf 1351813) (lf 1351813)) (node (lf 8191210140627843104918) (lf 8486276978811053899804) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14295867587) (lf 981894677446475848) (lf 14295867587) (lf 14295867587)) (node (lf 23891583074) (lf 1044925283570057238) (lf 23891583074) (lf 23891583074))) (node (node (lf 81605370723245044590002182) (lf 102263641554984) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 127005875364007) (lf 102258474123304) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035209) (lf 983152) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129856929895) (lf 118759605141536) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 83417800140907063963435012) (lf 954865384912748602) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040468655) (lf 8633913990591875072044) (lf 16040468655) (lf 16040468655)) (node (lf 7583965261) (lf 972891877848776712) (lf 7583965261) (lf 7583965261)) (node (lf 3178761) (lf 7674755353052736733222) (lf 3178761) (lf 3178761))) (node (node (lf 119309428007049) (lf 702645112269930520) (lf 119309428007049) (lf 119309428007049)) (node (lf 12416639129) (lf 14630469684) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571222) (lf 1044949472155140108) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211583) (lf 8781560015069509140550) (lf 3211583) (lf 3211583)))) (node (node (node (lf 40134926082057) (lf 3375481) (lf 40134926082057) (lf 40134926082057)) (node (lf 1335331) (lf 85769960456220) (lf 1335331) (lf 1335331)) (node (lf 1026937276696379524) (lf 8634058123372137234508) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 13208400242012121219110) (lf 7674737329858134196246) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1187857) (lf 837764098019508268) (lf 1187857) (lf 1187857)) (node (lf 90067113590792198824411146) (lf 102262634922024) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416439491) (lf 6493929528659879837704) (lf 120410416439491) (lf 120410416439491)) (node (lf 1076488969238724782) (lf 7674593222366639472676) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 30238247673875) (lf 954873081225707592) (lf 30238247673875) (lf 30238247673875)) (node (lf 11216124826914795094032) (lf 981879284820557868) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107619411) (lf 7010429357724455305228) (lf 6107619411) (lf 6107619411)) (node (lf 3293455) (lf 7674737340853250474026) (lf 3293455) (lf 3293455))) (node (node (lf 120407060603027) (lf 1035911484024455192) (lf 120407060603027) (lf 120407060603027)) (node (lf 855786745484361882) (lf 109963377180726) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1558297154224275530) (lf 7305631310497920057364) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162443) (lf 127558248759390) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3375437) (lf 155653) (lf 155653)) (node (lf 6862900449933387776138) (lf 8043618169236979400728) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 434205) (lf 125356540198966) (lf 434205) (lf 434205)) (node (lf 122610245066907) (lf 6125057704176870785044) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 84122371432581) (lf 3506553) (lf 84122371432581) (lf 84122371432581)) (node (lf 6644097059) (lf 819740901605031964) (lf 6644097059) (lf 6644097059)) (node (lf 56629748359235) (lf 126457528238156) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407277777095) (lf 8191291199919214952470) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2214731785) (lf 94567060668460) (lf 2214731785) (lf 2214731785)) (node (lf 129204361732267) (lf 112157702848552) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058124478226456714) (lf 1044917586049024008) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1657386792661942320) (lf 828759099465662500) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 84022336846697872777953286) (lf 13422911560) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466419) (lf 128654404042796) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 8191020978444014092300) (lf 14295916739) (lf 14295916739)) (node (lf 3293461) (lf 118759605272624) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1138823) (lf 3424599) (lf 1138823) (lf 1138823)) (node (lf 88521223348365) (lf 125354526933016) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819308705) (lf 918836586618650682) (lf 12819308705) (lf 12819308705)) (node (lf 122610177982622) (lf 936849887495585812) (lf 122610177982622) (lf 122610177982622))) (node (node (lf 1663115) (lf 83571944390680) (lf 1663115) (lf 1663115)) (node (lf 55528894308389) (lf 112160655638556) (lf 55528894308389) (lf 55528894308389)) (node (lf 7896134315035445444742) (lf 116556286525524) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266164902) (lf 891813891624452122) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7674638256168252833928) (lf 128652189450292) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26941055131661) (lf 126451891093544) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 1044925282630533128) (lf 5436465227) (lf 5436465227)) (node (lf 2023543) (lf 999917875538673700) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551422750854) (lf 125351842578443) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307581975) (lf 1053944574500094004) (lf 34638307581975) (lf 34638307581975)) (node (lf 118761551708308) (lf 7674566187574735667212) (lf 118761551708308) (lf 118761551708308)) (node (lf 3277089) (lf 1071984266475061296) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483134469) (lf 3457381) (lf 2483134469) (lf 2483134469)) (node (lf 6375858207) (lf 1053928081825529884) (lf 6375858207) (lf 6375858207)) (node (lf 1663171) (lf 128655343566906) (lf 1663171) (lf 1663171)) (node (lf 15504023779) (lf 127557845549076) (lf 15504023779) (lf 15504023779))) (node (node (lf 112711552966797) (lf 85770967646236) (lf 112711552966797) (lf 112711552966797)) (node (lf 56628540153895) (lf 10469965852) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107668906183) (lf 14630649946) (lf 128107668906183) (lf 128107668906183)) (node (lf 1630361895557480490) (lf 828753601639006240) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12013756563) (lf 1053942375476805639) (lf 12013756563) (lf 12013756563)) (node (lf 4228259887) (lf 1053936877918650412) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 891813890416492552) (lf 16040714443) (lf 16040714443)) (node (lf 3187075) (lf 118759605190694) (lf 3187075) (lf 3187075))) (node (node (lf 119307280507017) (lf 1106040) (lf 119307280507017) (lf 119307280507017)) (node (lf 100617327796375) (lf 1035944469373550644) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 891813890684928012) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178801) (lf 130857454469230) (lf 3178801) (lf 3178801)))) (node (node (node (lf 581639) (lf 3408241) (lf 581639) (lf 581639)) (node (lf 2214830097) (lf 819740897712701468) (lf 2214830097) (lf 2214830097)) (node (lf 13758963845) (lf 128656283091016) (lf 13758963845) (lf 13758963845)) (node (lf 15638241507) (lf 1044926383081701398) (lf 15638241507) (lf 15638241507))) (node (node (lf 1695889) (lf 128652189450280) (lf 1695889) (lf 1695889)) (node (lf 8486322024707295297670) (lf 128649974415400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979623499) (lf 7674476113383164837896) (lf 58829979623499) (lf 58829979623499)) (node (lf 110620845065368920025317422) (lf 972886381901168672) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 86321931657349) (lf 1035930177937129530) (lf 86321931657349) (lf 86321931657349)) (node (lf 16040452263) (lf 109962706092076) (lf 16040452263) (lf 16040452263)) (node (lf 114912858317001) (lf 1071975467697684488) (lf 114912858317001) (lf 114912858317001)) (node (lf 3326217) (lf 999917875672891430) (lf 3326217) (lf 3326217))) (node (node (lf 7969822190145161576584) (lf 837753097467265048) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959775259) (lf 128650377510964) (lf 3959775259) (lf 3959775259)) (node (lf 119311441764505) (lf 828744804740546580) (lf 119311441764505) (lf 119311441764505)) (node (lf 3547567) (lf 1044957172628963398) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3490125) (lf 155659) (lf 155659)) (node (lf 8043618172539877081226) (lf 7527172385566955733016) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11732412989545260630046) (lf 12214730806) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122060489244826) (lf 1044925283435839508) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 7379382255801213173892) (lf 3416479) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15235063971) (lf 7896044218846057807900) (lf 15235063971) (lf 15235063971)) (node (lf 56630687883331) (lf 13691191372) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108608413863) (lf 1044957169407737878) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436088337) (lf 102263641554996) (lf 5436088337) (lf 5436088337)) (node (lf 102816082649251) (lf 14227767336) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388921869) (lf 6051252706886319079432) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 972874287541518372) (lf 974899) (lf 974899))) (node (node (lf 87421443301523) (lf 14228185172) (lf 87421443301523) (lf 87421443301523)) (node (lf 12550856883) (lf 900819985864507444) (lf 12550856883) (lf 12550856883)) (node (lf 14430134419) (lf 7305586270103599759372) (lf 14430134419) (lf 14430134419)) (node (lf 3277079) (lf 1044939578966261808) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204363) (lf 3440987) (lf 1204363) (lf 1204363)) (node (lf 86321998758028) (lf 128653061865496) (lf 86321998758028) (lf 86321998758028)) (node (lf 1564833) (lf 954865383100809274) (lf 1564833) (lf 1564833)) (node (lf 6376005665) (lf 1071957876316946452) (lf 6376005665) (lf 6376005665))) (node (node (lf 81000833945388945089052676) (lf 774704900767711243) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125905692565667) (lf 954848890963263516) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489704943750) (lf 119861129461846) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638249700) (lf 127555698114586) (lf 15638249700) (lf 15638249700))) (node (node (lf 3422724115) (lf 9329115188) (lf 3422724115) (lf 3422724115)) (node (lf 97318390292645) (lf 8053981224) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 7674593206973476683784) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 1071984265669754916) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143619768329) (lf 126453166243942) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512784544503578646) (lf 918844280247222324) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 65427317907527) (lf 1044925282898968588) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162407) (lf 936857586492899398) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3457383) (lf 11074084997) (lf 11074084997)) (node (lf 14966595743) (lf 774704901304713244) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 8412634141893413404744) (lf 14161600707) (lf 14161600707)) (node (lf 15772475619) (lf 1044919786011836438) (lf 15772475619) (lf 15772475619))) (node (node (lf 7527046286980775231620) (lf 3489988615) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 88858040197222780681601030) (lf 963864884028997672) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638077641) (lf 15301738596) (lf 15638077641) (lf 15638077641)) (node (lf 129207851638955) (lf 7305676353091263610912) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 29138736029715) (lf 100064887242806) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468971) (lf 100067101294636) (lf 7449468971) (lf 7449468971)) (node (lf 8781650092566125297862) (lf 127555697967112) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3260675) (lf 7305766428382346068006) (lf 3260675) (lf 3260675))) (node (node (lf 119307817394325) (lf 702645108243398680) (lf 119307817394325) (lf 119307817394325)) (node (lf 135801968320663) (lf 14227767348) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 7305766414088694906892) (lf 118211661586583) (lf 118211661586583)) (node (lf 3391797) (lf 1044943977952362558) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1630343) (lf 3506545) (lf 1630343) (lf 1630343)) (node (lf 10805829789) (lf 954848888547082268) (lf 10805829789) (lf 10805829789)) (node (lf 15369674957) (lf 8486457149184428113996) (lf 15369674957) (lf 15369674957)) (node (lf 127558718603428) (lf 1044931880639922198) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 1302663) (lf 327687) (lf 1302663) (lf 1302663)) (node (lf 26940786647049) (lf 918834384642424872) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291233317385855918090) (lf 6124985639985762959368) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411994831) (lf 1044949473497317408) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 702645114753925252) (lf 102263910432826) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 26941189365801) (lf 954857686519414828) (lf 26941189365801) (lf 26941189365801)) (node (lf 941365585509941392) (lf 5682263784414951669772) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3260685) (lf 7305703380186586021930) (lf 3260685) (lf 3260685))) (node (node (lf 85231410240267290920763402) (lf 10200875032) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276699) (lf 983092) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311374647448) (lf 1044917586854330388) (lf 119311374647448) (lf 119311374647448)) (node (lf 3227975) (lf 999917878088810570) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548883) (lf 3342673) (lf 548883) (lf 548883)) (node (lf 2214830107) (lf 8486457120597125791768) (lf 2214830107) (lf 2214830107)) (node (lf 12819325103) (lf 900822187572265018) (lf 12819325103) (lf 12819325103)) (node (lf 1826911) (lf 1044926382947483668) (lf 1826911) (lf 1826911))) (node (node (lf 1138699) (lf 117656804573195) (lf 1138699) (lf 1138699)) (node (lf 12013887651) (lf 837755300114546716) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 981901274516242516) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941383) (lf 7453205266386399789082) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11879456909) (lf 112155286732811) (lf 11879456909) (lf 11879456909)) (node (lf 6862972516324592599178) (lf 117655797940264) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 182524098199564) (lf 7674566185375712411656) (lf 182524098199564) (lf 182524098199564)) (node (lf 1666396739890462770) (lf 127555698196516) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 118209782161559) (lf 14362402902) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550824083) (lf 100063074762804) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 7305604284502109274124) (lf 1744981) (lf 1744981)) (node (lf 3162395) (lf 1044943977012838448) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597587) (lf 3342687) (lf 1597587) (lf 1597587)) (node (lf 2214846487) (lf 85765396955164) (lf 2214846487) (lf 2214846487)) (node (lf 1450145) (lf 981886980865081402) (lf 1450145) (lf 1450145)) (node (lf 1859683) (lf 7674737328758622568468) (lf 1859683) (lf 1859683))) (node (node (lf 86321394720901) (lf 85771235524636) (lf 86321394720901) (lf 86321394720901)) (node (lf 1026915284114751620) (lf 117658213859356) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 180325276262408) (lf 1053959968602800214) (lf 180325276262408) (lf 180325276262408)) (node (lf 15638233288) (lf 999917874867585050) (lf 15638233288) (lf 15638233288))) (node (node (lf 5570224147) (lf 1138740) (lf 5570224147) (lf 5570224147)) (node (lf 792728653582860428) (lf 837764092583641132) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731143) (lf 828755799051681800) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 7453277330577507614758) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520954929301) (lf 15435874315) (lf 88520954929301) (lf 88520954929301)) (node (lf 101717107957911) (lf 13422362676) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104422856248672278) (lf 1044926382410612748) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3309863) (lf 127556906319946) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1155205) (lf 3457387) (lf 1155205) (lf 1155205)) (node (lf 12819095703) (lf 7822194192156302082076) (lf 12819095703) (lf 12819095703)) (node (lf 13758963907) (lf 954873080219074632) (lf 13758963907) (lf 13758963907)) (node (lf 15772442787) (lf 972865490508840982) (lf 15772442787) (lf 15772442787))) (node (node (lf 385055) (lf 100059182333959) (lf 385055) (lf 385055)) (node (lf 88859811120685952352403462) (lf 94566053412904) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638012041) (lf 128650914431082) (lf 15638012041) (lf 15638012041)) (node (lf 129207784521898) (lf 1044931881311010848) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 46732801155093) (lf 900822189384204346) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702699) (lf 7896044227642150830124) (lf 11879702699) (lf 11879702699)) (node (lf 7583965263) (lf 972886380290555912) (lf 7583965263) (lf 7583965263)) (node (lf 3482023) (lf 7674737338654227218470) (lf 3482023) (lf 3482023))) (node (node (lf 101715631349897) (lf 8412417942723020161048) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076626847213796245654) (lf 1035947767908483124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 1044943974596919308) (lf 135804116066455) (lf 135804116066455)) (node (lf 3408183) (lf 7674755370644922777670) (lf 3408183) (lf 3408183)))) (node (node (node (lf 40134925950981) (lf 3473779) (lf 40134925950981) (lf 40134925950981)) (node (lf 10805813393) (lf 1035913683047710748) (lf 10805813393) (lf 10805813393)) (node (lf 1026937276964864194) (lf 963882478497087564) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 65428391780423) (lf 999900282413105174) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1695903) (lf 94561490010123) (lf 1695903) (lf 1695903)) (node (lf 1333091880732491784) (lf 1035930175722176552) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 120410282221763) (lf 972858892499451912) (lf 120410282221763) (lf 120410282221763)) (node (lf 1076488969238724782) (lf 1071984265401319456) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 954848892909928580) (lf 12483354682) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11215841098488869093392) (lf 963864886311043116) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728595) (lf 6272559594774731063308) (lf 1728595) (lf 1728595)) (node (lf 3211535) (lf 118759605223466) (lf 3211535) (lf 3211535))) (node (node (lf 102815008792731) (lf 774702706844860440) (lf 102815008792731) (lf 102815008792731)) (node (lf 104466155454618) (lf 837769593765707830) (lf 104466155454618) (lf 104466155454618)) (node (lf 1794139) (lf 7674539170375017906196) (lf 1794139) (lf 1794139)) (node (lf 3408201) (lf 127557846040656) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 1138821) (lf 1138821)) (node (lf 2214830093) (lf 116558433779736) (lf 2214830093) (lf 2214830093)) (node (lf 105015911309487) (lf 8043699252721969889338) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245099727) (lf 7674638249566820237332) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 614411) (lf 83571943833624) (lf 614411) (lf 614411)) (node (lf 29140078370853) (lf 900805694897848348) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007486189767) (lf 1035944470044786772) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266394310) (lf 7305658335394219212826) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14026940553) (lf 125353386082356) (lf 14026940553) (lf 14026940553)) (node (lf 8633913991695749628042) (lf 119854821228584) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13758980237) (lf 828752500516749320) (lf 13758980237) (lf 13758980237)) (node (lf 1859795) (lf 1044946175230820388) (lf 1859795) (lf 1859795))) (node (node (lf 6715326495144419672198) (lf 14630838362) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1387137825643986964) (lf 954865381221548084) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 22817710100) (lf 1044919785340747788) (lf 22817710100) (lf 22817710100)) (node (lf 3293467) (lf 1044949474571059248) (lf 3293467) (lf 3293467)))) (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 4228112411) (lf 918820090991149084) (lf 4228112411) (lf 4228112411)) (node (lf 5570617411) (lf 1035930176393625658) (lf 5570617411) (lf 5570617411)) (node (lf 6778806307) (lf 972888580119150612) (lf 6778806307) (lf 6778806307))) (node (node (lf 112711552868493) (lf 1026906486007955484) (lf 112711552868493) (lf 112711552868493)) (node (lf 1368103) (lf 126454307012636) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 14362280022) (lf 13490512009) (lf 13490512009)) (node (lf 58830516477995) (lf 7305649331493499338784) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14161191059) (lf 954863185621057590) (lf 14161191059) (lf 14161191059)) (node (lf 96768634421388) (lf 963864884029063212) (lf 96768634421388) (lf 96768634421388)) (node (lf 14966989007) (lf 7674638242969750470664) (lf 14966989007) (lf 14966989007)) (node (lf 25233924214) (lf 855785095410728998) (lf 25233924214) (lf 25233924214))) (node (node (lf 88520954929289) (lf 128652189565034) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802102669479) (lf 1035940071326974004) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881991) (lf 828759097855049740) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195179) (lf 1071971072872398928) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1105927) (lf 3260783) (lf 1105927) (lf 1105927)) (node (lf 1318945) (lf 8633850931400998748188) (lf 1318945) (lf 1318945)) (node (lf 15369609411) (lf 119860189937736) (lf 15369609411) (lf 15369609411)) (node (lf 195719848542244) (lf 828753600967917590) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1187979) (lf 116557292929064) (lf 1187979) (lf 1187979)) (node (lf 819750800901554310) (lf 109955995041832) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107668906121) (lf 5460866824533992112136) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129856929871) (lf 999900283084193824) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 83418980732527781374738436) (lf 963872580610506759) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11745452199) (lf 837764096207568940) (lf 11745452199) (lf 11745452199)) (node (lf 5436448785) (lf 8191291192222633558024) (lf 5436448785) (lf 5436448785)) (node (lf 3211529) (lf 1044946175365038118) (lf 3211529) (lf 3211529))) (node (node (lf 6789122479188201341064) (lf 702645112806801432) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416630936) (lf 125352379449396) (lf 12416630936) (lf 12416630936)) (node (lf 9076770979996205891734) (lf 999917873928060940) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244351) (lf 972891882009526342) (lf 3244351) (lf 3244351)))) (node (node (node (lf 79790579942186610048679940) (lf 3408249) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2617548835) (lf 10469408796) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276964814980) (lf 119860458373196) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 131407277777123) (lf 1044943975268007958) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1140957193) (lf 1026915282100977708) (lf 1140957193) (lf 1140957193)) (node (lf 90068884478223274941366282) (lf 12482723880) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314800843) (lf 828744803935240200) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856716849) (lf 972868789983297572) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 30238650343447) (lf 1035937874518523976) (lf 30238650343447) (lf 30238650343447)) (node (lf 11216124826914660876304) (lf 119858310889516) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5839151171) (lf 7305577262904345001996) (lf 5839151171) (lf 5839151171)) (node (lf 3326223) (lf 1044943976610185258) (lf 3326223) (lf 3326223))) (node (node (lf 120409073885339) (lf 1053925882802372632) (lf 120409073885339) (lf 120409073885339)) (node (lf 483381) (lf 112162400469046) (lf 483381) (lf 483381)) (node (lf 1558297154224275482) (lf 7453205263087864905748) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195211) (lf 130857454731374) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286725) (lf 3391821) (lf 286725) (lf 286725)) (node (lf 8043492070650799079562) (lf 8486340027006813945880) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 368669) (lf 126456051843126) (lf 368669) (lf 368669)) (node (lf 122610245001371) (lf 6493992585651732906004) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 110511187370117) (lf 3539321) (lf 110511187370117) (lf 110511187370117)) (node (lf 11208532131) (lf 100066027552796) (lf 11208532131) (lf 11208532131)) (node (lf 47834058006599) (lf 128656551526476) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407277777063) (lf 1044949472826228758) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288473609) (lf 94567329103916) (lf 3288473609) (lf 3288473609)) (node (lf 102815948431523) (lf 112158239719464) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634058123378647646346) (lf 5903651732698609958920) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 202317723467824) (lf 7305703376888051138596) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 84023517438318590189256710) (lf 112157702848523) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691421747) (lf 11543642156) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 1044916486805815308) (lf 14295916691) (lf 14295916691)) (node (lf 3162391) (lf 999900284157935664) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 720662262378037388) (lf 1035911484695953432) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564857) (lf 112162668904506) (lf 1564857) (lf 1564857)) (node (lf 122610177917086) (lf 118759605043220) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 1155085) (lf 10201653272) (lf 1155085) (lf 1155085)) (node (lf 55528088969221) (lf 8486457122796149047324) (lf 55528088969221) (lf 55528088969221)) (node (lf 8486430125394151096454) (lf 14227996756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870067985174806694) (lf 936849887898239002) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1204243) (lf 9060614196) (lf 1204243) (lf 1204243)) (node (lf 24741897609229) (lf 15435874344) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 828753600028393480) (lf 5436465223) (lf 5436465223)) (node (lf 8121147495) (lf 127557845680164) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253401) (lf 15301640199) (lf 1253401) (lf 1253401)) (node (lf 65425170161703) (lf 102262098051124) (lf 65425170161703) (lf 65425170161703)) (node (lf 1761367) (lf 972865489837752332) (lf 1761367) (lf 1761367)) (node (lf 3293473) (lf 936853188446388286) (lf 3293473) (lf 3293473)))) (node (node (node (lf 2483200005) (lf 3506533) (lf 2483200005) (lf 2483200005)) (node (lf 10805829787) (lf 85769423487004) (lf 10805829787) (lf 10805829787)) (node (lf 1728707) (lf 12483166266) (lf 1728707) (lf 1728707)) (node (lf 15772459235) (lf 1071984264596013076) (lf 15772459235) (lf 15772459235))) (node (node (lf 6346382602072256233604) (lf 10470088732) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 30239724199971) (lf 94561490010152) (lf 30239724199971) (lf 30239724199971)) (node (lf 119310502125705) (lf 14630715482) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407411962059) (lf 7305658338692754096160) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14161240211) (lf 1053942377691824182) (lf 14161240211) (lf 14161240211)) (node (lf 7449485359) (lf 94565516607532) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 936849886690279432) (lf 14966972615) (lf 14966972615)) (node (lf 3195139) (lf 999900283486847014) (lf 3195139) (lf 3195139))) (node (node (lf 119309428007063) (lf 983051) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015642742935) (lf 1053958868151468084) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415255) (lf 936849886958714892) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211569) (lf 7453376422963449479230) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122439) (lf 3441009) (lf 1122439) (lf 1122439)) (node (lf 2214797329) (lf 837755296490618908) (lf 2214797329) (lf 2214797329)) (node (lf 15369674953) (lf 109959216758856) (lf 15369674953) (lf 15369674953)) (node (lf 128108474425509) (lf 1044928582104989718) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1302667) (lf 9329049640) (lf 1302667) (lf 1302667)) (node (lf 26940786663461) (lf 7516618792) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829174300739) (lf 5682263782215928414216) (lf 58829174300739) (lf 58829174300739)) (node (lf 13503521126143666798638) (lf 1044943975939096608) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 117108525703317) (lf 1053944574500093959) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040583343) (lf 7822338316140471222316) (lf 16040583343) (lf 16040583343)) (node (lf 114912724066449) (lf 1044957168468213768) (lf 114912724066449) (lf 114912724066449)) (node (lf 3178765) (lf 127557845696550) (lf 3178765) (lf 3178765))) (node (node (lf 7969822190145161560200) (lf 954846689523728408) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 34638576115755) (lf 15704342580) (lf 34638576115755) (lf 34638576115755)) (node (lf 119311441666201) (lf 7305586274501646270484) (lf 119311441666201) (lf 119311441666201)) (node (lf 3457347) (lf 1071984267951456326) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 286731) (lf 3178833) (lf 286731) (lf 286731)) (node (lf 1286173) (lf 900803495874592792) (lf 1286173) (lf 1286173)) (node (lf 1432179320012783646) (lf 12214796342) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 122060489179290) (lf 6494001592850987663380) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 900799099506311300) (lf 3383707) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11476983971) (lf 8412553052910864777244) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 963886876006727764) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526599) (lf 1071984264730230806) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5436219409) (lf 102258474123275) (lf 5436219409) (lf 5436219409)) (node (lf 129204361715875) (lf 981902372551442472) (lf 129204361715875) (lf 129204361715875)) (node (lf 182524299550794) (lf 6125039683181291503624) (lf 182524299550794) (lf 182524299550794)) (node (lf 811091) (lf 1044931881579446308) (lf 811091) (lf 811091))) (node (node (lf 100615582834835) (lf 14227767307) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388643) (lf 918834384642424884) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 7674521151578461880332) (lf 14698569923) (lf 14698569923)) (node (lf 3293463) (lf 7453376415266868084784) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335435) (lf 3473755) (lf 1335435) (lf 1335435)) (node (lf 87971467526284) (lf 10201464856) (lf 87971467526284) (lf 87971467526284)) (node (lf 12416589985) (lf 116560715481146) (lf 12416589985) (lf 12416589985)) (node (lf 23623090256) (lf 972881983049285652) (lf 23623090256) (lf 23623090256))) (node (node (lf 81000834017446539126980612) (lf 85765396856839) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 125905692565637) (lf 116558702215196) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 1026938370838528086) (lf 1646665) (lf 1646665)) (node (lf 128108541542600) (lf 7453376403172240179226) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5570207763) (lf 425991) (lf 5570207763) (lf 5570207763)) (node (lf 97318390292621) (lf 917544) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 972868788104249352) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 828755801064947750) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143619751945) (lf 126453166309478) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437512780695877238806) (lf 954873077803057204) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641372183) (lf 828753600296828940) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211559) (lf 118760544862278) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122437) (lf 3359083) (lf 1122437) (lf 1122437)) (node (lf 10671579287) (lf 6715389547731715719196) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 918844283200045128) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 828750302432985110) (lf 15504007363) (lf 15504007363))) (node (node (lf 253969) (lf 9060122664) (lf 253969) (lf 253969)) (node (lf 88859811084653856798556166) (lf 981879282806915112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399305) (lf 15301804132) (lf 14027399305) (lf 14027399305)) (node (lf 130857656139978) (lf 828759099197227040) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 29139004497941) (lf 12214255623) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 7379535393577343860780) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 972881982243979272) (lf 1712209) (lf 1712209)) (node (lf 3318163) (lf 972881984257245222) (lf 3318163) (lf 3318163))) (node (node (lf 101715094446217) (lf 7379400274593406222360) (lf 101715094446217) (lf 101715094446217)) (node (lf 7010591510958326464662) (lf 1035945568885194804) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 1044939576550342668) (lf 135804653068487) (lf 135804653068487)) (node (lf 3473717) (lf 1044949475510583358) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1122313) (lf 3359091) (lf 1122313) (lf 1122313)) (node (lf 10805829785) (lf 963856087936040988) (lf 10805829785) (lf 10805829785)) (node (lf 14295867525) (lf 8634031101774372962380) (lf 14295867525) (lf 14295867525)) (node (lf 1892455) (lf 891813891356016662) (lf 1892455) (lf 1892455))) (node (node (lf 1433735) (lf 1105960) (lf 1433735) (lf 1433735)) (node (lf 1333091880732508196) (lf 100063074762792) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 99740291233317385788735498) (lf 6493920521460625080328) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411994799) (lf 999917875270238240) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7822122132367603810436) (lf 102263642062906) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62125695688745) (lf 954857687056285740) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912791199888) (lf 5903624713299868942348) (lf 114912791199888) (lf 114912791199888)) (node (lf 3293453) (lf 972874287944171562) (lf 3293453) (lf 3293453))) (node (node (lf 85232590831888008332066826) (lf 774702702281457688) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911211163) (lf 7527109351664846848054) (lf 105015911211163) (lf 105015911211163)) (node (lf 977398781112287384) (lf 828747003763834900) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3260743) (lf 127557845991498) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548899) (lf 3375445) (lf 548899) (lf 548899)) (node (lf 15944730714125) (lf 8634031073187070640152) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325087) (lf 109963645616186) (lf 12819325087) (lf 12819325087)) (node (lf 6376087639) (lf 8781397857995132813332) (lf 6376087639) (lf 6376087639))) (node (node (lf 106507) (lf 1105931) (lf 106507) (lf 106507)) (node (lf 15235113123) (lf 837755300651417628) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 981901275053113428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 7674566195271317061658) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14026940557) (lf 112159514787892) (lf 14026940557) (lf 14026940557)) (node (lf 8633859947400709554314) (lf 1035947767908483112) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 182524299550732) (lf 972865489569316872) (lf 182524299550732) (lf 182524299550732)) (node (lf 2023651) (lf 7674737337554715590692) (lf 2023651) (lf 2023651))) (node (node (lf 100615985488019) (lf 14362001419) (lf 100615985488019) (lf 100615985488019)) (node (lf 837769598262853778) (lf 12214255668) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 22817710162) (lf 7453178237092054122508) (lf 22817710162) (lf 22817710162)) (node (lf 3195163) (lf 7674755358550294872112) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597603) (lf 3408225) (lf 1597603) (lf 1597603)) (node (lf 4228128799) (lf 819740897712603164) (lf 4228128799) (lf 4228128799)) (node (lf 104465954111648) (lf 981886981401952314) (lf 104465954111648) (lf 104465954111648)) (node (lf 6913040483) (lf 972886381095862292) (lf 6913040483) (lf 6913040483))) (node (node (lf 112709673787525) (lf 837755296490422283) (lf 112709673787525) (lf 112709673787525)) (node (lf 125355399856260) (lf 119857237147676) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027399367) (lf 128657222615126) (lf 14027399367) (lf 14027399367)) (node (lf 1925227) (lf 127557845598234) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 837769590141796359) (lf 10134659219) (lf 10134659219)) (node (lf 96768634470564) (lf 900814488306352172) (lf 96768634470564) (lf 96768634470564)) (node (lf 7449862223) (lf 828759097586614280) (lf 7449862223) (lf 7449862223)) (node (lf 16577650871) (lf 7674638259462424887334) (lf 16577650871) (lf 16577650871))) (node (node (lf 84122774184073) (lf 15436177510) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015777091751) (lf 954875276826345524) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110882003) (lf 7305676342096147333132) (lf 122610110882003) (lf 122610110882003)) (node (lf 3326247) (lf 118761215950928) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3506539) (lf 11074183301) (lf 11074183301)) (node (lf 14966579351) (lf 8043555121041219354652) (lf 14966579351) (lf 14966579351)) (node (lf 14295834819) (lf 963880279473832008) (lf 14295834819) (lf 14295834819)) (node (lf 8634112179769926238370) (lf 1044923084546768918) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 647199) (lf 100064618266664) (lf 647199) (lf 647199)) (node (lf 100617059360931) (lf 11543085096) (lf 100617059360931) (lf 100617059360931)) (node (lf 128107668971721) (lf 15704391786) (lf 128107668971721) (lf 128107668971721)) (node (lf 1071985919098699946) (lf 891813892027105312) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 46732801187861) (lf 918836587893719098) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702695) (lf 8412553061706957799468) (lf 11879702695) (lf 11879702695)) (node (lf 5436448841) (lf 1044943974328483848) (lf 5436448841) (lf 5436448841)) (node (lf 3514795) (lf 972886382303821862) (lf 3514795) (lf 3514795))) (node (node (lf 119307817394313) (lf 8486204919017992585240) (lf 119307817394313) (lf 119307817394313)) (node (lf 9076653869361651826838) (lf 119854284357684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 972891878117212172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3522871) (lf 8191264204709729747014) (lf 3522871) (lf 3522871)))) (node (node (node (lf 22541666230281) (lf 3506547) (lf 22541666230281) (lf 22541666230281)) (node (lf 10805780625) (lf 1053928081825628188) (lf 10805780625) (lf 10805780625)) (node (lf 954875284611940484) (lf 117661435084876) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 61029808136231) (lf 127555698081814) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695919) (lf 94567328546860) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 1053944574500093992) (lf 1400875) (lf 1400875)) (node (lf 129206375243971) (lf 1044916486537379848) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407344681134) (lf 828753601907441700) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 954848893111279748) (lf 12482723851) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 91882494582086001678942224) (lf 117659287601196) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5839167571) (lf 6493920523659648335884) (lf 5839167571) (lf 5839167571)) (node (lf 3244303) (lf 127555698245674) (lf 3244303) (lf 3244303))) (node (node (lf 120407194837147) (lf 94568200896536) (lf 120407194837147) (lf 120407194837147)) (node (lf 104466155389082) (lf 102266795671606) (lf 104466155389082) (lf 104466155389082)) (node (lf 52232909840411) (lf 972862191839690772) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457353) (lf 1044957173300052048) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 1204357) (lf 1204357)) (node (lf 88521223397525) (lf 117657945423896) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911309471) (lf 8486421110491804434490) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245099679) (lf 972874286467776532) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1155211) (lf 837753102634795032) (lf 1155211) (lf 1155211)) (node (lf 24741763391493) (lf 109961632350236) (lf 24741763391493) (lf 24741763391493)) (node (lf 127008023060679) (lf 126458065109076) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266394278) (lf 8191102050933888303130) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879587985) (lf 126452897726516) (lf 11879587985) (lf 11879587985)) (node (lf 1417261) (lf 14630469672) (lf 1417261) (lf 1417261)) (node (lf 14027432077) (lf 7305649318299359805448) (lf 14027432077) (lf 14027432077)) (node (lf 1859763) (lf 972891879727824932) (lf 1859763) (lf 1859763))) (node (node (lf 7895918115861830975622) (lf 14630469643) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1499191) (lf 963872580610506804) (lf 1499191) (lf 1499191)) (node (lf 14564368595) (lf 828750301761896460) (lf 14564368595) (lf 14564368595)) (node (lf 3178785) (lf 999917876343980080) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 6375596059) (lf 954848888546983964) (lf 6375596059) (lf 6375596059)) (node (lf 6644359235) (lf 126456320278586) (lf 6644359235) (lf 6644359235)) (node (lf 7181492323) (lf 972891878654083092) (lf 7181492323) (lf 7181492323))) (node (node (lf 95118293049477) (lf 1035913685262712860) (lf 95118293049477) (lf 95118293049477)) (node (lf 30239321546787) (lf 1053928082228723740) (lf 30239321546787) (lf 30239321546787)) (node (lf 119311039013063) (lf 125358956118106) (lf 119311039013063) (lf 119311039013063)) (node (lf 1630363545429098570) (lf 7674584212968361459744) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10403111059) (lf 963870384875814966) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 981879282806980652) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 972874285662470152) (lf 16040730831) (lf 16040730831)) (node (lf 25233924214) (lf 891813892429758502) (lf 25233924214) (lf 25233924214))) (node (node (lf 101715631349911) (lf 15704342535) (lf 101715631349911) (lf 101715631349911)) (node (lf 135802102669463) (lf 112157702848564) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653084887) (lf 7305703363693911605260) (lf 135804653084887) (lf 135804653084887)) (node (lf 3244331) (lf 122060287705182) (lf 3244331) (lf 3244331)))) (node (node (node (lf 73735) (lf 3285391) (lf 73735) (lf 73735)) (node (lf 2214846493) (lf 774704905331245084) (lf 2214846493) (lf 2214846493)) (node (lf 15369674947) (lf 125357748158536) (lf 15369674947) (lf 15369674947)) (node (lf 195719848542244) (lf 7305658333195195957270) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1187975) (lf 117656804573224) (lf 1187975) (lf 1187975)) (node (lf 1035923583015338118) (lf 112155286732840) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8560262142083443769480) (lf 5682227753418909384712) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129856929839) (lf 127555698163744) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 86321931657363) (lf 963872584167505978) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226795) (lf 837764096744439852) (lf 12819226795) (lf 12819226795)) (node (lf 7583965257) (lf 1044949471886704648) (lf 7583965257) (lf 7583965257)) (node (lf 3227913) (lf 972891879862042662) (lf 3227913) (lf 3227913))) (node (node (lf 7969714099905612644488) (lf 85772107743256) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1531963) (lf 15301640244) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061472918) (lf 127557845483532) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3277119) (lf 1044949476047454278) (lf 3277119) (lf 3277119)))) (node (node (node (lf 79791760533807327459983364) (lf 3424633) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 2885984291) (lf 6863008536317934354460) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276964864132) (lf 1026932872743518284) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 128108608643271) (lf 7674755344256643710998) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 2214731789) (lf 1035922481355735084) (lf 2214731789) (lf 2214731789)) (node (lf 90068884532267569981440010) (lf 13422362664) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314768067) (lf 7305586267904576503816) (lf 129207314768067) (lf 129207314768067)) (node (lf 202317723713616) (lf 1044926384021225508) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 47830836387863) (lf 109960223457352) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702701) (lf 1026915281094344748) (lf 11879702701) (lf 11879702701)) (node (lf 5839151123) (lf 7453151215494289850380) (lf 5839151123) (lf 5839151123)) (node (lf 3178773) (lf 127557845729322) (lf 3178773) (lf 3178773))) (node (node (lf 120407194820755) (lf 83570400329752) (lf 120407194820755) (lf 120407194820755)) (node (lf 483373) (lf 116560447045686) (lf 483373) (lf 483373)) (node (lf 1558297154224209946) (lf 7674566191972782178324) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244363))))) (node (node (node (node (node (lf 548869) (lf 3440973) (lf 548869) (lf 548869)) (node (lf 8043618172539944263818) (lf 837753101091291160) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564735) (lf 1053942376416755766) (lf 1564735) (lf 1564735)) (node (lf 120410684874907) (lf 7674584206371291693076) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 110511187435657) (lf 3187075) (lf 110511187435657) (lf 110511187435657)) (node (lf 11476967587) (lf 7527109337371195686940) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 112158240014412) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805324288199) (lf 999917874599149590) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5435957257) (lf 11543085067) (lf 5435957257) (lf 5435957257)) (node (lf 129204227498147) (lf 13690830888) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478159274122) (lf 828747002958528520) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974947) (lf 7453277329477995986980) (lf 974947) (lf 974947))) (node (node (lf 84023517546408279848181766) (lf 13690830859) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3557187619) (lf 11543707692) (lf 3557187619) (lf 3557187619)) (node (lf 14698602707) (lf 8781316788803793485836) (lf 14698602707) (lf 14698602707)) (node (lf 3211543) (lf 127555698294832) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335431) (lf 3359067) (lf 1335431) (lf 1335431)) (node (lf 87971467575444) (lf 1035911485232824344) (lf 87971467575444) (lf 87971467575444)) (node (lf 12819243169) (lf 7896161328929044070458) (lf 12819243169) (lf 12819243169)) (node (lf 122609909481630) (lf 999900282278887444) (lf 122609909481630) (lf 122609909481630))) (node (node (lf 42334217805837) (lf 85764591550475) (lf 42334217805837) (lf 42334217805837)) (node (lf 55528894341157) (lf 8634031075386093895708) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 14228062292) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608659657) (lf 118759605092378) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1543675923) (lf 7516618763) (lf 1543675923) (lf 1543675923)) (node (lf 26941055082509) (lf 128650914381864) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 7305658325498614562824) (lf 6376005711) (lf 6376005711)) (node (lf 8121147479) (lf 1071975469576732708) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619768341) (lf 15301640203) (lf 18143619768341) (lf 18143619768341)) (node (lf 65424633159703) (lf 102262634922036) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641470535) (lf 7674584201973245181964) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195173) (lf 118760007991358) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3359079) (lf 9463472261) (lf 9463472261)) (node (lf 10805829783) (lf 85769960357916) (lf 10805829783) (lf 10805829783)) (node (lf 1859779) (lf 12483231802) (lf 1859779) (lf 1859779)) (node (lf 15369789635) (lf 828747003898052630) (lf 15369789635) (lf 15369789635))) (node (node (lf 7526974222789667537028) (lf 10469212171) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 56628540137507) (lf 837764092583575592) (lf 56628540137507) (lf 56628540137507)) (node (lf 128106595147913) (lf 126459138850916) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407411962027) (lf 7674593220167616217120) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7748434236364146507923) (lf 100064618741814) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3154468903) (lf 94566053478444) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 118759604944904) (lf 16040714439) (lf 16040714439)) (node (lf 3227907) (lf 127555698212902) (lf 3227907) (lf 3227907))) (node (node (lf 88520954912905) (lf 1138808) (lf 88520954912905) (lf 88520954912905)) (node (lf 135802505322663) (lf 116555749425204) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631495) (lf 118759604977676) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244337) (lf 7674737351848366751806) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1237127) (lf 3457393) (lf 1237127) (lf 1237127)) (node (lf 10625473221738958618640) (lf 900805692213329948) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14295834757) (lf 13422690376) (lf 14295834757) (lf 14295834757)) (node (lf 15369789605) (lf 7305703369191469744150) (lf 15369789605) (lf 15369789605))) (node (node (lf 1433739) (lf 9060679720) (lf 1433739) (lf 1433739)) (node (lf 22542605918217) (lf 8053489704) (lf 22542605918217) (lf 22542605918217)) (node (lf 99739700883462732043010058) (lf 5903624711100845686792) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503521126143398363182) (lf 7674755349754201849888) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 117108257235077) (lf 102262098051079) (lf 117108257235077) (lf 117108257235077)) (node (lf 8781505959783715651750) (lf 8043699245025388494892) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912791199944) (lf 1071984263790706696) (lf 114912791199944) (lf 114912791199944)) (node (lf 3195149) (lf 1044957170481479718) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 1026904284635398168) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 8053981236) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311307448473) (lf 7674521155976508391444) (lf 119311307448473) (lf 119311307448473)) (node (lf 3162439) (lf 8191291228506517274698) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548875) (lf 3244369) (lf 548875) (lf 548875)) (node (lf 18143888236565) (lf 109961363914776) (lf 18143888236565) (lf 18143888236565)) (node (lf 1432179319744348190) (lf 7527172404258653405242) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 120410617757850) (lf 828753600833699860) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 900803497552822404) (lf 83571943604235) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12013854883) (lf 8486340029205837201436) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 963886876543598676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526567) (lf 828750302701420570) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9731940489) (lf 102263909990452) (lf 9731940489) (lf 9731940489)) (node (lf 129205167055019) (lf 1035945568885194792) (lf 129205167055019) (lf 129205167055019)) (node (lf 1495239061920104460) (lf 6493974564656153624584) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 811059) (lf 936849888569327652) (lf 811059) (lf 811059))) (node (node (lf 118207768879251) (lf 1053959967663112203) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282388627) (lf 954863182198259764) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 1044917586317459468) (lf 14698569875) (lf 14698569875)) (node (lf 3326231) (lf 7674737344151785357360) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597579) (lf 3277151) (lf 1597579) (lf 1597579)) (node (lf 1302559) (lf 10201530392) (lf 1302559) (lf 1302559)) (node (lf 1515697) (lf 963872582355566650) (lf 1515697) (lf 1515697)) (node (lf 23623090208) (lf 1044939577087213588) (lf 23623090208) (lf 23623090208))) (node (node (lf 81000834017453136398098442) (lf 85770967089180) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 94569074278532) (lf 8634040082585348653084) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453641) (lf 125358687682646) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541542600) (lf 7674737332057157451802) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1812127763) (lf 1105972) (lf 1812127763) (lf 1812127763)) (node (lf 95119232770189) (lf 983080) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 8191102041038283653128) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 828759099599880230) (lf 7986667575) (lf 7986667575))) (node (node (lf 1261025489527685140) (lf 15435874311) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 105015777091763) (lf 109958679560244) (lf 105015777091763) (lf 105015777091763)) (node (lf 65426780905495) (lf 7305658327697637818380) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227943) (lf 127556637884486) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3391851) (lf 10000375941) (lf 10000375941)) (node (lf 12819095707) (lf 7379472334386467536924) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 112163608428616) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 7305631311597431685142) (lf 15504007331) (lf 15504007331))) (node (node (lf 385041) (lf 3489988619) (lf 385041) (lf 385041)) (node (lf 88859811120682653817520134) (lf 1053936877918584872) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638143177) (lf 15435956326) (lf 15638143177) (lf 15638143177)) (node (lf 130857656139946) (lf 7305703374689027883040) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 46731190542357) (lf 12214919222) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 7527109346167288709164) (lf 7449468967) (lf 7449468967)) (node (lf 5436465225) (lf 1044939576281907208) (lf 5436465225) (lf 5436465225)) (node (lf 3326211) (lf 1044939578295173158) (lf 3326211) (lf 3326211))) (node (node (lf 119307280490633) (lf 7526974227183351070744) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651925158) (lf 117655261069364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 7674737324360576057356) (lf 122609976533143) (lf 122609976533143)) (node (lf 3522869) (lf 999917877283504190) (lf 3522869) (lf 3522869)))) (node (node (node (lf 22541666164741) (lf 3391859) (lf 22541666164741) (lf 22541666164741)) (node (lf 88521223381137) (lf 981870486713958428) (lf 88521223381137) (lf 88521223381137)) (node (lf 15369609349) (lf 954875278705459276) (lf 15369609349) (lf 15369609349)) (node (lf 61029808365639) (lf 936849887629803542) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1695879) (lf 327691) (lf 1695879) (lf 1695879)) (node (lf 1333088032240467976) (lf 918836583665713192) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 120410416455883) (lf 828743704423596040) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407344877774) (lf 127557845647392) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 954848893111279762) (lf 102263910498362) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 62125695672361) (lf 116559775957036) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912791167120) (lf 6051198665889813790732) (lf 114912791167120) (lf 114912791167120)) (node (lf 3326221) (lf 1044931881982099498) (lf 3326221) (lf 3326221))) (node (node (lf 85232590957989897410068490) (lf 7822194189957278826520) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816351084699) (lf 7822257256844736544822) (lf 102816351084699) (lf 102816351084699)) (node (lf 119311374549144) (lf 7305604288900155785236) (lf 119311374549144) (lf 119311374549144)) (node (lf 3293511) (lf 1071984268219891786) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 18143888187405) (lf 954846691403137048) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819292335) (lf 7822338323837052616762) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 972870987932844052) (lf 6376054815) (lf 6376054815))) (node (node (lf 221195) (lf 702645113813434392) (lf 221195) (lf 221195)) (node (lf 8338730055520019054755) (lf 102265050841116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118210990497987) (lf 119860995244116) (lf 118210990497987) (lf 118210990497987)) (node (lf 131407143297191) (lf 972865490777276442) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805715081) (lf 116557292929076) (lf 10805715081) (lf 10805715081)) (node (lf 8633913991695816810634) (lf 1053962166686400552) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027432139) (lf 8191075019440519381000) (lf 14027432139) (lf 14027432139)) (node (lf 2023635) (lf 972886382169604132) (lf 2023635) (lf 2023635))) (node (node (lf 118209782145171) (lf 1053962166686400523) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557187605) (lf 900822184887795764) (lf 3557187605) (lf 3557187605)) (node (lf 186922681647124) (lf 7674539165976971395084) (lf 186922681647124) (lf 186922681647124)) (node (lf 3244315) (lf 1044946176036126768) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6375612447) (lf 837755296490520604) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 119859250413626) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 1044943975133790228) (lf 7181475939) (lf 7181475939))) (node (node (lf 95118293082253) (lf 837755301926486044) (lf 95118293082253) (lf 95118293082253)) (node (lf 1026915284114751620) (lf 125354795368476) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270279) (lf 117655798153302) (lf 14564270279) (lf 14564270279)) (node (lf 61030076801099) (lf 6125057710773940551712) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10403094675) (lf 837769590141796363) (lf 10403094675) (lf 10403094675)) (node (lf 96768634470540) (lf 918828887084269612) (lf 96768634470540) (lf 96768634470540)) (node (lf 14027448523) (lf 7305703361494888349704) (lf 14027448523) (lf 14027448523)) (node (lf 135805122822326) (lf 972874287675736102) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 101715094462613) (lf 128650377510923) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091735) (lf 963882476215304244) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441748167) (lf 972870987395973132) (lf 119311441748167) (lf 119311441748167)) (node (lf 3457321) (lf 999913478834339920) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1220741) (lf 3162479) (lf 1220741) (lf 1220741)) (node (lf 14966841503) (lf 8412490002516081475612) (lf 14966841503) (lf 14966841503)) (node (lf 15369576643) (lf 117661166649416) (lf 15369576643) (lf 15369576643)) (node (lf 1876069) (lf 7674584207470803320854) (lf 1876069) (lf 1876069))) (node (node (lf 647215) (lf 100059182333963) (lf 647215) (lf 647215)) (node (lf 127005875298467) (lf 100059182432296) (lf 127005875298467) (lf 127005875298467)) (node (lf 119311039013001) (lf 15704457322) (lf 119311039013001) (lf 119311039013001)) (node (lf 1957999) (lf 936849888300892192) (lf 1957999) (lf 1957999))) (node (node (lf 46732801122309) (lf 954865384644313146) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819243183) (lf 8486340038001930223660) (lf 12819243183) (lf 12819243183)) (node (lf 62127843418185) (lf 7674755336560062316552) (lf 62127843418185) (lf 62127843418185)) (node (lf 3547567) (lf 1044943976341749798) (lf 3547567) (lf 3547567))) (node (node (lf 119309428072601) (lf 8633778871607937433624) (lf 119309428072601) (lf 119309428072601)) (node (lf 9076653868811560468630) (lf 119854821228596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 8191291194421656813580) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162431) (lf 1044946177512521798) (lf 3162431) (lf 3162431)))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 40134926016521) (lf 40134926016521)) (node (lf 725166411895472272) (lf 85769423585308) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1026932878649868420) (lf 8486484170782192386124) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 65427854647335) (lf 1044939577221431318) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 7600842271574581133446) (lf 837764092583575563) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 58826892337187) (lf 102262098051112) (lf 58826892337187) (lf 58826892337187)) (node (lf 129207314784459) (lf 5903633718300100444168) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407076245678) (lf 7305658340891777351716) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1237015) (lf 12483387450) (lf 1237015) (lf 1237015)) (node (lf 11216124826914795126800) (lf 981879284283686956) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107603027) (lf 828743704692031500) (lf 6107603027) (lf 6107603027)) (node (lf 3260687) (lf 7453376411968333201450) (lf 3260687) (lf 3260687))) (node (node (lf 102814874558611) (lf 1026904284635496472) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816283967642) (lf 900819989085880374) (lf 102816283967642) (lf 102816283967642)) (node (lf 50033349713947) (lf 828750302298767380) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490121) (lf 1071984268622544976) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 88521223397517) (lf 119856968712216) (lf 88521223397517) (lf 88521223397517)) (node (lf 860289795624386718) (lf 8633995063081749282874) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122610177982670) (lf 1044931880505704468) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 1269899) (lf 954846692946640920) (lf 1269899) (lf 1269899)) (node (lf 55528357437477) (lf 7822338307344378200092) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023044291) (lf 1053958868554301524) (lf 127008023044291) (lf 127008023044291)) (node (lf 8781695141208057757862) (lf 1044928582373425178) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14027071633) (lf 126453166161972) (lf 14027071633) (lf 14027071633)) (node (lf 26941055131685) (lf 125352379449384) (lf 26941055131685) (lf 26941055131685)) (node (lf 114362968260748) (lf 7453223270889304653832) (lf 114362968260748) (lf 114362968260748)) (node (lf 1728691) (lf 8191291207615796346916) (lf 1728691) (lf 1728691))) (node (node (lf 7896026202252887867526) (lf 14630871130) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638307680295) (lf 1026922976333217844) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295916693) (lf 7305631306099873546252) (lf 14295916693) (lf 14295916693)) (node (lf 3211553) (lf 127557845778480) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483101701) (lf 3391845) (lf 2483101701) (lf 2483101701)) (node (lf 4228112407) (lf 1026906483658653724) (lf 4228112407) (lf 4228112407)) (node (lf 11880144581317376917571) (lf 1053944574903140410) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 7181459523) (lf 1044949472692011028) (lf 7181459523) (lf 7181459523))) (node (node (lf 112710479093893) (lf 1053928081825431563) (lf 112710479093893) (lf 112710479093893)) (node (lf 56627600613411) (lf 128653330300956) (lf 56627600613411) (lf 56627600613411)) (node (lf 128107132035271) (lf 126458467762266) (lf 128107132035271) (lf 128107132035271)) (node (lf 1630363545429098538) (lf 1044925284241145888) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 12013723795) (lf 1026920779927552054) (lf 12013723795) (lf 12013723795)) (node (lf 3288719403) (lf 1026915279751774252) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 1044931879700398088) (lf 13893198023) (lf 13893198023)) (node (lf 3080313) (lf 909828290939273254) (lf 3080313) (lf 3080313))) (node (node (lf 119307817394327) (lf 15704342539) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015642841255) (lf 112158239719476) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610110881943) (lf 972874285930905612) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260715) (lf 15571026104) (lf 3260715) (lf 3260715)))) (node (node (node (lf 188423) (lf 3309935) (lf 188423) (lf 188423)) (node (lf 2214846489) (lf 774704905868115996) (lf 2214846489) (lf 2214846489)) (node (lf 14295867593) (lf 126457259802696) (lf 14295867593) (lf 14295867593)) (node (lf 195719848542244) (lf 7453232285785140805654) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1302673) (lf 125353654517800) (lf 1302673) (lf 1302673)) (node (lf 1035927981061849222) (lf 116553870114856) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 5903588682303826657288) (lf 1663051) (lf 1663051)) (node (lf 62129856897071) (lf 7305766425083811184672) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117108257235091) (lf 1026922978682372154) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452267) (lf 102266124582956) (lf 16040452267) (lf 16040452267)) (node (lf 5436416017) (lf 999917873659625480) (lf 5436416017) (lf 5436416017)) (node (lf 3260681) (lf 8191291208715307974694) (lf 3260681) (lf 3260681))) (node (node (lf 7969822190145161576596) (lf 774702701744554008) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228341803) (lf 126451354222644) (lf 4228341803) (lf 4228341803)) (node (lf 9076798001593970114710) (lf 1071984264059142156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3309887) (lf 999917877820375110) (lf 3309887) (lf 3309887)))) (node (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3422855203) (lf 7527091322972686172188) (lf 3422855203) (lf 3422855203)) (node (lf 1630279) (lf 1026932873280389196) (lf 1630279) (lf 1630279)) (node (lf 128108608643239) (lf 1044946174291296278) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 3288473613) (lf 1053936877918584843) (lf 3288473613) (lf 3288473613)) (node (lf 96218878664867) (lf 954875276826345512) (lf 96218878664867) (lf 96218878664867)) (node (lf 8043708269824413548682) (lf 7674521149379438624776) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 202317723713584) (lf 972870989006585892) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 47832447000599) (lf 13422362631) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686289) (lf 125355869110316) (lf 11879686289) (lf 11879686289)) (node (lf 14430150867) (lf 7674512144379207122956) (lf 14430150867) (lf 14430150867)) (node (lf 3195157) (lf 8781650071668893925418) (lf 3195157) (lf 3195157))) (node (node (lf 120409073901723) (lf 83570937200664) (lf 120409073901723) (lf 120409073901723)) (node (lf 483357) (lf 117659958689846) (lf 483357) (lf 483357)) (node (lf 1558295504352788506) (lf 972865490374623252) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260747))))))
set_option maxRecDepth 524288 in
private def p40880 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x456e11d809722b542f61d190bca2b704bc8acc3a321f5455e01d80aca2ab1d743de515385d20de482e90b0a29f148c02e8439229d454602e914f895e123a8a5d14b01b145364068560a2971dd43ae807e8ef71dec06c514980ba06ac0c251478d7213b23a4c05d0e9145163b880d890df42cc16647b3911621bc389476d81521db43d9514380ba0b9c01f807aa2831d743e3513f8356040c174834121794396117840ea17b017487288310f660b2c00880052179439602e87610f1a439286ed0dd05a11f7642e87dca25b04bc11c809907ce0e8c0f5912d227b1e243cb50c3802e036486187448f8320c43e0513b80ce09542df819ca2730ad489bc287066d1fc63f087f08ea31d4406c513580a20cbc899c287055d1dce3b980d8a18b0f9c06c90c503d543fe87f8266a1ab0a1486a513180ba03ec054807d225f1d743b4512d825e060a17cc3e705f144ae5d983fb182944a65e883fb1861449e61b83fb17b144962bc86150bf5219e0348866a24715dc2ca512181320be261fcbe307f630fa88fc3fb188544761fd8b58a23721743df50f390261f843b74a918f821db6418876c942b0fec54849fb813a044c19890f293af275c4fd8bc5029e29d24ebc9d7029a054c55349d7942a05544eb511986aa0b6a3dbc8690f6d445e2bb909a8eab1d5440e486786aa219a88ac5710c5d20a64458828a22712fc2b5505b8c5e15c439e487d90fe21f23bcc77901b1205e445881695c72bd41fd8ae28f731ee482d8372a223093c20f510f822e06ec044510d8a7a03da885c5490c491d36087874ca2130a14157510780ce094c1db819aa20b221c3dc510387f62d22830c04b20c14406140867505a51ebe43b87aea1ff1e843aec8770eb943de03082e921ed43f60d58266a1f7017c06c90df031143e6079841ea0ab012482a50f7807a01ea3b3c8890ecd43d68568374a1e7014406247bb91121eea86ed0dd0f5d43a603090e88f5708c410880d901561d463b888870ec91d3604e804701891d0e3f880d90ea21dea152c7ab0f661d0c3a687590fde0a92878c77501b11d2606c87710eea1d0c3a487590fd60a96152807ea1df21dc3f550ed8f6620c43f750eb8a8218a2874c2810599439e21c85ad0929439603d8003030540b6025902c86ef0ddc06c47c581520dcc3b388890f89438e051853701ed438686f80d88f931f2406c478990ee1e2286fc78921bb21dc3ba47c98eee41440c143778ef20ddc3c2c74d0f910a96003848e8543221c3c2429d853a0a941508b3ea1b7069404450d980be00fc08181ab21af01ec855c0d921561d6286ac36100d20ed416d50d390ba1e62868c4b508ed42e685c87aaa19f08e40c150cd86c20f4a865c8870f55432603280888f2b22243ca47e7910e1f9a863c0d9218b1e54861c8890ee54306084826701b242ac3ce4207813e081a85fc13503351e2e3c5885d0f6142f60c1807b21771e1485cc8870eb142de13381590f3e1dfe444877e8573028415c50458146411285ac74d0f65213e445884ea1671ecc06c874d0ef10ae61ae831685630ac400f82b88417027c10550b185020b2a105c13d041542be1b990ad81b21f0c855c8870ee142a606f80e1083d429e034836110cf0a1416d408f80ca023a3a9c75310cd42960108035055d4076026901ca14704641c050a1813e082a84fc73507b2064c1c683d08fab157483847578eae1f5284ec28f05221c8284dc5972133207439e87558eaa220a84bc2610c5d42560c983d2a1271c9439c509190f61f2e44587caa11f412401b508d850e014415947d1911a1f42845c165044d42262bf85e3210f05942d150858aee165a841c17f075521c64388712903321fc40c47918eaa1e42840c815104f2234413481f911a207a83fc3f307ea0e4418a507d806200cc32a507b852a0d7c18a507984e602e411450778e5e05fc2d9507586ba0c4a839c35b062941c639c906f8c5a15c643e887f106d159e2b380e30ae141b62ba8594a0d700740198474a0d30a2414383f6a0cf0fcc1fb80a1050e0d7418a50658b9e171c0a3506380ca0464044506180ca136c04750238892408a82fc0a30a7e1124283505d8f56416e44387c28faf221c3eb505981c603cc13b505780d6129439884a2a0ab019408b81c70115414e3f6905190ba1e2a827c4a5209b19f43438720a09703a40778036a0930a2414587208baf1cc42eb806b0a7e1292823c06b0a7e128a822c5410a0d410e0e4816aa083075c2f8503f8a9203da81ec13b0b2140ee38a871b0bb140e61258620a06f045c12381bb04ed40d608b806503a60222819c11700ca0754268808aa063072c2f8502f836604d40b6502d80ca1364046502b8a7615ba814c06502320232813c06509a60232812c3590ded408e051853f09fd17762ee87170bad40861258276a03f17642eb87310c45406605184432031188e29c806b096a1104252461f8c4603cc30f501d80ca046c266808ca037019408d84cd0115406628b853709fd130629c84c10945405e1af8316a02b0a3418946c189c61b02809c73b0cb6404643d883f911620fa807c71f0e2e093412783d0a01b015c116500b89c617fa804c13b028a089a803c7270e7940160a28204a0071c6c38b86a10d360d8c16d45858e521cf22c1c5830b0a00da800c28d06b60b8a7ffc6150af217e27fec2c305d9) (ReplayFast.packedGroup 6 0x15142555201897212928ffc527107947f6033825301ed47ee89780aaa3f309540cd51f7823246ee02491baa3eb0d641c0517f80ce45fa8f9c34b21e147c61f3823b03d547be1c583f6a3db105407b51eb86ae095c8b9503f84ae40fa8f4c6f70dea479e32586d2a3cb1f843da51e3826a068a8cdc25300ce466a3cfc7670f3d47868ad84788fcb15248df443f887e1f9281fc365207d477e32286d2a3bb1e043b451db8c961a828ecc545094519963328720a3ab042410b804123a9475e268808ea3ab0c8c54851d38a3e11d28e8c53909451d2e0c290510e95473e29c8568a39b04442b751cb8c1e18a28e4c44108e9471e01a8476a38720f43bd87590fe2470a8e2d0f70eb2441419082faa38701fc003848ca38316b40c4514d907a45328dfc3650ded46f683482aea377073486451b990621b928dbc5a50c4146d622084aaa3670c7406451b18b4a19b425551af87ba07aa8d6d0b922c146ae2a38441094946a602590c8a28f451c3de51a784a604d40cd51a5888212e423c51a38cd211e28c3c8250e2545de11891758ed61e8c133516f822a14740645163888211e2548c0a915220bea3dcc099063e09f43dc515b888e1114390515780f642ec86741c7822e071c02490c887ab08541ea47c586820b9407f8043064e1f128a9c799033945462e19149898612a28a3c7af22c145160d590ce8f331cd41e743d582521e621e6c3cd0e320f523dcc33f0f711f1604a87c48edb02543b641b5812a06d2437c06110dd437603090dc8f5703f43d5504f80d6413a89fc10d22dd1d0e2958742a2630d048a942a580c60a9286cc23321b1175e2eb85d88f330d243cc42f981320be2880c34306f1439e04d9146911b026c8b1488b869a456a444c0632201221e29690e690ff025489848778466461a43ac06b22ed21ce035917490e308cc8a4486d846644fa434c52522a1218604a915690bf0154157407f80ba01fa03dc05d00f501f602e807c8103017404041eb812e07aa165c061059502b604a80ac8163025405842fb81320bea0f6c09703d907be04b81ee8923018c248448f80c6123a054c095015113a604d84e8891b018c246449580c61252249c06309250b3e03082ce85a7018416942cd80c20b32168c06105a1062602f8188830b017c0c2418780be061a0c1c05f0305139e04d84e689d7026c27540ab812a02aa057c095015d21762ac850c85fb026417e44ed813613b2044c0670111215e43f8870904721fc411484190fe2102402c88b10091d1e43b87468f0321dc3c0483d910e45123a0c8870e811fe644388568fc7221c3fc47cf8fc61f3a41dc83d1075209641e8824903b20f440e480b907a202a3fbc83d0fed10fe434843e90a721a4429484b90d2212a404c86910111fd643487f4908721a4421474f911a1d3a426c88d1099211e44688468fc31f8443048338fc220ca409c7e1102520c6418885e8f5320c43d4482f90ba20ba3d1c85d0f451d1644487448f4f22243d3471390ea1c4a3f2c8730e251d3e4368712887f1f9421f40178e9e005a3a5c74b002d1d1e3a380168e8b1d1400b47418e82005a8cac10300ba46528d0c3e704760d24205516180c24582867c12f00be433a821c055208546461189190a33f043c02390c8a2cf14e48b3511980d24462887c065221d41ee050907aa0e702848395075814241d2260c06b0981467608f902a89ff028c27f40cb813a032a064c09d01910b6e03482da8a03028c280450581461412171c06905c50b7e03482de85bb01a416e42e180d20b8218dc0a106350c4e0508312862b028418a431781420c5a80ac0a120290c660508318894b01ac252419b80ce066a0d0c0670341068e03381a281170194045409180ca0242063c09d018d031604e80c4833f019c0cf419d80ce0672046c0650119401604f9004840b027c1024203813e080a104c09f0411129e03584a6895301ac25444a380d6128a823c449208d40a60259028a05b046c8165033809a40ca800c0692001466e1b2910c8f731ee417d519980ce011c887519780ce091c0de819aa32b43fc03d5193863a0aba85fc24700ce06cc85f5191812e04a410781eaa31f194401b50f7820a43da6fdc067048e06ec0cd4da19b4208441078d7c9b43368410a8dfaa31b0d0c08483728f33026411d83e70f3207aa86dc047021e019486d44ab80d612aa8c5c7890fb51e663cc82fca237189431390b18b0e183a3ccd11b0f311f7e41887de90031f8440050638096418a044c04901111e4e44387928edb0d0407f90b106461db28c4c09501fe0c9c02180a8a30f049c0d38182a30b00cc23d5183813e09448b95181826e00da8bfc24701ed45f614282b4a2f712742ed50178142405a80dc04d203545e6032804b01191dde2a286a481b31ddc06c5035809640d2896c061225945de263808ca2eb048429c80f6a2e704848b8c53b01ed06d63a880ac811306d4044516f895e45b637d8560a2d7026487d51698fce1d623a1c05d01361d0c8a7515380ba454a8b3c069097e1a2c25451658f6621228b1c439228d437686e80d8a2c30d1c85850df8242437a8afc7e90ff722243fd50df81420d4c07b45038146140a3b8c05d01b21dc4443875900fe001443747eb81b2437c0c2477581b21dc43ba888710ee1d643f5807d000e1232283c0a30a0d4576034835501ed)) (q (ReplayFast.packedGroup 6 0x23461b486fe8f9f039c01682db0f9e23d445b80e90146027405088df0d56477c379833706720da414c88d1129223944d589b9058623a67968f3f0d723d22468c0e7005a0b6c46889ad129623a44dd82c30db23d22468c9410e7622043db83fb1212247c7fe88d091bf039c01682db116e237c4a488e5242a26aa46fc8f5116e028c04e80a126ba24fc4a291df0da6237c19b83390da218cc1b482990dae1bfc432865a928b238407480e711c61bcc36c8fc2927f250447a88b701d2039c05180a1127e3dd47d9873b10f620fc4a286f313521ae47e149458146027405091df0da6268419c86330532196a49fc0e7005a0b6c47a88b701d248544a2893f0de52516073802d05b648544a28fc2927f2514051809d0142477c49f833706720da414c86ff255a21964208864928b028c05086d70db21b444a2535d81ce00b416d88b7135a252c474921585863d1a47cd21500fd23d647a935d11f14d7e7ba8dc906463e1a99dc0a3013e183247ac3fd11e91c4e3898ded903a165249cc09d0056006c04f8171045524ae6fb8ded042235da45bd35f0f9e22dc47ac3fb11e9243e04e801b014200b415a8338916f10bc442c09d01420cda3e7c92b12724d7c47c87cf267622da3e7d35305324d840a4890f070a0e6c3e788850b094d8604e809f04554d7e1fe935d8802243a9adc73122f54d6637388310ef12506394872512814d5e27185f8a107028c04f935492df1cbc841492b925625ba9aac5810c1d4d4e04e80a106714d4600d934f805a0aba9a6c17707554d2e01d807aa69319ec390534780364d1601682b48eaf1ca41d5873d0eae22129a1c56f0a3d4cfe9a1933f07fe0fec45950b18146027c8585343813a027c9a090bf045524ae1fd892aa67f4cec45b933f217e4d0604e809f04514cfe01580e503364cec45b809d013e09c41124d97842e083c6cb533d81ce036c1c0533b8806243a99cc2151b494cde1ad828d05b94cd685d8182a6670d54994533180a60322997c293052a1c82996c615105220d4317532b81320cfc3bc5329850a0b72993c62701be15b2992c52b087212548af84eca64704842b6532180c209ec3a052018882480298fc52f087219d424a531d8cea124a98dc12f0fd54c669548506a62f026c296883ca62b044c19680c8a627093c1f68202a623047412480f6a61f0474986c24b01ed4c2e2a384a8a6130d4c1959307850e0c4a982c11723514c0e6e480411c514c0633092ffa0221cea97bc06725ed4bf62c392868cbf18dc32f52fb8dfe4be63a98880a46748cc24652f780d6177297ac11f022235fa979c03b25e3142c05552ef895e124a96bc12903524b5a976c05502e14bae34b82e2a5d308e409781eaa5cf44bc05452e5820e148c3f552e381420d7407b52e1a03235f296fc36105b54b76093812f1ad54b6e0a190a0a5b31d143ad47eb80be1faa96bc23903d644f40c25155a2aa448296ac32325a70a0489052d180b24b3e33482b4a59b016401b427d84fa0c9489052cb822e075404552c98c9a4b1e3998720a58b038c07086f4a5870dfc05d8336a5830cfc13e831f05f54afe37d8378a57b170c95dc24d027a068a945c53f2515438611990e1030d4ae61f69074a56f044c06452b588220e2c1f852b3818608b2958c357083d4abe5d4840116bd4ab631a865aa55715d42cb52a98b0e182a0bac137040505be0ba801d02dd4a2e22484a488fb4a2c289447388e6008423e52a780a6146c952c44308e94a8e2c085a2a543205c41f86590e1a165294fc8170b294a760c9929b8e6a177a94cc73507a14a5e38d866b00b2111423a52958afe168a949c73503260f42948c30907ed4a3e32286cca51b13dc304528b909a200a944c8350c594a1e0fd860aa50b110c01b52838c9200da940c8170b3549fe43d873ca4fb20d441b881710fa165c384873ca4f719243238036a4f31604304527786121b3a93ac1d1044d49ce322866aa4e30c241f8526f901220b2936c287062949ae04d809524cd498604d809924c149a643e8850a4cf15642885265a24a20ac931c87d0e79498631b86c2a4bf15dc2ff525d86ba0fb4888525b80c21fbc87790b524b343c400682cca4af026c297883ca4ab027408880f6a4a700741575251a0f203dc04e8228a49f110425b84a2a2cb459433c479f84ce1e7c054524d80a6031a925c055056949263b387e8a48f123c8b4807ea48b092c08f9170a487017c2d6888720a60622920c04100be03f491e8877247f0a843b2523d842e02a291dc343081548e632586cca46f0d0c91ac7790fbe102a919d16900f948c602380c69bf704f46fd522f8c36161c304522d849a04f410146038c064012915c119204f01348135229836e066a913c2352329489611f83a3030547161a38281238911ee334847708f6133c2d152238336068c2df81e4a44304dc122821d0405487e22085cf23b12a461a38281152148761018207028a182226dc04b09b6023290dc4d70121463e01d821101553f56329918e9fa73f5429385311fa53f567f385251fa91a3634686930e41486632a8720889711342258720a42f1fc424650c581320d248625215a1720b32909c3a3024e45843c58182a423456c23a520f8a72129242bc857105617e2906c5770bf1482e83482b4a41309ec8a19207a1720b2a262c4c5011548162008158a407) (q (ReplayFast.packedGroup 6 0x1ac033871b0e2a177a099c1330961354e9f5889300d601946a985a119de38842578e229aa701944498917095a01a4033805b1ba214c47718e231a8a39bc7a082410b5a3ee48d18d531e1e4eb476b803f05ce040c03d87590fce0a840c388710016004c9e184949dc7245c6e88065112612bc6778d530c5634426e8c893122e01ac7108fab1aa618ac76a4d5383964eba6a6c7550b2934f617388dc9127245c30992f700d2019c032802728224faca0294131ba2354c298940d1a7a35646808d2d021a0d042d6889327de4dd469090b504f60b9416583a31a9a108ca074d5380d601946a94dd1a80a505c0358fe127ea009c7ed8f9127de3c5c6e8862b1dc5505e30992f700d2019c0138531281612bc7ae8e811f324fbc12085ad020a0ba4a0b8f1d11260694038827b273a120c09854178a62016c12085ad1126505608282e9068220f43f58759000601eaa09c06b282638d42578e3ca82701946795411895a03bc06e842f0ade501603594051f5a12bc7da540da8165032a07c0651a2a18ac6ac540d80ca3582a05c4af1fe55026140886ea1d30d1c874520985ce4822a03c36905d2349aa02c0651a8d121e1a0827b064e06d405684870ed2500e3d782cca8030b949ce512d842244b29cac1fb27294ffe1fd896ca7fb3b5c2578ed4a75f16849d753f98b424fe29fdc5a103a205c29fcc1d1275d4fde25686b29ba303ac06e806b039209dc10682230f8a37429fac06b00d23d52752c74f10f1245e25680ef01ba01944e08ea5122e4f562b78cf0a7a71fb4877905121e2002c0c249179d4a270448b84ad01de0374032856f27aa356248bc0ef01ba12b40328ea5138215bc6a247f78e7e228a33bc6430cd519c638d87150bb505e648b8d3082671fdc44141318682016c3b98779273a1d1485a86770ce204c409982cb0e9e05e443c873911454e9e30286249d4b12b475293a727aa4f4a3d5c0970f554f4e4e08fb727a54fce3fd87aca7e30d3485e53d3a7a64e9c4e084ad01de037403480270ade3d749f78f1d05ce239a9f7c66924954fb6494840311854f4e2568ea5274e4f5407780dd138215bc7f953a7938212b407780dd274e1a8e2b78e3e8d3f1a8c38a869ea74f270425693a527da4f4c9d38e06a7a701a49e98e10a7db01a470886691c0e4f4e17388e71f6f41bc39f4ea5938212b407780dd1d4a15bc7114ea59d4a3edc0e593d29f6f270425680ef01ba3eda9e9c4ad27a53a9625680671d4a06949e98e7103563b62752c9c1095a03bc06e8ea51f6f15bc7da4ea5895a3edc75293d29f6f12b42d085e89d4b2704256806900ce00a40128019004e16942f193eb1f6e3d047378ed71f7216f42da8103046611e48d186631e1e1c848a18759054221c40c3812f073a0e8c752839507d63e929f5c4ad2749468e014801923454fa633493a6a7cf182410251dd842e4772748c0ef01d6189a6c9cd931d2208546cf4d93842e083c6c953e58e7e4f8e3aa906ca7c30a840c153df80d6019c72781a91bf14f7627b86cca7b70e8c1a690e0a7b3169431349c18aba27029ebc4950cda1ac29eac1d127a716842f853d18b3a17a298dc43909cd339611c931a99bb33746738cdb0422339266eccdd19be08546824cdd842e083c66e53cf9106096c41d862ea3bb02ac8ee815aa79b1fac44985e3111d4f2e0328cf4a48f00540029246a793019468c53c78c6a19629d9c06700ca4eca4a3c55d128d05e60bd81792185492692480aa9acb12bc6b253c582a6166a9e1d1430eb20b2441e4d2780d601a40328d2727833bdc1758f309e6b01a40328d2b1df20bac79a53bf85ca0b9c69e53bda2820dd29dbc0ef01d601ac0338627276e18929ddc06b00ce15fc2ed53b980ca357a9dbc5870bb54ece6f193b319de019c03293b5834e33ea9d9c0671bc601946884de3a76606ac0d68de2a76737dc0d48e4ca7630b4c3c58188a75f009400c817092af06a4737491785ca34fa485c1fb044d22be4578916913b255c485815311393c0e17482e71e054eb603380651cde35140d58ed6a75701ac03493a98c861a829d3c019004e0ad29d2c0ef01ba15ba9d1c15325554e863af87ed095e1234003807ca73f1b24365869aa47708d491d539d868221ba152c2a505994e6e38d871f052d4e660a18139044d4e5e18d939587160fca9c9c34f05994e46023810f01154e3e02691d6a71b412c252538b8a8e12929c4c68b26514e1e76982e91d914e16375864b0d354e0e07180e10df14e0628d937f888613fa9bec34501fe43c29bdd09d05b54de62fa81eea6ef08e40978188a6eb017c1208778a6e711443905371803e05aa9b7c0dd01b6110c02b8036836706cc0ce536d868e0b4a9b5c1410b96068a9b4c22102e94d9e11f8188a6cb13bc9175363821e02329aec5430d8a114428052a590a620b248bc897113e055444d48af922e22bc0a988b8922f053c0a68916a3cf01a416e802d01ed461643d9091907e19627fec57f13771cd439049b98092023a387c70f07351f3631b86588e171c2c421865b0e0e1c3c39d909107351c2e3e6888107361c2c39d49ad84924b8a4d5c229044e013c06449a1901621124a5c66b00b24a924a4c64506061b3a4a2c7350ba92506278851e927f1b6431e86bc923f030c19b490988ae11a401b48e5803a4612065c0530195237e05180a123cd) (ReplayFast.packedGroup 6 0x3b1c77587831b46025407d93e91d7a120e13d84832286120496c47838f064fa475e478380d23b1c01e805b05ce09ec3c1851b085e3b9c768809b08724b6487b448384f60b9c04a80fb22861d6415090cb2642061424180d3059935062c887209147085c1078d9891430e844508d41026206a425787a90292019c03288a303ba4fac0348f5d085a3e6417488e6914335041d084af00d6019c45085dd0c263eda450c3a11a8212bc45085ad0b5e41c2450c1311a8206a41d084af0292019c03288a10e7e0774441825b1b1320ec3184d41895a4e9403289c11ab127ee21887a892af1c5c4a3c71f07ad1ea609887a900ca0e842568067128e33ec25793a512ad251e03287a9026206a425693a51a8a01a403287a9026206a469281492766019c21583cd1a820e8c4a3488f8a1211d23d4c7a900ca4fac4e08d44858b010404a8127046633c407e87690eca1e243a3883d058a060a3d4c88f0206041407d83a1095e12b43d48f811b7627ec76647a9895a03bc06e856f00d6223c081843327f91e0e06e8029003211dc064863f0cae0c743c187a90551223e1d084af00d2223c9f58f411f72450c9f48f0e9aa3145c2b4488f8eb20a841d084af026201a4033888f27d639bc7a08127244a10ac7d2488f9b120194098814900ce076c447875905421d6c1d084af007a01a402d8ed71cde3d0443b8233024e061424084851aa21d126c4c0650262052403381db095a1d6c3b383a1095e00f407780dd0ad2142428e8d891b16184c83787f69b1339346788d889b170194098814900ce076c447875905420e840938d8b1db6367e12085ad0309362e09881270eb20a843ad803d074201a402d887110ee08cc24085ad090a1d147a28d51858a20f21d0cee308620e8231fc0dd005200640638475041a18fa4fdc0ef2399153e19380a8874301ac1d08ed50a9e10bc767454f826201ac03383a11c9e049c0348ec5029235449ef80eb004a43dc1a08759220a0a849128edf0a9e08344fd8d9f1b264c4c1018ecb07ba4b524fdc1311aa20e84035854f041a05249ef80691d8a43dc3b0878506820ba408280dd0032031418e83728a9f01ac0338e4f024e05249ef80691d8a43dc3ac82a1244a3b7c3ad87a70efe1d9c01e815b0b2601a40358ec505d2041425680dd005200640138ee5234611d423c8ebb0a12195c13d80ab0552367c18e831f018a3b2c95c822687434fac1d08e9b1aa204c40d684ad00d601a403389c11ea639e47c790f70a9e3f6a31fc59302b515ee3c9879d04cd153e09381ad007a13963ac875b05421dfc438815b0b4a164c2f443a1a7d6354409881ad020603ac06e806b00d2019c0128019041a085c10783a11ea639e46e78eaf04660314101831d07ba13944fd832d1e2a3de48a1827b068e4552272c02501d6080c1ee806700d639e40348f531f1e3a8487b82e9217a1d647e3910526264b4c7bc43a18262085c1068d51035a040c03580dd00d2019c00c8e49074239b472e8d8b018a0c742178e671d4243dc174843f8ec21e141b943a1804a083407581311aa23924101821700d612b406e806900320e8479e8daf1eae031c062842f0a363cc47a8809b0a4610fc6f383ed1c223bdc7a5834321b110fe2178335074f19a435943a1846604c4093820d004a35447248217035a040c01e806b00b6153c6e1842f1b7a3a8487b82e910da42f43ac875b074e0e846e582a1262621c46da8099238a354c41e857b09ca18fc21f454f9aa204c42a78e9b885e3b8a2a7c54f01ba006478b454f9d4203ac012823304060f740d6810300d63a8c2a78e9a9d47026404d8f771f1a0fb417490bd1f893a86035802506820d341a38f8926263daa74dc0dd0032031418e8233024e06b4081803d00d6016c41e87730f921d643dd807b21ee384415e8de722423daa724c20f041a06b4081806b01ba01a4033805b0032364c74d8ea31c92031c119851b1d5a10bc04d85231d4243dc1a090aa9dc74fac03589c11f5538ce3b380a89c3744bc87b4e11a80e01ac6938e0785ce3c126a8c06500d612b49d289c11aa133c610b8cf09bcf037400c832f0189354e04c82810e8934f60208cf181fa02aa673c04101fa477248bd2f90df9224e1d1886c8d470c9c056448791021cfa163c0ef01ba15a2098c893095a03bc06e8029003238cc09884750b420b1c24384af0ad238fa243c4ad0052006423a85a127950b1e44984ad0052006409884750b4211dc7198d53122e03bc06e80650cd20b1c2f181d70ad2121c673862b19e1121e0348067095e379c7088e070b5a34f2163c893095a17bc00c84ad005204c44498d5308ea167448b861300d6019c2ef873507b504c66a98893004a00649fd8ee31c6612b448b8067026216b49d28de682633b8c48b8e330a62354c256806900ce410435193a51bce384412084871afe146c71c8439085e386c04d834105d2041402d941521e2069403890ef0262125400882c721f5121e25693a50a12121c2178e1a890f03ec01d80691c22016c00c802705d20d0424381b51c0e4eb618e866905651a8e07780dd0d45410603280ef01ba4f52771c9171c66354c44984ad00ca12bc771846b0c5641046734ee39c6612bc03293f719e938ce6a9891700d64fac7718e330c5610c46fc4f9184f60b2a78bc51b018d3b8e6a993f9112538863aa873e9ba3)))) (q (q (ReplayFast.packedGroup 6 0x42ae11d90c48edb01843b64d3b8a8634ea2a7c1090a9d41ee08393a0a0e702549be506f821a4afa820c53b264d405612092429fb708fc9094fc7867e47527e2c529227d1d0e08387429f6f041489846a380861a8a6a9c0611aa53e6611e93789f1f14cc98e4f8d86ae4c427c4c24b0c4d3de6020923c85f30d2417c4f77821244027b5c52f21cd2236295888c91130d2c444488780c6221a43fc03b10fd3a8e1478ea29b6b01646da4d0984a23422678c04119e106ce12381b29ea70d8c975487780be21da430c0fb10c133de33f8cf69ea3011c9b1460384a2180a7a5c6c720f53cd61ad90149dbf3b7c78a80c89e63110c2804f17837e416278ac01f00423c2618a80f50a013c1e33a82a49e0b07ec3064ef783f63b8e305871f07ed3b7e07080e3062a00d42804edb8a9234e61af80f69a3f34e468f82e91e0d34e617282e71a71399e1758e669daf15142dd924e9dab1564316498f8136263c7ff89969da31c641f84ecf880622fa3aad3a30eaa401a765c73f10fa201a763c1fb1b5d3b1614282da920310044804ebd87160f3a75dc7070d853abe2f285dc9d5b0d541704ea58062007415a47758eea000400792329d470ec416f4ea1850a0b7a74dc83d001e123274bd2690e793a4638e86a09d071c1473ed2f90e7d39e608282a49cdb1c7c1e94e69a17601f2733c1ad007a489a730c04b221139760d091e303c9395e18f918c9ca3150c1af86c90de50a9692382a49c9f1524726c2570c493926140936c9c3701540b94e119f663f0c35c8f749c0f100c2028b469147228c99c8e969bcf378c6a34dd78e561c9c6684c5f98be1b646314dcf8e66190c34d4dcb87ee0cac8334dc39ac2502c7f04d178076345a6dec27b069a0b2a6ddc10f246136d619586691b630a1c1594daf8b02182a0bac25102e9369e080852903693666390915b1b1b193c01b4d8b888247426c4c3f7083d34f6341938a9a771b2498c44d9823613640454d2b851a41ca68bc0fb25ce01ea689d3c105d2381a684c541274d341609e910694af194427a86cc947f28fc6828a4b0546295a682c29b053e29c251fca31147e0a9c51946f1826a0ecc91446ef8dde03d43784cff86120cd267bc7150e3642744fdc35505b9270689e81ee9143014c06247a9812e04bc11c90c28f4f0134269808a87431c9431a91850e750af6752873a855319d49c9413180ce019415e87a9074204c4154843119ed0aa625680ef01ba15bc257806708623942098c067057a1ea41d08131095a01a4450803d095e06b415485090f4e4e947308d8d085e33c470d8e688f4f0aa425680ef01ba15bc28481ad020612bc03380ef01d601a402d8e610a3610bc73e8e69013614ac21c834121ee1d643f1883d09ce08dc2f986251d050aa625681ad020612bc01e806701de03740348029003215a47308e8508ee195c334842f1cae39a4173827b22861d6c3b387a70a9e0aa48d98d8c9143019415e806727d6270467f454f842e153a3fbc21f018d0af645087a9057a04c44fd81a7138212b403580670bde17c43fb859d110620ec31683db0c264a6a4fdc131057a27044fd8d05095a01940d493a51a2534163fb8d891105338e2bb929e99bf09eca00477d8f8e0dca240c0290032474a163d2fb0e710af609883a10f52228415e82c713824fac24044858be61882240c1d700ca344c240842f1a7512060328d570a56026c0348d2b034a049c1a087830b4a16b47488d5a858f0af445087a903ae069409881270742052425680ef01ba01a4032802900320b1c242847509fe164c4e08d2b1a2608cc2408d3b0efa0d040848ce3018e089c3028d5b0a6216b49e6477d808217cc0938d130466085c0ad877d05421e4c6cf81ed1ab6181468444858f5210bc28d84ad058e0af40328485012a34f2242c51b0a1212b445082c7057a1ea40eb83a1026205240758065004a12146898d0f19be14949e4810d1b16090411c8d171a0a181411682049b17010403280691a1a0d0402d81b5064e4fa468544858a36142425682c7057a01942428d3d9382338a3cfc6050409121611982bd034a04c409383a100d2019402d821701fa34f43b389c1090a34ac1a08d3a858f145c1634783846604243f544858f0e12143b9463fa2421f049954485890a0612272c217090703f43cf4481885e1ea215ed3eb074212bc098803d11421ea40eb81a500d21e0c08182bd09063d84240807b085e4fa479a4481895e01a401e8127095a03bc07587590eb60a843f1877f1b3e21c431f8f5f0b4a120424285090a3618847ac85f309cd120e08184af00b6120c2728d8b228636626c5c05b090612b4257803d024e1d643ad82a10efe21c431f84810a3610bc7ca8f0901364c82272c05b090612bc9f4842f1f35120e1198103024e43dc17483410eb21d7415090cb10e212242429258857b12bc24182bd27d2376215ec4af00d20af49f48f60857b085c04a8103007a016c00c80271b1601ec15e87870ece464c05442bd8466040c01e812710ee21c416082bd090212148614483824e120c08184af01de03ac0348db11b4e450c3ac82a11b3e21c49ec8dd68907040c25684af007a049c10b84831b5e139403d4daf885e3cd2241c103095e00f4093805b0906362c87b8d99885e3c226c5c2170466040c87f4483812a120a3c1c4ad095e00f4093806900b6) (q (ReplayFast.packedGroup 6 0x523401280dd01de4c849d585910ade420428f93b3043e10ac1fa4835a6c2523c30f846f08c2116c5f186630cd220d42188425044e08b476581f301724a9c28e949b0e321cdc340868707e2152c185948ca937198c5f18de7a9361ac241ac66326c2523c5f184610bd211bc22d94991bce096c21586b129361c6439183f307e2079c10f82f51069526ea2d9481004a1644a12545b80621644a384ecb80d234ac713d47d07e1379e5f184610cd2198c9b0861f0bd211bc22d82271d9608b40f981f7257602e4953851d2722379c84094250e321a0434386890a96389c185c027052e0c2c07b5425a8e2516c825806900d603b437a86a4a1031cdca388e27914a520241ace270a3e15343188835106e20a443e873916e5389e30f84df168650948408e271989526613882272576077aa47c46108de116c1c59405256a46140f981f71a5651ac399948d0d624baaa46d48d29012dce2008b72a8e7128c34f5185813e00b4a235067a0ce088480e851ea0ff187ca488fbca0134aec0d180f120fd3016394872518093b2e804859097c751cc765847108ca1174235850517d62f8c2bf948f0716501420892b50e6a027c695947107ae019ca404be397d6159c30f949117c6525c316883710fa4612a4bc5590aba2eaa944d1250c2a4a22a4ac57920ed524e31e86d90d7d2f8e5de8bd517c62ebca36c4e328d952465ec861517a1523e5f48be517b22f045a490c50ab2138c43d88051d060ca428849178aae245a6e8c6251ba152360768314a9170924113548986a6521e0898380a90b0fcc1fa80a128f9520e04f80a107e95206a3e803703ee511aa3fc0e30c412dce5bc912516e551f61c88393006d4b9604d92e49ddb192414b4e679e46357c7768e671f3951ee07a80e3070151e62ac84e328dd51de1a98314a8eb08841f94ecb9d9651ce2c081fb0c1e3b1c2a0846b1e6151c61c886490e413b2ea0f942508d610045c28b7b16d215642718ecb0a1951be30a92891ffd31662ac855518b151b62aa8fe6a85b0594a16546b88220e2c1eb8ebd07b20672a34c6490c864e32a33c3930e415196350869d28c7151c251546181e2095c83f4b43a8623b1c5a1545f89aa15baa2ec25b044d3b7e77b89ad1dbd516e01b83911b31502e95a841128155166415882320ed515e2d88823105551560f3940498131ca46045453868a42ba5a1c46b14eb110c2824a5b94b62d0c53a5451811a078aa27c7330c9e1c82a26c2a705462b4aa25cb49080a29eaa24cd2b07e1510638d87172881511e1fb83f306ba0c52a22c5550c59510e1c58ffca8830b5c352543f81e60812a1ec71d07e1381e7038a7894bf100c52f543b853e2ba2a1cd2a3088650de02b8476a86b1cc439054338e663662a18c40116dd50be2008b6ca5ff4bfc3e64ded8f9a37b442242c580c20b1252dc4010806296aa16c271045950ae38c82db0d4950a60a98596a84f2f94a12c4011705508e02c847894ab100452a5421a4c6201c28642bd870a0af2a0fc401170d50762008b7a93eb2d2c5ba817f13e9506e0a78a00a8332ce42028a6aa82f0bd495a541385462b52a08c40514c5211e4238878a81f18d43929012a50719ac2379282a7f3207483649ada7f213bc0fd8ef70c161c7c1f9835d0a3611bc18a822926c6009c4d6540d8c0e1c829b1c0b904524d8c115540b9a563af29b9d40714d5297e2008a5e9e13113c9b94edf9e123c5476f81fb045208ac1388170a80f10045295405871610441f94b43880a2d0a784c03100663c22a00c051018d2f161518b2e954f2a9c5e253fd9786100c55253fb880e1f441d453f98b1e080430553f78e621a6a9fac38b25914fbe224853f0a014fae38f83f2a7d3013426e53df87ee4f661f8824f04093b3e76788b588060fec45a4ecf91620ffc48649219d9e24829eac0e30a0d4f3639886a4a797028c2c185a30886058401b528581464a128c0c0a30b46110c8c0485190a221043e653c9826226024bec13112f94f0e13892b2a5cf03c407992e6a51320a494453c1823602329d7c033004205c29d3cd4d0e7d4e961fd8c36a74300c48505393880e0ea29bec56501ed4c860149320a6f3162401b511782a6445a9b6c26901ed4d8e1378170a6731c1c39c532783e608a2990c0ef0a0d4c7631e872505794c4640e8844a5f74a942ff52eb852a0a1c33552e7863600d42834e978e4a3a5c49f52d98e361c542ea52d587a24b4e126813d040949663888596a48f150c37a524388062aea91ec84f10c61bf2918c40315693e162ae86fc9f03100c55b4e2b9c561bec7114ecd9f023b343158f84a453100c55f522788062ab2911c15502a62772909c037072647762c58720a10315dc92f90810b294756950887aa3a704348a651cd80420ad28e2d0990b3546ce72e81e2a347009c076831aa3270dfc19d45718ae21cfa8c6c6d91939461639c872717a12e8e50a8ba2a2ab091407b50e180be4382488c13112212a9e2018aa69c4f49fc40b884f0b2a1c343614df79c4637dc3158e26a287077c26881da92f304c44bc513f851a0d6c18d5131974a0ffc53b5121826e05ca884c287056944068808a8987f6100c544510194d60ffc5cd4a158806285287bc35f0de9439e3948b9494e32e7c1ff8a70a18b16145ca4ba397460ffc53a50c394ce0ffc5cb447b80b211ea85ec2552445) (ReplayFast.packedGroup 6 0x18faa24c10d0df60d1487a42bd8e520af2765cecb0c5d4046808865ea8630e2ca248ebca85f02fc1165425854e504aa10cb7f08022f72a0fd413080250eaa09d41316914fee2008b84a7ef330c8928cb88d7f18dc35f53d58db22f824f0c29f13c14df608b822ca6c718f439686d90cf30b0c33c5355836e06f411353438a863c2428345638ac64df2990c0350b214c460fd93548a1b138c28652c78af21854a2c9124a4eb112c2555265a2464c4433052638bb2176c2a28624a4a3155c2865215844e08a40278170a3c70d8c9bd518580b20aba862c0e30c4d42062ae8e82a0ff1c9c93250678a921882804c141033d3c8e079856c9dbf0dbc37f4ed18b121c82766c36f1d053a5e316855d190d327636c8c8298a315642aa8c5097cf2f9c64ac053045532468928c7516863242629cd2b17c70ed41f8487d83ae49d2240c2850d41008e6298beb17c612040fd802318a621f4309940517d22f045ca85590e5241c2629d41f17c612040fd887d0c2650140118401170a2d2c394873d110620ec316855916d12ec62a0850090fb07ec76f860c890312045ec848110fa2faa4d6c643193921f60118bb109022f946298bc109c62fa42ac946f17a23a5c5f0849d0e6226b432186a70d4220ac695887d256a43124d6ce9717c21cc424e8c9503ce26b4a028b950e523b3435082bb1a5643141fb83f510f20e0c9fd4ecd8d4e43145f0887b109e24fa765c1e728b93aee0a9908489031204a0f4e67a7ee35361b182da89031204a0e482d850e51da240c023090210042bb882d16961ca46a6873c905b10042bb9405256a079c17a8b8316d2138c805882b105a498c4298eba9ba30f649494c9d893a4fda1d5c3850755323e2008b6a97632ec40118c9d17b22f045d98577191e374264ecc5317632ec40118c9c9bcf15dc6f34dd18aaa37426f3c55509c637462ca850d1013202440d4c9d88022e1c2008b7b080232745a58b6317061ca42aa84e3284132762008b6897632ec40118c53193a2faa651d26f0a1932765ec8c9d1056515464a4c9d90fa1cfa64ad25f1782323e2718be498a72f8c5e54bb19762507a5f3c227045604440644bb180461204a0281e7176125e61a989789763100439f887b10522e0c5b48b7b168715dc8054979862a205600f803508e912065f194308617190c963402388c22d0c2408be30616161c30784f308de008c21592a704510c2e41a8b4320f226b42408be308de46f4335845b0d62008c3988413082a10ac11382290292314c2b9871f07ee511c69580270616325425088150dae25e4647859910361d4ca0f8be71f0a2ec2647d42f179125e65a189ad106a11bc8de845b0cd61ac4240873118a615cc9d38b43135a11bc8de845b004610ac114851d0cd61ac44bc848098a7519ca12497988de008c214842b084a10543988835135a2f8c4bc948128fa51c41fb8d2b192a2c2c5b78ca506de3b325a1c1fb08de328c04f845b29364ad45f18b4317d637445e54b43a83e12040fd846f18a6328c04f845b29364ad43358c8f214e104c6f38425193a2d0a6f3c7310d421a7482f8de6993b301439e887b102e448ca0e4b4397c62d0c64e87310d421a746f3c4a123d132765fe8b0b242a32726e8d0c510f6205c8918bd89947027c2408c5308b611840fb8be30d621cc4a12857319462f2c2ca881d11061cfc5f54ca3a83e1204629809f08b61cc40fb942517c615cc9d39430992b1cc431285c70a921a92647d133055e32361c883f0968734245a14c5383ee07cc0fd809f0c92191c8258dd1290126b638e8649288d008e1f983f500460e44a464481890207ec5f189ad18a6189c07480ef09de15142a4860f08b6118423787170e361c7c2c7803707ee34ac97586a50d61314e0729460935b26b47824b738a82189a41ac09d0146036c0749342902b02e4953851d0a9603da240cbe308c217a440a8835090210442128b72890311bc230845b17c6008ca4d83f107ea0e441c9947d0442412c06e93210ade12025b9c45b08de2dcc629802500ca019c8404c5388b611bc5b98c53013e039407380e924a1314e237846108b6526ca3e948107ee00c495d81712506078c83393d522f120d640a8be308c217a4237845b26c220d4a4d907f084a244471348158c3e2f8c23085e908de116c1068669102a52447918c8d1f7a109421780231d963e746298f630f8a1c64a3a8dda991b524430f820d1c8241fc2188425085e08b47e78f511ccd20565f184610bd211bc22d948f106a40f45b98ed1084a008c62987190e460fcc0f382211029314e3318de68047027c011948496e709c4215821d02e20094a424815906a05242308be3191a314c2cd8815104e2dca629cc5319463254647855d2511323630f8be30e7a21ec40b88290b362d0c28f854d191a3a0c5b7836f16153236649912519193b46237845b1da240248c29447290207dc95d80652103078c0b85009872605c48259009086a48ac0f1806725765212804c413082a0fac8f1925100ca078a768c6690cc611bc230802d00620e44a3881710e6e1a2414b8ed1086a402491581e29da305c420a83ed23c64d8ca284835a91e11bc230845b26c220d4a4d9499086210ac7689080a93320d430f8be308c217a4a4c549ba5d65232a4cc22d0a3a516e7f98eef0c563fe2840cbe30bd252649b0945b2902))) (q (ReplayFast.packedGroup 6 0x3bc075802912fa178422f92f70c4a100448183fb080625b448d88c291774f3c39887190e2e03bc0758029122204c445d897b0bc2117c97b8625080223f41fd840312c6246c45e48bba79e1cc448893c901de03ac2f0845f25ee189423283a10e321c5c077802907f61004201895f11f622ec48dc1fb29020fdc18485009223247448884650742246a9e7d58d13864f3c452958f0e46019c03281dd029247144c5558fa5ee096c309872320b54f3e4e1958d25ee184c391806700ca009400c81a502e21cf49e78cf2ab1b270c497898b0e4604c42de83fb080626042f28973114a231497e91171335562e0f181e104e205ca9ddc5e127754be697c873aab133cf42d68f44ab0f06a40d38d18ab0b16b49195583871649c235fc6bf05320bd419a5581834a0f6aabfd277061250f2abec72725fd55ee34b94dc8a9f01042a7507b8a4a41ea837c34520dd55de0d395769fa7184c7e946a381fe1a8a7bcc0fd1ef106ce09a81b2aaf3132c1d350e586a243929edc06127b51f2602f87c8a46f08d491b53d380be4f4a876c675263e43b4168557784663452abac7b10ebe01ec00282cca46706ac83d84af20a221c400980032465339604b8ce4aae7012c847557186fe0df407b556f80ae41ac0b6556da0d652d2ab5c049011555a641f8660aacf1b5c37e556580ae11d2ab1c11f221955861ac930eaabf38946a381a91ce1557619d833906fa0c6aaadc32b08420fd28c9c0b723254f362a593cd0c3d5566026808eaaaf03c407986f4aaab1b3c79a86a48f8b3e0c7888dc70f8a3d0aaa9d5210701554604f80a30c1d553e0cb85db2a0e1762aa6c19707a553aea7194eaaa9706341e955498e2e1c640a355478e32498aa96d47d006e05740fb858b2a59032608780c8aa8b4a1430755438cd6191c23a4cf9835a069c67c55418e6a176aa9fc7950eb554f634a8720aa771824307922f04a203daa9cc7330d4153be399858329dd54de2aa8d44aa6b1924155866aa5d74bac18d5533848a4282a98c22d045204dc97654fda16253f2a97c03703ee5212a96c18f028d529e0fb81469da31cd47684dd79bae529a9dacf251ac20b9c7b24de3877a1c82677cde31a224ed4677552b891232eaa94c3fb1849477639891dca743027c05083f69edb4e841894effa14208a26dfc25707e536de6d48f6d1b7e0c947854da99b520c7c1938db69b5336a41918efeaa4f538c4dd55258a76189aa47c69f291e411aa54c1f9295126ee2c389baa8e7523ca395523a53a2512a90c35306b21b3aa8fc35306255476126819ca9d31914335805929d1504e1449184a4a7093409e819aa207093c8504f9d8062494a729c2e91f3932a66549413196537a61fe91029a032f5c1fd8c3499e734046ff8cf3035637a268ac1270309340668a8d01035a394a68ac1a7035234527e9c52d1fa5546e20c9262aa330d7418d5517889e13faa8ac3d3079e094c0ce55139a8e3e0c1748f42a8ff037ca3f5511a76e4bdaa87c193212a4a64a86c36105b9542e5b9860eaa130d9437c55078a8a1292a82ceef1ac23e7c744886d1ec9540e2d68ce4aa03428411354ff89fa4a3a8a9d153079953f601b94fb8b1e07e4a7b94f99762183aa7bc6090c1614040fc904aa9eb03dca79c61d03ea182a591c675164553c639994efa9c61c82781c03d00f92be61fe8af89a6b08cc3f54d1b9a6a346c7818ef49feb0f4c7f1c1410e4135967f18d651fe953b62da85bd209153ae39a91dca9d3191436991330cd5538e1c694e2a2df014c8b754e787661c82a72c5c5299f16e43904d35a99e34d2a71c38f006d538629d8568a9bf3e2c6a782e91e9d53761b182dca9b73df47e883e71d6950560309414977f308c1fd8bbea9b3155431854d79e863c441738d46a9ab07e430754d38c3e09a431354d1843e04f40ed54cf85d60b9469254cd8aaa12ca134c1f504d2089aa65c99b0c2a264aa64cd4b1f0e531e1748f46a98b1cd42c5838f0e41530e76e8d4b1cea3ea47c388931e8d53062c1803702c2168aa5fc3fb15f509661348258a12b1cd484a54b3a96630b2a5ec0c30a3d52ee0c983cca9731c7c1e7529d8be24a742f44a1d943e185450e4d359e5e3c0c69a54b7872a456a3bac0630ee952d602b8170a9670fec5e554b183324a6aa57c13902761c82a56c5a303ae08b29b6c26f26d952ae05b8228a953163c30554a78e4a32c2a52c3fb15f1527e5de93ab8aaa2eba771c64506121b3c36985430146526ca4f87191dc6529418486450da61b3c2a1949b293e1c6405180c308de247c27a833928fa409433493aa9dc7526c0fd8ee307ea40fc3f293ab0d4e4f228f6c41323d9529618494a38c8a1b4c367854326fd52860f983f4a93f028c1fb83f103e607ec20980f7005213fca4ec429123d526e05b837f066d52661a98380a8a351445e8548f8e621a728fcc5db23f217529f4c4dd27d24322a46c729181552060fd860ea8eb0c9c68b546f8882129aa09c4e318e5008e011941328414a9622c80368bfb1af495285fc9b1b19346c6546783f60fcaa30c7311b312b462008ad096eb41fc5ba5451a1122802a1dd07f17a1121e243865aa84f178494a5413a8a2509ca1d9413202150ee200943b20212b56574840115a951665b7945588022f2aa28cb8708022faa243c843090d214642886bea023404439f463f867e) (q (ReplayFast.packedGroup 6 0x1d6403d55d98a3a4932aebc23f1a29575608e833a944327fc1538a2095572aac0a98a78a5f7066c01882e2a0df043483746c18e660f5a2fec5fd09c61b0438692fa8bfb138c2fe55d38c961b3a396c30906220aca33cc72d0cf157467a38e7507463ea235fc3690d7d573e2dd9046ab9b113c3008506ab970f3c1e982531fea3ff40ce41758c1e05d4304527fa54249faae3c7210d4a4274ae355c9860a0fda8e3c01f238d571e1b083bf05b553aea758036aac31524ab04f0589ee3c12a19c5490a8248e26dfc2511b7d3bf6a7194329a47161ca8b41799dfa05e46914efd9dfa0ba41738f0c9dfb3bf41758f389d1708e411e8e8a99fb017402f806319f957162dc937aab870a1492555c1ab2a0bac21f55bf8afe56f639a81930bb50326393861520e1011e02380c89f431aac7d053578af24d5aadcd40d07ed56be02b816a9d1f1524ad74d91ab723a3c6c8477d8f5e1df2addc1370276182aab1c0a106be558aadcc2171b2152e638b94b89d3f026404b8e9ea5bf0a141e292de9e0f14cc78355b781f601fa8edc23502161dea7f7c35f06353d6e7898f8705ca3d1a6fccf5b1fae19d47f74d9d9b3a35ea6fac6f523b61bda6f7cd811bea08446ff4d9d9bf208446f74d919b3a083c6c84e8f842a3a3aadacb1f15ce0a9c56955b385360a7c5ed52f9a5f21c12acac03f2b2956c601f807cab5f0d9437a55ad9a8e06ac73855ab85d255d2ad4c2e105ba0eec84e55a7805e11daad2c03b0151568e0978184ab4304bc0f6430d8dda0c34367559fa65e0c4aacec5410c0a4dfa90ec24f07da487271bce3f095e38daacdc54126fd566633482b6ab2f19fc390559585d601eaac9c4b51b15564621c852b091d563e01d807cab1b14dc798551d803a5472ac5c3fb16b542b6128820299f309540d045b38b6633e46764897a766225a837c345215a41baa9fcd751ade1ee46b9551d806611daa5bc035006652daa24c529064e5122a69c1a71aed532e10880430155486e08d921aa92b0a341ad82daa7d73b1402580e121914f3e09e951ca77b01240b853b98a7e11242555275801e0054437523d899e1ac290fc60f0c1647062218bb0a2e314d4294862ca29714d437443ad80be01841d650ff89ee183a87bc135033d42661b182e0a10f182c3078541088647b4a4250778326078a7f5c105277a01fa7efc6150c5d0ade02c82b69ec7193424f86a09d671c6c305860f08a22ec274ec54109fd3a1e38f87190bb1219637e88650cb139e61368e53883210d2099c1330e71378627e860890a7162c2ed484387b209c421a46bf8c6e210c42986bf0cb5376e91e86bc9abf01649424d2f82ca4224a69480990ba202483649818cea3eba4bec3411cf125ee1cc859892db0c3c180802292c704348b6493d8442081249dc05d229524763459200923700f4094820f020607b4a9f807c92233a8c2559275006a0eec16f49038236019412b917091fb02841ad80f691f714ac21c848c91db12d490f48c3825208c40f64295862e0c4c14a86cc917b09048e048bb99e248fc43b481f8d9243da2d9c1ad035637822bec6450d9d06be7a183a31f4d055e082807e826324bc0988029117504c6014857d1386264c45e8131130206bc45281d10bce075c803887b102e262c9558155118a04c439383fb12e6242c07780eb0c4e532c0ab41afa00e21e440f872701de03ac31381a502fe17ac2d981af299652544cd45b38ae61604a6585b2917b401c43d8817026203bc075862700ce22ec4c088c30bce22940bf8e73299616040d748bb81d601a4012894f28d623ea3d4c64b24ed15f62be87a900ce01940f0955f11491ea62be806700ca1ea40ee825b1386264c803887b1106205c41d862f29964a8c836898a8f53019c03288a5086233ca2bec025003224bc2be8903114a05ac4e1899301de03ac313806707f6401c4b988831d8e20eca6593b9117a3a1a2bec9930292262c955881d1106264c80389c2859307ec9f542bd869a102a141c1270afa16ca014c8bb138624bc48888fd0052264c4cd88a50af2401c83f887903ce207c83b894f280a23ea014c8fd01de22ec0758627122224bc4e18723034a00a416485e9095a24ec48e81578e7a220c41d8879103e21ec414881700b6264c4c5899b11da4aac2ba905b1ffe44943168157057a16cc2d8810b046610e429581e712360a0c16087a8927700a439183d913264264461492991061ce2164c06700ca009400c82c9123a0f64ac5491d9276247449e42c980ca357c0348f6312c63ef47e784211ca623b2014c1a501de03ac313871701ba01ac034806700ca016c014802500324f2425685e708be3d8c7438d5f1fbe421c27f80c7040a3fac6ed8eb3013610e4295803b01f608e403e87590fce0a8441e848f0592433a47ec0ef117603ac3138911125e270c38b8929132625b44529007110620ec84b88fc92db4f242f392a312070594481496380d2019c7b183a31d0d257e3648500925322ec49489c2923b1c8c48e49298e46264c4c5891da7c61cf248dc06900ca34bc74e807d041e43fa488c92f11f622eca658613125e1c5c9438903880623120d7d00711061e440d7814d11fb231494388fb87f625ca0d7c1af07f609844b992871189230e03380650bd6262c955814902aa076c13888c4917b06ac31748bba79e22ec49487190e2e) (ReplayFast.packedGroup 6 0x35ecb7182dcadcf04746b6811919b606ac119809900ba04846bf80f9095e48cc2d695b11b061d643ae883d2d5a0d2c6bc96e58fca361ab71c0f90232336c08e8d6d2dba35c41478291006a038c25596e1ac763602b6fc5230a4a149c6be8d7b1b0658e49dc56dd835608cc17393f12db759346bb56d9834a06acb6bc19b1ad15b5619f831f2b815a3e2d285ad2d1d37ee120823d046e35a46b58d6d1bf64bec66d56d3acee4004b68c6851b095b3e31596cd8b9e360ab65cd7f2d9312fc6c256c78a5235fab62c2570d92472ab61d6911ae95b066bb90d51add5afe2638d84ad7b3b5c6c056bb8d6a0c6ab5cc5371aa15ade00882ccad6b019408c80f6ad670e741da83c51ad2534c86756b187ba083410156af846a0d0c41e56ad81320d2487856ab837a35da86fc341068e35d486f8d72ad5314f431356a785ce5a966bb83b91ae15a8e0df913aa59b456c96656a19aee0ee46b4569f8a921bd2b4ec25503395a6eb35938ead2b01346c084ad2cd6023ab18c0e30f4f36146c0966b0f4d4beeb4280631aea0434175803f00fe1d643f390cb25f635c41a0827b2cd20b2c6c3839d0a92150c6c18d7d262e23ec120823d0b4a35a495d8d6aa5f75a146ba810d05d600fc03f87610f0a1d643f385212d2a19b4b4c8d870a92150c6c18d7d013623ec2d285ad1ad236040df92fb279e0f146b58d79047658c2b4ccd7505d604341a286fb266e0dd4b4bc31f1ae55a568a78d7d0a860c846c35693822e4bd466d968505d600fcb445691884235dab47c1a31ad1240e29889031b055a361d19652ad170f7420f5689820e01fab43cd75085a35dab42c4af2d07336cb40d0331b0159fe18f82e506e92166b378d71050a043442c90ef106214cc03183210cda4cdc9948d7306c24cac6bc823f1ad20b7c407c3b91aed0c86257853310d2453c24983211afa185c4078d82acfb3b146b7567b8386406aae6c5412b9959e6a4a9677876a35da974d13f07ba0fb46b592dd1f32433c9748d83034a534c10690211ad959d621c8d7b09763682a04c099281159ce11782370466360c6b4853b0b7e189aaedc2d121ba432c00095daa05b40b46c2567185ca0ba46c28d6f19b659bc8168d7eacdf3614b348cdb1aee59046c0566d9b0259ae0ec8d76acd304341a782e9095e3c1aac6c5172b19240e29585251afa35fc0518902accf0d04030886f0ef243d413c828110620c746b986e3257241d435a83e9288d5996121823b1b0618146b548f98002003447c56638d063612b30c14129e1597e2118d76a6d7068c9b5813f0d1945363f28d79047634246b5480f8a4a203c42c87f921de20342478963086e0054284914c901f15040518069045e0d1437d85250dc61ad4b2f848f21de203c4b18509176234240198d6b047608c411c8d791ada35a41b083c501ee09d40cd565f886e41143028d6b047608c46bc91e5885635b28a6cd85068a1bec292959b1762181430086b51ad611ec11d82391ade35e46b4914d1ae219d417286e323ca0b328a6c3c50dcb59446bb4321801e0d1437d810d0a4a018c3bd914d0fc20c84372565da66e35ca426c2eb1add0c8621c843d001e043429280630a26200c42686c306420ddab2dc2532cb359540d096578b7e3602b2ad64f1aed586e1b2961b2a115946b288d6d232e04f46b5823b2ca7108c6bc5651846235ac929964f838a3602b26c4211af1592e2168d6cac9348ac6c25647894659162e18d80ac8707046bb564183b2418289ed377227a4ba29a4c681269158fe25c8d3c9b2302dc116492b9b2224aab1ec2eb1e4958ee2e085b70e4158e62e385cd213943f608190fcac6f0fec5a74a1ba446286ab1ac5d30e4158cea71929894a71cd42ec49ef93de58cc5298153149558ce0a6814f167127be4f789c902aa27b2b18c343127558be0d58186ac5b151cabd8697006a12aab15c1270f91586604c9618ac53015c0b9562795c20fec57956258472414486981850c2a07b2879d0f30ac1588e99b9333067158863f593d32c3f004c246561d9e263d1c1738d4aa8370fdc12783f0954b2754552815314e54e1e9c38d18a447488ca0d8a7aac371c743638d889fb706a47ed555b8c4a582c07b4e9383b2486a70fce1f19ea0ba47094df18286080a6f7c1191b4301340464d9582320242491c479006a0ada48cc57f286922de04f83d92ab622da48ac5590c6122ce48c88b3122a248c2718d949147228c6f74d958146027404f8da11be23a4c10b8d949be3028c04e809f1b4237c2b0cc3490f91585e44282aeac2b1c6438e869aac27029c28a5611a3d21b426cec4611069364e6c98d9c9d231c6474851ef8142027c8f7560f81460284369560b8146027cb05860cac1b168423c51db8fe2476ab05c0a301d2039404f911aac134a2c907851eac0f057c0c785e303c142b6019858d0c1e42b4304560584e205949595603ac020c147135601806e0804a4255ff87264bb2afec64500660c241c9927723be0fdc2a1820109fd57ee05080a323bd57e61848cff2bef0ce408980c6abeb4cdc67b86ceabe7150c8df55f1a25e2182af7c4f10d9957b60938241030940e63029038859f09ec17382ceabd72adc1518a48934314544d08660abd307eca0255e78ab21452af2c6d724ed146628c81152bc714dc2b555e186124ad2aefc3410599577600a82ccabb7))))) (q (q (q (ReplayFast.packedGroup 6 0x278c1238d6d020609346b582531af201dc06f80f100f61d643b091050f0a47d416d949504f20a146b98d6f1cae0be46ba831d070147d640789e2a1cb278c07880eb01ca00fc6b7828505ba0b6c39983c3032a4b324f1d67913c54366b3b8d7893c743946c38d6919b61f7486c89e2a1cb47d406f801f21ca4324b3596a6a1cb43946b490d9a1b23602872c285051a35cc14780771ada09141248d6b07f235e46bb83e7085a43866b98d6f1aea0ccc18f8ac693c735b41248d79048a35ac07889e305b647d41ce8d87219e1e343ef90e493c735b41248d79048a35ac03b828f051a35cc1fc83e704da278a86cccdb00ee040c0d590d91b0e47d4142828d1ade35cc01f807b0eb21d8415087852d5243846bc56a9845e093cb5492dd0309436666d971921b200fc99ad7131add43660d5807721b2040c11796d100f6002c99a56d18fba017403b822f020643648ab90d71ad60d441278d78ad4f4524b40957b87b2077a8a4c0f105b6037c00f96a680ef037c078957b1ad2452403b96d105b6007cb7dd64321915b46abd96a0a29355ec6b480df01e206948a48cdb2192007c40782daa29355ec6b480f10fba361c6bb914907723b12abdc0f12da20e74b3c8cdb00ee1f740d580791b0e35b48a4824504960a1499492dd1b0655ec3368d7b117a16b4298878f0fe2124ab68c0df01e20b6c00f82852da206948648cdb0fba45246c356d181e20b6c00f80df00ee5a9eb3690c8acf3361406f9026922314cc6c3407781e2336c03b932905c235bcb5396791ad101de6c28cdb00ba08bc06f80f10cda1a1434586891b0e35ec29980771ad2094c12682471af235ac6b68351012e040c3b987790f7620c4373891105b6525413c8d7305f20c741b783811ae9244607580e505ae5a9c1e18195259a35ba03bcd850d0a361c3458d7b0a66336cb6880771b06095c1258910ada303c416d82851ade59e666d8d7705d635d42168421122324446b640779af616b46c3866d045e0e740c3878f0fe25c5c24a8077001e004c3e48351069659e46bc51f581e24546b6882dca1c3395c87051499ade0bac870cd8523ea35d23eecd8121c21f746b650e19b0a069407881ab1ad235dc8708d7107720b840cf82db0d1216e484e50e181e60694b8d8d85035635a48a48d7b020608bc02e82531af20d441268d6b012e43c43d790ef21c245442d295dd899e17ba8a8cf8f092a01e4aee51498b86493a870c66d0cea45446bd47ddae36361402e8247048a092c1248d691ad6360c6bc87dd1aee35c487096fb06a2025c11780f30ef6222c3f085a50b5a1b9c6bd866d22915c6e6c097198a6614d4294852f1af6360c6bf8d7d097a573a3eec1ab1ada35dc6c0805f0fba5bee08296faae2f16b424947dd849235e41a8824b1b0614d41228d6b012e08bc07880d90ef61f743f08d8521c21b9c33682e1266e0e748d08d72a1c303cc06f842d1aea1beca2f8d7ea1b30e74a4a8d730696026407882db050a35bc00f82e101be35dc86c90c903b2360286cccdb21b23614299868b1af5244666d80f112220e747628d771ade0bac2178d749223361466d81031af203cc07897131ade0bac6ba8d7723ea361c1a897171af61a2c16e9337122235cc2d296390132360c29a90e0a3eb037c34291f5266e0ce2b8bc22f06a214ccb8b85ad1b0609446b592dd012e1f22b8bd3d321c20264b8ac00f1ae612543369336ae273614b88c28525a15c3ea4a80991ae55b761ce82da8e87041c49d4181851a35cc04c82851ade35a4b8783610b5a360c12b85a504f219b403696a91b0e14cc3a196dd1afa06046bf92f5024235b46ba82eb21b15b7616b828d051e0d8412b947f0c0a36223a1cd6f1ad236042d68d8304f200b4013801f01ee14ec2a08d7f1afa060466d966b2191060621c8063007e453c3a187e903021d12b54d6d1051a35cc1428d6f0b4a00d401680272e1a35ec2d68d830a9240fc12b96dd1f125aa4091570f851a35cc1428d6f0b4a00d401680270696361cb85903f1b0616b46bd86972e1b151c255570b8696361c19f8d752da25b72b84c253034559e6b3c8d72ae0f52546b95705ad02046402690c9011a450c08c83d92191067e16d8031033d5c0e08e917eae0301a41e1872122b605042c18590adff10e424756fd809a4322b7dc42d1ae94cae33696f71afe0d6c6b983551aea0d8c6c3805f067a03d4070932b2d5a20c487786e90d7236146be868b1af6124cb7cc4ad1aa15bde1ad8d7301320d546ba83631b0e017c19e810d0a521bec9ac56479b0e1bec294810d0cda0cf407a85a5093a591c6b4805f047e5bc46b8835b1ae64cac41886e6adeb360cb79c5bb1b015bc611f805f07464ec487890fb0f5e004416953b1801600349d8505d8df6043419e836106ba35c46b9966f2ce235bc874905d2cfd591e24f9646addf0cf41aa83571ae235e414083a32ddb0b4c3c59376a3a71bec8e956eb9b0e038429485330a6a35fc6bd8d83093a40aab74d04f1b095b9e6b496e3878a35e2b6fc6271b054dae1e281a31fc704fc7f150b98232336c01f81211afe03e406f80d70a46149429385291afa35ec6c18d870892173ca3193b9095a4dac34b839d2d4e35c416590b900fd5b7608c8cdb023a35b40908d7f01f20384b6e8d712dc65b7c16e56e381f2046466d811d1ada5b746b880e12dce) (ReplayFast.packedGroup 6 0x36123ffc6f7073d1efe30585068f635c34b9096348e9f173cb86472d873e0e9409e8d6b047643646b88061012e050409f86f5006603643a78d830e5a14942918d7b1afa173c34693b88e5b00cc09f8141073e04f46b5823b012e1bd486c8d7100c20e9406c802b004a01dc29080f70e9e360c3d88407006235fc8b9811b1aea336c174872d1af614ac6be86f70cda43a46b986c92d891d3e29385311af61cb634696cb27150e96012802b00ee03e44f180f70a7a35fa1cfc13d1ad608ec20390d91ae204fc37a8125004a00ac01880771b0e0e7c07c89e301ee35fc29c853b0a6e35ec6c18d7d0cea17d46c083a510b61ffc8a5888d087b1ad4b628d72874b278c6bf853b1b0614dc6be85f521a607b410682631e2e35b21cfcd87027a35ac11d90d91ae2018404b86f52dbe5c943bc90f1216a43bc39685a5031e59146bd86751f1e12542568015087a10ec43782d3074a0e7caac874f19b621e403c8739144d1cb609e8d6b012e1bd411d90d91ae20184b928779106242d4019872d1b061efc33a971b1af51efe20390d91ae204fc09e86f5006201dc8a586b52d8a35cc724839d0f7e0682396d7250066480c6bd8d770e5a593c67c472da1b235c433a8061027a35ac04b86f504761de485a8407028204fc00e8031073a0ef472482d321ba1c846b9827b2ce24e5c6b78d750c8a1cb49845725827e04f429a85330a5e360c6bd8d7d20ca4ee2b6fcd8721b235c4030813d00ee19b4b9287310e6606843df97270a4214d4b6f57278d6a19b46c38d6b0476025c37a877910621ba282fd43300ee189a3dfc13d1ad608ec20390d91ae2018409f86f500625b146b9828107ce1efc17c82fd1aee0c7435c81c11afa336c82f940905ce3e746b757258cda361c09e8d6b0476101c86c8d7100c2050409f86f5003a00c4390864b0c865b146b983f905020f9c3df82f905fa0c7435c8d7d20be50241598d6f053e30e282fc13f027a00cc012802b00ee148429a85290a6614046c18d7f1af6158c83291d08f7f025c37a81250f7e1eec869877303de14cc29785f31af6417c6be56c587e60c6a86cc80f21b11a6634886990e415aee27683dd2d755a5633f8d84aa7b00c416e50d980620b6a37ac6f5067a00c486c82daa1bf3e646be50d98dea437c6c3835121b14546257969519b5441e1c7813d078a0fca86fc6f5067a00c48a84d3b8d1e54f237ac33d1ae20d3c6c390df0dea35c41a38d73069a35e488383ed006600ac012801d28fa437c1a78d87006201dc3638d3b1b0618a42c592130ba2051a314d6c50b1e18a269dcd71069a35e41a08d750056437c0128f8d1ada34ecb82c62b1afd441e6b883411aea01dc015833d21be0d346bc802501ee0d1c6b9803106fe41d286fc0251ae234ec6bf83411aea0d346bc834f1b0e15246c184272e0934ee1a78d8700ee14f486f4d05867a184c03b8d05076e441c6b581a1024a16942e18d7b095e34ec6be88fb0fd21e54b45d68b1f3134ee883803300ee0edc0d08d051a765c8e2108d74ae43150c36293189a770d1419f8d871a7635cab8fc4231ad95c761219651076e35e2b70d71d051e0a44b70571d806a5c6e253971389723612b82c62b1ad95b4625f91d0ad5304842b756a787465b6aa20c38d2882513ab43c34f0b5a19d4b7656798a5214cc2978d7f1af635f40518872acbb08fc3ae805f13c65ab46b987590fce05dc0058013107a0d341a18d711aea597466d93370cda1a5c4348d7aacbb5c14a4a562d847e017c4f181ab2b8a33dc3ac875d0fce0a84b1781830b4a002c00993d31b0e58b46bd852510d25ab4336965c99ef278c8ad807d095a12bc6bd8d851b0233dc345963b094d571611f805f13c600040038003007e060c6b7878f0f124ccc3f8866d10d235ec34b8d8727a714a41a890f082af0ba40ab4de3871e05046f1510d86b244328fad3d3091939a622085452de6128a69ecd79084a35da3eed0b51c9101deb3c8e69095a47d46bf89e32b8a35ec03b8d7101e636046c29201249e3b5c33686830b4a170c6c18d871ad234f43ee834f2de233946bc824f1ad539a68fa8d7f2b8a35ec73492258a52148c6c38d7d089258fc6c24e699b0239a466d966b2d4e39a6b438d6d23ea35fc4f180771ae25aa404b8001001635ac126824f1ad235e40d58e6924495aa66c295c51af603ccb548d870d064802b54d1f51afe278cb5495c51af601dc6b88061045e03cc3ee834f21e21dc43ae82e700fa35bc01c8003088212e433484a3234a169494a87eb0b8635a2b43d1f51afe278cb5480771ae208bcb4082450492336c6b58d79012e0d343b882e92d0d278e083810b13c55aa633695c51af603ccb41d2011b0957168fa8d7f2b8a35a41238d6d04aa18ac6c155c5a3ea35fc29280771ae208bc6c095c51ada042cb4185ad1b06095c1288d791ad64b741a683a3012e1f240d281ab2d4f336c26880df01215a0e8fa8d7f2b8a35b4292810b246659e6b3c8cdaab8b47d46bf852500ee35c4b4082450496092466d8d6b1b0635e408385ad111534f62988d7b0a6a14b46c38d7d089234f28facd8501e6037ca2f8d80897b12f42b7514981e6037c2b750e5a65e0c6a72bc109020a278eb418d6c833f0414aca407793c601dc66d880f229101de4f180f100ee06943ee8d811b0e35dc1dc82e1033e1a54ae24077a1ca)) (q (ReplayFast.packedGroup 6 0x1ebc3dd879521e20bf40f7852b0d6a1362263c1bd1b0e050409f885a837b0f8c1cf813d1ad6025c0a0813f0dea131c6ba83550f7e06f4b248cdb1aee361443a904d1af521d66b880610a661dcc3ffc1032c9506f63df87ad073e131c6ba83551ae2018409e8d6b06ae35e41a98d7307ce0a0409f83f907c6025c37a97250ee61ffc6bd8675055259246bb8cdb020601d46b681bd14091ffe1cf84c71aea0d546b8806107c604f46b580970dea1efcb92877313c635fc07a80332d9212923dfc13d1ad60e7c2638d7506ae35e41a98d7307ce0d546b8828107c603d437a812500661eec3ca82fd03de1ad435c84d98be6141c6be44c7898e35c4018813f028236146bb83b905be1a24acb44c7873e038400e84c705d259c466d8d7b10ea3612263ce5707c60e7c07a813d1ad6025c01984c71b0614d426c8cdb0c2235ec3df866d2d7e12923dfc6111af6395c0708cdf1ade5afc8bc46119cae19d466f8d6f2cde40b46bf44d987c6018409e8d6b012e1bd487890ef0ef242d403b84d91af619d415490dd002a00141ce849521ae16940d281a089b30f8c09e8d6b012e1bd41cf80f5028204fc01984d90b9f12b4b7444d9944e1dc2263c4c70a5214cc6bf88ed1af5131e0308e5707c60e7c09e8d6b012e050409f86f5006600743bc8785216a131c6bc85cf19b65a046b68f770df636146bf966d09b1173e1f1813d1ad6025c37a839f01ea00cc03b85cf1af619d486e839d2cb1173e2e784ab094619b42568770898f03d41ae8d7305020aa42638d7a87c70e7c07a80e1027a35ac0a0813f0dea00cc012802b019a08f4118823b1b0635b46bc903f2d023e341b08d8719b635d46b882e9098e35ec7839669095a15bc6bf439f827a35ac0a0813f00660f8c3df8d7b073e08f46c184c78b9e12ac8268d84873f00ac012807707c603dc3ff8d6d25ea18446c397031aea1bec29484c701f20e7c6bc90d91ae204f46b58097162e599a3ffc7bf1af618446c3802b004a01dc01987ff0a6a14a46c18d7f0b9e47442b19040962f1efc6bd83e3144f19b4b4147ff827a35ac11883e30f7e35ec3ff8d7d027e00cc513866d277212946c29065097e5c146c14a27a1b235c4030813d1ad6025c37a802b004a01dc1f180f701f2036486987bf1af61ffc6be84c7073e35e40a0813f024a00cc86e9409073a35cc20f83dd03de17cc28386cb0e42174c6c2868709551efe3ff8d7d0c22361c263802b004a01dc1f180f701f20e7c6bc90d91ae2018409e8d6b012e050437a80330cea14cc58b8d6d04621de451388310f7e1ad43744b1781f25a0497a96851e0e336a58ac0d9105e18623ffc6111b0e14bc015802500ee0f8c07b80f9073e35e486c8d7100c204f46b58097027e1bd40928b151af61ffc0cb9065083e360c1ee823d218e3e623ffcb151af618446c3852f09be131c015802500ee0f8c07b80f9073e35e486c8d71027a35ac0a086f5024a00cc255866d0ffe472c6c14b158c22361c86c8d710cea131c015802500ee0f8c07b80f9073e35e486c8d71027a35ac37a81250a561ffc6c18a27046235b4b4092f52d0a0a9466d4a27812e43741ce965a8fff018404b823d21ba03641ce90d32d15131e1f1839f1af243646b88141027e00cc6c287ff1af6413c263872c8fff0e7c6bc90d91ae2184478b8d868c230f8c6c28141027e4d2437b43e3873e35e486c8d7100c204f46b580970dea04942908b150ffe35cc3088a271af63c5c1f14a278c2243646b88b150ffe35cc29080e3073e35e4030813d1ad6025c37a85450a7e151c6c18d7d1b0e08f42fa877b10023dacb3a872d99b60ba4b614611a1b235c458a87ff1ae604f46b58141144e35ec2a2853f0a8e360c3088d7d1b0e08f42fa86b90e5a2c5a513d19b1afe43646b88b150ffe35cc2908061027a35ac04b86f5024a289c1f1cd870a92150c6c18d7d047a036486983e31f31289e1408521027a35ac37a801d055219d43da94090fe208f45138d83087215046be519b962a1ffc6b9852101c60e7c6bc90d91ae204f46b586f5005614e48cd853b1af6361c6c18675047a502258ac39f1af243646b8813d0282278c1d28d7f1b0e14e429d85371af6184478b8b1519b604140818d75084e35b258acd6b13c635fc29b8d7d0a76360c2fa85391b0e5a046b681091aea2c54915869e962b35c44f18d7f0a7235ec33a8b148fff0e7c6bc87ff1aee0edcb2847ff8a420e7c6bc90d91ae2018409e8d6b012e1bd400e80d90ef243c43bd90d3216a43bc400843d1b0e1ffc29f85371af635fc33a8a27002a0aa478bd6712d85289e29080e3091e21a42568cdb2c86022a3ffc13d1ad6025c37a852121b235c403080d921a61dec400843d1b0e43c487780e3073e35e4092801d006235f4396831b07ba3e646c185450a7635ec6bf86750872453c2478cdb095a596c0c6808a8e5b35f46c38521012e1bd4030877b100243c4877877910621ad4947872d0bea360c2a2853b1af635fc33a84390dc6123c2ab84e88e5b1484019801d09da13ac21c85091af65c4c23b443d8a42049401885470a92150c6bd8d831afa17d47cc84392d750e7e86c8d7100c204f46b58097027e1bd40928031080e08ec1cf83a50e5a434c3ff85210a8e15242a1877b1af6360c6be88010bea3e6421c83e7087a13b23ffc39f028204fc3ff885ba692) (q (ReplayFast.packedGroup 6 0xaa61cf8d71037a35a411c8097059e35ec37a86750a660aa42428d751cae18443ff8cdb074628146bc4485855203d41678d7b073e35c433a81bd1ad208e4092807706a60d5c6b98d7905025bbc1f383a32d0e16944448d830f5a1e5424281ee85530b3c6bd839f1ae219d40de8d690552395c26096a71ae90aa61678d7b0a660e7c6b88675037a35a411c809700be1bd43bc877b216a1fc43ff88f91aea59c430882a919b60054002849502fe435a47cc1bd1ad20e7c6b896a70ffd216e1d1964c8fff0b3c6bd8533037a35a411c86f5012e017c3bd87f10ef242d41cf8d710cea04943e490dd05a659c400a827b1aea123c6b784ad00f240a466d44c1859e35ec0de8d69024a0094015807701f2278c07b8d7f0a7614dc6c190151af90e7e01884c1073e395c4fd8d74873f079c26087ff0062216c1ad83611ae635e41cf84c690b71304a9e47ff859e35ec0de8025005600c403b85210a6614c46c38d8306c60b8c07b838f028e163c3e3c58b28fd130601884c106c21ec6b3b82da898306f40f39549006236142608e571aea4464915838f07a21ffc66d44c1837a35a43368d791b0a1a146c3867f09820b3c6bd853304721bd404b812521f616942d68d83098e35cc3b883dd20be44fa3b8c1bd1ad2025c11c86f500be48d2263c1bd1ad2025c11c86f500be1de43ef91a089830b3c6bd8d870a6606f46b48239012e017c37a8125006600c403b839d09b235d472b82db292a1dcc3bd80f51ae61e543f883e703de17cc36785071afa10e47cc8495236e360a167c2cf037a35a442d8d71074635e46bb84c104665c7a260c1bd1ad20b3c42d8d711aee0e8c6bc9723037a35a41678d77074635e43d88cdb0982131c33686f5024a00cc72b82e90f8e151c2118d6d035655d482881850b4a128c25688f90ee11f1e37a84c1098e19b43d88cdb05d206f46b482cf074635e45028d871b0a1f1c26386870cfa361c167839d00660074012802b006201dc37d8d7f2da2484c20f47c79cae599c1bc800d28061f1a502c35706ba35d46b98e5705d2502242dc7bf098d1ec6b5f81bd00660074734808d011e038c25190570b1659ac2ec44c18982216c6bc44c18f62336c06a84c70cda0b3c1ce81bd1ad200cc01883a31ae21a5c16d96eb2dee13046bf485b8f62336c29084c700660094015807710b603dc1b296eb1b0e1304b63485bad7e046c7348d7f0a4e360a3d8c2cf073a06f46b48031140a216c6c081ab2e3235dc6b68d871ea61ec2502c4c7059e06f46b48d850d1635c41d182e911db5b0c6bc485b91da034406a8521098e19b40de8d690dea04940198081095a128c2d2818520a255d442d48ed898e23b46bf85292cc6361a476c0330a42049406a81bd1ad21d6415081850b4a5b2425148759af24b8c6b94873837a35a4012802b00ee47ac0908d7922ba0e8c6b844c78066131cb8984a48f635a346b844c7859e0e740de8d690dea049400e803101ea038c29085450a7e14e41718d831afa35fc6b882410136278c1d18d791aee131c3f581a52e26022c2118cdb035635b2263c0330b4a5c6a167c1bd1ad21bd40928033098e14842a2853f0a72360c6be8d7f0482026c4f190fb0b4a360416784b7094d0b3e26385451b0606f46b48521048214e46bf89e3024a1bd429f8d7d01361f240d2805f0ef242d4071801d0cda126c0458cdb1b0a1a2c6b88e4905a20b3c6b982e91ade36d46ba44c7803a5c4c3d88d7f098e4f0466d44c7898e35d401997130946162c2d284a5037a35a409288730b76360c120818920a221d40d58d77086235b243ace570cda06f46b486f52b5635c434c86970286361c6b5853519c921ce01997130946162c82b81bd2de6176242dcd710f7f1a2c6c244c78f6235fc0199713094a128c012802b00ee131c0908873221a5baa3d8c0332e26128cb7a89e300665c4c252866d0946162c2d281bd1ad21bd409282410a4e43ec04b93b11ad635c40a186988f3724746c245cf8b9e01fa3c5c2e902ae173e00282ca898f06f46b4805f0dea049401985cf06aa0d5c1a98d711af235cc11f8099098e43c44f18d7f2d92128c25285a50cda4d9c332c78b1c91173e0de8d690dea04940198025005601dc07b96b501f2047466d8d6d035608cc0c187c920a2025c000875f1ad601f40a181450b9d13661aa80312db9131e3c487af031246c472443e3a1f60e7e1ce82de85f31e6c3ef83a3234106f637a8125006604f409f81411ad6025c1cf83e3037a361c1ac836506be0d8c6ba8d791ae635c472b83e700c2131c17c8d7b0e9e360c3d88d7d1f3214b486342f99aee593c1cf81bd1b0e0d8c6b884d906be35cc00e80e106b235d43df9161073a01dc0d0839f037a361c1b18d7106be35cc14086f5003a03841ac8d750f7e3614030813d1ad60d946bc83e71cae04fc1fc83e3012e0504092803121c2216c0f7879b21a61f0406c82f90a620c746c182b30ba2199242dc39f037a361c1b18d7106b235d437a80611cae0f8c09e8d6b012e17cc42d87730a5614946be90191afd216e1cf81bd1b0e0d641b2813f027a0d7c1fc8d6b1af235cc1f3801d01c235d41b18d710f7e43841408d8500621eec9d682f88f7f0ba4b7d8cda89b30e7c0de8d8706c635c4030813d1ad60d946bc835f1ae60f9c14083591aea395c1f180f5012e1bd409280330f5a) (ReplayFast.packedGroup 6 0x6f46b4805f024a007415f874500de475c66d485b837a35a437a81250f92069402f90f10f5e43bc1f18d71059e35ec86e82d3002a09ec6c2848f1ade01e43ffd06119b51f1e1e383e31ae20e7c6c182a91ad60b3c6bd81bd1ad2017c37a8125004a19d426c90f10f92437487787af034a59c41698d75002a09ec8c1848f1ade35fc257906319b513661cf8d83055235ac012802b00ee026c6be85410c0a51fc07b43c7873e360c1548d6b00ee03d426c809b078e35f226cc4d91aea03841f18d71037a35a402f86f5024a007487887c90f5e06943e38d8706be35cc8b082e92192336a3e3c2cf1af61bd433a967105a113661f18d71059e35ec0de8d6900be1bd41ac83531b0e35cc33a8099216639221f1c39f1b0606f46b4805f0dea01dc26c80f506b60d841aa83631ae635e46ba8d87013208fc72b877b100219948db83e3037a35a426c83551aea395c1b08d79047e4caa1f1c39f1b0613641ad8d7306c6361c04c86f506aa35d472b81bd1ad2017c1b08d79047e1dec400866501ea04940188077236e0f8a332c2a91ad60b3c6bd85f30c0a22346be44d9855235ac0a28033003a0094015803105b60b74b4a94f0898315247c444858a8240e21e3c6050c410e96012802b00ee03e44f180f70a7635fa1cfc031073e35c41d283612dba0e7c6b883a506c206f46b48241059e35ec2d682a91ad605140a186f5024a00c445e878f0fe2121487d80990136003c6b98d7d092a0fb4336913f05c61b2c1e38720890b00c426043a5873e35c40188d79074a121472b8d7506aa1306260866d05b912166bc8485059e35ec09281bd1ad20e9445e878f0fe21e241cf8d71048216b41548d6b0286017c37a803121f65ab40078d73092a0d6c33682e325322652242c2cf1af604940de8d69074a22f43c787f10f120e7c6b882410b5a017c37a848521f65ab4b8a4485855235ac0a28e571aea0d54ad4866d09810e961cf8d7109b235d472b839d037a35a412082cf1af616b401882df26560b6a1cfc39f1aea0b3c6bd83a51b0e19d424282cf1af606f46b4812506a60d5c6b98d790746199445e4485837a35a424296a7098112161678d7b074a361c33a839f1aea06f46b485ad0dea5bc4b6d43a5873e35d40de8d6904820b3c6bd85ad0dea04941ac83a5087a43ec24283a31ada18462138d78887b0aa46b580330062026404d8d73087a35f2242c39f1aea0d641d281bd1ad209041678d7b0b5a1bd409287eb21f6216ca69439f837a35a412082cf1af616b437a8125003a395c1cf8cdb2d0235b43088d87090a1fac314c1a523ae3602242c0310132026c6b98d7d090a1b247f746119cae06f46b48241059e35ec2d686f5098f19d4b3882f8890b0aa46b582cf1af606f46b4812507ba0fb46bc83a3117a462c91d439f9cae06f46b48241059e35ec2d682a91ad61bd4019803105d20be433a8d87073e026404d8d731afa0d7c21ec5430d920c6c1008506873f06f46b486f5048235dc1678d7b0b5a04943f590fb03560e8cb298d6c85f3496c93a849485530b3c6bd81bd1ad2017c37a809704720e7c6b886291aea121472b866d0552360c2d685312a061dec0d287f12e2e1254256801510de0ba4aac8cda855310f46bc802b0c5235d417c802500ee395c30880f70552361c1cf8d71037a079c1678d7b1ad200cc00e87c70a5614944818d7d25ea336c6b6886d073a207c26347c7887a35e401586291aea0be401280771cae184407b81bd1ad208e404b81e700be1bd40928033003a1dcc3ca87ff073a107c1ee947d03de051c2f987c68fff025c1cf8d71037a35a411c86291aea395c242866d19be35bc37a8d7721ba0ba46c0877199b659046c2443d8c5235d41cf8d71037a35a41d1843c8c530aa46c3839f1ae206f46b48239012e0b3c6bd86f5024a0094015807706b20e9430880f72d6a04740908cdb1ada35fc0d585251aee216c3e446118552361c0de8d690472025c1678d7b00be1bd429085430a9214f43bd8d7d1b0635fc3f88628890b0aa46c381bd1ad208e404b82cf1af6017c37a8d751cae18443bd87f1090a150c2a4853d1afa360c6bf8629887216b48a8848c890b35d40de8d69073e35c424283a31af20e7417c81e700660074012802b00ee131c0de8d6900ee079caa482a91b0e35d417c8485073a0e7c6b883a31af218a46c1802b004a03dc72b82390dea025c02f86110ee61e5409280772706107c36483dd21bd18a6015802501ee00cc00e80312706586c20f947d242618a41fb4611837a35a41cf8d71090a0e8c6bc839d1aea0be41548d8703ce0b3c6bd8033003a009401580770a4214ac07b8d7d27061b24263c41f28fa3622242cd7505f20e7c6b882cf1af606f46b48025005601dc21e8d79090a1484292890301ee4bd466d886d1ad912166ba8e570552361c0de8d690472025c1678d7b0dea049403b90fb0b4a16b46c185490c4d10f617c8e570552361c1cf8d71037a35a411c8097059e35ec02f86f5004a00ac0188077090a1dcc44584c70ee21e543fd85a50b5a35cc1ee8d83087a0c6c07b86b50d9235f421c84ed0be651fa242c2cf1af606f46b48025005601dc290852501ee35fc08d92f519b6224c6b642f99cae0aa46c3839f1ae206f46b48239059e35ec092807706ca0d7c6bc8d7307460f9c17c84c703de14c42f9910b1b05)))) (q (q (ReplayFast.packedGroup 6 0x136e1a290f089835a6c6c043e39af6038c6b883e31ade16ac6c396690f4e336a1f1c34100c6278c29080e300de01dcb378d870a8615246be8d83013610e48a883e30ef220f487890b50eb243bc6c2848d2d1e0e746c085cf09b6336a1f1c06f00ee08dc1208d6d1ad25a041f18cdb11f61fbc3f890b50ec602042e781a5098116ae1a083690a8635f42a48d8322a2026c4f1852101ea01dcb188cdb007e4bec49d85a7846e35b21f2c3691b0e150c6be85491b06454421c809b04f2018c4f1852100de01dc15d8285051a35bc6b9833f063e1ec43bc90f10c7e1f0487792c1091a123c35d968f0b56169c2d691651ad20f94b7147b181ea01dc6fd87718482090cb7346f58a8a1e6a374c1ab2d4119963328eac8cf742f46c14665823a35b40908d7f0c5335dc1ce83b9076a0eec1d88d692c5a35e2310d6d51ae513061ce819a891707140ce819b0b721714a7341bd8916046c66d81bd1aea361429e8d77098218846b882e9068235b472b806f00ee18a4336867b0d02360426a86b30cd235bc13d82cd21961d64aca81a503565b646b483b3299e0672314c48b0a7a038437b462181c21a1437b448b89163612308c53d0add136608f853d28bd130608f848b8a7a132c2b7443d888258fa1f1c06f00ee1694b55819c874b0d543d8439f86c20e946b9839f1af60f1e34596e105b90e963c982a10a5e1b5c26f80a1292a4cdc1ce83b5078a48e41d28d6901f24ba21d2c36100d21f9c04d80770cda1a2c33f86891af6018c21c8495107a123c2d2936b1ad2221c1198d831ada5a149228d7e873f0d843fc91050a5e1ae41cf92c11ade0e94994439f8a5e1f8c35c888d0be61fe46ba839f074b19b4374439f8d720d84150910500de01dc75682dd04f20bf41ee90a1084e35acb598d6c859f42846b542bf846e4c5a0c4c121221903466b68cdb01a20624154cd75037b10bc6bb40d1837a01dc068835922e506f6037802d003600bc0518d7d1b0a14ac6bd8683097e4e320c4c18900ee01a40358d711af621b4449852b073a35e46be8d09083e4b746b583dd037903466b68cdb1aea0aa46b882bf1af203441ce8d6d19b6062406a852100ee189c31282cf0b4a1cd42f9858725ba35acb17909d0f0e1e343ca87df03de46841ee8d7306361b1c4dd83b11aed034666d81890356034406b8ec51b0a35bc34295c120025a5a167c52100ee0b3c31342bf9ada336c1548d710a4201dc0c48627057e0b3e6848d7d0a5635ec34b963905b90afe03b818925ba35ac0de83dd2cee107a154c8931a7906f606a85210c4e393c2d285f3138221c20c4c36306ca35c44498d7880df0b3c6bd82a91ad601bc298852b1b0634246be406f855235ac0de8d690dea0494012802b00ee0e7c6c1806f03120afc6c3843d0a9203dc1d28d7f25ea460c08d8d6d1aea336c0d58782874b0e941e38d6c874b122c0c482bf1b0e10f41cf8d83074a01bc1f18d71059e35ec0de8d6900be1bd4012802b2d025584b428cdb1aea470c26087ef0fe242d43b1878b02f60202260c2cf1af60f8c6b896850056009415f8d87073e360cab08d7509165a0466d897d0cda06f46b486f500be01bc0c483a5087a470c47d914d1af9122e15f8d8707c635c41cf8d83004a00ac1e38d6d2d02558466d82e91ae90f1e0c482bf1b0e10f41cf8d83074a01bc1678d7b037a35a437a8125003a08cc91987eb0c52336a15fc39f1b0606241d2806f055235ac1678d7b037a35a437a8125003a00940158077057e35d48c18d7f078e35b4119923319b65ad408c8541219235f40d2809b0fd50f1e0c4839f1b060afc6ba806f037a35a41f18d71074a1bd41678d7b0cea5bc430842bf859e35ec1f18d710cea0e7c6c18189074a01bc0de8d690dea0094015967105f208cc6b69681248a336cb348d7e831301bc1f18d71059e35ec0de8d690dea0afc0c483c71b0e19d4b788d7906ae0d746ba8d732ce241748748d7f0f6a1fc498f92e0831303d403783e31ae20e7c6c182cf1af606f46b48125019a278c72b8d7f1aea21cc1ac83530312361c6b9878d0cea1f721e3c06f07c635c40de8d690dea04941b2835f1af235cc11f83a322d50afe03783e31ae20e7c6c182a91ad606f46b486f5024a18146be809b057e0f1c6c383651af208fc8ac43c7857e0aa46b5839f1b0618146be85f300de0f8c6b882cf1af606f46b486f50cea5bc49928d790d720d746b942bf81ea01bc1cf8d83037a35a409280cd13c6395c6bf8d7510e60d641a981891b0e35cc3c387fb0cc901be1f18d71073e360c1678d7b00ee169403789e31cae0e946bf8d7501ea21cc1ac83530c42361c6b986751c924fcc332406f859e35ec0de8d690b4a0f8c6b8839f1b060094015806f046608fc6b68d792d02130466d8d87057e49146bf9669084e35d215fc0f51f1101be1f18d71059e35ec0378d79057e0d5c1ae83651aea35cc6c38099050219d4b38939c857f169426c83e31ae235dc0378d79059e35ec6c0839f1b060afc1e3972319be0ba43b88d6e878f0f8c6b882a91ad606f46b4805f0dea00c4a04886f1ae609ec1f692b91ade4c2418e90af1ae90afe33686752dc901be1678d7b037a35a46c085a507c635c402f86f5024a0e8c1e387c71b0e10f487887730f921d743d781a510b612242458d8500de36f42e787ff1add01be0d283e31ae2) (q (ReplayFast.packedGroup 6 0x6f46bf86fb25c635cc17e83411cae0de43ac876121961e1487483752cfe19b418e8d6f214a12aa168c2fd02fa35ec154807f1ae20d042608cdb05d201bc03b81a3033a0e740d283790eb2432c168866d23690de617e817d1af6130466d82a900fe35c41748e57010212b422084a285fb05f46bd964502fa35ec0f48d6904825bd20f4c17d1af6110417e8d73014206f46bf817d1af601ac154807703d20de425292e301ee128c6bc835f2c8d0de62608cdb00ba0aa472b807f1ae20d040be8d7b0a7e35f417485451b064c5c3e181bd1afe151c95f8d8685fb06f46bf839f02fa35ec154807f1ae20d042608cdb05d2395c02e8099281219b422081e9271641bc6c341e982fa5c4c6bd41bd837a05f46bd81e90cda188a167c2331ad907a61f18d7d1b0e05f46bd853900ee01ac1f28379089a4b8c6b986b900fe35c4140839f05520d042608cdb05d201bc87487ad0f761fec17e83dd0ad6142427585f303d20b3a1bcc3e31afa026c0be8d7b0a720e7c03582a900fe35c41a084c119b60ba472b807706f2502425e887486f30aa403f8d710682395c1f18d7d0136130466d805d073e1dec4008d8724ae1f0c0be8d7b0a720ba41f2866d094a10dc1bc44bd873e0aa403f8d710682130466d82e91cae0174037807710de4374002839d0746435c3d38d68889b35e412182351b0646746b643e582fa0f921f1c17d1af614e43e38d84873f3604290817d1af60e7c6c18527097a35fa1cfc17d1dae35ea0bec06f00ee05f406a83e3098e1694159d655033905f603780771b0219fc0be839d056635a40d1819b0b7e06fc2d38d82856719fc0be82b31af208cc8f242a5873a01bc03b81a502f65b5a0bec67f073e35fc2608cdb055201fc6b8834105d206f46c38d85054a05f48768d7d0a6e1f1a0bec1a500de01dc2d2817d08990a9603f8d71073e35fc2e784c119b60aa4174834105a2432c3ac87b50fe219fc72b82a51b0212b4037807700f6001cb3984951ada16943728d69048246746c146e5837e067233fc07f1ae20e7c6bf85cf05520d042608cdb05d2395c037807707c6131c2d281a3033a0e740d295da8b9f19d425f44c7898e14ac2988d7d0b9e360a263c39f1afe0aa403f8d710682395c26384be8b9f0e7c6bf853b2df20e7c6bf82a900fe35c41a084c119b60ba472b8f07097d0f8e1cf8d7f07c612fe0de8d8687c70aa403f8d711ad20e7c6bf83411cae01dc29984c70b4a16b4a928d82873f11fc154807f1ae20d042608cdb05d2395c03b966907c612bc2928d87054a19b41cf8d7301420d7c07b80671ad212fc448817f80ba20f4878893b23861d643d78005010205fc16544bf847e173c6bc439f80fe35c42608cdb05520ba41a085251cae12bc152866d2cd2361c23f83e300de0e7c6bc8365097e173c6b491fd013e35ac11e82311b0635b4b518d808b9f09043f28d82897f01fc6b88281013214942608cdb095e0aa41a082e91cae01740378077107a43c48e187590f5e169404082cb034a05fc226439f80fe35c414080990a4a130466d84af05520d041748e5700ba01bc03b839f107a43c48e187590f5e169404082cb034a0e8c226c19d1ad10e7e29284c119b612bc154807f1ae20d041748e5700de01dc11f8d6905660b2c3da90cb0eb2055c0408007034a06742d29216856708fc6b4839d0dc901fe1548e570982336c159833d06b635cc1cf8d7f089a35ec257807f2669113615980f50f3510fe01b845705690f1e15483c71b090e7e1cf84cb1b090f9625a8d7a80ff00fc175831f087e01fa1cfcd8505660d6c6b983631b0e0aa41f28d7b0d16459c907928b089a35f436a86b9073e3a847688ea31aed0e7e6b983690982336c6b7833305d60e7a1f2c2b306b635cc04c83611af20d8c6c3833d0552395c2608cdb00ba14cc1f28d7d2b1a110c28b90190d6a15f423b966500b21de46b787c125810f96159835b1ae60d8c6c386b90552395c1b483c72e2254fa1e3c4c119b60bacb888d6e873f0c7c56742b380d20aa472b84c119b6017403b82b31afe438c6be809b078e35ec1cf852b08720bac6c281bd1ade35dc6c3932921aa3b141dc83b107760d14336867f1af235a4390823f21e243bc2478495095a16949e88d80878f0acc6bf806900ee14e407b802f1b0a1a2c25f920e873f0acc6bf806900ee137c1cf8d830a7623f407b8d73037a361c35c81bd0da2238a1cfc2b31afe0aa40378077073e12b40de8d811b0e0f1c3b88237048235b46b481bf03350f1e1a284390a56026c72b84c119b60174037807721e243bc1e388870b9e12521e3c3451cae026c2608cdb00ba1dec40092570f860de61a283790db2159c28484e8873f14ac04d82b31afe0aa472b84c119b636140de8d87068a0e7c3a4893b0cda00fc9948d6e873f130466d806f00ee1dc412182411af235a41cf819b0eb2069404043218fba35da159cd850552130466d83c71af614941f2866d0d0a361c1a286fb06420acc1758d6f10b21b9a159ce570982336c3d88039000e00fc4348d6f0fde19a4142878505660c741ba43218982336c3ac87e706410f961e38d7b05520da42608cdb00ee4ca46b7803f05d61ec43b087852d320b741f291e68fbb5c741208d688f8f132c6a846298c5235b23d8c4af2d111e9e0d2819a8c7f427416e45cfad425a3a2d5c04b2265) (ReplayFast.packedGroup 6 0xb3c03f807102fa35a411c8d6b001600046b8800d002235d407c84c119b601bc0ab8d732daa5b020abc273262501c600580011ae200340be8d6900fe03e42608cdb00ba435c001803f0f9235bc1ce82ca801b01fc0378099012e35cc6b5828d26264ae42158d908003002c2608cdb02fa35a400080059aee06acb8f4001801a002c0be8d6900fe03e42608cdb00e235d4000875f0ec2597c3d187851ada0dcc119840521f90006006807f01f2130466d807b02ae0004002415780fe05f46b482331ada4bd41208d8301f2130466d80812d0a5af46bd400580e235d4006817d1ad201fc07c80e30982336c02e883d21e2435ca0a87590f5e00142d28081059a12b4244866d095235ea038d691001500460be8d6900fe04746b68233024235fc07c80e30982336c02e883d21ae1d6400180810fd612bc6c085a5249e35ea006c00b09821cb2005c17d1ad201fc07c80e30982336c02e8d79047e00346ba8121023a35fc6b681ab001635c41d192091b0a055c6b7400b801a35d40058d790982336c4338d6f007e01fc332817d1ad204746b681ab024235fc11f80f900ba4464a4a8d85051e35cc34496ad0eba33da006c00b0982336c00682eb05d205fc6b782851ae1003603f80f90982336c02e817d1ad235e411f800d21e21ebc3c4883d0f3a1d6407182a51ae20e8c9f890dd0f160aa4159866d00e200443d893671af616948da42a58016130466d82a5007e35bc165c28500fe0af607082da854b002c0be8d691af208fc2608cdb00ba01fc07c800d107a1d64070806f00ee435cb6c8d6d1d8a0a946b7400d80fe03740378099013635cc6be800d1ade0a1c6af42a987460b2a0bfc07f01c2130466d82e905b635c2006c00b02fa35a46bc84c119b60bac0068d710746235a006d70f001705f46b48d79047e01fc07c80dd0982336c037839d001a35c415480990136002c6b98d7d051a357c6b7817f1afe4bd40908d6d1aea06ac15e417f80de02646b9828d013635f403f80dd1abe35bc04b8d6b00160e740be8d6901c613042a6817f1aea048c6c082a50eb20a849b385a5249e35ec45e84851b050a9603f80e305490af60c190bb2b290aa61ce817d1ad208fc03f80f90982336c02e883d21e21e743c482a9056705f46b4823f00fe03e42608cdb00ba01bc03b8d7f25ea04846b68d75228a48dc6b596b121f90aa60be8d69047e130466d805d00fe03e441e875901c6037406d806f0a9a05fc6ba81231aee0ec41dd81e91ade0a96b49879b1af507a614292cc82ff01fc2608cdb023a18a2006c39d02fa35a46bc823f00fe03e407184c119b6017400693f124120ba46b78d851aea04846bf815782ae20f487887c90eb21ebc001801100fa0b4c257866d240235ea0abc0991b6a35ca006c39d02fa35a46bc823f00fe03e407184c119b636040d58d6d25ea04746ba82e903d2493c6bd84af02fe0004006920702ad07a62608cdb00fe05f46b481ab1ada0aec6bc80f900de01dc2d2873511160f5c6b5838b04e6080a0bec07f01f2130466d805d00de01dc0be85a503d2048408e8d7f1ada0a943f382f905525b643748d771b0235c41db85c31af235ec11a834d095e3a6a154c2b31ae20aa417c82a500fe07a408e8d6d01f2130466d805d05a20b9c6b78d77076e35e411a834d107a02646b982bd26110be603f81e9024235fc0be85250a4e5b346bd42d1856635c415290cb05520e748b08d7302fa1cd403f81e901c20dfc15e959f0b72360215ec2b31ae20aa41ce82a50fae01fc0f4811d1ada0f742088d79046a0af2159c80f055307a40be807f0982336c1598d710cca1cc415442b380fe07a408e8d6d02fa0acc6bd81212d9e35fa159c2a50fce01fc0f4811d1ada04846bf817d0b4a03e42608cdb00de12bc2928f8f11f6124c6c38d7d0cda39446b983470eea08dcb28867a85530a943f3807f03d204846bf817d0b4a03842608cdb0cca219c3368d6f26f644642e582791af642e497742a580fe07a40be84c119b60a946b886650e6236042dc909d22325a94152c7590982336c15282e71b0a35bc6c0817d0b72171482492d0854b01fc0f4811d1ada04846bf817d0b4a03e42608cdb1b02170c2df8d7b1b0612bc292823701020a940d2834d1aee34146bc41e982fa07a4b228d7a83d335d41548d710682130466d82e902fa169415987590fce432c0f482d10b9e0b3400a849085a305f42d282b30eb21f9c0f48d75055235c41a084c119b601fc17490cb00de35fc0918525091a0054165839d232e35da0f4c2b30eb235d41548d71068205f42d284c119b612bc6bf8d810b9e16fc0f48d82856701bc03b82b32caa066a159cd75055235c40be85a5073a0accb2b8d8285670d042608cdb05d201fc29882a5046e35b497a96850f621e2c00392170f690a9603f80f90982336c02e82f90b9e35fc25782a4855301bc03b9655101e066a152d1c300021ec20f4c5310fce01fc07c84c119b601742498495095e003c97a85a7107906f6336849282fb01bc03b82b280ff05f46bd81e900fe15141908d8280ff07a40de8d7f02fa35ec035807f1ae20aa42608cdb00ee0b446b4823f047209046bc8d6b1b064b8c04f903f1ae6361c37d82fd054a3eda17ec17d1af6130466d82a900fe35c417481e905a235a411f8d7900ee08e46b5809f00d609046c1903f1b0e))) (q (ReplayFast.packedGroup 6 0x23f26c5c3d91cf11ba611186e88deb087437a420b849a082a6c3c1152bb1361603295729b07161ca9d42c5871e3fd20d3c1a70589360608492369aff0d3c8764d7d803a53ea6bdc13729a135e60b294ac9aef191ca344d75871a513a6b9d0471b16147a69cc6cd0da6151c69c4d71822249326b7c4b5239d35b62bf908927cd1fde08887f6878f18141e34d6b80aa423a6b4c51b27224a9c8448dba9aa308e4ad14d3d85be0b741ce833d0f91343e19894869a1b09b421a4d0b86465692682c0530886146c23b440f86a2103a67bc3ed01be03848818f6d026e3642672c35f0d9249b266fc7171cd9336e1219358995b05a40b08d8c85c30d841704ca388824342639c571212d2dce99c865896bb475439f4b178d562b3e23086b0955344548034aa5a7de1822109d12504263f7a178c2c305e1289e16c969e94270b5c14b496f871225ba502d2d307e5278e03c84b2938354c419d4995893a1cc42bf85d48de31bc480083f092fb1c7c1c5838d0406551249eccd119b21b6466b477d85ca0c9c07f877c92371cc42ed4911a2a6066a481d53b09f653d247cc13f072923b636986cd11c70d7c37b48bd80ae583245dcc7308d61f3465648919f3a386a446c6432869222e2ed813523f122261888296910f0f441e983610c7d21d67618e5b03563492378c36105c5111e2bf929500ae11dc0198447088217542ed8255036e066c3788ffc90e710441c5929290e30fec5ae486f8e524c02436d139056121967ca8f1905ca3d6242dce0b1d7e36ac72c8f1b1e42142c45d4859838a21362df93ce901f0fec57b480197d21ffe1fd8c448ff313542b347ef8aea1c9c84d47dd8a4a48ca3e3c1ad12351f0e1c7838d12111efe244865520fa4dc23dac68521311eb6080803b2492453a3d3c44b09451e6e0188035102a4a0c23c478b954a1e2c0a7815513f11e2e509814d178516ae19585aa8eeb08a402782268ee30154028822a8e930174174834121ad1cb609d93788e1f0c24afe8ee327bd125e24b87350afe119c25d94e32c0e425484e80368e1304dc10246f5826e091410246e98222013c06346e788062eca33fc5e522f519ee5008b9517a24b1c5ec46658da60ce42a193808cb7155c7414629806a0c4c18c835f14ad188632981568b9f173c3108d0f05ce3b02310c2eb05ca34322e7ceb91a160ba475b45c58096023a2d3c309067115ae2ac86fc89b720fc3e5870f0cb5131e7b48f2b05ce359a262d405256a104409e933707ad13061518b1c897f193424f869a87cf3ea47ba83e71d5512f63848596895712749d444919a561b02244c033004205aa226c44d029e054c53b444d955205345e3431f81461504986407180e237046d5831f1b7110de02f80631bc90f967378e23035235121f1c61519710f1e12890ea874b0944850439fa9ba1b3a1bcc095067e0c8c87a43758c6a2192190c4e319464d5a17ed5ad1db10be62f1929485a713f436642d1a4e6487a167c1f707ee0cbc11242cd899e17a2165d53512110ace7b283a31d110aa6ae983350dae2342152c15d2565061e94394811b7e2dca0c0c2570c4d05fe18486d282fb00dc329831102af13dc36940d58e3a1c541e740d380525442068c527048620f203fc137127901de08484da80930124262407180e23dbc1928f0c80e30c9c1918f0080df042c8ff40118dde1bdc2a186d280170274005400d82065612005c0bf2a5d001627892388007146c9984001800a0e740058d7102fa35a4000807f0006219c6b7970b2e0d000e26080030002003403f40058982000c000807f000a00366ba8123068a12fa002c00b1ae200040be8d6900fe00446bc80051ae65c2c6b78285074900160088d79001635c4002817d1ad2130466d80031ada06ac03f80f900de0a340068d6b22ae00e401f8d6f06560aba008c07f024235fc0058d71000a05f46b484c119b6000c6b681ab0002035c06980f906a257146c3807b0eb259749f0400da626364495c400b9aee00041a68d7906825c8a002c001078e35c41a0834d11d9000e000807f023a35d41a18d79067e35cc1a28d8706825b4c6b8400180fe00040068d7b000a000c91292f4800b01c46ba84c119b60ba40028d7080070004260807100fe048c0058d7d1ada00346bd817d1ad2336c0088d7100061d6415090cb096a411c94585a50cda5adc438400b82fa35a4260852f0a5a002a001cd6d002235c40be8d690982336c0d5807100fe048c6ba8001001a35ec07c807b096a000c3118d8b0cda1694ad5905110e10046008807f01c259f40be8d690982336c0d580711aea01fc07c8621002200040068d7b0f7e4002002c0711aea00042608cdb000a2132038c001001a35ec03f80e301c201dcb3c8d871b0a1a0c8124011800200346bd839d002235c4912817d1ad201fc2608cdb1afe4bd40908d6d10da35d2008c39d001a35ec06a817d1ad201fc07c84c119b600146b780111afe4bd40908d6d1aea06acaca87590542061c2d291671b0900460068d7b0a4e1bd46c1400d82fa35a403f84c10a4a14cc2988d7f25ea002e6c380d11b050016142807f01c20b746c293890d0a24446bd4001801600046b880052cee05f46b4807f01f203842608cdb05b60b848538d6f05d635d46c28121023a1a2c6bf8d6d1af606049194005801605f46b484c119b600140be8d6900e2) (q (ReplayFast.packedGroup 6 0xdde087833686c312b425d84d1038e07a41ce810b0466096c0bb80af0096019407083612192390c0d280d7024e3fb47f08f7d1fa214acb0c41e9821608cc02f8285292a219c16d90a71d42038419e83630cda3e7c7f08f7d1fa23fec29280990df64f4c1bb90ef063a0c8c6e980031bb9071e268901d1fe5035e1429285071e110c15a81df0cce11841dd8f6b1eda1c842be858f14e902be268901d038e02bc0158033027607a406b843f039a3ee221fc13b071e0a1402590c901c240ec99441e980960a1403281a521923efc070924b26520eec62540d7815e40e40f481c709a212ec7f081250466042c09b838f00960a142929041266e3a7c69e40af80ca0a146af81e9038e0e7426884bb203a12b4025905d2192069421f809f01ce4ca433680af1fba3fa42958eb0815f02bc049809f009643240d291bb03d2071c1ce903909a212ec085905f1f5d02be07393290cda027404f804b219206940f481c7073a40e426884bb203a12b406b8eb11fba02bc18e8e609d63374c3f69051219e3ad26e9d6ff1fd902be0678dd31fae3ac4285821122ee02ba82fc2330a4a1f240978eb4a0bb012c142806501b610fa820c13b20770c2c15a41e9838e019481d8089026a0f0c1e580db03d140ee0e384d1050a019473a903b249646ec99483bb0762190c06d94af03d140ee07080891d11071e0e3886727d6429c0e68434a073071c2688eeea0334064816c04b22f9406625d8dcea02b07041dc93ea989719dc3218c4a9de73bcc77286751d91401e3228bff11d912f640b84bc9feb05fc2a192769fbf014415a4a7987fe0fec53c4fb783a23e662d0816e9f2b0a041a382fa9f1f038c06f85bd0c4d3e3632983070d9d3dfe1848336954b1c6c55292d89edf01a401b82dd05b6163c1854f6d8a8653749bf858f1a75257e2a1895e9ed7028ca4a93370e66538c9cf913f0a0a441c7b1c2011ebf163c0a34edb81423b6a7acc24f07d637c27a9c61518ad3c7e84992692925315662a903a9cc7017c0308e62857b0af4046429f853e0a8c5a44f1782ba0892786c6a91f7d3c1e7e189811e8d27f622689d902aa27f2780c52923a53bf607484fb0c1a183c81f871b0da93b0607880df070101ee01e8103035a01ea75fc099067e43c275cce1b22be23ea34ec7190e3a1a72450c8a10a3d3ade27b92389d471e9c3524e9b860e194c14b4acf959e49ca74bc251040d39e61a29171215d39be2ac87049cdb0be46da844102cd356e2f0816e9a03045c8bc4cd3a9c600dc3298ffc9973006cad34cb38d4e19da654c101155519e631e867898ff150c27f4c7d85ba4cdc1aa83329437488c50d8aad029a2f2a630c197028d3156a838670989752bc6b54bff8dda48e25cec0e729c62e725fbc0590cd246925dfd06b2c512e7639a90cd2c652dce07d934a962714bc87d4aab8a16148c0da4a198cfa48024ffc9ff1556053c0a68bc893ff28644ed815513fd2a4e70095871ca92a2e38e888692530e3c48448bb86664cdc0bc4839831e19c241bc34d06923cb2171d00105c60d8c2be48258b7e48b495448238e321c7c87247f3a2620fec2018a928e5f04fcb8445b18e3a1c6438f932f227e3fbc34e428f8bc6179c2d88391051e411c251854524f211fc8948825224d1ade35b8b9d07fe29b235bc40307f62a2a147c5e30bce411c25185450e3a518c2d882930daa0e441c6838308fe20dc1478c6118aa1adc5fb428f8bc6179c82391d128c6128c07185450b620a4c1c8871d051e007c14486d510461fcc23b46b78e5e1ada3f9c5e30bce411ca3184a30a8a16c4149838d07221c7436a847f106e14243f98cd328c6128c2a2838308fe32dc35d86b68fe7157425887f30fea20fc41c862d0c2a22ec6594837a4f23402411d27908d60234680882318c2315463294791899208e5df8555106e18546548823162520de2aa946d1e3e356c7af82e7164d208e7ac8f1905ce355a2d8c5e30bce411ca31871d0d9a16c2410c72917fd16c673685e30bce128c074854501ea518c411883712521c9c5b98579070611fc03586150d6e16c474d831b104251f43d9846d08e218dc6254b739cda179c2f1806b094603a441189290af21c9c41b854501ea518c1c1847f0c2a1adc3ea85b11d360c6c410947d0f6611b4238863718f924a625180e908fe01ac494872917fe315ca71846d08e231d4657855516e524a623f8c571cde32e241bccb508fe20962bc87270c2a16c441289289047335c03584a301d2151465d857901ea518c23f86151cf23a6c2d88823106e31fc2358e97189939e635d8c6929c611b473c8c8a98ff18542bc838308fe01ac74d86b70b620c6c410947d0f6611b431b8c7e8d771cbc60646b78af218542d8882110521ecc7ff86b70d763dfa74dc57928ae4d5a5b9c4b10fe61fd441f888116e539e630a8555064139b62f185e70946411c2a2927908fe33147368c5b198639be2ae81329cdb1c9c655416782be059c01b4e69831a3bf2207c243081d19fe398867e898b0e3c26247c784621f1a72bc5312e2d13ce27990ac9c4703f4a6549638a52258a6bec0311af9386e295931a8c2304843084dfb865a522225fc731097d3796197908c8093073c02446e5848e1b92186c64f061936f607d958e9b7300ecadb4db58bc656fa6d5c7311ec5207e2a1881e9187083c46148fd80d2) (ReplayFast.packedGroup 6 0x184c9f688af01de22e4639889e81df49f44628403212e226a076c06900ce0f6466f8eb080eb3ba40138025003205b406e80eb04ee0f6c44b93b31f9d016e1ed8434804f009c02d80ed01de03ac03a862503f650144a7407580ea253a076c131004e09c4452805b004e096c4e187291316416c30992fd1336445c497405b804e09c4452898b1386009c02d80ec80eb01ac034806700e903b612d894f01da18bc93e8153125d03b6035806900ce184c03ac1311d161cd494d8423128d016e4e1802704b61ca42c2905b10f6220443c8883102e1edc3e8883b0c6225cc1c480ed00ea05ec891805a82f705ec121875680eb41b44c9405b8b4a2254293861300d6019c02d899b0c32161c41785df01b21cc403a810d05e226c2013c0250032009c774817107b62192076c389058210241d440659f2e10ec2ca40279dd2009400c813102e216cc06984d501de03b406e806900ca0064013856d25660e047e445b3803200940b8822d02624854014806900ce16cc2e78299065e4ad447883d7070624bc9ff873f10f60fec3e5889d073523c62128865a76622922e7c06900ce173c21784290799173e2d280ef01d601ac034806700ca39dc68985cf066a10941eb871f0e3a0e2c96d929b234617cc68486b511da19b49928d1f10ca397c7998d29021a1f722d9c019004a05c4098802901da0374035806900ce01940138381055e16cc0bc88f1124a0f5c38f84cf0bb52496208892491e301a403288f119d233ac1728cec99d30b9c1758e0c924b0fec44e48f180d201947018ce905d238122d9c0ed01ba0e04034806700ca0064013889b055e23c42d985ce91e324941b788f09a2701ac03480651a26349c69b82e51a393f3e201889a9f930abc0bc4f978a4a12327bdc5f309fd3dbe35581789edb1c9436c82c69ed7030c19d4ee9805201ac03381310bca4edc75740cd819a01f2758c06b00ce1794aa04e9f8bc204c20d7c1af1ce13a2e035806900ce337c94d4e7f8b4252d273bc06900ca346a732c6d90df939861758d2c9caf09cca554e558e3e0ddc18883f6992b015c64a4e4ba45a04f495d824d28d538ce52e8403168937f639083ef2b3d374e38e87190e3e1a848f196149b4b1b34369835f2b3d30861ae8822982730846078559182530862aa855d1841154636d85510df9368ea3892129b3752bc2cf8d6a9b1f1924142866a9a7b142c430400d9f823ebc2988faf1dba3ee473a800d1a95083e1078215042237f2107c001041e368a69dc09f22a9348e29c856e96a314a4837468f87f62d42297c53f1a46411a15ec5290a6a14bc7f341778cee11e2057c06500960a14057808d057a036c07080e3265205dc348844129c61a54251417780ca012c14280af057a023406d80e1265205dc3479029056a34f43998d011b1e34ec9084d8f80ca012c14280af057a023406d80e1265205dc347902902360ad439982af1ea2116ca7183bb0a3e4d0c36483369a7b1174a774d3b87620efc21a4177809602bc046828501c24ca415e92cf02ed003eb10800f23e9180630085412a2d312e39a85db0ce21c7c34a48218e4e2082494c1010216369243bcdd51c7a490477446959da253aa2c8cfcf0b5a3f221ddc72106ef163c2c68036815f134c057436188ca0ad20f4c09b1b0105de1428dcf0569035e29285290a463f62057d01d01ae02bc742901d202a3ee2057c04b050a0ad41dd83631d8a0a14a6e868f0cda1a541b08377095a12ec05780d703d21494025806508ae11842c880a112522424a628f6f02ee5c046f58e7f1cd6392cb7f810d0fd21d9c4338d8f065e011a433c041042a4bc22c8c46508ae0a141dd94dd0cda0d841bb84ad097602bc06b81e90a4a219c04f809d0b2237ac73f8e6b1cca392c6c796ff021a010419182151c661fa22c8c04b01b6432401583631d8a0a14a6e866d221e4b7c80a8193078634ec2c885f31eea312c7698f971f16042c1a488769897043419f8fb310ef0274049809f0a4a018cb7f87e921de1fec8788e1b0a16373411d8d9a90cf115c1dd83631d8a0a14a6e868f06c20ddc25d80d703d2012c032892912125984484845729ba1a3c33683630a4a018c2568e7f1cd63994a628f6f02ee026cb7f810d067e392c87790f1045e419c74543bb81ae1344025828500ca0eec80c82dd01ce038486482b51212063474443bb86ee12b425d80d703d20eec21fc4d11f7d0eee750866d050a0b6c19e90a70a4a018c81a90151caa39fc73b809b23b65bfa1bbc28500960ddc21f949505b603d415a8443077510fe22182850096406499b82dd01ea0ad41ddc4610afa14021bbc44300960194142928501460d8c76294e31eda118481643618096134406b83611dde443c744436190ce02bc999901904b6219c025828520c60ad422b85ab06aa01941ec9143031a357c82591e883d339ec80a8fae81af134406b8eef206a3efa0e3c23f2c3105de22b809f12120514a7840d7815e134425d84ad009601940e381e9073a035c99b90190d1e390c43b878f0fe23f8433680a10776395c22186c929e257347fc40d7895a12ec26881c703d2096c0bb80af01ae55ec83140d79cc212b425d84d1038e07a41b093290cda0e74085823304b605dc057804b00ca0ddc86481a503be4354721812710ee1e3c3f880d707763dec7e58fd70a4658621ddc5251ba5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4aba8c0c731093a17842bf888b284d45f64789466973f16248fc4b5584ae094c2ee4b3f96aa2e7c1fe8b3e99b714d466d448189022272599c40507fe2cca255c731095545ee2009410a2ef07dc4c9842b044d436686c8334a2e73dac19d80bd2a8545ae52c8b40a2cf044419b417582ea4a8a5f9cb9307f62fca5a2cb4507fa2e9217cc45902ce0be28b2c57f0c12183c846861d1be144c68918bd49c6738cc898840514ed457e1bb81fd0c1d45761ff83fd14612d561fd840116a9456609a969ca2af117448b50dd8cce4372876d33721d9455605d851ea2a3014402a822ca29b199c7eb5145806e33a476850df8b16437a89ccd75221944c62008e32a25326ec324899a9fc705747f1512786ee18225a0cb4107fa10145d0802314e5296620083fb08062d5c0118a5896b710041fd8e3300462d6a586d12320da2c3288bc73d10f6205c3e59259073504ee09d94b4832b0ef40ca8026901f203c572511581c24932876d0ed05b9443e07080f50ad9443622e864308e21072883d0df02d543fe32294c4873f4cdc1cf50fd832e0f5a87ac64905ba0352876c355066943ae16e94dd129143a61ec841903220f32871c4bb015e4ea2870d4af03c1437e39a954ea1bb167439050d9a8020cda867c71d219d434638e90d0a1ab351c71281ad1db1433e38a90ce91bb116c46e50d1a82619aa867c3d3219e0f4262ac64718a9433e6c7950ca0fb41f4a6250cd8bce40b495150c788aa245a862d5af254542f69978334987b2e041fe8c3ca17715fc2ef49ab84d607d44d550b98b0e53ca14ac2950da1077e0ed81df0bce36820bac58102e92b1e85c83fb08022b1a85ccad907fa2b12859c3fb15d142b61fd8bdca14f037c071862489230e2c20880230921427606f90c4a137014c116509787161044248508f880a2b1a248d405256a4b4c248508d8b021c8220ec58319d9013e027833a8837106c20e80f6a10f1c7c1e185de91b7417446d506f88da160a832c61f0c4e094430740b58a3e182405a837691370e2c44d4fdf866a3f7c19b46918e361a442ef505f806e417602b85a2a0b71c6c2e59538a09f095c07b5041826e082281fc38b08224b54a024c4b832e312a81dcbdd20730fec61c4a05940a0f5a816c45502cd40661c7954a9137226c1f9501587160fcc9e783d6a0070b5ca9c4fe383f23d7a068c34301a10b1616295149fb3106407b4fd792121a527eac5891a6d31460118a4e989331446244ac99592101451c4fcf817a11da7e4c5f11f2f0f6c7df4f33924a2aa278bc7a90dd61bb449294a101ed2fe662e8bb317f21ca49808efd85462bf22ebc5dd0bae127c9454ef7818608a2774c6eb0dda03da76dc6eb270a14fc91c48578af2215a758d32f06313a8e96983d68897112c8274e9f8b06168a745c54d2acd39de0a38e6d88da00da734c2470341397e10a887e9cab07cc4e14e27867e3cb2035c06b04552a466e4803b01f62a42706d4b708ed3816a1c92789c071c6c38f8ea29bef0c9c5644de1849e522a59ac40314712a662018a98949f293c20184051669293e5338401149d006600c8e549b3700646cd4da380323b6a69dc0191a75312e00c8c4a877700641dd437780320dda34ac0190d29366600c8da29b1b00647364cd38032334a6b5c0191ad5059e00c81669b07006477e4b9d80322e726afc0191cd134e600c8d38859700641654cad803232b24bec01912f9240e00c8902892f006424b47c380321f0a18fc019063d1e6e00c879a8e5b00643964d498032363269bc01928c1002e00c800a9a5300648714d2780324b3268fc0191abd062600c81889a3b00649524d138032580a676c01929e133ae00c960099d3006493d4cdf8032556a5cbc01924252d3600c95629553006471349c3803255c24d8c019210d266e00c94fc93270064a97498b803254b24b9c01926d9253e00c8d82928f0064942492f8032549a492c01923d9245e00c94c092130064a7145638032158a478c01928f9239e00c948491bb006494148db8032460246cc0192795235600c8d98919b006448448c580324c3a45cc01925c522be00c9254914b0064922489f803240fa07bc01901ed00de00c80368b0700642c1489d8032400a424c84f1091226e9e783d0913303ac93b48978c2a2aa244ac64b2aa9219607880df0702362a35fc6bf07fa0fec59a46bf969a10045cb462f81860ce22e7c7530d7e1bfa2d9c031264104c622c846d02611356184943d02fd0b26164948087130e241f690fe8877152488d438989ee055c368864b0fc90b069468f050e360b02178c7310bdd0b0627b8157243a18320d3c6b10cd505f600c83771bc200da0bdc50b034d04c600c847721fe08040be40ef8e4203ae00c8fd481bb178c95140d383ee3c5a03ac0191dee4a1c182837680d754cc116406987da081a014c9170e71009e7f1819c803300644668069003223541fd88d90052009a034c06901a604c2034d3c91d3e006403487290e7621ec40b88db0b3641b40a988dd0bca2262034c01911cd019eb0e842f02f1006600c93c8804f01a4033838b08220f5a00cc01900524eec0984019803204c2012cd111a9218ac6a24019804e01ac03380751d5e4bdc0778025003205b406e80eb04ee0f6c4578df709aa38a2077c06b00d2019c39a8e8b25361c7c076c42507ad01d6013807501da) (ReplayFast.packedGroup 6 0x1c945874c239846138c61a53bb805a00bc32a538b88be20d42c152199a4228da6f6d28b27161b4258cc4f101ed2c466f68b191622079ca2e88969bdb2c6483f8b109667412490c4acd80a22cca565cacb1ffe2b32424c4e310912bdea4a95d2909324fc4249362908f1614423936295e72bdc57a8af323aa2bba2bac5751bd94ede46686b0a76b49cc23286b0948f101452351f79eca3c949da82e523ee3e7a91ed23d09a634829d9c36f058d3f6e7ba8e291cea3d1c6a58fdb1f514ec6a958c689ebf07f47af53ad8ca211da9cfd1c722b619529cec5f119e54e6eaee92a2a44700dc39681350bb128469118c1a9417284450547b1807e1ec27a6c349068e3d326a0d15b1a814ce602b86452bf62054835872d26714a9695283f29e1717ac7df42d39e16028407582d3006d4e5e84193969c6f15244764cf59c6e33d25b3d12316cd4e5e075908ca72703c418a941aa71b4d9427b88eca713116c01b5385a4a6089a92dc5a124b54e0694591ab0d992a4e77486cc941b2a4c5068cf4a4b7496c93446c78ca61b1a9bcc64b17fe4c1c36953718be23f42363c0eb0d8e0284785536da6760ddc305536b83f6163427e860ea6cf4e442f88dc28c531944314930ea62f038407186f68d8f1bbc07586c701ce4c5a9acc0af24914636652918d19414d2e6a78fcd095e3f2a9a1d5f706693cde3698f370d9931362ae8c4ca673251c6d24295894a4e2c94580f505294cd692991a707e54cce30a8cbca6573ba434f532181e623b298fc31324f54c6e1b280109d53090475453178ca23c2c82586f6a61f13d4369530d85fa011c1144cc78db2331a97dd50b0c154bde27d922e8d231a447ea5285a1724a144a752f5886608a2658ccbf0c2a32c2978ccc50c2a32ea6bfcff71ec23fa46bf8fdca5df03ac93d52e98d66476a971c4f523bd4b8641a80eaa5bf1aa4924454b8a9603da96ec6ef18be3f0a96dc56724914b6624f8dd2a5ab1cc46a486a49dff14748a48efea11f390c8478d608d733fb435c8f7ca5a31684ab752cd96362c9a964c67d2c7537ae77584af1dc92a4e54981ad035637aa963d1c91b851a86b1d86a09fab47747ea8036a57f4a2c9c5928ea5734dfc47652b78c962462957c03308f12c0e2aa855d16053136632855918992836ac38d0285673f441599504941728342ac8a0a9f8f0a047e352a5a79e0f327f8c61f142228747f8529ba92a1ed42be528589f203da93ed27d1a494a0e02c84769b8b49248954a118aaa157450849db8e8624ec07d8dc48dab411ca3186d4939b251c8ef465b939a27644ed865b139d49f679e84af1e8149ee00886cea4ef411c341928ea4eb0474aa94f3786be0c4a785c6cf0da2028c0754e619dde35840d58e889a4339849df8d2105d23c2a730cf371cc23bea934c05708f1248e3348922864b3bd46d683251e591ae635c8ffaa4b700cc010816c96e341b45b8525981c203c413b482d865620b27a9cf5318b5000601e803b0001317e62f8c6689031c6c38b8480a4af270c19952559ff63e7c37d8ff2a493352c7dc84af1f5d2c6e58284e3163549163548fc2a483155464343e387c6330a87cc0f521f148de08f856ca46b0d64379523384361452912cce912123ff2911c6151831487e41f87cca43b16048f684430c1d485e9648d4919d9484e3939450a41f3dac317835321c915c62b894d8852f54d415583050d120a5a386c5e91e85166641f88170cb21c342cc50c18ab215ac48a8ed50e0a45c41a28237218109be1378d90a3631a9c8d852098076120a903cf5124560cea901c6b12a691c260b293a10e12059a8ffc219122947d61cc865e8e130e4418283f728361c228f6c58129f236ba8e7c5830e3e473c18282bb27260fc28f5c643123147a62f891f89ccf1a9c73351e78d623efa8f2cd7d03f648528f1c091272226e49be51db8be23efa8ebc9472979285e03c94cc93fb05248e2444d93fa113450b51d58db215aa8e9c265215d474620090aea39f160c182939aa2fb520c8be4c558c863152348c7150d21421e38c908680eb4cec03a48678202219a35dc7270d75342e07d8d0a8f3700b43cd47dd82061f724d6c6a7135912ae35384aa8277167c09d50cda1064332034c24f00d135f60198d7c98430fa4610472f87821cba3bec3410ef9199633286cea1af017486b49b1aaa226c24bec38f12f90de607f83788e9304143a451cb825e5892780c3451e01470e11d91749207161c48142cf87260b3a3d6c50b0f591e6e00f879aa36f0424b57406f846e01ba675d48319d546d608295c09a27520c6894aa9a9062aa28aec7171c0542c6390915b0b3e5592847c1a91d112e9685885871a6d2e7e019849f173d2e6e5e383fb18552d6e1fe8401174928de8ae908f146d1a3e3478b3907fa2e6a347c4010d1d2d160118b5b168926ae06f89aaa36312ac6a689aca34b029428a51a384ae4ac24dbc9b724c2268a599c331256d26562f0899494cb2ccc52583fd14c946862018a3ca2f7100ca034a4d880645ec5264a8388062a0a8cdc2610c61399e24e95350c86399c255502d83ca04d40f145e78bce40b42d14bf197e20fec5c8519783fe465c306871f1b7d465e0ff860e8bbf176425b85de9463100c2008a309ec70e4c7b14ac5958a28c42008a32958b100c562518b94662b162028ac4a30710145af4de99bd2)) (q (ReplayFast.packedGroup 6 0x32544d848a780e6156e0148511804637a2287cb3707fa2e6212eca3517b2448c2718bad24a22f1a039c7290e722fa45e0806591021d4c43d880518e500a6014806508062fa2032cac10053019401480730a1e2e3a039c07300ca100c5c688b50e7d01ce0328a7f0ab21cfc4588e8310f60da4402851080cb1ca412e8065080600a454f88cb26e5019612e840315460974394873b08060e1443c87d1075a220c41d88810ea60194453856b1cde245476a90c10a6a0d14084825f23a1019612e87290e7621ec201838510f21f441d68883107622043a9884b102e019445593630ab632cc465840100e6293a465c73b117f21ec4028132915722fc525455b9366292a12eca7b00ca1ca439d855b04ba10144558be5108e4f9445a8b371776399c5db48b5910620ec43d881723fe166a455c73b110620ec43d88170b360864a4b863084c7525c28a425d97ca220c41d88810ea6232c4678a3315ba10142b58e6f122a1b6c36e826304ba42ba2adc02900ca2f94394873b10f6201456f8bb51392211c5e18cb313c62eb210dc4d3099e0794816962880cb086c0328a4c8a1f100c540421b80ca298c1ff8b89181e101459840658e5249cc28784b9099e1a9c26984cb095a4a6c014873b10f6205c10d8a3b17be2b9453b8bbd178e0b0c2cd93e5029e3bec7ae8d2d1eaa156cad8916900c9086e01487290e76220c41d88790fa222043a9887b102e086c1c283ad1156303c45a48ab8e521cec43c87d104360e141d68029110620ec440875310f6205c4e48403080222ac5288a4ba78a430210dc7290e7622043a992730a1e133c269929b0436303c5338d2106d239bc5e0421b80521ca439d88790fa221ec40b88050a1e115c23486452bf6292c53285952246166c5808711029223344898f63043633aa525cb39176a29ac2ac96129477100452e8c0f0fe5143e287873f11021fd45378a830a1e1cfc44087f514de292c51d4a6f8ace49cc94d8ad7172622b45c54a4d949a292e607840307f629f2287c0291496303c28787f30e521cec43c87d1070a0eb46078883107622043a9887b102e22d6544840307f622d49e290c1150d143e01487290e7622043fa887b102e201493986b10cda1ad45378baf14ee2ef45e385710aaa41b42cd9123042e12c4992850e94df292c60785670e521cec44087f524e64a6c53388ad2185299e51983ff15b1292e71987290e7622043fa8a3ba4e64a6c51d8567149e22b45184a3b9c66293c2b388ad231528d65da91231771278e2ab874892272cf42028a6e8053119401448d78806290a469cadd15ca2f948ea8ae091632934a088b309153046419d421b880e4d32099c5590e9100a6454873f11021fd410d8471268652542b38133005222c44568a989163100c55048ad8aba12cc74182eb05d23be2454c73f10f6201410d813300520c7403984031536156445440738e7e220c41d88810fea21ec40285710aaa51142598515046e01cc03c8403090504ce10d8133171a2e2c39f855510f620144548b928e9b525c3a4c74d25f104ce394873b110620ec44087530fea00a40998a7714d2299c45888ad0aba278c8604133843611c49a194950ace1ca439d8883107622043fa802911a62ef44898bab292e1f540998631096608dc298826100e63a0c3a482eb1df1234e394873b110620ec43d880511a62ebca4b92331229234e39d887b100a15c42aa923291533a0c3a6c3690a23469419d40298436144418e8b3516061cfc014888111062bac46b8a3511a62bb43a9883b29b251142b5870504ba098c29a94528053144410d831d0052100c51d40298e520e1439d88790fa20eb4441883b11021d4c20188a7148a28e42ac87d500521c1448a9171068a042411b90ae8a23086c18e88cb119e2b6c5198ad715ba1cfc39488831076536412e826315ca1cfc441883b0aaa3a0c73c802884372b14288821b0ace1004719873f110620ec4408753149e100c2ae88a9115629447da95812181086e2b3873f1102220c7198a4f0ea620ec2ae87051e3a3b3431882eb1496086c6ac874d1ba914462b38ac50a2238cc39f8401110620ec4408753149e100c2ae88a91156294486081a500f20f6caac8d448a231cfc441883b10f620a44028e33292e18c43168ecd0c26292c59b821b04c2144449584df0bc649e459d821316792f567888d4705d63e0a5e9cbc7210a2f5250acbe51e3e1e2c5e1908517a5272e1fd8403142a3c7c54749c9a2f65062495c92b080610044e4492b93da10144e5465b9256196a9ffcdf125f53d4e30f85671f7a3ed47a9855d07c54fce7da955f14154fc62aa8aa0a7db0c2433253ebabe22dca9e8c3071f1a477c37584fe981f57e402985a69423303c50887d4972f1cc45cb4b0187224f4257fcaff22462c029f3c1e503c2091c0d14c7390ba15ac26f8c7294bb100c52e53e18d06408c94753df816e02f4169cee905a531ce36b928e957728a46398abaa22b557488a831aa76f49cc44493b6a7a349cc94d8888a25326ec3239128a4ef211c5a545eda4e617b493b8d210d0a22525f1d33717c54f2e2f68d612c7a3e7a8c1d3cb23062a5a9e5c3fd07fe29829e4c57d251e0c4c07a937e8edb37746b08e431efa3d947cf804105d21db2791c0df1e454f0618386649667456c59953bf852233a407382dc986b33a41dd4b0f8e4e) (q (ReplayFast.packedGroup 6 0x5014390900f04091ee639986452bf649cc3a487b9059a17c44dd85871b1637c44be8da50c160134ae788bf112a09d477447b9a4e619143a486b51156556445f9259062615f46db868513de544c70e8e3d1c12385c08687b8917f57ec7298435024641d4774857c915749cc32287490e6657ec6c588ab04ea409c77481e10d9a53fc44a819309f6128a455c43503ca41d402689cc8e931ccc1c58411280a3af439086850c0e1b322f6d06b2bf649cc00c83d90be25564a5a85ed0d621ccc4559193085e10c419d873f044e02f4953847524224a3c222844107620ecc77485db1a4207d43a48b109157006493985ed0d621ccc1ec95590be210bc19d873f249a014c43d80df08ea484440b897d088a11041d883b30bb634845868749161117b6835801907b252d440a86450ab61ccc2f68be7086208b4998805301c211d44e684451bf917b621792730ab600641ec95590be219144558073146e1ccc3228d210bda0ec44dd48ab8e660e2c39085730e7e21ec40b85951391156e358927280e71914358881527921bac376937f06261b4a014c06521250066014801900e6156c3a68b9507f62fd2039c01900e62fcc014820d0e7e21ec4408883102e1d4c41d8b9507f62fbc49a8bed126e292a039c01900e600a42ad88ab1816083439f887b1102220c40b875310762ff45ca8bfb12a225346008ebb2181156e039855a8a2b11a422b899280e700646058bfb00ca1cfa00cc073117e00a400c85150e9b4d4c22e8471119e0c1419a8429155114564c5802900e600643a687290e7621ec40289e3014a14542ac8b068a2b145458349e38e7622043a983390676028418283690e0a0b1c5818afd119a11a422b8cb303ee264c8c6842713fa08924c5c0731659233e48b80370b4245da45fd0b315f522d68598af29157464c0fd88ab192a487423a8445136122b652e88ce8e9b00a400c8ee300e61ca40c3c73b0e9a203c1fd8186803300a400c802300e62b1a287c50f07f6100452c8b5923aa2d3a287cbe50a1e47545a0474990f6205c0328afe803301cc00c8ac684bb21ec40b8a3500ca097200cc0190e5200a439d86452bf601cc580874904d11d36572806515b91d26238845d122e00dc2d081f717cd09a643d881715fe09a40328ad084d301945724019805201cc00c8ac6830f019457740198c8a57ec0fd936b192a23c48be8019030e09a4212842b250e26c4390898b0ba23e3c98689ea8d1311c48ab42698c8a2c02099d06d185d01ce456802904d21d2403983850e521ce443d8879100a1f443a68a7502664d4c8c9846508ba11c42b388f1239e22d433186b10e4241349a482970d124f344928992916b4d4c335953519d205848bb48ad8e9200a413480730e521ce443d88050e9a48740fd81338ffe04cca94474d8802008c1fd8b5e84d31d240398729005249cc94d874d0e76100413488ad24e6119435886450e7611c422e95fb1dc6481c9e888b5006e4e6448c83fb00ca2842456c06516d109a6014874924e61194358929b2bf622b49039193119622d413485a102ca34841ed90f7140d22b603987290e9a1cec20088810fea1d24232856724e64a6c03288ad16c11d36014874924e64a6c03987290e9a1cec43d882908022e1493984650d621914238845d2bf6481c9e88917006e22d42d09399044e24640f393f68e9b00a43a4927308ca4a6cafd807308022e1477192070ace1ac48c988cb116a09a42d0816507f60f6c6098fb484d34e6c116822704d207e49ef8ee91f191d2651d88bf005229443a6807314ea1ca410687490cee54d437782df13c646341638f2b05ca3da24f1c7290e722204425887b102e4f142cd912313c631dc9b18c7893c71ca41c2873910f21f441d68883107622043a983991e36026c86047498e7221ec40280292326409c5318a65196631c43a489e31891299635886ef231a133c1638d6305d63c9a531c73910f6205c8918c7b0e7221ec40b91230b3620141cc8a63196631643a44a638d62132c26785591e3928ee45f87290e7221ec40b8a3a94a31ca439c88bf00521d34771807314a20fec52ec87b102e019460d9123182d2946394873910f6205c1fd88ce9477330c8918ca4919f30cc8918c2a917f1d3401488cf147601cc45f9528949b192467480bd2ab922fe03980290e9a1ca439d88cf147622fc3ff4a3ba3264d4c0fd88ab102a32541bb89b0919742e446548cf80521d34771927325361ca439d80732326409c45a88cf1476089c0a483fb238a019460b4a3ba326409c9a981f511960b3495d8d21085e281e21481ae9197464c46548cf9dc61ca439d887b102e4d4c8c983fb173647149e2906d0292281c617826911974bdc48189c306060cd245ac4330862346a3a6cde90052008c3a68073080258dc394873b08020194ac5474d805249cc94d80730e9a1ca439c840110f6205c458806516ce2d92458cb6b22462dda453c6b12572133c269947b1a411d369b581fb17ce32544739565084a10a42698d1a84c7100488e407397821ca403988a717d2119439d887b100a1d3212ed131178d01ce3948073114e1cec43d8805102e09745e08be511622054aae80a504c64eac28a425d8052464c5f2825d116332cc5f4884717c122ae6be960b03f611a422b88cd00ea344c478830504ae104c6c4425d9796165412e857303f6) (ReplayFast.packedGroup 6 0x14c3b6845d1212107489f873301c64b14352891909451076182841c8edb205423a9115088a4fd2332c0190052032c3218187830e460a169c38d14250ae639982b91a560c6418b90171d620a4c07a94410d82172c70141878e660e2c20892b5280a425c69589bb1c961b02065c0290032032c0c382d3066a1d3419d80bd0cca1ac489f866b2a6a546406a466581421174484874d227e0f64358866b2a6a1c545269519122e0f5c0cb85ee85a700a40c3821b8a1e1cfa0c3c02900320b4c19a818704360cea169c0290cca006416991828e5b15fc2f187350326498a332c0190d6200a41ec80cb0ace293c32d91830bdb0f641c5841123de4ad4a028be30bda3a8a32dc7350bde5564a378dc28bdb08042f685ef218917b61c594430e6a0b5467483d71e2a44ec93c42d58afe4a5482e8489220d032e06582d50d6245ca2dccdd70e72143e4408753062b008c2878b4485ab00a400c80cb05aa159c35891db062a1bbc2f4925516890c560c982cc85ab00a4065802300320f642f8856705aa1ac47cf8f2504d25564a378ddd2796370c6fb42d5841a1cd4358839d04d219ac94b95592ada315475883b90ed9032e065833b04d31ac4029954284bb1044a8c421b84d20972065c21b019617a48f342d3882250c4134c715034d086e06585e9005200641ce83d904d20e2c95a940517c64f3c40a9559062a49643589504819700a400c821b01960cd40c3c6b12a6a4452065c0190052086c39a82690d624a5c1668bbf01963ac40c980710be2061a166d0cf0cd509a600c83d902de17c401486b10f363e7c72180cb063236a44f7421b8e6a086c19d825da56a0c1426291ef08220e2c8768a0500a630d210dc735280a4ad4208838b286234ac1ec83d70be24b4c2c389bb28e2191c18a80e101ea024425285691a42198c6e18ac8830f27bc721402980521174afd801908e22424322821b0e66107416b8187041310a421783ce830f086c00c802908ca191422e95fb08e224247fe8ced0b3a061c7a9821b003200a4232864508ba57ec2388909083a061c509831119da167416b93d107b25564104421ba76a00a2104cd21158d061e014845d2bf6006423889090b020c2c9da407384e20f6483b4029830e00a432280731966082410d84692bf6006422b890927821a547718dd70e7221ec12e881707f622b210dc6452a4257ec93d8307065a23340fc92f4830f00a41048ee300e611a4afd801908ae242493984d31966133c3228335060e4cdc34a8d21161e061a104c02900e611a4afd801908ae242493984d31966133c3228c0f26860c1c99b86951bae061c690842f29ad00a6104927300e651ec00c80290436134c65984cf085e409456395f529ad082600c80730052086c65982090c8a49cc95c80f524f64cdc4538ac6843757ec20892b506221452104c02900e6115c234927309a632cc26786452bf600644d5892f041206541698ac6832b11a4466837703f24bea014c07308d2006422b927309a632cc2678645032a09a4a90927528f60e0410d80df02de4ae406595fb0c8a24bc104931f0062080c0ce88a319de27544ec8029139d09a60ca807324e6134c26787c500e611a400c845724e6134c65984cf0c8a08241348031073e4862134c01900e611a422b82092bf649cc2698cb3099e0b34466420988224ad41888cea832b10bc0ca8073196649cc322820900620e7c39f88a704d10656039801907b2065410442cd8c8a0b5400c4195abf6191422b801908d224bc0b78cb324e600c40ca839f1ec60b32104d27300e6134c65984cf0c8a57ec00c88cd04120b5651b82d39a423cd416a927a859b48f451b420988d257ec22b8909196619145f193b680e71914afd92730032205483585ed00e6481c35882091dc616e41698665065a10cc9f0906b102a57ec32d82cd0be2064c0ed80570e5a251c94e928f2866393434294ba8cb741ac32d94b50459196e0f1820b25e90b4e8c988cb086617a416994b5242a08b40fa93de85a707940f1816303220b4a2dcd1932bf60cec953928f1dd2156e1358e528413006493980730d621ccc90385ed20d61914afd8bbf181e156c1b4837f249a16e410484330cb60b342f8819303b5196e0f2865a8b730dfc9268bbf063a16e416685f1032610cc0ed45b9aa420da42b386b1073a16e4412905922fe4fca412c7b9245a196e86a865a8f73159c6778a0b10ee3a022dcd52103ca078413697031dd213ec366455b977e00642b3833b249a35c402992a701be10d423a9211251e111422083c112fa442c67781db2a464a747f88a0e80e717b483588150c8a49cc00c855b0d621ccc2dc952124ea51ec1c087b900e64dfc2088ebd0d0a4a3a3dcc1130e9208b4a8f936f0da516e600c92730d621ccc2f6906b0c8a1ee4039838b08221c849088d4107a201342dc87c597aa09a439f47b9803249cc2ad86b10e6617b483588150c8a1d243dc82cd0be24ce413888248f73156c00c92730c8a17b435887491356083483588152bf61ee4a5a8be7104a09cc10f8ee90afa3cd43e24825845a10d4029907513991ee693986450e92210c455907502c627322adc5ed20d62054322927300322efc065855b0e66159c44a87490f72548493a8381085248aca8f80df0afa080c34283cd29720f3c9ff8193104a228c86a89dc912b41ac32280730716)))) (q (q (ReplayFast.packedGroup 6 0xf4200cc039196600e42328187085200a40f28019030e104420b807300720cec19a919f266e4bac267873f1a4222043a988b4830f00a40ca820906d201cc39f887b1102205c3a9842f030e17ac2dc859b20da3c441cc8269179d061e01c8019032a00a40c3807304120da40c8873f11021d4c43d8817100209a42dc83fb278a448c5014191ac160642134cbe51eda2f8210dc3fb17d108260ca8073003210bc36141958072061c0f28335110a0cec05e820900524cdc17a8073233e0064377821b1bae17ac39c8d210329086e10491930e6a086c3358457032229d425c84cb12120f5c0cc86950e420bfc2e4854a84371cd438e90fd14990796014821b030d06462348457121244a2039c191085200640c88411082e01cc1ec803900520cd417a8c21227e4bac84a84d3099e375c39c9513032b21ec571884f2c4e524c4074191803201cc0c3884300724d4c13481e51bae1ce443d8881102e1d4c01483690032061c01c935304e20f642348457121216e42cd8595029215cc116822722860cb4105818d032206545268eed07961c822dcd18d0dfe2e6a134d2b504130c1428a40738032061c01c80290b720f642f28735032601cc32d8268830f00e465981870852082232dc71b1515082600c8187007200a4208873f10f6213c8c1833b066a36ec17a9519227e19241048d210fe62e8ca499626830f00e4232818685734ad4a029337057107961ec94bb213e27ea0c3c0391966079401480190e7e22043a98665030e0da4217865b0d870e2c95a93370a233af439a92a4830f006401481e50a220cec19a9337030e0f3421a8111059b091c13b4187803200a40f28511066a4cdc17a873f0cca21ec427881700720b342f5873504121c6c319871d07ae16fc36184df0c1228140c387f28ccb48a45f245118e7e21ec4279183256a38cc52d82f5292645aa166c73f11021d4c43d884f00520b3419d83351b760bd499b8d2111a6100c5228a4329262902166c1e50e7e21ec4278039005200648c1838b256a50145f182f5158a348413487150c9213149c9820528d62a943098e3314b6524c55d426989a619aa0f2c0391966079400c83d9007209a4166918306fa43d410442cd87b24ad499b80d5041109a61ec8435037e133c16641e5807232cc00c8039005209a41b481e50a22375c39c88810ea62e8c32dc7f31cde327437f41e587b247bc95a933721d20f340c681e5060a23320f2c35328f651dcb5a9703003e05cc0f2426980320f6421a827504d2460c926833a8a230f64a5d909f1ba20b741c780e7119909a600c83d9086a00e4014838b256a50146e893371bae0f3439c81bb25a6220423484571a421d4c6898a3111a50826267866a834f490c5f0418793962852065c47108ba489201cc187019600a400c803904d20dfc3a68da108e211740d385110412027419689090cb600c448b85ef032e47ac358842f0599196e52680370cd60b4c358420986fa0ce410486b125d514461ec816504e2422c10581da834f1174238874d1afa420c2c08a4d19da069a222c01d02d201aa01cc187019600a400c826906fe0df46d0881520d600e4aae809d017a4a9c23a84450cb619942f885110ace4a14304842f2d3a4fca332c3d904e2199232dc2210c1e144620e851107f630b461b8c251bce3052288cbcb17822f646f38bb2883b447c5f24039830e006401480cb04d20da41c58411256a5014af48dfb03ce29d401c830b0ae61cfc43d88171052165420e8e831892155c638441d993e31bc8058c928073159c40a837f1b420c7437790ed0d6219acaa180d500720f6421685f126e235846ee8ffb1dde3fb47f9835100ba041c11a8aaa84d3061c014851084c7098c5f24187819600a400c8269030e0dfc926865b04130ce405086430e6611c422e841d121244fc104465b830e09a432180cb06fe493419c8da106fa0c7400c873300520e745df881506360e2c20894050cb617c4219842f0f72226c4dd92d28cb70f642198664830f09a43218029030e00622f6d4af2c5109a60658029003209a42f6837f06fa1ac492684710cd654d419c8715063602842628ce88bdb00a43b68269003217b48c1838b082250c441287151ff917b62b380290eda09a400c9183149e1ac432d85ec904b0e2c20892b51a564a923e2ca0d12551db600c8029019609a48c183d90716104495a9405252651dc6958031006a43a4102947b0c4e140493c42b9a5a60f32134c0cb0052006415c837d04d21ac419c96230cd64bac38a8411085e3af2332c1e503b6064c2f442b9a306032c014801912f24ad2065c0290032032c32187330cca0ae419a833b110a02f43b6874d08ba44fc484908d0f8a209421895ca904b1ccc84687c52b961ccc21290b10d82082c11347c587b2362c0b28271203254023b6c733102a11d4222844127ea44fc7f786a4857300a4332801901961db401188f50c86443415c82d28edb032c01486650032190c011876d0f8a09cc1388da10be22f5456347c58e66394c21a8825045a1f14ab64825a662014c9628475088a1104ae347c5a0d62054399822d0452058c8589565013e42844a38377077e11043048e8f0d491db601486650032032c835864307b252d43b6843104591db6399933100a64b1423a921108820ec435246658032032c32180290cca0cd419d8885249a) (q (ReplayFast.packedGroup 6 0xac449b821300d2192c4e684250826054456a4069ac1e084c49b8de908762324034816301e203cc20a81f3139e0fcc9aa887d11ce096438f8a570c3e1bdc24f891a80d3084c49b88c902c637a421d8657056208344c5876d13a602e483c822d01a6052445886d713420da40db843500d20fac32d8ad5006e0a7c38387b51e2506de1b481a5036e07440e681230aca1acc7448eef1e4a3fe46ee824100860c9c24148b194ae2774367476d926e084c6f4843b0e7e22043a9887b102e23240b1865705621aac4f1896d213227543b688b113df3d6c56a49d5842624dc6f488c902c627544f1c0e101724c5c93d80d314ae2776188803693ab195c3558213126e23246f4896d21322754a3d902493ab195c1588ad502f207647928f6505ca3e7a464cde9126e084c32b83db25d2273c46486ab13a602e483c8463045a07dc0b849d39dd225b2464c8c91f7d273e76084150869232676e843b13163f043158fb90aca158c26b896d082654841b188c92985058e0b1942e939b1c749d086530ca2002c8068992939713dca4049a18e7e21ec44088170ea61bfc9fd8bd291631b5c1b486ff116125b636786cd12da2c624c5c625221657ba21dc4f727ba3c140fd9197087525f61148137296925e601a91cc92a3526c4924937802e24d614c8825904a1cfa499c883107622043a9887b100a49ac86048ef8afe178482e845507ff0ffc4c94003a96a000c11648c9a4a6066c1c983f28cc319845ca48bf8562005a437c4f702e904c6841845f02611d36060847887ff0c4455441318b0204c21c4c64b0582118c27b84f317fe48e40ab8307006e0e24774856322a90be647a88ac8427084c17c88bf04250be62018a850c6e1ca432b95eb2025084e33288ef0e1621bc10982f9080623245428ac10e521cec440875307fe0da4214874d0dfd0ffe184865b1efe33fc060829911e2404c319888885f31c2c47788f5042721bc32b8a7b21ce1cec43d8881110620a41ff875310762ea41608bd917d224cc1098bd108be2fe42ae86310dfa098436b8a011f1a0be2477c8ef12261ca439d887b08064a84556491388062a12477d0e724fe2f2a456c8ad14f519862008b4a89ab0a6433042c189ee05fc26a871b0581234e23183ba916b244c2018a551225222618492711fea4b0c492486f916a222400b829910de100c53f48b59782222644484031112005c14c83ff080a439c5f48b491752404c39d86330c6e22045f287532bca15aa444c017053221bc542487787221c1a3f0c64b19d91ee64fb840313a51c2e43b944a8d871b0c53847078ca622221c4c01d07111a2e01990de85a7193c169465b8ca24c3a31dc4591ced125e24b8db4816b036c05a463986a2336a243c4d321c50e26072915e82fb4cec0be42c187120b0220ec0f5200d097e0718d8280d333dc034415185c21aac0a890a31eb50546355865a829724940ff83f4802f097c345831d0032234c49a87b9116a005c5838c850546404200bc017297e0a8c808841c802f083400b88ef11d62ca459685590e7e3a0c44088830ea620ec860856b1daa245436e86db046e474a00bc2a320220a8ca078cd5137a26fc2ac870b029224dc515873f090e3a0c0a5815111021c1c31c863b06da1d4c83880170ad61f848a54937a11209c465a890b0192330245ad0391902332466585590e7e21ec40288b50a1a32f23dcc8d304be24dc3dc82a320222d746504937926a0834469825f00322c8464089a5134e332464c873f10f6220444188170ea620ec665856b1cde3b5448a90c10dba1b6c1b882371d764e8c58a493591a6097c49580191f020a8c2019011157d24ae2018a4891a7097c345892b114654a412f83fb11a6097c345892b1146311457d8559054624d42178f0f1e26132c2b34935867602944d0492b84be23d4607868a91eb100c1fd8a9691a7097c3458019207200644518f80916b4c448e08ec6914733fc2d39193013a02f445389251fea1c7407581f725211de60bf8ff509fd1b0e1fd84031519097e345801917ba2ba44988bc1125a22d45ae8bcb11a6280439f887b1102220c41f875310762fa473789151daa15ac1b4836d06e2097c8b8877910621b0c35a914b066a0cec336919f1145234e106892d12620694909873b1102220c3a9883b21822fa245ac01917ba2f043458a7b116a2804130873f110620ec48a8be8916b0ffc5d488b517ca22fc1ec838b08224a4cabe8bd0917f439c97f48b5abc233fc873836917d2156497c48ad87fe2ea2455cdbf0c4d229e18484d507ea55fc2a18e5491474cdc7b7489597420ffc539474d8dae55fa361c7cd17c91a2e3618895284a1a2c3a68401281e2e046f484030716501453081e72bd2008c5bd92b716e9225634586c30e9a2ba45a4829f281e2f846f484050716501453d81e72bd2008c5ec92b7287521de200840314c11b0e00c94208d172b5400c9421053e21dc345840111022f043a986c317d121de4378b4a904b55a443d480f854655a23dccb5d16151d363a6876d96ba51523a6cb5d16dd1b0e1b78e6e8d171cec20090e68cb70b84b0e45b9885e58722a5cab707a3100c5ee43cb80a60cea17fd0830b0244e2134d0830b0233b2104c68b210d07964a39126832b1cd40cb858b24c506460cb8886830f058c84d407398e241b463a4039abf643fc0654029804e) (ReplayFast.packedGroup 6 0x56cc5be4a5f94be381a546c01725992a2e22d8018951300bc96c8fd491131914237830925c623c44444a858c8a3b8c18493ed02ae303a541c3d915030e2c5f1901494ff10ac4c94a7d895e000253cc2ad1a2529de8528f9d287e13fa53ac2ad055600da000c00100f929ce6f58d18833b0674497819a87f323c41fc4a71929244ca47cc28911f129be02c933128020aac0db4a6ba94a2b9a533cf931aaa0ba47ab4a658e4241240a18d1e94c73c3c6a28f411f563eec1738b2294c3018c04d852b21e129761a082e51f2109ee13d877d05ca577a52cc22d045204dc9de4a5584c228fa528c05900a65572527d13f1fbd21f68f7887c8acb4d1c2b2431780460c5a415d333195d196631b900b1056210432c45cf8db2173a526c57f08ba11c46cc45d188c2005a2e4c5c90ba241222e3c5cd0b8e4122341c6832615292e07f8ebe94935254a394a4385421f9c2d685312c3e367a520d2530bca4aea51dc303067128de00e92ae946b4e4c10294469463467c9be8090841f337410784af1b2528ae02e80631a8528867158e18940f14f437b4a0388d600624f9ca2113e50b1638b82c48eef15243bb42d3860a0b4a152c46908ae280c46641df88b60a9446e418d8d6254d4503845d122e00dc2f7815f031a09c413781de841f083c74a820f1b2e37ca514c0e121b1285699b950d07e1284e22e81669423116c23786631fad1c6e38d86470321281e3589535055a49cc33590ed00a61c54330955c91bb54d401b82ad11b9064639a8909032200da501c19713a62e7416e428d85560a324fec4710b0527ee8b390d89237117c8668581003e412448d49d38e6a274a4fcc16f1436390a4fac4f729d120d61c7883493df19141cf927293db008c385496f8b0e25ba4f1c64524f525be322896e93c319149ee439f850a0e7a4efc45b08de24224eec6af011a58724ead32d22490ae615c8733207d0a9e15389df054627b24e9c38f2a99273e7848504934317844d049cba79e4bea162c71b0e3e0b124d0d05d218d262e53c8ba708062a52438c871168e0ff45d34871880221c24bec27102c525be27b8da4926f31349208c6492374cbc9a148c98b024bea453d28d09ee10ea153c2a713c100a61c58411256a501401181f303ee454c99b8733256e192c01444f38b0213cc236887d8716485a436cee90d9d20d62c58c608edb162401b4757860a3232368c24b24c50a36169838d051a3a6a33dc82d108509be0b2826e89e716042798d751cd919862088ebc8cbb160c2f3462990da3daa308c46d0cf5167e7748004899707dc1fb443b9c6e1b321d0c4f5006d0a7e26484cb1f7d0a564e5871b0875098e0b180d31161084e6a593eb1b9106dea54817c81a707dc0ae822680d3084c49b806901a6030c39f887b107e06dc135827308be20d41318433123e3dac181829901ee19744a084f10c6614f43664263907e1f34109893701a630242198f6b05324c020dbc937042601a4069873f10f620fc061960526824acc330822902920584929845f08b2167c3e68037036e03ac1838f8d123e4b0c31786d30a861844812842f0116366c1448d092692415c00641b797ca136c15183fb053218bc1828af481a7084c0db8069126e195c6f480230856520c069865108da0ffa069c42b2906034a0dbc213126e01a433093410cae098c844845f0afe06dc14a813108b223c41ff92b7053e104c20a83a1270249ec4c5925d0bba22f411343a18e2a03ac36894a6852b24dc0348213036e1cfc43d883f04c6117c32b8bf90afe42249a086590c6618d414a8731256e36949cc84f70a3601ac1d082290b42094492985d8852b18a422f9089052a1aa49c68757045a089c9c89253141a28a23abc66102c2168477f8dc30116037c850907884c7084c49b80690cc24d041318de9004619ee22c83fe8cc305a4a1743a1a14208a483c8d051525098e0348213268224dc32b840704c60e846f480230262105432589d320f2079c330867b070a1d5c20089f4874301a41099341126e1cdc1d0802308261b44a17822724ba07dc97746d182c205a4075927b06220fa42c180ee8743101c13188210e720e843b64263904201a41099341126e059422f942d02c6089c6f080b90da2098c01181f725c2274a131c213126e01a40b28de1285a107c28d8bff04c51b46109893700d20594113925d02c6117c368802303ee104c970927a8da3084c49b806902ca089c92e8de1285a208420f83650a361b44131d2ff04c51db643c87d10eda27e45c88bcd12de2e823b6c40107f62d5a383c7071d52391a383c239047a39ca14fd1a7270901a61098937053e09c4034865707b64ba421989390cae247c7b58ea512f20a1c23180368acb25e46b5429f842624dc03480c304520a7c92e949c853f084c49b80690cae0a7a269c8a71efd0a7e06192b3045204dc14f94b487d7555c0c4924729790a7e0d292b301860c74106829f0d66134c25684cf07d610bc48f8f6b050e492a1f5cd4710fe371a14fc1a5053e3efc76e8fa91b92073c11a84830076352a14fc1a5039a07447778fd11bba358411a920884b34acc061897c80d301a40dbc2130046098c39f8151a43e21ea034c213126e195c6f4806904e20f6c49c92e901a61944329842b08c6264a069c27107b609cc13582b124ea25b44e990990d5627ba034cde90cae))) (q (ReplayFast.packedGroup 6 0xf4605180db01d210121afc45b11ba0d7c95981371ded0d7e1af8433123d0d7e0ef930504d609cc061845b11ba0ab4a9a83bd06560f4407a835d06b60d7c21894c9080a141c235837703f24bec11589d3217e145c23085f1035e49545764405a97a11842b743d194fe4baa1dec0c30c8a57ec1e8846b0cd6077c1de9531086609cc135891f060603dc2788941140e4a3a1e8c46f2bf60f449598ef7026e19a4317830727110f4621986691ed50ef623095fb0c8a030c22d846b0cd6077ca98843304e609ac48f81ed0b3e23f4a3941df84e2077a1b1d52121b10d362c0845920ba344a187c0b72baa3642172d317204a436215cc56308c6475a159d27106121c7493d429d9afa0b2a131c30913c507fe2308f3083db237c77441e98dde0d8c800927a826319a423940f38c0a3a72075c215008204a404b80630a660d1406c877321a61d9c0f680ab0be6142427f40bf8ed610047bc40b98b3a11e203fc09923e501ee2f9861e805308446e4402784ea34ea001c029256a0c4400195e1004e191403d871700fe229c8c28016816b10ec304407f804e000c03f8acf256a0c44af0918480ff4ad418880030052009c322807b0e6a0e2c50a95e1280a005c7ce807f040a29dc990407f88220e2c0f4843104e24a9203dc38b142a4e84a028411098a19841eb8a830e4210c41269145137607fc802402780524ad4188838b00062854af0940508221aac1588017004e3c4c1ec843100f613141eb8a81049a01fc9698587251a04c442c89f880ff27342458f2480f71c5c38a87230e6a229c39d861f10f63ca441f8cb1255a20aa013c0292bc20ac400b8003256a0c441c58a15061e4e84a028411004e0f341eb895707b210bc21887150e461cd439d887b105201ec0fb80b5147d01ee45382b10d5601ec1028a3f01e623b437b84df116201fc026817880ff1014565407b914e1aac03d846d017e17ac52c82b280f707cc3558037116213d450393170a3e18442298d39219201fc9ce9367141d009e01495e10562005c00192b506220e2c9d09405082204f403d87170e2a1cd41de88a7279e0ae4013897d074101eea0280292bc20ac400b80030d56142495a83110716285420883dd073a19841ec842f086202e47a78f391d9248ec3ed87d90eba1d9c3518db3233e05e4698819f00f629541108e1281730e7405c8f8b1dc20b9452e877d219637343ac919f1a9e067c03d8a55044238ba05cc39d069a02e42058243046a3bc442c8eee81730ac41ce87db0fb21ebc3b38f9114ba05e414e8ed3233e370407e80ad080a02aa014d2b506220e2c0018a15274257842088029016602e4217843114be57a430f92f101d607a493985150d6107a68a882ae81d71aac1588fa11ece3ca417295b48173501420892b506220e2c0018a150e6a0f5c05c92d3005202cc9d0843101d61b2c0f440eba56a0c441c58003142a00a40598431085e5014208873507ae02e496993a101d607a6390869500a604ec11640eba80a104495a83110716000c50a873507ae4b4c26285a501664e84af0839d0c8a27340758f4b0d560ac40f488ef088e05a451889370ace170c0bc8d7e8173104495a83110716000c50a873507ae131401480b327425784a0295e91376161c32280eb0d961aac15886090862216482e95af13fe382c7008a5513e502ce208838b0a2100a695a830f07164e84af0841107b221940138029108610d415c827509f603da014c38b274210441ec95e1256a009c0018e510622285406a927528f600a4af48263257100a6af08a5e804f104495a83110716000c50a83d901aa52e4af0843b11da1824a3d88430571000e95a838b280a1044399864b004e000c1ec8dd1207e07dc4218dfb285a3502001d5e10e66192c0598003004e4ad4188838b274250142088721028a0f44158801724721bac301889b086202e410280df114245242318028817348e40a281f3086e3ba401b858301724ebc11646038e660ac400b838b0e424e84a0292b5082224647ea86030cc240fc80788fd04e610da301c2b1002e05143998431086e4b4c102816f0c060f5c06f86970d0a22842ee8e930f8910de09d942e87a35784399864b256a0c441c593a1280a104494794e90d0a1b04330901525a610c47ea81ffa2a2062623780168167192c399838b0e4204ecaf08a5f280a0e2c32587330e4205140019239256a0c449d081f31dd209cc11680b30053456c01b400389be009c3258733280a079c1c595e10e4215cc0018a5f0e7e21ec41485ff1169000ea02838b0c961ccc3908145256a0c449d08f09006e0c3caf08189103e009c0f9896d01ee34a476d8003005205a4218909a8007000c33482b08007005c0f48469126e17c400184311f6907a659781e903fe10045be8b6d24ca2de20ffcbc917ae49945ed41e9952656cca268b4683134ad4013864b0e660c441c593a1280a104406f80e30e423c24a8b900500160ffc139900c816b507c1e840278c961ccc1c59405281a009c20883d90716192c9d092b506222a5ca0281ff2bd2180caf092390e923ba4a748275056210d40c480b51529009e3999405040207fc54b858728d60e2caf486030c96423420883dd073a05bc013889b085e10c491c85eb0d2e286c7208e3b1bfe38b470e84371c6a14c40f44a978e660e2c3258720952b005c52f4a93963e) (q (ReplayFast.packedGroup 6 0x3d2406c84f51c4d04c605c84d102323cbc0898dad022a3d040d98f3d00de04c477a86a30ede204c4b18f4900863d1a098c0b9033a01bc07180df01b64274268804d0b7a16fc2da94ed22b63614390866723c211dc45e863b0c4a080489540b9822636b408a8f4103663cf40ce806f01c6037c07080db02623b0c46281b51e8e0bec05c8f3f1f1218942d285f31d710bee7978ef5074e44bc35140b98886133c02c8669284622f405c84771f1234242df94ed0c7506d606d80e3033a03840d98f3d022604c476188c51e5e34946d6806f022a3d04284850b1e7e110c0da875d06f20bec1d341b58a1206740898dad022a3d042858f3f088603cc74c91c10c02036c07180e103663cf40988ec3118a3cbc29280631f1216f42df87211cb61b1411c90731e9104c66d68d25007604547a0825b091611ec0da87690f421ff408a8f4101f251fc2f981310a163cfc3028446826303e406f8cf10156386c194411383663cf40ce806f022a3d0407c810f0226044469281b500a6112c1d3807d007a3d1c70784cf0b4204c405d8922889704547a0819d03663cf40878d2502223b0c23d81131e5e038c3ac87610f0a112c22694c91eee060479d447b8b4a16fc3ee8e5a889b01bc2678c6688971f9c0ce81b3021e04440898f2f1a4a04547a08f3d0df63d247a384cf08963cec3f2866d2692453c2ce92a71e7d112e2038434836b3b0c2268d24836706742dd909d033b038c7a180151e7a3d1c261819d0d0612a48ae904c833b130c2e085b70895005606f80e101c604547a08f450c563b0c4578dad022e349401d811d1e5e3d0c037819d1e7e06cc2848559002a3d24221937f068a14040da8feb298e346c17dc669099e4a0a0dacf2f063a0c9c19180a71dea3cb402c82871b6206dc33494c9148906ce0ce8f3f01be038407181151e8218ac76188af1b5a045c692811d1e5e149c0d9831d064e0c8c77a8f2d19ca49b47a486b5068a1bec7e291b9102106ce06f80e101c604547a0862b1d8622bc6d681171a4a00ec02e811d1e5e3d0c293806f01f221843b4876f21de1d7440983791b720e9c2b0836d036a185c249866d0cd2133c356419d822a3d043158ec3023a3cbc06f80e101c622bc6d681171a4a149c03784390a16067469e87690eca43bc3f188fb0c2a139a0cec1151e82142c03780f901c20c7419383231dea3cb493686b509d21ff43f1875d101a36e41b78560802b047479781171a4a025403181151e82149c03780f901c6037c06d850909ea4d74796844326fe0cfc28086b5002a1ef43dd87c10eba1dcc9ba8dbd074e08f472d81a500b23a6409e819c802b0c8c19f844300c60bec9608279002a3bd468f858f0366292c11e82411d3204f472d41b3a1de1d7424683790b4a16b423d81b31cb513d6284844312bd122e036825b00de1d742398dbc874f349468d87b11de90de6a638db880df01bc7a143299c1e13d479f406f9e8e01bc21e806f095a04547a080e31e920ca47a292010882493c50c866d25921a1c2e185b71cb6017c12083a706f23cbc08e84058c563b0a1bcc0df01c2036c1b483791b5a014c08888f11212107c21a4379822a3d047a486fb068a0da47a2824100be14a407c80e3012a4dd431c88311e761b8c35a8c211e5a23a41bc931914ca346a1d3c1151e8214a407c8119021e045c7978dad1d860d1404a8751074d0ca676b806f895a04547a080f924fa3cf408c810f022e018c2928f2f1b5a3b0c7a38095074e1d943b380431e920d143b9806f046208cc7a28e991cb6070c426404382323cbc03181151e82149408b8ec3021e36b404a83a70eca46dc79d87e3220a1d9c026840506523d140218f3f1c3617cc727404382323cbc08b8ec3021e36b404a91b71e7603e4221848b1e5a0cfc02187731dea08cc83081c31cb50ca608b8ec3046e0ca2245c6c9184257349a493828087010c8828095022a3d04071833f25821eac03786b51d323d143028506880b04547a080e30a12142c79f844312be140423b8f2d0d6a19a49608ef4874f013420285090a163cfc22183a708ea168470744058d4633c477a8e0f039e4182194c04d021e36b408b8ec302323cbc07c83291e7e110caac81a5039e383c10b9175074f10142a786691de90ca608a8f410a4a018c21c810f1b5a04547a0850b012a045c76181191e5e0e9c77a86a30eca1f8c8db84e91e761ad4747811f8c563d1208ac121022a046c7978dad1a4a122c08f819f16e63bd4abc94c6823f046c08f8ec3022a36b40908f2f01f21d6c3b383291c1e34947a1803b00ae3d1c3fc85090d4602b477a831d064619a4299cdb11e5914467a3843d1e7913d610682111d3204dc3cf44f18a12159a194c75b0ece0ca47bc448b8236349408f8ec308e73d0c43a81a5035a383c09a8e7e889b069443a81ad0b7e456470744479d3208441188266886f0fb4796440588ee22f42848cf11c1d0fae6c78d4c87a309c404543bd86ee535401b435f85560ab461a4353817a0cea0a6ca3d15be05344f24259889a27fc3c58f1f13ad07d6484879883bf077c33481df07a20ef4061862f1ed611ac1a983eb08664acc77b813704b225f4230845b240e00dc217830505261ac40fa90a11dfe4b9c28f41f583ea2e946b985e9288246ca0efc3d1077a030ca9a845b11ba077c1af801d08d655744c9842b04b1) (ReplayFast.packedGroup 6 0x3c068406d802a187c03640d18a6e15b2054c5a11e8501b650e8f44802b3d0c0548f4109920054761800f034a02a47a0806d229209da036c0a91e8203446d6806d1a4a00ec07d800f041a04542b7856701ea148429c85370a7a142479e8f3f015610e43b287e309d23d1c35a88e9062e077c3594115815213247a040d181523d0428e80a91e82159c0548f4109923d0a054c0a9034a467c0688f3d002a3b0c00781a5022a09dc1238e5b04963d142d682451d32025c1248f3b045e416492c852500c602a42a68d2524fa041c0d48e0f0dd210cc2848f2f1e020d0c7a490f10dee43bc0de411581a23cf429280630152153400a8ec3041a088c10f8e0f1d3204a408a8d2524fa06a401e8e5b1e8606d408e41b3848e06ca0dac0151d860694123823d1e8a06ceb5185bf0282272c30f411d9a4a041c04b842b08663cec79790ab06863cb43a194c91a3619a46f24115a1b602a2068c0a9034a467c69280a9002a3b0c0d280d11c1e06a472d8f43048e170c1d384b703420b14a378111a09a3d1a068c1a504463e647a140b9884e3cea056c3590a8645fa054c0ad1e86003c0d296fd0a9a005476181151cb6091c05484ad24fa3d1c22083a70b86129c0d082c5209902a6088820d1b5a003c0d296fd1a4a00ec79780a91dea346c8c4912f2d1102a6088820d1b5a003c0d296fd1a4a00ec797810100b202e479f844301a20de43ad87671a16047405440d180b2133c33482b108ee442448f40b9802a3b0c08a8e5b048e04441068dad001e0694b7e8d2500763cbc080850b0a464bcc06880b90ed21beca6490ef1e92133c334843d0d5a3cf4336914e822b0444106800f034a5bf469280151d8606a4707821d1d3208e408a8f46823b3cb418e9132822b16846d681151a4a01747978095087a2fdc7a48ef51a36512208ac4cf1a4a36b42a68f3d24fa045445e86ad088619b43d68f3e822b3cbc6d686691dea346c19d8df68223003c0d296fd1a4a3cbc6d681110df63d247a3843d1e7a3d0c26781151cb606a470792d124b6142433482fa822b005476181a5001e0b32088cf470222133c7a141119e863d1c00781a52dfa349400a8ec30222346c334925b1c1e06a41668e5a82230054761800f034a40847a285271e8e5bf4692805d1e5e36b404a854d022249f421e8f4904ee08bc5a8411180760404b448a390ec21d8c3c288130ac2029c1bd40d1820243cc05540b980765a243ad8767020202ac1068276815b00542198ec280df1b9472d4015802a3494036c1a5271e3d0a00ac06d04b611ca007c00f1e8a00547618115008718ac7a04015801e3d1405c80e301be0384457811d1b5a3cbc0888e0f002a1e5c037831d0646010c7968e99047a0a4c1898215025246ba037c0150ed2037c07080e3115e36b408b8d250076034408a8f4101f234f40568f3f0a124dfa00ac1111c1e037c07080e3115e36b408b8d25001e02e4037875d1b7a06a472d8f43074e005479e4111822e0474068800f1e8a02e437a8e99047a015c088828903664b3ca6441b38172044414480df01c2038c4578dad012a045c692803b023a3cbc08a8f41001e3d14293806f1b72276c3ad8343068a0cfc3b38f3b1e923cb461083e906261b2418e8d3d1e7d044606f80e101c622bc6d68095022e349401d811d1e5e04547a0800f1e8a149c03780f91a363bd46dc89db064e1d6c1a2833f0ece3d247968d3d015a13d479f40d1801e02e438f85f30c1604547a0800f1e8a03440888dac81a302e4068820d1eb23cec0a180df04060fbc796800f1e8a090c08a8f410a4e03e40d98f2f023a04647618d2500ba122cb5641b381720344106814301be080c1f78f2d01323d6479d8837001e3d1412181151e820da419181b31a4a045c20241b3822a3d040078f450a4e02e438e87190e3e01bc036805d00761d0c6548d1b14ca3cfa068c1151e82003c7a28527017201bc07c81b31b5a02540da8ec3022e04746928f2f00ba00ec00a8f431e7a0ca41d38e5b06d6568474c8043078202a479d80d10ec90dae01d805d012a1e5c869875d0ed603646dc836b01510f0608e8f2f022e349405c806f1eb2010c10e887f0352383a1d3c13f0b861b92194c00f002a3cf47a28f43017208f412082431d32396c79d83c1257906d608a8f41001e047a0d9c1151e82003c7a28111822210120cec4d1039e26e2098c23504663cec3978e5a801f003c84e404381721c7438c871f01c20c741918042801f04547a0800f0a5214942888f48808737f4796400f8b4a02e408a8f4102623d0c2dd85bf1e7a396c0d9800f1a4a044c83d8ec320a20672007c1b31e7a02e438c806f01f2038c0708119022e13447978ec30466003c1a28f49008637d20d9c1a5271e069405c8d250352383c09c8e7e833b354474c82731eb104c67a18f3b01b6038c07081311d8623147978343033a36b408b8d250076017404a85a5017201bc07c85bb0b7e3cf472d823f001e1dec49d81a90fe2346c70788fb051204e468f8f3e8263096c0988d25023210d2098c11502623d020cec1151e82043c0888d251d8604c67a181138b7611ec79e40b981723d0a075c42b1e7502e605c81171d86046479781131b5a025408a8f4103663cf42928063033a03e4071804d09a204c4284850b1e7e110cacd80f308ea17cc74c85a10462383c46180eb21a6))))) (q (q (q (ReplayFast.packedGroup 6 0x14c063844308ea34142c980071c1e044c692803d041a3d0c01d81b91e7a028c00a84af020e01f43ac875b0fce1dfc0ad81250026049c09488691cb63a64336824d031a068a089c053037902b62198f2e8123003c0dd8090801300540898059039634940048f2f015a532468b831d02b102b60048f2f039634940898059000e383c08f81291d32049c72d80150cd202b443f831d064614ca056c059013e12b493e817108822fdc7a184a7279e4aec2ce8d5e8013072c0038e0f023e049c72d819d063a0024256927d02e21104a3d84a28013072c692811300b2001c707811f02523a6404f81271cb600240928f410202010400a800f02da36f4284850b0eba3cfc221894701e60a1c7a28f2d0a4e18ac76180ad084e3d2479d824300fd072e08980590379044e089804d809a06f6007808d09a23d0a089c113033b34940038e0f023e049c72d81291d320494052801510fe12b493e817108823d0c25392bb0dca1ccc1168e4a823f047c7a14159864644cc7964113863a0294007811329320c9208fcf410202001c7078041002a047c69281591e7e142c979816d0ed212b493e87810f123b5c0ad8f450b26067c2f44159823e34947a08101000e383c02080a5002a02a40dc8f3d24fa29f40ce887e823f3d040038e0f002a1344819938f1d86070c72d811f1e7a14940ac8f3f0152028c7a081010c563d142a083c71d3206f42aa855918cd06f602f80071c1e010400a800f01561eac8e1833d209e3cea0acc52500be040402080950a1610e40558ce70ed21d943c087890e8e1f8c0ac9577070e13a42d485af0c821c4a08fd0331d863d0476b811e837312dc82341b5888217a42f7859d051e1c820cfc0071c1e00542d285c32bda396a089cd251dea00547978d1b28e900ee7a1851b002a01dc95385e30a3200ea054c077088616940038e0f002a044c05495cf0b863d1472d82411a2a1e1c82887670ebe36f4692804d20664e3c76185e3111e33c2089c1131e82034628b80d08227067c69281130bc64e3a0cfc101033e3cf429280071c1e010422185a5002a01f43ac87630fce204c2468013036a396c2df8f450c563b0c2d284431e7a067c0808015000e383c020807d0ec6204c29287590fce123400981b51cb606fc00a8a0e836b005483d90510a4a028c0038e0f001e1f746a895d71b3e3b0c74c8f3b1e8a0c7c079889f06ae14247a4916d1e5d044e9538dad033e110c79e85250b4a003c026808b08ea14247a180071c1e005481981c31d86396c678823302261d920cfc4430a9a16940038e0f095a49f47a1804d1ad240cc9c785e308ea36b476181c30a1233c472d87690f1255da054c19f095a003c7a281b51b4202a20dac4ad088614fc823800f037206d4b5c8f40836b1694007854d0a4e06f472d855f0c5615540da8ec31b5a087c92641bd895a001c2e18171252a013423a41b9895a411c2d2853f001e142428b851b1e8236b40808527036a396c6d08170836b02540038e0f002a003c09382410fd6345419e87871a761d9c6788ec2815334940cf84ad208e16940038e0f007a005474c81b50a12145c28d8f4102e236b40808e5b042a02a405541b5a08e4aa4811419f895a573c7a1419d8eb61dfc90240bf800e383c10b8041002a396c09380bf0b4a06743c0815b0b263d0c26b85e8833b02fc0038e0f001e1da46788509099a35bca709588817f001c7078127042e010400a95770f0e41443bf80bf02b106166788dac82e704241334171a4fa170c7a1416d9b7a03ec8fd4007800e3d0a09ac54901ed045625c8f4682271f9c150848d00260612054d23f1aa1001e0038077899e3d1a024c00f00ee0d0c7a4889f1e75001e7a18007015217a2003c0491e7a16947a1819d1a4a001c08981cb03723b0c72d87dd0ace3d02089c0a9026a52d201dca0b1e81001e7a185a500923cf40548d25000e3d0401d90311d8500ee28e8dad0a2e3cfc7a3852b08724f5c69280fb0076142402b87e90ece02ac106821122423a62003cf43000e3b0c089811e800f00540248f3d0b4a41ec8288107095e14947a1813500ae02a40e5800702da1fc411187631b7a36b2003c50900923cf402b80a9002a23ec2468f3f000e4a9c03e8dad0eb604543b38e9901563544106902f1cb504d67a181351cb604dc74c801502e216946a887870ece02a4835850900923cf42f89031039e3b0c69281030fba3d0428e918f1b5905c6054870c8093015c0549163088211d428481731d320124b148031024a04e409a8e5b02e2190c8ee870c82e308e422080152516129c252950723564afc79f85a501ea14847a28d510bea1e1c3ca87fb03de13ac1ee831b11d101260548057088211d48b18d9d0152015c8b1844108ea077c0248f9d001e0574ab580310152015c8b1844108ea077c00a81710cc61914321961d00460c6494591ab11d227a20b8c05722c61104a57866b0d0e129c2e08f42809302a402b9163088200dc67481711e8602a402b9163088211d40ef820d02e63a6400a800f1dae01240dc81cb1e8a1c1c6928e5b1d86472c0cf82892c7617a20cfc75f0ed6040c02e80970a1200540078ef50f36388c0cf843d1b5a3cbc7a4851d254e0e0415e833d01b105ce0548057088211d40078137022a3b0c7a18ed71e8a05cc1108d732c1212842b78042822b04dc10e962881a3) (q (ReplayFast.packedGroup 6 0x3cec1a886390aae51ec6fd831d1b4e36b2007c0071c1e0134692805d0012010c76180011e7e026c00a8f47087a3d240078f41020e004c7a18ed70b863d1472d819f024e09043c492e527a60d1479d84271e5d004e0048f4728de1a1c33e81b51e85003e0078d230013010c7618013001201140dd901a808b0024024820d00863b0c00980071c1e349401e8045095a3d0c7a381bf09b23d2403680771b5a01bc28480ab036608ac21587651e8a494c79d87d7073a103a037c06f001101de28e87f880db03ec0634045800e383c02280011e7e3cf40218ec3002a23ec3f887631e06041405640098012010c7618013095a024493e40098092010c761820d001236b47a0801300ee041c036407780023cfc0228f3d11f61fc43b1804900863b0c10680091b5a004c0038e0f002a3c0c036d1991a4901260218ec30026091c0078277037e3d0a022cf43008a010c7618013048e003c0df8276808b16940218ec30026091c13881a1279e0b1497d806c80273cf40218ec3001e396c03b80450b5a3d147a181d5204208348cf80431d8636b40098008808b01dc02480071c1e396c09380011e7e3cf421c852b00c6010c761809b00fe23ec03e87870ff61d9c70d84e90be61ad40228f450bea3a6405f820d043e36b402080ab01fe02c43a28f2f063a09e417b94771e5902fe0218ec3048a12b4102801d25963d0a022cf3d00023cfc21c852b1cb6012403f849500fa1e1c3fd84e90d6a011433686ee808b3cf40008f3f087214ac72d804900fe125403e87870ff613a431e86b51c361e343ef88fb095a01dc0038e0f024e018c04d800f1e9223a437086730db245e477a80450e8a09e413f80bf1d3208e42fb87b30fa60334203825d0752302a066cf3b07c2103205fc06300023cfc04d80071c1e049c21c80450e8a09e40218ec3049614ac3fd84e90d6a386c2f984ad001e02a479d823f081a0f74a998207003a0f42054c3ed2a3101f672d80071c1e010c761801500f901fe0038e0f00863b0c00a87ed20a201f6aeb80ea80ef396c79e80011e7e001c70780151a4a00f403e807f00ee23ea03fc07d000e383c692803d0092396c09380011e7e3cf421c852b00c6010c761809b002a12b493e8f431e8e13647a4807f1e8a09046cf874b0f0e1e3c13c87fb0fe213a424a86b511d21b843f5810501f63cbc6d6832d28ed01f669280491cb63cf40218ec30b4a16b47a2807d095a467493e407d80863b0c12580071c1e00f40008f3f1e7a10e4295801501523d04083807d0eb21d8c3f387e31026564470d84e90ac21b642f990671e9102a60218ec30496549203bc7ed0fe241443b180cd1a29012672d80491e821424037cf430992159a024c50900023cfc0218ec30a1636b40298d710fee083474c82390a9a001c707812700023cfc79e852b00c6010c7618f432066349493e803d0239010e0248043009208dc0038e0f002a01bc05f8e5b015255dc3c487a100ee033c1334077809202fc72d80a9000e383c0938077095a000479f852d046e026c00a87eb0f06040c7978def1a4902a62d285ad015102fe03b84ad00023cfc024852d046e40746928103017e3a641268f471e8603440898f3d0be610e4105811f14c2185487793d6823f027c007833d01ee14f47a48351069610dc79d411381a23cf480e80bf1d32096c08980011e7e01dc80e8d250206017425680490a5a08dc04d87730ff613c470d4113827a093404f8007001e0cf407b853d1e920d141a8834b1e5e3cec79693131bf608b2068c5c32b2502fe6928103000e383c03780011e7e012411b80150bea15ec46140a9ab263cf203bcf4301523a6404f8077049a02fcb3d8d24817f000479f80490a5a001c7078015001e017401e810300fa1d643f387e3057e0cf407b853d0a723d2479e843911f6564430a86e109d901de02480071c1e005472d80bf1a4a00f4081807d0eb20a845218076817f3d0c26480bf018f36b428e856681533d0c02480011e7e001c7078015025217d43e388c31a4a1e5c80d87890386396c6cf8077aaee3cf42d2959280df001c707820d042e361c6d640499e863d1476b8077009202a4063806f24f902a67a2807700ff003c815406f9ea236b2024cf4500ee001c7078015001e0344692803d020601f43ad8767009214ec2b485090a3a0612024c015000e383c7a280d11a4a00f4081807d0ec6204c3ac879305421d740008f3f1dae3cf4295806301363d040638dad00a601bc72d81270466060c41e804904a2095c74c8f3b08124642037cf45018e36b4029809d1e8201dc0548c571dae3cf40008f3f0a5610e400a80071c1e0344692803d020601f43ac87e7091e1cac3b188130eba018c04d800f04aa01241188131046a3a6479d813d2576227c1e48f4922b619bc01b82790e8204ac09691870505012604e80011e7e14ac21c87e7091e018c04d800f107a0cf402480f71e5e15247a4807f0dbe3cb4037856081a301dc0078da0818f001c7078217001102a676b8f3d00023cfc0038e0f0b4a16fc47d8e5b20a655da037c509262900ee0038e0f024a049c037401383aa486a000cf43000e383c00a80131b5a02a40dc8f3d01a23d040048101042e08547618e992066349493e80010eb200ec72d8a43090a3d1201dc13d0dc9004e7a18077001e146c00995e31e81004e007851b2662) (ReplayFast.packedGroup 6 0x1c20b9c23502e507963da83ea83ab121c659410182024bca0e5c539222506f632193be830b0e440c241bb8006502a0dcc64f200506d61ec8872800b1bac00241b3a716168a0d1c6452759068625692c6833f06dca7b419da67607920c6c64b0d8d0616327829682f7000c248417187b23efa0b6cee318b9056e20d958282b313dc75b8e8b297904c600b812d80b20ad2095c57f1341033e20880ce80e301c454241218c8a055c143959913e9047e22d88dc823b4cbc19c41158cd23ee2089d4b7286d04462ae82190c61042e001806881ff160494b40f3805a006cb0b40eb9586100c5f540d78586301a068c0590cd500a675580291db9033e1c58a04819b308c62040c781ce03a437c40bf8dce2a7205ccf931eae39ec7728fcb11263552058d41f16422dfc14d8bdc801f0a9c00740ad88b2417a055c3010571029692e83368123186c97e40859dd21ea203fcbfb0ab2302a03ece5905d639aa03bcacf003101c6322817f05560ab4afe84fd006d01be30981b680db0c0420983f480bb02f419b4045a4a633e4804860a807b114c1ff400f93e227dc14d89e68013003c01e8001073a00242568d4b00ba01b46e480451ee9003e004803d0022003c4e9873500a233a416590a5055e242482483d329ca172c8b784dc80db00f42558011001e0a1c152405d80ba00f400494c9001e1cd4008806d003e00d414582892a6a41240fa94e528f6172c1ab91fd02421372036c03d0956003c152405d807a003c39a87c307a5003e01e8001073a00242d2809f0142024c04e80a31b92352c7ba8fb31d5603ec1a3800f00ba39d47e18239025e2c4a022d1ad1b71003e004803d09560114000805d001e170c7df405d81d2039c01e84ab0ded011605195fb01d2028447089a9299248d4708403d802200242d284ad050a00f4336849d23620e745158045013e028404e80a31b92352c7ba8fb31f5e3aac07d95910a561fb4877905126ee39d41e28fa9009b08ecb564045807a190c008828523625314466403d80223a8499480e7050a0a92008c461003249cc01e8cb319a200445698045148e161c00c82d103f62be2022cb05164e2cac58d893f10aa202c42e403d996600f2021cced26f500f601e927308c2006449e403d801200f40bc80131b1e537201ec461003249cc008800928f648d42638d2b1d5a4ad443840139f46359c1758f2a8023118400c801324e60024a9a866b08d22334319864319a243b400880a5007a0cd49a18d7d0b722c9c5958b0516361b6423e86bc807b029417a832d02f22c9c5958b052926215440595e6802354d4335864321da0064668927306760ce41b482f50b722c9c5958b0529261b6442788630ab21c02004c01108c2006400480138142027419c809d01424cf403889048013004400984bb09a200240e086710cd50026009846909a212ec00883db00860022009c01100261794042866b097620e4674401380260044234866b0cee363c38d82de80270044230801924e612acb7e8cd101c2038c37984bb0089004605784ab009600f425d801101ce03a49a786f7110a22dc02289b48023199c22b8461007a004c05784ab119a29d400882870d9e179404384bb009a02bc8b5805d0bba0704022405d850e012c02e861b1e66012202ec7250e7622043a982870512012418a93d920d101363679331127a01340e98fc2809b24f402681cd1f8501361168a5e8023004c46682870cce02bc255931b007a021c2308457002629d499888cd050e0a241f88011206a073411691828023004c46680af08ae00f453a866709560a1c00886ef2a4210d4138870a80931c9439d850f230500f6009804b2192036c67482cb02364c14831919f015e12ac25d846508ae23342688287296a4c5c02490c9262e037c06d919f008a0f6c95a892f214208948c140158f163892009c04b09761344333846508c2133405784ab002643248319317007a0052024c22d24aa2ae451282611ddd00f6333803c808700ac0188c4a807b012c8649317015e53141ed80448027134425d84cd0b1600ac057818f010e56f475788530e32004c0e6813702ba224402186ef007a0116007804c808710ec2a0937f0c3a270c07b830321b100f601e8dcb234657445f8403d8dde0052009c4bb09a2063c42987191d5e162c04381a5099a00cc02580af028e03cc21d843f206a004c377842f002b495466740138066162c4298719028e03cc3778df90136094409280310b4a004c926899b0c4a1484779803b1ff6042c00a40138dde3bcc009803b9ec23fdc33a8fdc802737e404d80d70216004c00acf65069e19d469a8e7a80273f947b48e451d1a377c21c817a801f26047e140098cd611a4b7e80db19d1001e53483fb150d000600481151e860024220800f0b4a128ca31946f00863b0c01d8001074e06fc73482c50221000600485451e8a013469285a52b263d040838f490a4219b40038e0f007a01740008f3f0136005472d8241008a004c79786fb068a18e486b87c91e76532468d839d21f249743348059241501160268d25020e3d240008f3f01363cb4474834b26ea20c48a54013801215147a28e5b0482013469281071e9201740218ec300023cfc04d80130eba4f4c05c4013801215147a28e5b0482013469281070cda001c707803d00ba010c76180011e7e026c00a8f03084e))) (q (ReplayFast.packedGroup 6 0xe44848433110900e61c6838b002200bc6c684330072116492c882313f500e62158433071a00bc6c68431071600442bf812b04e600e42d1845908ba11040278a4f0799013e045838f071a0e2c1e185bf033a01ac7ef8567065e3fbc00b92d5126e298a01cc4310866156c1c6842b0716004439a857f0446488419b90e5227e03d41e68441007216fc46c911a807315fc2d085d4802300441c6838f009e251c008871d071a0e3c01c804f011e1cd42bf86cd0da6028401b85a108821154ade89450bb605ac0cc8da3016e464c38e86cd0da6368c19585490716159c88d92211372048a047c08f0da6028468e408f81460e82027c057007300e402c804e80fb1b3c63f86d2809f00e42368011071601f400dc01b017a111402c830f1476240a01cc011071e0e341c5871d0afe013c01c9353006e116422a894708821b343698db50606023c062830f129e01ac19680ef044e09ac09a843103da2d348438d1b0d522bf45818fb881df0e3c1c583a529624282062c011071a0e3c0279353006e0e2c22c807c811f4e44454808a80fb005c4c5404f80221c74b078011071a0e3c06582b48023004439a857f009e064c06e8dd10bc6546a027c011252a00447fe86510c8a194c95b87350afe1784027802b003a065c75290ed0d5e023c0c883d70842108c094404f8bc23ff43228653025a004495b8ffd0e6a15fc9a980ef08da000c322865321da1abc00b8013067602f44c54013802e365449b85671e4235747b08e3f1f720b9c21689eb035a3baa008cffd0ca2191432992b70e6a15fc0098011085e10a42b290ed079d00462bf888502ce03bc0b4801080274adc2bf8ffd032e1914329873500260f5cae190ec802710944434011910a12246b5804f02d5003e0bb883504a2003c312838f032e4a6439a83d7085e05dc41a8201227e0e3c39a918325460074008846b21ba4d0a008c0311fbd003e0bb883504a2003c0cb838f003a1cd41ce85a501c6186c2a485450a76081c0ca83dd082240fc0da84c50be2416404591eb1d4a28342178a0f13d6004c9a58a7319ea0d4411a840b0fb61e24aeb807c801f003c267817900221cd42c581970bbe09f40bc817711ca091441a82010c36094401880c519be0a0413f82dd13a503160cb838f003a00c439a80e1082e0f5c47e82d906aa031463e9182850320d430d8251032e0e3c018873519be09fc16e80ec84ff20d41009183005600c405d83892ab9091639a858b032e177c00784cf09a212dc2f28177106a09441c7820708224ad4262800307ae0d6cb4f86250d3641643198a0d145e1cfc43d90910f7105e600e803105060ad2007c27d02ee20d439a858b032e177c128801d005600c4429935b048a12d425d84b9098a3a5c302800f082e337c0bc8283006223948aa82b682f3105c0cb803105ba274c1ec8421084605e467989ea801f05dc41a87350b16065c2ef935b098a3a5c3028853097212ec25a838f003a00c41ce8dd107ae0b7499b80e124b20d5467989eb04fe3a9406288bb001e216a13fc033003a00ac018914d002109f60bb88350e6a162c0cb85df04a21784951819482ef09f400e803102ee09fc1b0816e84ff09f40cb827f0b164d6c0bb816f08be005c39a84c5131509fe13e81771ab509f60bb8f9904fa05dc0b7827f003a00cc345838f23d611da13fc01d006211ac15a427d82ee00cc13e9269117a065c39a885305aa09fc2c5838f0d320f5c21181970e6a0e3c429858b05aa1a641eb904d003a023c13f842102f239844f5427f8b160e3c34c89d284fb00742c58197071e00cc39a827d173a274c446863e84fb05dc0cb838f0e6a05bc7db846b18aa42c20bbc033005600c40b38177146e09f47db827e84fb162c1c7803104f905de0bb82810507199ca6242818062007415a81778bca0f640bb427f8b160e3c51b830b0d1509f6446950e82ef0e3c0cb89d300660074018802b02ce1cd442992230a8a2474a87849d02ed09de4ef86670d2909861fd839b0d1e054c504424d8eae008a123c46908ae242424e86a70c8606e47ea42458932214c3b685da826b092c09a42438d7632ea120c92507e508fe2638ead002508f6377836684770f2c23c4225844a2802062c335018908c62c4858b14ea0d4c01b422587f6282210ec2fd13d5085620183fb151d084630a8ab483d71604682860e825f03a46a4877680fb01f4681412982f228344f540fb8c8a1b3c4f1931706c5036e7df85a5073a027c050809d01463ad47be8ddd01b63a241dc83b71eca3f44a6d8281047603ec7218129042a0f540f586b50d721e5c3d780c70cda392207dcfbf0b4a036c74483b301423df41dc83b71e9a027ca6d8193013a3774015802d073a03ec9768ffd0cce492a07dcf651e4a47dc8a3827c81b702746ee80a11efa027c75a802b1f7e0e749bb812f0f0e1eec3ca821d1c86036c1da8fd129b647c41a4827d041a084479290431ddd036e04f8eb526ee1e3485a87870ece1eec11c812f01463fb404e8ddd01423df406d8093005a3d941a3916123ee217c8dd831d1ac23e5407d886109c243ea10ec39d013e3ad49bb878d216a1e1c3b3812f01463fb404e8ddd01423df47df82150082219c89e8ff329b60ed47b28d531c9210e433686231fc1053e20189d0829b05340a78153146507d618292b483df1ca41d54071abf6) (q (ReplayFast.packedGroup 6 0xa2408e40c7813e05a4398908911e216845cf40a5803e004c01c85a11e1a004c2d0809f0072480c3444021814a10d200fd08900a60f6a00dcdc30035004e2bf80130882117422c8021006600e42d1908900a6494c00f82f12176094470681fb0c4a03d49bd812e803f007c01c801308b2159c844857f0b46008406d845d006a014c92986a9003603b4139821f06760df4063842d05b6277458140ed8ace283450580c681b740cc045810f0459007e009845d12f1006e5fc8c68802700e42bf85a32112014c929809f01da004c00d84770ace007c1558a750cd2199c0a191e307b62464b1d82df00b74924a648afc803f0cec19a821f24ba016a00dc0db003e006c5284013a11200e4029837f2dfa040c23b91c70d66016488c801282070f6c219822d19de0cc400c8a2e81db4acc219846d0186077c31440db813e07dc06d846d01864acc68e84330159036e0768ee301b503b60fb809f007203b405e8fcf006e29d4182824d08520cd2076c22d086607dc04f833b015a016453a82b481b700e423b8fcf003601642d340d7a092194c9e040c78d660f6c7dc403980a600e48c084650072178402983db0d563efa056d1370675022601a8653011100e601c845508ce117ca13815f031a02b48668037014201f2056c03908aa422422f83071f1a1b4c03e84fb12361cc41724089860e01f201cd08908be022400b898b0bc2422422f8089002e00e422a84650afe119c029948311ce2aa44788d1325a60bd4182935b0de2334466686ef127a1aac4288f6901ae2c9a044c03908aa1194233808922122aa2044d08900a61194063898a80af00dc47895c8807342242f0845f00a600e45aa8089015a43e402b40ad8112509c232890f08aa119c844845f015a059a044c5e100722d5422a857f08ce0224398867f132a41240c790cd20961892044c08908ca1aaa044d4270bc200e45aa845508ca15fc233908908be057c2b28719056a4d1c14380db010e36ec04485dd176203b41ab833681db014c20f80f7245e1c2206dc4650afe178401c815f268e159438c842508be1374ac680db0bba078c88788a481b7119423382b5050e057c2f0803916aa117c02985c91ada443c6c440c780d21b0a01cc46508ce178422f8ca3097212ec01c824904ae094c0f180db03b900e601c84bb0972119422f846719464fbc2f08053268a031c01882890b8e0a141438d6d07ee4ac4a1380db299229ac0348b2081b70724a2d40c78afe179a01cd35300a6117c84484990072015c233865d08be119c84480ad860a4d0a02bd0a92562493445c83328073117c00b8499093a542425d84b927de11542f080530492095c12992791d0e0774384893d047e29aa008c103021234fa007c00f018a00e400887350afe2cca029c00f018a00e439a857f20924d1c7528d26801f0044007857f0326015c33f87350072031402983d9092d015e02b800f018a471c65c8d8c80af003c2f181930afe117c2d1846d01d9014e9dd8720801f003ca13801100a6031401c8ffd2776003c2f0845f0e6a15fc3df812b265e4ad402b90b91d662a949b4861b24ad015e2bf87350022014c06280391ffa4eec00787bf02564cbc95a829120fa178422f89cf00ae0f5c2ed8a530832440c24c911a80af004439a800f08be00e44e7857f00a603147fe93bb0f7e04ac99792b5052206641058e5701121aac02b8499138603dc20b823c80af117c00b80ac80a7003c2f0857f26b6065c01c935320ba485a007c0db00ae5564029800f002e24dc063856707723ee2063c5671c7e357474281a9145d003e091805305ae036c01c801108da11649a98037032e04a406383b50186003c34841298072004494c842904ba0cd2029c12301b619b4062803900ae1cd42bf8dab00a611b49a9812913a62352094d3530e6a109487e88d480a7005c23b80530ace24dc0098f611e423e6c13d8dd881531cd40cb883501520f5a091c0c50072004439a857f024611647fe8655265e0a4419a842f08520352091c0c50072004439a939f1ff903be2d08dc2815b1bbc668893d1bf2131c546405780ae02b4076d35300721cd42bf85a10bb6294c22095070afe3ff490b8cad02ed02b69a980c500721cd42bf819700ae456c23b8037265e18bc05640db818a1aca063c42f067503160639353018a065c06540c580723ff406380c50c9215fc446873521da03b2063c0390cce3ff2062c4650e6a00e42bf888d110e065c7fe86490c8e00443588471032206f46bb89b5018e3c1a056c17702d500e601c838f071a00440778947015a027401b80cb08b2110422a8db5272216944bc80170ace1acc062893707660ec41d78d5d1fd23f347ee8eeb1d0a3d84081809b0a5606ac9ed40c58ace1acc92480c5011d02b6077838d071e02b401b80110716036c4bc955c815b036c008838b071a0e3c09180ad01de00e465c8129268205aca134129a106039439640db82460e3c1c6838b0022032caae866901b502b62bf80ad08d64d1caae4123871a03bc1c580112aba048c2358459268e2422091c38d071e03bc4a3838b0e3a1cd401c85a1045a4594008955d0532048c06588b307f625da091c38b13160e2c3619011174503be1c6838b0022294201cc01107160e345288038818b3a44b0a8a27210d023e35492dc809f0e341c78037093e12fc10492d48073) (ReplayFast.packedGroup 6 0xf64a028a090bd6423a089c11308ca2fa409194970e7e220c41d862d02260bfca48412388d6044a08ec9ed1bd1044e39f887b102e044a08ccc532029044e5e8906d1795043e1568188811f023cb154107811e4302082c08f0f05040e0478d808203023c3bd40d9811e0362053c08f0ee5027e047883c813b023c857404d8cd23c3a021ccb3053e190c35381032a7202bc0218faf0372041402684dc8087040c353804324e5013635380af1a9613247dc804d1f66150c0ff404d820e1494353800900c612b4336959108721fa43f690ef0ff61d9c828809d07161f0c2d883bf013e3dd47d4804d1d55027623286a70c861ccc185810f119a350404e85f31b92139c69e80a70201043e1ce812502820514a578e751d5638a411c81a90305010e35386432a7202bc6a582d90372118425687332bf63b6c06884570f86010c46683bb02820514a5784ff00fa39d47558e2929d244d40d4831d1cbe3722081c6a7020504163538dcf020712dc7df40ed8bde014c2f840e7a92e527a06dc9fd1426168a06bd2a302ea04e44a340cf9d823432066c153222d00966628bd9283a033465e80cf24624e940668cbd01ae31ec64b802518b63b8c660873f11021d4c06d8cab198615642b58e650dae26b465f40db90f6205c1068999274624cc66140d7819a32f4012846518b503362608069019a21ec39f40cd907e197c1fd8cc1000630da012cb1d198a1cfc43d883f004a32f45ec82a307f6197c61b810b1981009658e8cc50e7e12b44cc80cd073a1ca406b8bd90802100c5bd8ab503be330c63d85670faa24cc2b88613034a01e412d85c507b6009206bccc500322f642008b7b019f077c91840cd97b2033465f8c01198a0fec61b8003256a330417a8f1f1985033660080cd17b22c7450f80790e66331439f88810f6e035c14c82f307f60bbc61b82bb07160c2c6618369133e0dbc5bd84110556033c118901481af331439f887b1406325c0a984bd238903366008733198a0f640668bd90032100c55a81df03764e92066c3d917b20fec61b8003207e4ad4208867a818f3e7c1748f648137112422886a4810755647df8da10106045c76e81191ea2070c73a823301363e1c6e4831d064e4d7c8998f12814b1cc49d440a18bd6389204dc1a51ea2073c6e4930309ca38a204cc6ef237e0d9413190f8810353240008f8706823e1c6a5810506e64504040409586123c5a049c0710e1d023e4e2873f10f6213c0478095138a268c4db810b0125025643d8805124e240404d8095080623040ef85131309024e10d8968811f023c04940978612222407d4093812621ec4e28069100a026c04a89a71262499c4c381df0806231a049c907080224c2047c87b109e023c93080930802025c1fe890c812f000c5f2409390f6213c04792611052025c04d80930132028400195e9132e497c4c48013131d028649883fb12e9026643d808f109e498476780031241024e4e288ff021623dc1fd88f2811f21ec4d3808f12620fec4ba8003137d023e41489c50126025c04d80991e3e26cc49883fb080225d4483838b256a1044182830b13fa2634201925f118e4e544ce408ba7723c1a02dc4fb103e409419b403986122542017c4171fb1007e05080a301ce03a4b08401b81120ad2009c02f0e62004c00d822b018600e4844857f0b46325406d822726c2083400f805b0c86159c5268433123210ac052813f011624dc1f28a2e8117169400c832f0cd2352c71483e71d564b5c73a405b8026006c113826b007200bc398822b018642240298fcf2a3a07ac220819b2176442c35984be805f422402983db0026006c11580c3007242242bf85a3192a036c1138053005e159c358953508660b7ca648afd13d62c0c92485c307c900be00d857f0072004c11580c31f9e110401790890b46325406d856725be023a017c57f003600e40098c950456030c0d193812112168c06d82270862159c01788a30d623712017c0390036004c11580c30ace089c21884330afe32540d193812112168c06d8053065e1b4c3678d0503d219a402d401ba112014c00d83db0199006e02985a10036004c64a808b02c206340178731018e52dc6cd88ca819b00e42d08f0d00a6168400d808b005e1a2415593b4818f014c2bf8731256e035c1ca408b8036168401c9089002632540458053018e1164a5b845d08821cc489586a90ace370a063c0530b42006c01780131cae15fc0b08c95211200e401b80c7111635ac997920f022648749f7953500320cd40e5893707b610a47d88f711f4a0f7c06640c78e62004c64a816100a6168400d802f006e00e407690bf018d03b63988013192a058402985a1003600bc01b803901da09ac063cef7018d03b60098c9502c2014c2d0801b005e00dc07691ed26ca030c4e180ac81db1cc42bf8013192a058402985a1003600bc01b80390206407c2eb80ec8207004c64a816100a6168400d802f006e395c01c9045205603b6a5e80c7a406471a017c57f01ca420c99f87cf0e62498a00dc57f0b4205840098c95211200e40298e571362006c4738057234e1054aa393a0803715fc8448c9501160584017845d088247e438c8731266a090435485dd0a76006a052c0530afe1cc448c8395051242f2045d0550116043c1144013802608840b08169013e014c2bf80a50e62352448c80c7072a)))) (q (q (ReplayFast.packedGroup 6 0x191400486cf01a2025c899405ba1fe189a014d5f3016900260048645237e57cc06780a50169002698b808708ca115c022864501a249cc1cf8099096e12ecb8685470b0e23b481288e329922aa4004860b14de299402d85d31f3a00a4a5a922103c500a6aaf81e113d5002622b970d001212ec25b864501a249ccafd85c70e9e173446694af0052557c4f54099810e011404c80af019f13ec2a4860c815f1914068845711ce49cc1cf9317204a238c2b68435015e09c407d9182815f119493995fb0c8a46a49f494c90bd64aa42df94ed0b7a2334a578fda8133029404380450131029693995fb0e2e1c7c2c7860706be53a204cd2730c8a0e7c98b845701a257ec05a84fb0d922994ace86f7204a3ccc2b6871914de03c40b6843524423e74101827127d224449c794c91fb5021e02285670c8a4e0409b4071abf6026412b90a9129203da022c64501a249ccafd84f713c2055c14383771c6e4a32006c64501a257ec012800d008a54d41bb807108b6001427b89e102ae047c94687e1010e009c052906480e3011403895fb0c8a0344a9a837724e602bc019906b019e035c304860b09f6415c53240d7a3b23b5c7ea801301ad033e02295fb0c8a0344a9a837724e602bc01987e1004e41ac34f8dd3014a1bac2b380cf00ea189c84e82551ebe45e407740cfabf6191406880452a6a0ddc9398071015e41ac01987e1004e1a7c37693a90c12182cadd88db03fa04f4888932b05e209d406740af86ee01d401b894702fa110407f9539015e4b6a07fd43315124192038c2c100e1011632280d113ea03fc022845d04d2009ca7490d1291e1a342b38137828a01d2067c43505e237bc0ed40458c8a49cc07f894b083a4a3c8ef86090c1e4de43758dfd07de1cc4455400d8086115c3228465004a034493995fb004e12ac006849b096e12d425d8045050e0ddc01b80870d3a033c9b688ab2612532492a8b2c819f4aec100813703f24c240f080a1a9920532043c6c90d1a050c3074045804a010c013800d097612dc24d84ab08ae118423284ad0afa1bb434991df004a191406892732bf6021c02280cf0e42299482488f1072a4db4a578f891a8e3a9c05087c71db1033e8ef86450e3e04ecadc955f0449021e32280d124e657ec014871f0b1e0d7c9f385ed135625cc8d940298e424124478839511f24382013c1e515ed00360218dd324e61204446846108ca57ec34f86eb0dda0034013901d1e16069404381ed04da00a421a80cf1a1e16ac165812503163ed47388fad035e3e9c7b989290a4a071a014c181049e182a013c4dd2646532479192371cba46cc10e400d8d3e010c93984811ba62234375818d09a2132437684650bd600a43058a41001a063c0139142831f57ec09b82cb2c5207ec563400da99210cc00640298086374c9398481111a11942f581a50d3e207c26886ed0dd612b4302862703023e2412a80cf1a1a0c746878fa9000200a467d8d071a6634448968ce080533724014887e831b4194304418980ea05a42b391c926b1060e135932682f30a1c7ce8a3482ef57ec87f847119a5043608682650c6105d6325800514ae2924367416d8606548419b4097803e3b8c04b40bf803e025a03ac0bf00ea31a45d9912b0802042c0b68b6280eb31a403a873f10f620fc5d98c631dfa197a03ac0bf00ea44aa0b9cc1307f6039a03acc691cfa31a40b98c5d18ce077c627855912fe260c00c82ad0dfa39bc62f836902ea315c0798821019241c4012861300e905d632181df00320ab4155820d002608c45cb8731022600cc24f873f23d20694499417398a21afa01cc0390c963fd20a7c1fb00da395c66f4119829e280203bc64500ee1ac408c408b81164a3a0a6c16f165a27ac0a68a208077334449b85670d6200ea0b5cfed1ff217d475a4169a39202920b3c331002d058604383da82bf508c11d414581064922074c2111565039607280e90c4d05062019490827f244c5ca413588ba233a089c1350c860e2c8f78113021e1a5209cc0c71ac104be11a834302e6048e3d180d88233034489940f381e6190c399838b0e42048c08c91ef025704d44fe411981e61ccc08c41238e6603cc0898119823206ea089c7330c86043c07991ef071604d41dd8123022604bc095413585560b4a097c5e903be04bc099c403156504be30f81df0bda04bc7de8e4107b2286a097c403042104ae39980f30716043c091921081e7044c1fd8113025604bc079873f1106077c200868f27f22d4a097c0f302261cfc44183fb025e305c9fc8c18825f044c39f887b0f96006414c83fb025603cc40b812f073604b439f887b102e0fec441883b11021d4c616815320da08344ad8106825f044c39f887b00320fec07981230c861ccc40b8711070604b41cb85970d1e30444ac8c27021e0aac2ab83bb019230a2096c133185504ae079873f110644049fc86b681e703cc8c1811307f625dc50182ab221903ce0918de903be280c15581130e7e0fec4408753221a254c4aa80f312d6155c1b48704825311ac03e412388ca048c2e8804302261ccc094811987160f640018411023104a639f887b0f960a641fd881707b20984504871128521a3a091c1130e7e21ec1fd881708ca048c8f7895d20da2562091c6a70e66075432184570ba20aac087846502260fec0218ced05960ddc81e8de3028a) (q (ReplayFast.packedGroup 6 0xec95a8411280a0bd40f3845d14f211ac01283e300e2321c49e85fc80e31cfc43d882927ed00ee2328067256a4cdc22e80c5094e11ac50186ef0075019e8f7838b02560c2a032c0c303060fc4269824d015500a60328029199901960ef80ea80532fac6538029029205549e18ac28053329c0148845103a42142cb92ab004a15cc65d936508062b0c0618183029e4a1a014cbc50d6a00a2025c345069e0bb2020ced50ad639bc29a834500e100b676585fa8053197c66b4021800e3f2402d866900c500560a9800d897a445a003c063000e171403180070096016c0068d01011a046c853801503b219a4a2d40158cd2020a006c00d000e018c02d90832052012c7a882af1a02023406d80df0bc6076401088c8801b018c003804b002a016c03a802d006200d4324828705120aac04680e101be038c08d800d00521604846846b20ae140493c909d0bc602e494a81cd028900a61028d8907f2460a006c063050e016c32480350afa04a400380630096016c046811b01c63d4403a82890c9200d42c0908d20ae00340a281d9008100369a486b0800f019c00380150e7e220c41d802907b6159c03a8403001a291455089d900f254da014c3db0ace01d450080e71a8a466c03c8a32801b018c1ed856700b601d42ae8114800f016c2358007002a016c03186690ace02bc03a873f11021fd400684b11fe611fc0eb81c5085e10945398e851f364d2c0148d5d11263d82014cd8f292a0b6c51482ae801b01d407384030aba4fc2003c01500b6018c33480070ace01d40a293ef0e7e3efc44185a10bc63b5c41d8e2924f202d47e0400780b6018c0578567001a19a4333801500ea00a49c0873f2492370c2d085e30b3a075c39b872120921fcc1ca941300ca050c07d832f041e001a014c07500b6018c0578567001a57ec334845d0cce0054013802901261c8c067873b1b861a7c44081d7038a1b5c3a9842514e61fcc9a5855d1aba1c0c7b088931d09024e334845d0cce366ca32857f01ba178c44688f903ba1b442ec402980ea051406794650bc63efa006d5fb0cd2117433388f1012644cc8de807d0afa0fc405285f3084a003401440cfa0ae1a4c29f928e81734d4415786b1051234da05ac0e902220f8a057c47100b502760a080e8802b016c057845d013a57ec03184710cd202d448b801503b2020a00ac05b00c6019c04e80af08e202d406786690ace01d405c8669004e0052067cacd285902e6afd845d122e160c01b86451f3a02e47dc94c9160502e60eb81c51af24e647f1832f00f902d602d80630cd211c4057816508ba019c2b39089013a1914afd807500620a1c14482ab050a53a42be807d0daa4e5c2a192a3028a10bc0ec8425038a33f49a59089034a083439b830d12e629cc05c8d2f002235943158531025e3e6a057c05b013a019c0318075015e159c33480b5050e0a242e283db29d215f4924928b0a5e1a3205ac471055d02be02d809d2bf6018c15580a1802617bc344409d80c6016c08e8013013a0f6c2f786691f7d027603a805b00c60474009873f11021d4c3fa80670ace0aac238820d034a09bc1388165285a45e49a0908b08ba3a7c0b38a75257619a46be82cf273235ec0f885050c3e4374212809d01ea14847628e63014211fc0b984b08143187c5398d652696004431583e3025e1c1204ec07520ae03dc67e8a731aca0cf4008823704ce3f4c091406788d6016a031c06700b6006403181df0239026604c868e80cf019c012805b0032280c03181df28b20266710912280cf016c3228a0324e6006403181df052a13dc0ab8f370526019c2b9858710421cec43d929f0d1d019e9ee9349114d018e02d807500ce0264501809d22021cfc43d88811106157440b87f50ea620ec31886fd0e0a12c4259859b022218b411b81ad0212099c8b8834500c6048a04ec0192bf62224385409980ce016c7198a850fe5019e02d801908d6016c00c807501322a2c23780670e7e21ec40b9123004a220c41d960b20da16542cd8573013a044402d864301421cc46cc88f514f502860998a6c813b2fa43f9840311e222345584099a44e2f2a033c6650d621e6c16f8c0500ea047404b809906d20cec19a806705ea3c7c59240998aba4be204bcbe908062b02033cf5100cd022e012912328b1021e891802480b701a4a10808700d23e0402d408780b601a439f887b0116030c043942d04e2326477b8ce3004a0fec0fd8c38811701d439f8883107621ec40b801719025114045827112f2454423b40878d66021c7cb408b8c26288c9e28c99002617bc702882a810f17c400985ee80e33b5448a810d046e027202dc06917b901167a8808300830f6c0e081cd03a606947218eef1d123774020821701fa08cc0938483080242da00acd8f05c50026012800d0c8a00243679273010e115c14380d1002a33ac98480450d9a13ec23295fb086a48dc038860504963e2449782e301164c1c07b8e5700b5022e93986450d9e034453840718c8a1b3427d86cf24e6115c14380d119d64c2421a92372bf60ddc9b6819f13de01c44a482ae80e3191436792732612119469d805b84ea045c0504015abf6021c939864500121b3c14388cd01a20ddc36684fb08ca115c022835d012e4c1c21590eb00b64db40cf95bb24ba04f48a190ff0bd6022c00a405b84ae016c0384097a4e6) (ReplayFast.packedGroup 6 0x41c60e402b8e7e22043a98be917ca00bc0348bba801b0134038806103be006414c873f10f600ac00e804100fe2f94006802b00e2013403081df0292025c9d340a9937a24ca03fcc0500fe2fa488b8149072e025c98e8cce812f15cc2bb80252c16242c13880b480ff083439f88810ea601a439f8883107622043a9887b17c226bc6418015020d01a6423807f1cc9018600e80410cca025c0d3804f908e04fa026c01d0082008c602916b14b638cc019c0b924ed00ae0158023139100ae39f88810ea6212c00e8071008246345fe802b03be00cc2b58c9f0cf2326a019cc6b0cf231b2015c041003a2ff48c6873f1102212c553867927f90076038804100020e7439f888111061d4c3c8801d00560f7495a841105ea013c3779337009a00cc0b78259231a38c470a8061023a00ec08c86ff0dfa0ba42a981030361013e1c5864301e602ac4dd817a806700ac95a838b274200740389337009a013c00b80330e2a13142378ce8809f0bd412c816f0e7e21ec14c8287023a0ab402780a92289013e3f7800d17a1013695a9337082201c402083d901aa0f34019882d086a06fc81b9512806701a400b402b85f200760388041003a0f6408e802b0e7e220443d81df00320a64112803301e6010c5f48bc10ea61fd42b58a170dae0302021c015296500ce39f887b29660054018c73f11021d4c5f48be5017600be9ea856a80571cfc43d8829004657a41c592b5280a4e840ef8025060a079c0fb8019055a4514067401d80e200bc021838f006600740158031295235f42c783bd0a82077c18581910c4e3b042ad402f805e010e026804300e2008c1c592b503ea104450a80b303be210c1958018809b01c402180ab0045010e012873f10f6205c89194b2805f01c4b0595e9005e190c0798043137601d406c80190ace013c14c8be907f6304c0268fb881b3582c4ef8070809f03cc39f8883107622043a980190aba3e1431686310dae184c12d9151009d00be06c8149023a57a4b0581df00320aac1568a7506ee200439f8883107622043a980bb1daa2454737861304b60da43048d91086a13e401740d9abd2036ca5940cfa24a324465a40c1935a01d205dc73f10f6213c6428c891782320c1fd9493282e309205cc6d9276502ae03381128127420c6be809188ba29d2038c071010700042a54071800233246658bdd014a020c012807100b6300c2c2887b10520244671845f193102460008c8101260242038c001004a332c664873f10f60fec61c807119c63262052c0012841020e0008bdd010657a481c408380022f7402d8c032842161405280c308be0fec64c8c3927c607ec0c18caf01064aa2052c0011996300c2c2888310762f7466489a5041a32040498559195e40ec31689330eaa07ec3098daf193102460528cae810702440a7404195aa020c596831d15d223ac201892b0e7e077c4408883160e1d4c41d8041126501960fd8064810700045904069962e19aa032c7712379000639f887b107e135400b80ab0106000403280690e7e21ec40b883f0cae02e406e95e9004a448c3e68ca0817310441c58dd10bd21acc0b840ab8172020c03491ef0002033c39f887b107e1f3440795690532235c317830500f3116403c40838e7e21ec00080cf107e020c8fa83fb01b255a2041c73f10f6000406784db07f6487c06c4001926a0002029c74d0a3d000605c8065019e01a439f88810ea6195c359800100a63daa000c0650cae1acc05c80cf00d21cfc44087530002014e02980ed085e3efa029c36900ea142418e81a507b23c4c04182a304262cb419687050cb60aa42a68ded0289000603286570d6602e400f8069063a0cec19a80bb1ea20c0c1838053034a0f646c58f131f0e352c07b91b5000a0d04876800080a702e4060810b00ca01a407680dd10de06cc02980252082187c28d816a80cb019408580aa80cb0194067873f10f620fc3e6880f11ad02ae03288f5019d019605580b9278602e422f80cf00d21cfc43d83fb015605240ae84db05320a8c7b593530b3210a4578838b00c902ae22f80cf0e7e21ec05c80e301ce02ac0a484db05323dac07484331ded03a60fb94b48157117c49c80c3256608ac21981f303ee030c48f80ad0155039e067873f10f602e407183fb1412117c49c8817185a054c25e908525fe0094621846308a613dc06b83bc81c7117c06eca1b019e1cfc43d84db0546468406dc73f250221ea06cc2a315e9035e1838620819f033c034873f11021d4c43d883f0172035c5f480d902b24f1c5f040d981721cfc43d8657004a338c5e580532c0a117c30f94910bde1acc7fc40d7819e042c45640cf8e7e05445f240b9a83e209205ac1fb250e5204057806d1cae0c7c8f240af83f60c241fa949b04be2492053c0c3004a060c0fd806d1cae3bdc07b842b09de0b22049c5a500b642b460189a519021ca439c887b1102220c40b88290ea620ec2b58e6f1daa245466386db0dba184c11b8109132a029c06c8c990f2a20bc30c908523222d0a038c59300e2024a052c02510564d5a049c053199a32bc640873f0e4e156444090710ea620ac37e94050b02331c100801700b221f2038c03b00e2326203cc46d119d01c622f805323de1044a0281e700e20094af4834d040217bc1ec84f3198e1bbc9224071999a41fc657403b9996335465280c500ce))) (q (ReplayFast.packedGroup 6 0x10bc06340218c96583c38f845308c61f8200ec00f071a0024098400f8012007445f80090002007439f88810ea600343258041001e4f7436b8022801f008422f800d003a003c32587330e4215cc39f887b1052002400080250b6620ac2fc85fb09be079ca028f3680430034002864b2c1e003c399872100121e9c010800f0bd2002400e82b10d6602c4792402396fe3b7c665401d801a003c32587330e7e002400e8023005600b60bf83092b7100ae0048027800240ea011c883107600044158c811daa332a00ec00d11be003c32587330e420024002801d08be1e9c010d06f0d6606e200ec64b0e661c842b9873f110620ec43d88290002020c8ad801d004a20ac81e802c803b456c00288df0c96035c27b88d300a65aa40af400f801a003c00e80050c96583c4dd80251232531439f887b102e0024000802101be056c04180c300d605248428c9880430034007801d0c96583c4dd94c500120084184830721421a5464a808280430034010864b2c1e001496180f68043192cb0780e101e20c0c436401d80120292007c00f001222fa007c00d0c9626ec48c8ed10012000446f80890d2a152c006864b0ef20024000873f10f602f400b829900aa08b413894b317ba00545114009801a57ec00480f3048e1cfc43d882921fe1694399839d0c9619b4007927301a2032c00e845b023e09dc4ef87e1125e53a4899827905ae1a842b9905b004a137c7448f7d1eca17fc1a396ec803b1ccc0c49211076205a2007c00f0cd20062007c00d001203cc007828d2bf62842007c00d001203cc0078733000625bc04c802480234294545400f88b205da004c00900ea001c00680270c96003c06880110ace05a42f48045034100460068009000e1cfc43d881700660044090808a8023003400481750dae01d439f88810ea657ec44481df1f0a1fca007c6690065002600695fb0d4e002416584612bfa1194019802b1042009c39e887b102e004400786d70afa1a7c195849b096a493c92a400f801a00cc232802b2bf61a9c00482cb08c257f4410873d10f6205c007801197d20fec096400f801a00cc01588210e7a22043a995fb0d4e0024165812508c257f4155802700821bf437f854d06d20dc41b6800f07b6069400892551eca04e437586ed090e12ec0b081cd206a07047f080f72a92390c7778e890a4a08bc1289111020a023c1d1859080230f6c0d28369001a010425b84d103ae07140e8889d0d3e3a445339387028e398c70f86ed0a4a444410c812f29bd003e7df84d1299100260068465006600ac410864b0d4e034422b8461095a009c0209133055e15f403e830d0dae1cf444087b70ea600749d98009096e17ac26881a5001e1bfc1b48080801f208439e88810ea61bf40d281d7038a074473188d114ce4e1c70f8011058e0864292812f084a537a004c299001a1ad4020800907b606947b28f7d1f2a1ef43ae800f06d22b341c082f31bba03e4ac7400f8272011c0e69035001d0076410873d10f6205c5f48c8f08022dc2004c5f300120032007cf9f1eca37747be8eef1f8e390a006c00d00e2003c00e80f3018a0472007c00d00e2003c5018021023a11ac0494021804a0074038800d001e280c39f887b0042220c41d8829005e1dc408e82ab03be00c401183fb112e15e4064861504b600b460993410b42431a017c025003a01c4006873f10f6008441481e7224a11ac011c03107f6100461880c500922d5a010c071001a003c501801d280a47bc01181f70121003e00e800d00e2003c01092b5280a0804501908300b20a1c22e803680430074006807108d623d4018400f85f2007439f8883107600342c9807100020084007803b08d602ec04e8ed480430074006807107164ad40bc8a02803b00340388465000d0036021804100e20074006811d08060fec017803305320084622948d1582329439d80cd222e21ec5168149102e09c448580868043100c1fd80330556043c0108e6708c21cfc43d88811106201440b8753107601cc76a85591cde143442e861306d2009426f8885224d008603a80210aba420439f81a506e20db4440887911061d4c3e8883b0aa218b4318823704ce1e943ce87df013e103402f81ef1299010e0208071003a003408e802f17d22f2c39f887b1102220c40b8753107624b45ca8729008601d401087d50aba3e148408551034a18c436e8371046e040404f88330f3a099c08887ef210a1862021ce6720da2f42019ccb300c500be604873b110620ec440875310f62f941fd8403005e2e8c61f896503be006460f82990086041a017cbe50806302439d8883107621e43e888810ea621ec40b802f00ea018c0108299034a328488b8149072e00cc3ea855d1f0a4204318834522e20dc411b82670f3a027c1d6894280672af40ef80970b2900be5f2840318121cec43d8817194211843538e67224641b40128aaf13220a72015d1b1050a12aa006c00d005e30f4017802b001a01c40ef8215112900be015800d003a01c4020802f03be1fcc0278ba2805f30140178b8300662e12017c02f07fa310a017cc0500662d6a015c00d003a01c4020873f10f6220c41d88810ea6006414c802b07f652cc2018015009a01844b0802e809b259c026406191021d4c03480a9183d013639f8883107622043a9802f009a30fc0838c1e809b01a4622402f9876) (q (ReplayFast.packedGroup 6 0x4400b80030aea003200bc06d1cae004c04a9405009e00949f792471762150401a864d285622aa009c043003e0092007c0230032005c03480050002009c003863709c65014007800b070a00a4009800d0aee14344038841103225ec32f402980be00440178856804f008c00e830900720fd2011c019003a00140f9804900460c2432580411fea1b4c05b8f7b12f2169a011c04903ce006400b8069000a000400380230026017c19080108047005c02d800c80330084061802b0032029c01181e7004e08b4014845f0026016494480108053001c01480e8804f0084015802303ee079c053801d04b610ac219824d123e3dac4ea83ef00221cc4693402381863bdc11592f504e210ac05683f3072601e4a5a401d800a0074024802d002e030c0158ef70456008c3778271085610cc01383f32bfe3daa016c02d000a000400c80690062008c1ba401d803a001c018c005000200ac00b802d00420064034803110c620fc9568299114500c618480330dfa39bc36b836900ba2262015c3090186247c214803a803b00b400280010d6a007400b801900461bbc2e7800b1036009c00680291d7600c2013c02d08be004ca37802b006d007600284e30d6a00040168635003201a40118dda800b0074024800500da395c00f80e5004e1504027871f008e01141f98a7500ae10a41a94027800a01240368e57003e03941208f890e3e0e4c1c88775128e013a00fc04b009a337a00ec1df00c2077c7718007003a138c00b401d803a01ec0098ee303be184c0038017001a4834937850c803b3b8c00381df003a004c00f803d007e11942b3802700be005c2718fe700aa014c02880f5006a0b6c04d40518a86015201fc01d03be3b8c01680230dde1194037403da56a019c99b803d0cc1007e00e80130e3211c49d0801f0e6e07d409a401f8e324e842388185026900760ef8ee3000e007c01f8051003a399c032806180d2005a00ec007003a00b2028c1f500e100fe013800700ca1cc401680230dde01ba00fc1df003e20540ef801f00d600b401f92b5280a0e2c18592970cd20e2c0ef80270ace190c0058ee3000e42c40308016807f077c00f80270ace01ac0168ee3000e083402881a504e2034c0c3894700e6464c046801709c6018c78c8fe71dce355c11b803f05d64652039d211239219a46e9401f80d600b40ef8ee3000e32cc155801700e2399c034801e80e310448f7851480d719b403592b5280a0e2c8f781f5098a4cdc0f9866128d610bc21883d9228a02f44e0406f8ace009c33686b11fed01ae771800703be007600b8019003a212400740698ab20062032c017003f138c2868803104e007c00688090021018e286880b10d61c1400c406189c60fbc8ad80531c72138c1cc8f1880a30f6c2f88fb4800b01240288005004a028c2278c9500ad01460248050802b0fec00a401f9ffe007a02fc6150021016e2bb865880b3157403a40558be6140a029c5f30a090096305802480a31834012404f8c1e0092026c61b0049012e30e8024809307ec01240478b1a0092022c58f0049010e2c380248073237c01c404191be021201ec411150500eea4184d2806f1aa47f240338726132a004c403001100060008ccc805300040144031800228ba017c001048500b60008cd0805700049d84027800224da011c0011279008600089c6803f000465b401d80022cba00dc001170d00660008cd8802f000464540158002311a008c0011975003e0008c0c801b0004653400b80022faa004c0011585001e0008cd6800b52a401240038b020092000c003001e2f2c0058465000600140058001001200345f495fb03be006415580a10ace1ac4a4b800707b23ee2001c0030ffe003c00580050012077c00183fb296630940098c310e7e220c41d800b000a00240ef80190556003408785591daa0324008400f8016002400281df00320a64001820d0e7e21ec007801707f6005461289711265005e002800b0e7e21ec00481df00320a640078883107622043a987b7102e2014155800d021e0c74020892d178215ac7378ed5122a1b5c8b8804b06e2184c11b928f036e027c26f80250eca499c7bc9084802301bc012400f97d2000c3ff400b8006009a002cde90007003c0018461000a003400780030ba2002477195fb29460c447ce88cc800b003400780030ba2002477180648007003c000800300221aac00d8005267a51ec81282b100120034020801710ee117c52b842f085210cc005961d07fe058c52c400580020024001801b0d560044007800d00820ac445f801f1eb61094002401ba92a0b7c1708c8c802300341848009041a000402086ab003e02bc39f88810f6e228c008891f00ba006a008c29906120c7435a836906fa0cc417682f3056610845488f748007000c006400f801a003c001805a801f0024000800d0c8a3b8c00880770d62278c2be80d106ca2aa2004c08305f200343858001017d0016231803c8003002400094210012000400688df00560c2400292c3012a152a002c00d00561ea43768005002e3b14004804111be192c4bc8779015e0c243d48ff5001e3dfc7ef8dbb00a20a24554802d084a1a04a64400f86fe052c4e14005801e0e2c0048001167e003400e8005001e002401080010a961acc1c7838d004625f415a91d72d523daa011c04101da55647df8d610762) (ReplayFast.packedGroup 1 0xb0012000c0008014800737a4200801b0003003c0118019003a0084002800100da395c04a80070026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40880 : (runProg 6 (evenMask 217) (s40880,get4 s40880 0) p40880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h48 h52 h63 h64 h84 h90 h96 h98 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
  have u112 := (R u48 Z2454 48)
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
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have good : Claims4 f s40880 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z644,(R (R (R Z4798 u63 63) u90 90) u127 127),Z644,Z644⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5487 u63 63) u127 127),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2332,(R Z7080 u52 52),Z2332,Z2332⟩⟩,⟨⟨Z166,Z3862,Z166,Z166⟩,⟨(R u1 Z823 1),Z4956,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1767,(R (R Z5742 u63 63) u127 127),Z1767,Z1767⟩,⟨Z2644,(R Z7283 u44 44),Z2644,Z2644⟩⟩,⟨⟨(R u7 Z338 7),(R Z4243 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1051,(R Z5140 u84 84),Z1051,Z1051⟩,⟨Z1920,(R Z6760 u44 44),Z1920,Z1920⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7510 u52 52),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z506,(R (R Z4510 u63 63) u127 127),Z506,Z506⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5306 u63 63) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2115 121),(R Z6897 u44 44),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3415,(R Z7692 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3718,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z683,(R Z4892 u124 124),Z683,Z683⟩,⟨(R u96 Z1637 96),(R Z5539 u120 120),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2449 u112 112),(R Z7130 u28 28),(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4014,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z878,(R Z5009 u120 120),Z878,Z878⟩,⟨Z1808,(R (R Z5785 u63 63) u127 127),Z1808,Z1808⟩,⟨Z2663,Z7346,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z370 71),(R Z4299 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u30 Z1078 30),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1977,(R Z6802 u44 44),Z1977,Z1977⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7559 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z544,Z4676,Z544,Z544⟩,⟨Z1355,(R Z5335 u90 90),Z1355,Z1355⟩,⟨(R u98 Z2177 98),Z6940,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3471,(R Z7730 u52 52),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3778,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z723 7),(R Z4916 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5582 u124 124),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u57 Z2525 57),(R Z7167 u44 44),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z292,(R Z4111 u120 120),Z292,Z292⟩,⟨Z922,(R (R (R Z5055 u63 63) u120 120) u127 127),Z922,Z922⟩,⟨Z1851,(R (R Z5834 u63 63) u127 127),Z1851,Z1851⟩,⟨(R (R Z2743 u54 54) u61 61),Z7412,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z4352,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1135 7),(R Z5203 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),(R Z6839 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3317,(R Z7592 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z580,(R (R (R Z4726 u63 63) u120 120) u127 127),Z580,Z580⟩,⟨Z1379,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1379,Z1379⟩,⟨Z2223,(R Z6990 u52 52),Z2223,Z2223⟩,⟨Z3524,(R (R Z7766 u28 28) u52 52),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3825,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u48 Z771 48),(R (R Z4936 u63 63) u127 127),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u98 Z1750 98),(R Z5703 u124 124),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),Z7222,(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4172 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z968 u84 84),(R (R Z5083 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1874,(R Z6721 u28 28),Z1874,Z1874⟩,⟨Z2838,(R Z7459 u52 52),Z2838,Z2838⟩⟩,⟨⟨Z473,Z4401,Z473,Z473⟩,⟨(R u71 Z1172 71),Z5247,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2053,(R (R Z6879 u44 44) u52 52),Z2053,Z2053⟩,⟨Z3357,(R Z7625 u52 52),Z3357,Z3357⟩⟩,⟨⟨Z596,(R (R Z4752 u84 84) u90 90),Z596,Z596⟩,⟨(R u30 Z1450 30),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2270,Z7042,Z2270,Z2270⟩,⟨Z3613,(R (R Z7828 u44 44) u52 52),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3675,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z650,(R (R Z4825 u63 63) u127 127),Z650,Z650⟩,⟨Z1564,(R (R Z5505 u63 63) u127 127),Z1564,Z1564⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7091 u44 44),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R Z188 u84 84),Z3868,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u65 Z845 65),Z4969,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,(R (R (R Z5751 u63 63) u120 120) u127 127),Z1773,Z1773⟩,⟨Z2648,(R (R Z7288 u44 44) u52 52),Z2648,Z2648⟩⟩,⟨⟨(R u7 Z342 7),(R Z4256 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1058,(R (R Z5154 u84 84) u120 120),Z1058,Z1058⟩,⟨Z1924,Z6774,Z1924,Z1924⟩,⟨(R u57 Z2940 57),Z7517,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z519,Z4575,Z519,Z519⟩,⟨(R u57 Z1248 57),(R Z5313 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),(R Z6907 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3425,Z7698,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3735,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R Z4897 u63 63) u127 127),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5543,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R Z2453 u127 127),(R (R Z7135 u28 28) u52 52),(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨Z268,Z4053,Z268,Z268⟩,⟨Z887,(R Z5018 u120 120),Z887,Z887⟩,⟨Z1816,(R Z5794 u124 124),Z1816,Z1816⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7359 u28 28),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4306 u90 90) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1090 30),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u7 Z1987 7),Z6812,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3022 57),(R Z7564 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z548,Z4696,Z548,Z548⟩,⟨(R Z1363 u28 28),(R (R (R Z5339 u63 63) u90 90) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2204,(R Z6955 u44 44),Z2204,Z2204⟩,⟨Z3495,(R (R Z7739 u28 28) u52 52),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3786,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z739 71),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),Z5653,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),Z7181,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z296,(R (R Z4120 u63 63) u127 127),Z296,Z296⟩,⟨Z935,(R Z5061 u84 84),Z935,Z935⟩,⟨(R u98 Z1855 98),(R (R Z5859 u63 63) u127 127),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2761,(R Z7421 u52 52),Z2761,Z2761⟩⟩,⟨⟨Z440,(R Z4360 u120 120),Z440,Z440⟩,⟨(R u7 Z1143 7),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),(R Z6845 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3322,(R Z7596 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z584,Z4734,Z584,Z584⟩,⟨Z1386,(R (R Z5380 u90 90) u124 124),Z1386,Z1386⟩,⟨Z2228,(R (R Z6999 u28 28) u52 52),Z2228,Z2228⟩,⟨Z3550,(R Z7778 u44 44),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3830,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z785,(R Z4941 u90 90),Z785,Z785⟩,⟨(R u98 Z1754 98),(R (R (R Z5707 u63 63) u124 124) u127 127),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u98 Z2602 98),Z7243,(R u98 Z2602 98),(R u98 Z2602 98)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4184 u84 84) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z976,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z976,Z976⟩,⟨Z1894,Z6734,Z1894,Z1894⟩,⟨(R Z2851 u63 63),(R Z7479 u44 44),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z484,(R Z4411 u120 120),Z484,Z484⟩,⟨Z1182,(R (R Z5267 u63 63) u127 127),Z1182,Z1182⟩,⟨(R Z2078 u112 112),Z6884,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3375,(R Z7632 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z615,(R Z4764 u84 84),Z615,Z615⟩,⟨Z1484,(R (R (R (R Z5416 u63 63) u90 90) u120 120) u127 127),Z1484,Z1484⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z7049 u44 44),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3644,(R Z7835 u52 52),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3694,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z654,(R Z4856 u120 120),Z654,Z654⟩,⟨(R u96 Z1580 96),Z5522,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2347 u125 125),Z7102,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R Z192 u84 84),(R Z3903 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u65 Z853 65),Z4975,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1789,(R (R Z5760 u63 63) u127 127),Z1789,Z1789⟩,⟨Z2655,Z7300,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z362 71),(R Z4266 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1067,(R (R Z5162 u84 84) u120 120),Z1067,Z1067⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6783 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),(R (R Z7527 u28 28) u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z525,Z4608,Z525,Z525⟩,⟨(R u121 Z1279 121),(R Z5322 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2131,(R Z6922 u28 28),Z2131,Z2131⟩,⟨Z3437,(R Z7714 u44 44),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z707 7),(R Z4904 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5558 u63 63) u127 127),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),Z7144,(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64)⟩⟩,⟨⟨Z272,(R Z4059 u90 90),Z272,Z272⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5026 u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R Z1839 u34 34) u44 44) u52 52),(R (R Z5810 u63 63) u127 127),(R (R (R Z1839 u34 34) u44 44) u52 52),(R (R (R Z1839 u34 34) u44 44) u52 52)⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),(R Z7381 u52 52),(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1114,(R Z5193 u90 90),Z1114,Z1114⟩,⟨(R u7 Z1995 7),(R Z6816 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3058 121),Z7581,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4706 u63 63) u127 127),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1369,(R (R Z5361 u90 90) u124 124),Z1369,Z1369⟩,⟨(R Z2210 u44 44),Z6966,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3503,(R Z7754 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3805,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z746 71),Z4926,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R Z5669 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2550 121),Z7197,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4128 u84 84) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z942,(R (R Z5070 u84 84) u120 120),Z942,Z942⟩,⟨(R u98 Z1859 98),(R (R (R Z5868 u63 63) u124 124) u127 127),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7439,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z454,(R (R Z4367 u63 63) u127 127),Z454,Z454⟩,⟨(R u7 Z1149 7),Z5225,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2036,Z6864,Z2036,Z2036⟩,⟨Z3328,Z7612,Z3328,Z3328⟩⟩,⟨⟨Z588,Z4741,Z588,Z588⟩,⟨Z1390,(R (R (R Z5389 u63 63) u90 90) u127 127),Z1390,Z1390⟩,⟨Z2234,(R Z7018 u44 44),Z2234,Z2234⟩,⟨Z3572,(R (R Z7792 u44 44) u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z156,Z3837,Z156,Z156⟩,⟨(R u96 Z796 96),(R Z4946 u90 90),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u98 Z1758 98),(R (R Z5716 u63 63) u127 127),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2629,(R (R Z7253 u28 28) u44 44),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z330 71),(R Z4190 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5105 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1900,Z6743,Z1900,Z1900⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7486 u52 52),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4417 u63 63) u127 127),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1201,(R Z5282 u120 120),Z1201,Z1201⟩,⟨(R (R Z2082 u112 112) u120 120),Z6888,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3382,(R Z7647 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z626,Z4778,Z626,Z626⟩,⟨(R (R Z1495 u94 94) u125 125),Z5426,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2294 u112 112) u124 124),Z7062,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3651,(R Z7843 u44 44),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u30 Z664 30),(R Z4866 u124 124),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u96 Z1585 96),Z5533,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2427 u63 63),(R Z7118 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3978 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z864,Z4991,Z864,Z864⟩,⟨Z1796,(R (R Z5778 u63 63) u127 127),Z1796,Z1796⟩,⟨Z2659,(R Z7322 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z366 71),(R Z4284 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1074,(R (R Z5169 u84 84) u120 120),Z1074,Z1074⟩,⟨Z1954,(R Z6791 u52 52),Z1954,Z1954⟩,⟨(R u121 Z2957 121),Z7552,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z538,(R (R Z4645 u63 63) u127 127),Z538,Z538⟩,⟨(R u30 Z1305 30),(R Z5329 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R Z6928 u44 44),(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨Z3446,(R Z7723 u44 44),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3761,Z35,Z35⟩,⟨(R u7 Z716 7),(R Z4909 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R (R Z5576 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2515 57),Z7158,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z288,Z4082,Z288,Z288⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5048 u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u98 Z1847 98),(R (R (R Z5815 u63 63) u120 120) u127 127),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2735,Z7400,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z421 65),Z4316,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5198 u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2010 71),Z6833,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7586 u52 52),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z576,(R Z4712 u120 120),Z576,Z576⟩,⟨Z1375,(R Z5365 u90 90),Z1375,Z1375⟩,⟨Z2219,(R Z6980 u52 52),Z2219,Z2219⟩,⟨Z3517,(R (R Z7761 u28 28) u52 52),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3821,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z754,Z4932,Z754,Z754⟩,⟨(R u98 Z1743 98),(R Z5684 u120 120),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R Z7213 u52 52),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4134 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z961,(R (R Z5074 u84 84) u90 90),Z961,Z961⟩,⟨Z1863,(R (R (R (R Z5872 u63 63) u120 120) u124 124) u127 127),Z1863,Z1863⟩,⟨Z2826,(R (R Z7449 u28 28) u44 44),Z2826,Z2826⟩⟩,⟨⟨Z461,Z4384,Z461,Z461⟩,⟨(R u71 Z1165 71),Z5231,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u48 Z2044 48),(R Z6874 u44 44),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3351,Z7618,Z3351,Z3351⟩⟩,⟨⟨Z592,(R Z4748 u120 120),Z592,Z592⟩,⟨(R u96 Z1426 96),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2238,(R Z7029 u52 52),Z2238,Z2238⟩,⟨Z3608,Z7822,Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z161,Z3858,Z161,Z161⟩,⟨Z811,(R (R Z4950 u90 90) u124 124),Z811,Z811⟩,⟨(R u98 Z1762 98),Z5728,(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R Z2635 u52 52),Z7273,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z334,Z4200,Z334,Z334⟩,⟨Z1044,(R (R Z5113 u84 84) u124 124),Z1044,Z1044⟩,⟨Z1908,Z6753,Z1908,Z1908⟩,⟨(R Z2877 u127 127),Z7496,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z496,Z4474,Z496,Z496⟩,⟨(R Z1207 u32 32),(R Z5290 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2095 57),Z6892,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3388,Z7668,Z3388,Z3388⟩⟩,⟨⟨Z632,(R Z4794 u90 90),Z632,Z632⟩,⟨(R Z1499 u125 125),(R (R Z5453 u63 63) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7075,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3661,(R (R Z7849 u44 44) u52 52),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z646,Z4818,Z646,Z646⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5498 u63 63) u127 127),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2334,Z7082,Z2334,Z2334⟩⟩,⟨⟨Z178,Z3863,Z178,Z178⟩,⟨(R u1 Z827 1),(R Z4963 u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1768,(R (R Z5746 u63 63) u127 127),Z1768,Z1768⟩,⟨Z2645,Z7284,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z339 7),(R Z4246 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1053,(R (R Z5145 u84 84) u120 120),Z1053,Z1053⟩,⟨Z1921,(R Z6762 u52 52),Z1921,Z1921⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7512 u28 28),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z514,(R (R Z4512 u63 63) u127 127),Z514,Z514⟩,⟨Z1235,(R (R Z5309 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u121 Z2117 121),Z6898,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3418,(R (R Z7693 u28 28) u44 44),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3719,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z689,(R (R Z4893 u63 63) u127 127),Z689,Z689⟩,⟨(R u96 Z1638 96),(R Z5540 u124 124),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z7132 u28 28),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4042 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z879,(R (R Z5011 u63 63) u127 127),Z879,Z879⟩,⟨Z1813,(R (R Z5786 u120 120) u124 124),Z1813,Z1813⟩,⟨Z2664,(R Z7355 u28 28),Z2664,Z2664⟩⟩,⟨⟨Z386,(R Z4300 u90 90),Z386,Z386⟩,⟨Z1079,(R (R Z5185 u84 84) u124 124),Z1079,Z1079⟩,⟨(R u7 Z1981 7),(R Z6804 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3018,(R Z7561 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z545,(R Z4683 u120 120),Z545,Z545⟩,⟨Z1358,(R Z5336 u90 90),Z1358,Z1358⟩,⟨(R (R Z2185 u110 110) u122 122),Z6941,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3472,(R Z7732 u52 52),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3780,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z725 7),(R Z4917 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5583 u63 63) u127 127),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u121 Z2535 121),(R (R Z7168 u44 44) u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z293,(R Z4114 u124 124),Z293,Z293⟩,⟨Z926,(R (R (R Z5056 u63 63) u124 124) u127 127),Z926,Z926⟩,⟨Z1852,(R (R (R Z5836 u63 63) u120 120) u127 127),Z1852,Z1852⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7413 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),Z4353,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1137 7),(R Z5204 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),(R Z6841 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3318,(R (R Z7593 u28 28) u44 44),Z3318,Z3318⟩⟩,⟨⟨Z581,(R (R (R Z4730 u63 63) u124 124) u127 127),Z581,Z581⟩,⟨Z1381,(R Z5377 u90 90),Z1381,Z1381⟩,⟨Z2224,(R Z6994 u28 28),Z2224,Z2224⟩,⟨Z3545,(R (R Z7768 u28 28) u52 52),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3827,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u48 Z773 48),(R Z4937 u90 90),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u98 Z1751 98),(R (R Z5704 u63 63) u127 127),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u98 Z2589 98),(R Z7225 u52 52),(R u98 Z2589 98),(R u98 Z2589 98)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4176 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z969,(R (R Z5084 u84 84) u90 90),Z969,Z969⟩,⟨Z1879,Z6726,Z1879,Z1879⟩,⟨Z2848,(R Z7470 u44 44),Z2848,Z2848⟩⟩,⟨⟨Z477,Z4402,Z477,Z477⟩,⟨(R u71 Z1174 71),(R (R Z5257 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2057,(R Z6880 u44 44),Z2057,Z2057⟩,⟨Z3359,(R Z7627 u44 44),Z3359,Z3359⟩⟩,⟨⟨Z597,(R Z4754 u84 84),Z597,Z597⟩,⟨(R u30 Z1455 30),(R (R Z5412 u90 90) u120 120),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2272,(R Z7043 u28 28),Z2272,Z2272⟩,⟨Z3620,(R Z7830 u52 52),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3677,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z651,Z4838,Z651,Z651⟩,⟨(R Z1574 u32 32),(R (R (R Z5507 u63 63) u120 120) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7093 u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨Z189,Z3875,Z189,Z189⟩,⟨(R u65 Z847 65),Z4970,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1779,(R (R (R Z5752 u63 63) u124 124) u127 127),Z1779,Z1779⟩,⟨Z2649,(R Z7290 u52 52),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z343 7),(R Z4258 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1060,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1060,Z1060⟩,⟨Z1928,Z6779,Z1928,Z1928⟩,⟨(R u57 Z2941 57),(R Z7518 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z520,(R (R Z4586 u63 63) u127 127),Z520,Z520⟩,⟨(R u121 Z1274 121),(R Z5315 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2125 121),Z6910,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3427,(R Z7703 u52 52),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3737,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z703 u94 94) u110 110),(R (R Z4900 u63 63) u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5548 u120 120),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u48 Z2463 48),(R Z7136 u28 28),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z269,Z4055,Z269,Z269⟩,⟨Z897,(R Z5019 u124 124),Z897,Z897⟩,⟨Z1817,(R (R Z5795 u63 63) u127 127),Z1817,Z1817⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R Z7360 u28 28) u52 52),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4308 u90 90) u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1103,(R (R (R Z5190 u84 84) u120 120) u124 124),Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z6813,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),(R Z7566 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z551,(R Z4700 u120 120),Z551,Z551⟩,⟨(R Z1364 u28 28),(R Z5352 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2206,(R Z6957 u52 52),Z2206,Z2206⟩,⟨Z3498,(R Z7749 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3789,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z740 71),(R Z4921 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),Z5657,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2544 121),(R Z7186 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z298,(R (R Z4125 u84 84) u90 90),Z298,Z298⟩,⟨Z938,(R Z5064 u84 84),Z938,Z938⟩,⟨(R u98 Z1856 98),(R (R (R Z5861 u63 63) u120 120) u127 127),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2764,Z7427,Z2764,Z2764⟩⟩,⟨⟨Z443,(R Z4364 u124 124),Z443,Z443⟩,⟨(R u7 Z1145 7),(R (R Z5221 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2024,(R (R Z6846 u28 28) u52 52),Z2024,Z2024⟩,⟨Z3323,Z7598,Z3323,Z3323⟩⟩,⟨⟨Z585,(R Z4735 u90 90),Z585,Z585⟩,⟨Z1387,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1387,Z1387⟩,⟨Z2230,Z7002,Z2230,Z2230⟩,⟨Z3564,(R Z7780 u52 52),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3831,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u96 Z787 96),(R Z4942 u90 90),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u98 Z1755 98),Z5712,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7246 u52 52),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4185 u63 63) u84 84) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z982,(R Z5091 u84 84),Z982,Z982⟩,⟨Z1895,Z6735,Z1895,Z1895⟩,⟨Z2863,(R Z7481 u52 52),Z2863,Z2863⟩⟩,⟨⟨(R Z487 u90 90),(R Z4412 u120 120),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1183,(R Z5274 u120 120),Z1183,Z1183⟩,⟨(R Z2079 u120 120),Z6885,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3376,Z7636,Z3376,Z3376⟩⟩,⟨⟨Z620,(R (R (R Z4767 u63 63) u84 84) u127 127),Z620,Z620⟩,⟨Z1485,(R (R (R (R Z5417 u63 63) u90 90) u124 124) u127 127),Z1485,Z1485⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z7051 u52 52),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3645,(R Z7837 u44 44),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u30 Z655 30),Z4863,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u96 Z1581 96),(R Z5529 u120 120),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2401,(R Z7105 u52 52),Z2401,Z2401⟩⟩,⟨⟨Z194,Z3939,Z194,Z194⟩,⟨(R u65 Z854 65),(R Z4976 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,(R Z5765 u120 120),Z1790,Z1790⟩,⟨Z2656,Z7301,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z363 71),(R Z4271 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1070,(R (R Z5163 u84 84) u124 124),Z1070,Z1070⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),Z6788,(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7529 u28 28) u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z529,(R (R Z4618 u63 63) u127 127),Z529,Z529⟩,⟨(R u121 Z1280 121),(R (R Z5324 u90 90) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,Z6925,Z2136,Z2136⟩,⟨Z3441,(R Z7716 u52 52),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z710 7),(R (R Z4905 u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5563 u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2507,Z7153,Z2507,Z2507⟩⟩,⟨⟨Z284,(R Z4060 u90 90),Z284,Z284⟩,⟨(R Z913 u84 84),(R (R Z5028 u63 63) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R Z1844 u34 34) u44 44) u52 52),(R Z5812 u124 124),(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R (R Z1844 u34 34) u44 44) u52 52)⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),(R Z7392 u44 44),(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4312 u63 63) u90 90) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1123 u94 94),(R Z5194 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1996 7),(R Z6819 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),Z7582,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z573,(R (R Z4707 u63 63) u127 127),Z573,Z573⟩,⟨Z1370,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1370,Z1370⟩,⟨(R Z2212 u44 44),(R Z6969 u52 52),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3505,(R (R Z7757 u28 28) u52 52),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3806,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u71 Z748 71),Z4927,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 Z1739 98),(R Z5670 u124 124),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R u121 Z2551 121),(R Z7198 u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4129 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z943,(R (R Z5071 u84 84) u124 124),Z943,Z943⟩,⟨(R u98 Z1860 98),(R (R Z5869 u120 120) u124 124),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7442 u52 52),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z456,Z4376,Z456,Z456⟩,⟨(R u71 Z1158 71),Z5226,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u48 Z2038 48),(R Z6865 u44 44),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3335,Z7613,Z3335,Z3335⟩⟩,⟨⟨Z589,Z4745,Z589,Z589⟩,⟨Z1391,(R Z5392 u90 90),Z1391,Z1391⟩,⟨Z2235,(R Z7020 u52 52),Z2235,Z2235⟩,⟨Z3574,Z7818,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z157,Z3839,Z157,Z157⟩,⟨(R u96 Z798 96),(R Z4947 u90 90),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u98 Z1759 98),(R Z5723 u124 124),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2630,(R Z7254 u28 28),Z2630,Z2630⟩⟩,⟨⟨(R u71 Z331 71),(R Z4191 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5110 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1902,(R Z6744 u44 44),Z1902,Z1902⟩,⟨(R Z2874 u120 120),(R Z7488 u52 52),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4418 u63 63) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1203 u32 32),(R Z5283 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2083,Z6889,Z2083,Z2083⟩,⟨Z3384,(R (R Z7648 u28 28) u44 44),Z3384,Z3384⟩⟩,⟨⟨Z628,(R Z4782 u124 124),Z628,Z628⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5428 u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2295,Z7063,Z2295,Z2295⟩,⟨Z3653,(R (R Z7844 u44 44) u52 52),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u30 Z666 30),(R (R Z4867 u63 63) u127 127),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1590,Z5534,Z1590,Z1590⟩,⟨Z2438,Z7123,Z2438,Z2438⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3986 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z875,(R Z4999 u120 120),Z875,Z875⟩,⟨Z1797,(R Z5780 u120 120),Z1797,Z1797⟩,⟨Z2660,Z7325,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z367 71),(R Z4290 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1075,(R (R Z5170 u84 84) u124 124),Z1075,Z1075⟩,⟨(R u98 Z1957 98),(R Z6796 u28 28),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u121 Z2961 121),(R Z7555 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z540,(R (R Z4646 u63 63) u127 127),Z540,Z540⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5330 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R Z6930 u52 52),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58)⟩,⟨Z3447,(R Z7725 u52 52),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z719 7),(R Z4910 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1674 1),(R Z5578 u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2516 57),(R Z7159 u44 44),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z289,Z4098,Z289,Z289⟩,⟨Z917,(R (R Z5050 u63 63) u127 127),Z917,Z917⟩,⟨(R u98 Z1848 98),(R (R (R Z5816 u63 63) u124 124) u127 127),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2738,Z7404,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z422 65),Z4330,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5199 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2012 71),Z6834,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7588 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z577,(R Z4716 u124 124),Z577,Z577⟩,⟨Z1376,(R Z5368 u90 90),Z1376,Z1376⟩,⟨Z2220,(R Z6982 u28 28),Z2220,Z2220⟩,⟨Z3519,(R Z7762 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z88,Z3822,Z88,Z88⟩,⟨Z758,Z4933,Z758,Z758⟩,⟨(R u98 Z1744 98),(R (R Z5686 u63 63) u127 127),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7217 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4150 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z964 u84 84),(R (R Z5076 u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1864,Z6713,Z1864,Z1864⟩,⟨Z2828,(R Z7450 u28 28),Z2828,Z2828⟩⟩,⟨⟨Z462,Z4385,Z462,Z462⟩,⟨(R u71 Z1167 71),(R Z5232 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u48 Z2045 48),Z6875,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3352,(R Z7621 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z593,(R Z4749 u124 124),Z593,Z593⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R Z5406 u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨Z2239,(R Z7031 u44 44),Z2239,Z2239⟩,⟨Z3609,(R Z7823 u44 44),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z162,Z3859,Z162,Z162⟩,⟨(R u1 Z814 1),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1763 98),(R (R Z5731 u63 63) u127 127),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2640,(R Z7276 u52 52),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z335 7),Z4230,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1046,(R (R (R Z5114 u63 63) u84 84) u127 127),Z1046,Z1046⟩,⟨Z1911,(R Z6754 u28 28),Z1911,Z1911⟩,⟨Z2888,(R Z7497 u44 44),Z2888,Z2888⟩⟩,⟨⟨Z499,Z4494,Z499,Z499⟩,⟨(R Z1208 u32 32),(R (R Z5291 u63 63) u127 127),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2097 57),Z6894,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3390,(R Z7671 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z635,(R Z4795 u90 90),Z635,Z635⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5463 u63 63) u127 127),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7076,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3663,(R (R Z7851 u44 44) u52 52),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3672,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z647,Z4821,Z647,Z647⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5502 u63 63) u127 127),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2336,Z7084,Z2336,Z2336⟩⟩,⟨⟨Z182,Z3864,Z182,Z182⟩,⟨(R u65 Z840 65),(R (R Z4965 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1770,(R (R Z5749 u63 63) u127 127),Z1770,Z1770⟩,⟨Z2646,(R Z7285 u52 52),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z340 7),(R Z4248 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1054,(R (R Z5146 u84 84) u124 124),Z1054,Z1054⟩,⟨Z1922,Z6764,Z1922,Z1922⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7515,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z515,(R Z4543 u120 120),Z515,Z515⟩,⟨(R u57 Z1239 57),(R (R (R Z5311 u63 63) u120 120) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2119 121),(R Z6899 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3422,(R Z7694 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z699 u94 94),(R Z4895 u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5541 u63 63) u127 127),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R (R Z2451 u112 112) u127 127),(R (R Z7133 u28 28) u44 44),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩⟩,⟨⟨Z247,(R (R Z4046 u63 63) u127 127),Z247,Z247⟩,⟨Z880,Z5016,Z880,Z880⟩,⟨Z1814,(R (R (R Z5787 u63 63) u120 120) u127 127),Z1814,Z1814⟩,⟨Z2665,(R Z7357 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z387,(R (R Z4302 u90 90) u120 120),Z387,Z387⟩,⟨Z1082,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1082,Z1082⟩,⟨(R u7 Z1984 7),(R Z6808 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3020 57),(R (R Z7562 u44 44) u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z546,(R (R Z4689 u63 63) u127 127),Z546,Z546⟩,⟨Z1359,(R (R Z5337 u90 90) u120 120),Z1359,Z1359⟩,⟨Z2189,(R Z6942 u44 44),Z2189,Z2189⟩,⟨Z3473,(R Z7736 u28 28),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3782,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z733 71),(R (R Z4918 u84 84) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R (R Z5585 u63 63) u120 120) u127 127),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u121 Z2538 121),(R Z7172 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z294,(R (R Z4118 u63 63) u127 127),Z294,Z294⟩,⟨Z928,(R (R Z5057 u84 84) u90 90),Z928,Z928⟩,⟨Z1853,(R (R (R Z5837 u63 63) u124 124) u127 127),Z1853,Z1853⟩,⟨Z2757,Z7416,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z431 65),Z4356,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1139 7),(R (R Z5205 u90 90) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),(R Z6843 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3319,(R Z7594 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z582,(R (R (R Z4731 u63 63) u124 124) u127 127),Z582,Z582⟩,⟨Z1384,(R Z5378 u90 90),Z1384,Z1384⟩,⟨Z2225,(R Z6996 u28 28),Z2225,Z2225⟩,⟨Z3546,Z7776,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3828,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u48 Z776 48),(R Z4938 u90 90),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨(R u98 Z1752 98),(R (R Z5705 u120 120) u124 124),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2590,(R Z7236 u52 52),Z2590,Z2590⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4180 u84 84) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z971,(R (R (R Z5085 u84 84) u90 90) u120 120),Z971,Z971⟩,⟨Z1883,Z6732,Z1883,Z1883⟩,⟨(R Z2849 u63 63),(R Z7472 u52 52),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z479,Z4405,Z479,Z479⟩,⟨(R u71 Z1175 71),Z5258,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2069,(R Z6881 u52 52),Z2069,Z2069⟩,⟨Z3372,(R (R Z7628 u44 44) u52 52),Z3372,Z3372⟩⟩,⟨⟨Z598,(R Z4758 u84 84),Z598,Z598⟩,⟨Z1458,(R (R (R Z5414 u63 63) u90 90) u127 127),Z1458,Z1458⟩,⟨Z2277,Z7046,Z2277,Z2277⟩,⟨Z3627,(R Z7832 u52 52),Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3689,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z652,(R Z4846 u120 120),Z652,Z652⟩,⟨(R (R Z1577 u32 32) u63 63),(R (R (R Z5508 u63 63) u124 124) u127 127),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7096,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R Z190 u84 84),Z3881,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u65 Z849 65),Z4973,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,(R Z5758 u120 120),Z1787,Z1787⟩,⟨Z2651,(R Z7292 u52 52),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z344 7),(R Z4259 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1062,(R Z5157 u84 84),Z1062,Z1062⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),Z6780,(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨(R u57 Z2945 57),(R Z7520 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z522,(R (R Z4587 u63 63) u127 127),Z522,Z522⟩,⟨(R u121 Z1276 121),(R Z5316 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z6912,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3428,Z7712,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3738,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z704 u94 94) u110 110),(R (R (R Z4902 u63 63) u120 120) u127 127),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u96 Z1649 96),(R (R Z5550 u63 63) u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R Z7141 u44 44),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64)⟩⟩,⟨⟨Z270,(R Z4057 u90 90),Z270,Z270⟩,⟨Z909,(R (R Z5020 u63 63) u127 127),Z909,Z909⟩,⟨Z1818,(R Z5805 u124 124),Z1818,Z1818⟩,⟨(R (R Z2715 u84 84) u120 120),Z7377,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4309 u63 63) u90 90) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1105,(R (R (R (R Z5191 u63 63) u84 84) u120 120) u127 127),Z1105,Z1105⟩,⟨(R u7 Z1992 7),(R Z6814 u44 44),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),(R Z7568 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z557,(R Z4704 u124 124),Z557,Z557⟩,⟨(R Z1365 u28 28),(R Z5353 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2207,(R Z6961 u28 28),Z2207,Z2207⟩,⟨Z3500,(R (R Z7750 u28 28) u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3801,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u71 Z742 71),Z4922,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R Z5661 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),(R Z7192 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4126 u84 84) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z940,(R Z5065 u84 84),Z940,Z940⟩,⟨(R u98 Z1857 98),(R (R (R Z5862 u63 63) u124 124) u127 127),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7434 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z452,(R (R Z4365 u63 63) u127 127),Z452,Z452⟩,⟨(R u7 Z1146 7),Z5223,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R Z6852 u44 44),Z2030,Z2030⟩,⟨Z3326,(R Z7601 u44 44),Z3326,Z3326⟩⟩,⟨⟨Z586,Z4739,Z586,Z586⟩,⟨Z1388,(R Z5385 u90 90),Z1388,Z1388⟩,⟨Z2232,(R Z7007 u52 52),Z2232,Z2232⟩,⟨Z3568,(R Z7789 u52 52),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z141,Z3833,Z141,Z141⟩,⟨(R u96 Z790 96),(R Z4943 u90 90),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u98 Z1756 98),Z5713,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2613,(R Z7250 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5099 u84 84) u120 120),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1897,Z6737,Z1897,Z1897⟩,⟨Z2864,(R Z7483 u44 44),Z2864,Z2864⟩⟩,⟨⟨Z488,(R Z4414 u124 124),Z488,Z488⟩,⟨Z1189,(R Z5275 u124 124),Z1189,Z1189⟩,⟨(R (R Z2080 u112 112) u120 120),Z6886,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3378,(R Z7639 u44 44),Z3378,Z3378⟩⟩,⟨⟨Z621,(R Z4768 u90 90),Z621,Z621⟩,⟨Z1487,Z5420,Z1487,Z1487⟩,⟨(R Z2292 u124 124),(R Z7058 u28 28),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3647,(R (R Z7838 u44 44) u52 52),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3707,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z657,Z4864,Z657,Z657⟩,⟨(R u96 Z1582 96),(R (R Z5531 u63 63) u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u48 Z2402 48),Z7106,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3971 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z856 65),(R Z4977 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,(R Z5766 u124 124),Z1791,Z1791⟩,⟨Z2657,Z7302,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z364 71),(R Z4272 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1072,(R Z5167 u84 84),Z1072,Z1072⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),(R Z6789 u44 44),(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨(R u121 Z2955 121),Z7547,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z531,(R (R Z4619 u63 63) u127 127),Z531,Z531⟩,⟨(R Z1282 u90 90),(R (R (R Z5326 u63 63) u90 90) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),Z6926,(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58)⟩,⟨Z3443,Z7718,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3759,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z713 7),(R Z4906 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5564 u124 124),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u57 Z2509 57),(R Z7154 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z286,Z4067,Z286,Z286⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5035 u63 63) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u98 Z1845 98),(R (R Z5813 u63 63) u127 127),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2719,(R (R Z7393 u44 44) u52 52),Z2719,Z2719⟩⟩,⟨⟨(R u65 Z415 65),Z4313,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5196 u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1997 7),(R Z6829 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3060 121),Z7583,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z574,(R (R Z4708 u63 63) u127 127),Z574,Z574⟩,⟨Z1372,(R Z5363 u90 90),Z1372,Z1372⟩,⟨Z2216,Z6975,Z2216,Z2216⟩,⟨Z3506,(R (R Z7759 u28 28) u44 44),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3808,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z749 71),Z4929,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1740 98),(R Z5678 u124 124),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2556,(R Z7200 u52 52),Z2556,Z2556⟩⟩,⟨⟨(R u7 Z315 7),(R Z4130 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z954,(R (R (R Z5072 u63 63) u84 84) u127 127),Z954,Z954⟩,⟨Z1861,(R (R (R Z5870 u63 63) u120 120) u127 127),Z1861,Z1861⟩,⟨(R Z2771 u125 125),(R Z7446 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z459,Z4380,Z459,Z459⟩,⟨(R u71 Z1161 71),Z5229,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u48 Z2041 48),(R Z6867 u52 52),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3337,(R Z7614 u44 44),Z3337,Z3337⟩⟩,⟨⟨Z590,Z4746,Z590,Z590⟩,⟨Z1392,(R (R Z5394 u90 90) u120 120),Z1392,Z1392⟩,⟨Z2236,(R Z7027 u44 44),Z2236,Z2236⟩,⟨Z3579,Z7820,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z158,Z3840,Z158,Z158⟩,⟨(R u96 Z801 96),(R Z4948 u90 90),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u98 Z1760 98),(R (R Z5724 u63 63) u127 127),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2632,(R (R Z7255 u28 28) u52 52),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z332 71),(R Z4192 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1023,(R Z5111 u84 84),Z1023,Z1023⟩,⟨Z1903,(R Z6746 u52 52),Z1903,Z1903⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7491 u28 28),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R Z492 u90 90),(R (R Z4419 u63 63) u127 127),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1205,(R (R Z5284 u63 63) u127 127),Z1205,Z1205⟩,⟨(R u57 Z2086 57),Z6890,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3385,(R (R Z7650 u28 28) u52 52),Z3385,Z3385⟩⟩,⟨⟨Z629,(R (R Z4783 u63 63) u127 127),Z629,Z629⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5430 u63 63) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2310,(R Z7064 u44 44),Z2310,Z2310⟩,⟨Z3656,(R Z7846 u52 52),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z679,(R (R Z4875 u63 63) u127 127),Z679,Z679⟩,⟨Z1591,Z5537,Z1591,Z1591⟩,⟨Z2440,(R Z7124 u44 44),Z2440,Z2440⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3994,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z876,(R (R Z5001 u63 63) u127 127),Z876,Z876⟩,⟨Z1799,(R (R Z5782 u63 63) u127 127),Z1799,Z1799⟩,⟨Z2661,Z7329,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z368 71),(R Z4294 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1076,(R (R (R Z5171 u63 63) u84 84) u127 127),Z1076,Z1076⟩,⟨(R u98 Z1963 98),Z6799,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u121 Z2962 121),(R Z7557 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z541,(R (R Z4647 u63 63) u127 127),Z541,Z541⟩,⟨Z1341,(R Z5331 u90 90),Z1341,Z1341⟩,⟨(R u98 Z2164 98),(R Z6936 u28 28),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3469,(R Z7727 u44 44),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z720 7),(R Z4911 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1675 1),(R (R Z5580 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2518 57),(R Z7163 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z290,Z4102,Z290,Z290⟩,⟨Z919,(R Z5051 u120 120),Z919,Z919⟩,⟨Z1849,(R (R Z5827 u63 63) u127 127),Z1849,Z1849⟩,⟨(R (R Z2740 u54 54) u61 61),Z7406,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),Z4334,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1129,(R Z5200 u90 90),Z1129,Z1129⟩,⟨(R u71 Z2013 71),(R Z6835 u44 44),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7590 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z578,(R (R Z4717 u63 63) u127 127),Z578,Z578⟩,⟨Z1377,(R (R Z5370 u90 90) u120 120),Z1377,Z1377⟩,⟨Z2221,Z6985,Z2221,Z2221⟩,⟨Z3521,(R (R Z7763 u28 28) u44 44),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u48 Z762 48),(R Z4934 u120 120),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R u98 Z1746 98),(R (R Z5697 u63 63) u127 127),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R (R (R Z2584 u34 34) u52 52) u58 58),Z7220,(R (R (R Z2584 u34 34) u52 52) u58 58),(R (R (R Z2584 u34 34) u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4154 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z966 u84 84),(R (R Z5077 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1869,Z6715,Z1869,Z1869⟩,⟨Z2829,(R (R Z7451 u28 28) u52 52),Z2829,Z2829⟩⟩,⟨⟨Z467,Z4388,Z467,Z467⟩,⟨(R u71 Z1169 71),(R Z5233 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u48 Z2047 48),(R Z6876 u52 52),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3353,(R Z7623 u44 44),Z3353,Z3353⟩⟩,⟨⟨Z594,(R (R Z4750 u63 63) u127 127),Z594,Z594⟩,⟨Z1447,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1447,Z1447⟩,⟨Z2240,(R (R Z7032 u44 44) u52 52),Z2240,Z2240⟩,⟨Z3610,(R Z7825 u52 52),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z163,Z3860,Z163,Z163⟩,⟨(R u1 Z817 1),Z4952,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1764 98),(R Z5740 u120 120),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2642,Z7278,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z336 7),Z4234,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1049,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1049,Z1049⟩,⟨Z1914,Z6757,Z1914,Z1914⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7499 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z500,(R Z4506 u124 124),Z500,Z500⟩,⟨(R u96 Z1210 96),(R Z5301 u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2099 57),Z6895,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3412,(R (R Z7683 u44 44) u52 52),Z3412,Z3412⟩⟩,⟨⟨Z638,(R (R Z4796 u90 90) u120 120),Z638,Z638⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5472 u63 63) u127 127),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7077,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3674,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z649,(R Z4823 u120 120),Z649,Z649⟩,⟨Z1553,(R Z5504 u124 124),Z1553,Z1553⟩,⟨Z2339,Z7090,Z2339,Z2339⟩⟩,⟨⟨Z185,Z3866,Z185,Z185⟩,⟨(R u65 Z843 65),Z4968,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,(R (R Z5750 u120 120) u124 124),Z1771,Z1771⟩,⟨Z2647,(R Z7287 u44 44),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4251 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1056,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1056,Z1056⟩,⟨Z1923,(R Z6769 u28 28),Z1923,Z1923⟩,⟨(R u57 Z2939 57),Z7516,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z518,(R (R Z4551 u63 63) u127 127),Z518,Z518⟩,⟨(R u57 Z1244 57),(R (R (R Z5312 u63 63) u124 124) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2121 121),Z6900,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3424,(R (R Z7695 u28 28) u52 52),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3733,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z701 u94 94) u110 110),(R Z4896 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u96 Z1640 96),Z5542,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z7134 u28 28),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩⟩,⟨⟨Z267,(R Z4051 u84 84),Z267,Z267⟩,⟨Z882,Z5017,Z882,Z882⟩,⟨Z1815,(R (R (R Z5788 u63 63) u124 124) u127 127),Z1815,Z1815⟩,⟨Z2695,(R (R Z7358 u28 28) u44 44),Z2695,Z2695⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4303 u90 90) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1088,(R (R Z5188 u84 84) u124 124),Z1088,Z1088⟩,⟨(R u7 Z1986 7),Z6811,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3021 57),(R Z7563 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z547,(R (R Z4691 u63 63) u127 127),Z547,Z547⟩,⟨Z1361,(R (R Z5338 u90 90) u124 124),Z1361,Z1361⟩,⟨Z2200,Z6954,Z2200,Z2200⟩,⟨Z3489,(R (R Z7737 u28 28) u44 44),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3784,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z736 71),(R (R Z4919 u84 84) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R (R Z5586 u63 63) u124 124) u127 127),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u121 Z2541 121),(R Z7178 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z295,(R (R Z4119 u63 63) u127 127),Z295,Z295⟩,⟨Z932,(R Z5059 u84 84),Z932,Z932⟩,⟨Z1854,(R (R Z5856 u63 63) u127 127),Z1854,Z1854⟩,⟨Z2758,Z7418,Z2758,Z2758⟩⟩,⟨⟨Z436,(R Z4358 u120 120),Z436,Z436⟩,⟨(R u7 Z1141 7),(R (R Z5206 u90 90) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R (R Z6844 u28 28) u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3321,(R (R Z7595 u28 28) u52 52),Z3321,Z3321⟩⟩,⟨⟨Z583,(R (R (R Z4732 u63 63) u124 124) u127 127),Z583,Z583⟩,⟨Z1385,(R (R Z5379 u90 90) u120 120),Z1385,Z1385⟩,⟨Z2226,(R (R Z6997 u28 28) u44 44),Z2226,Z2226⟩,⟨Z3547,Z7777,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3829,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z779 u32 32),(R Z4940 u90 90),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u98 Z1753 98),(R (R (R Z5706 u63 63) u120 120) u127 127),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u98 Z2596 98),Z7241,(R u98 Z2596 98),(R u98 Z2596 98)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4182 u84 84) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z973,(R (R (R Z5086 u84 84) u90 90) u124 124),Z973,Z973⟩,⟨Z1893,Z6733,Z1893,Z1893⟩,⟨(R Z2850 u63 63),Z7474,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z481,(R Z4409 u120 120),Z481,Z481⟩,⟨Z1177,Z5260,Z1177,Z1177⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z6883 u52 52),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3373,(R Z7630 u52 52),Z3373,Z3373⟩⟩,⟨⟨Z599,(R Z4762 u84 84),Z599,Z599⟩,⟨Z1461,(R (R (R Z5415 u90 90) u120 120) u124 124),Z1461,Z1461⟩,⟨Z2283,Z7048,Z2283,Z2283⟩,⟨Z3642,Z7834,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3691,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z653,(R (R Z4848 u63 63) u127 127),Z653,Z653⟩,⟨(R (R Z1578 u32 32) u63 63),Z5521,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7097 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R Z191 u84 84),Z3895,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u65 Z851 65),Z4974,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,(R Z5759 u124 124),Z1788,Z1788⟩,⟨Z2652,(R Z7297 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z361 71),(R Z4260 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1064,(R Z5160 u84 84),Z1064,Z1064⟩,⟨(R (R Z1946 u34 34) u46 46),Z6782,(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,⟨(R u57 Z2946 57),(R Z7526 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z523,Z4607,Z523,Z523⟩,⟨(R u121 Z1277 121),(R Z5317 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),(R Z6915 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3430,Z7713,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z705,(R (R (R Z4903 u63 63) u124 124) u127 127),Z705,Z705⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5556 u120 120),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R Z7143 u52 52),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64)⟩⟩,⟨⟨Z271,(R Z4058 u90 90),Z271,Z271⟩,⟨(R (R Z911 u84 84) u90 90),Z5025,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1825,(R (R Z5806 u63 63) u127 127),Z1825,Z1825⟩,⟨(R (R Z2716 u84 84) u124 124),Z7378,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4310 u63 63) u90 90) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1108,(R (R (R (R Z5192 u63 63) u84 84) u124 124) u127 127),Z1108,Z1108⟩,⟨(R u7 Z1993 7),Z6815,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),(R Z7578 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4705 u63 63) u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1368,(R (R Z5360 u90 90) u120 120),Z1368,Z1368⟩,⟨Z2209,Z6964,Z2209,Z2209⟩,⟨Z3501,(R (R Z7752 u28 28) u52 52),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3803,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z745 71),Z4925,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R (R Z5662 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),Z7195,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4127 u84 84) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z941,(R Z5069 u84 84),Z941,Z941⟩,⟨(R u98 Z1858 98),(R (R (R Z5867 u63 63) u120 120) u127 127),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7437,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z453,(R (R Z4366 u63 63) u127 127),Z453,Z453⟩,⟨(R u7 Z1148 7),Z5224,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u48 Z2035 48),(R Z6854 u52 52),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3327,(R Z7603 u52 52),Z3327,Z3327⟩⟩,⟨⟨Z587,Z4740,Z587,Z587⟩,⟨Z1389,(R (R Z5387 u90 90) u120 120),Z1389,Z1389⟩,⟨Z2233,Z7017,Z2233,Z2233⟩,⟨Z3570,(R Z7791 u44 44),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z155,Z3835,Z155,Z155⟩,⟨Z795,(R Z4944 u90 90),Z795,Z795⟩,⟨(R u98 Z1757 98),(R Z5714 u120 120),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2625,(R Z7252 u28 28),Z2625,Z2625⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5104 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1899,(R Z6738 u28 28),Z1899,Z1899⟩,⟨(R (R Z2872 u120 120) u127 127),(R (R Z7484 u44 44) u52 52),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R Z489 u90 90),(R Z4416 u124 124),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1195,(R (R Z5276 u63 63) u127 127),Z1195,Z1195⟩,⟨(R (R Z2081 u112 112) u120 120),Z6887,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3380,(R Z7641 u52 52),Z3380,Z3380⟩⟩,⟨⟨Z625,Z4774,Z625,Z625⟩,⟨Z1490,Z5421,Z1490,Z1490⟩,⟨(R (R Z2293 u112 112) u124 124),Z7061,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3649,(R Z7842 u52 52),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z663,(R Z4865 u120 120),Z663,Z663⟩,⟨(R u96 Z1584 96),Z5532,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u48 Z2408 48),(R Z7114 u44 44),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3974,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z859,(R (R Z4978 u63 63) u127 127),Z859,Z859⟩,⟨Z1793,(R (R Z5767 u63 63) u127 127),Z1793,Z1793⟩,⟨Z2658,(R Z7303 u44 44),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z365 71),(R Z4274 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1073,(R Z5168 u84 84),Z1073,Z1073⟩,⟨(R u98 Z1951 98),Z6790,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u121 Z2956 121),(R Z7548 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z535,Z4635,Z535,Z535⟩,⟨(R u30 Z1294 30),(R Z5328 u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6927,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3445,(R Z7721 u52 52),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z714 7),(R Z4907 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R (R Z5565 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u57 Z2512 57),(R Z7156 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z287,Z4068,Z287,Z287⟩,⟨(R Z915 u90 90),(R (R Z5046 u63 63) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u98 Z1846 98),(R (R Z5814 u120 120) u124 124),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2731,Z7398,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z418 65),Z4315,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5197 u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2007 71),Z6832,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3069 u124 124) u127 127),(R Z7584 u44 44),(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨Z575,(R Z4711 u120 120),Z575,Z575⟩,⟨Z1373,(R Z5364 u90 90),Z1373,Z1373⟩,⟨Z2217,(R Z6978 u44 44),Z2217,Z2217⟩,⟨Z3512,(R Z7760 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3818,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u71 Z751 71),Z4931,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 Z1741 98),(R (R Z5679 u63 63) u127 127),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2560,Z7210,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z316 7),(R Z4131 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z958,(R (R Z5073 u84 84) u90 90),Z958,Z958⟩,⟨Z1862,(R (R (R Z5871 u63 63) u124 124) u127 127),Z1862,Z1862⟩,⟨Z2825,(R Z7448 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z460,Z4382,Z460,Z460⟩,⟨(R u71 Z1163 71),Z5230,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2042,Z6869,Z2042,Z2042⟩,⟨Z3339,(R Z7616 u52 52),Z3339,Z3339⟩⟩,⟨⟨Z591,Z4747,Z591,Z591⟩,⟨Z1393,(R (R Z5395 u90 90) u124 124),Z1393,Z1393⟩,⟨Z2237,Z7028,Z2237,Z2237⟩,⟨Z3606,(R Z7821 u52 52),Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z160,Z3854,Z160,Z160⟩,⟨(R Z806 u112 112),(R (R Z4949 u90 90) u120 120),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u98 Z1761 98),Z5727,(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2633,(R Z7263 u52 52),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z333 71),Z4199,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1030,(R (R Z5112 u84 84) u120 120),Z1030,Z1030⟩,⟨Z1905,Z6749,Z1905,Z1905⟩,⟨(R (R Z2876 u120 120) u127 127),Z7494,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z493,(R (R Z4420 u63 63) u127 127),Z493,Z493⟩,⟨(R Z1206 u32 32),(R Z5289 u120 120),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2089 57),(R Z6891 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3386,Z7667,Z3386,Z3386⟩⟩,⟨⟨Z631,(R Z4793 u90 90),Z631,Z631⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5452 u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2313,(R Z7072 u28 28),Z2313,Z2313⟩,⟨Z3658,(R Z7848 u52 52),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z680,(R (R Z4882 u63 63) u127 127),Z680,Z680⟩,⟨(R Z1605 u127 127),Z5538,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z7126 u52 52),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4010,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z877,Z5002,Z877,Z877⟩,⟨Z1805,(R Z5783 u120 120),Z1805,Z1805⟩,⟨Z2662,(R Z7341 u52 52),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z369 71),(R Z4296 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1077,(R (R Z5181 u84 84) u124 124),Z1077,Z1077⟩,⟨(R (R Z1974 u110 110) u118 118),Z6800,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z2963 121),Z7558,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z543,(R (R Z4648 u63 63) u127 127),Z543,Z543⟩,⟨Z1352,(R Z5334 u90 90),Z1352,Z1352⟩,⟨(R u98 Z2171 98),Z6939,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3470,(R (R Z7728 u44 44) u52 52),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3776,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z722 7),(R Z4915 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1680 u34 34),(R Z5581 u120 120),(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨(R u57 Z2524 57),(R Z7165 u52 52),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z291,Z4107,Z291,Z291⟩,⟨Z921,(R (R Z5053 u63 63) u127 127),Z921,Z921⟩,⟨Z1850,(R (R Z5831 u63 63) u127 127),Z1850,Z1850⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7409 u52 52),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),Z4348,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1132 7),(R Z5202 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),(R Z6837 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7591 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z579,(R (R Z4719 u63 63) u127 127),Z579,Z579⟩,⟨Z1378,(R (R Z5371 u90 90) u124 124),Z1378,Z1378⟩,⟨Z2222,(R Z6988 u44 44),Z2222,Z2222⟩,⟨Z3522,(R (R (R Z7764 u28 28) u44 44) u52 52),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3824,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u48 Z765 48),(R Z4935 u124 124),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R u98 Z1749 98),(R (R Z5701 u63 63) u127 127),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),Z7221,(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4168 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z967 u84 84),(R (R Z5078 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,Z6716,Z1871,Z1871⟩,⟨Z2832,Z7454,Z2832,Z2832⟩⟩,⟨⟨Z470,Z4398,Z470,Z470⟩,⟨(R u71 Z1171 71),(R (R Z5234 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u48 Z2048 48),(R Z6878 u44 44),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3355,Z7624,Z3355,Z3355⟩⟩,⟨⟨Z595,(R Z4751 u84 84),Z595,Z595⟩,⟨(R u30 Z1449 30),(R (R Z5409 u90 90) u120 120),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2241,(R Z7036 u52 52),Z2241,Z2241⟩,⟨Z3611,(R Z7827 u44 44),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z164,Z3861,Z164,Z164⟩,⟨(R u1 Z819 1),Z4955,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1765,(R Z5741 u124 124),Z1765,Z1765⟩,⟨Z2643,(R Z7281 u52 52),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z337 7),Z4239,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1050,(R Z5138 u84 84),Z1050,Z1050⟩,⟨Z1919,Z6759,Z1919,Z1919⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7508 u44 44),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z503,(R (R Z4509 u63 63) u127 127),Z503,Z503⟩,⟨(R u96 Z1222 96),(R (R Z5302 u63 63) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2112 121),Z6896,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3413,Z7686,Z3413,Z3413⟩⟩,⟨⟨Z641,(R (R Z4797 u90 90) u124 124),Z641,Z641⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5480 u63 63) u127 127),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7078 u44 44),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3666⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40880 ok40880)
