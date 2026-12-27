import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s15746 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136347898544192) (lf 155653) (lf 155653)) (node (lf 105015777091751) (lf 7231952429390097743908) (lf 105015777091751) (lf 105015777091751)) (lf 13503521126143666995246) (lf 1080976068271767563)) (node (node (lf 5435957257) (lf 9150666053121420951658) (lf 5435957257) (lf 5435957257)) (lf 4362592305) (lf 8523604031) (lf 963853891597418520)) (node (node (lf 14832345229) (lf 1130494776270176282) (lf 14832345229) (lf 14832345229)) (lf 14295916691) (lf 3244337) (lf 9150485879449511854132)) (node (node (lf 128654404575394) (lf 16442392656) (lf 128654404575394) (lf 128654404575394)) (lf 53332690018385) (lf 3482023) (lf 1116994970222854202))) (node (node (node (lf 4630585349) (lf 8855392030659290234956) (lf 4630585349) (lf 4630585349)) (node (lf 66524816023605) (lf 855777393594843178) (lf 66524816023605) (lf 66524816023605)) (lf 2007267) (lf 1053967664244621323)) (node (node (lf 83418980732527781374738436) (lf 1103483072902791176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7822338331541218279556) (lf 3547567) (lf 85770363207708)) (node (node (lf 11476983971) (lf 137999715745828) (lf 11476983971) (lf 11476983971)) (lf 12618104419557713788950) (lf 3506491) (lf 7822257256844736544822)) (node (node (lf 130304007577741) (lf 675616911396077580) (lf 130304007577741) (lf 130304007577741)) (lf 195719848296484) (lf 1080947480969019403) (lf 1080966173606936634))) (node (node (node (lf 319495) (lf 1035944470984310868) (lf 319495) (lf 319495)) (node (lf 34638576050203) (lf 107758045757508) (lf 34638576050203) (lf 34638576050203)) (lf 2007221) (lf 7822230218754297856024)) (node (node (lf 31337759301653) (lf 1130500272888872972) (lf 31337759301653) (lf 31337759301653)) (lf 13490495625) (lf 3326223) (lf 1080958476085624876)) (node (node (lf 10847144907794593103878) (lf 1130500274902138922) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 66526426865689) (lf 3244369) (lf 100064014368822)) (node (node (lf 35737416605713) (lf 6789149493632830849036) (lf 35737416605713) (lf 35737416605713)) (lf 1974501) (lf 918833285130780683) (lf 1008922871206674496))) (node (node (node (lf 81000833945388945089052676) (lf 9150612004428334268512) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 851282596235411612) (lf 136905708437688) (lf 900803493190172696)) (node (node (lf 85232590831888008332066826) (lf 138001460477972) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 129757137707148) (lf 3162407) (lf 8855256909476329340980)) (node (node (lf 1450149) (lf 134702523088952) (lf 1450149) (lf 1450149)) (lf 14832853149) (lf 3514795) (lf 1026920779055136822)) (node (node (lf 31339638464533) (lf 96762929217556) (lf 31339638464533) (lf 31339638464533)) (lf 137454725906602) (lf 119852807749643) (lf 1035951066443415616)))) (node (node (node (node (lf 548883) (lf 7896161336625625464904) (lf 548883) (lf 548883)) (node (lf 9076653869361651925158) (lf 90167336058916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7584211025) (lf 1053958868151468043)) (node (node (lf 1812111379) (lf 1130480481410842632) (lf 1812111379) (lf 1812111379)) (lf 1614019) (lf 1040481) (lf 1035911485635477528)) (node (node (lf 4228112407) (lf 1130507970409906202) (lf 4228112407) (lf 4228112407)) (lf 14698569875) (lf 3391797) (lf 8855401024664405458996)) (node (node (lf 1417261) (lf 16442572888) (lf 1417261) (lf 1417261)) (lf 7181475939) (lf 3252619) (lf 8412670162993851039802))) (node (node (node (lf 2483200005) (lf 8855464088253328293964) (lf 2483200005) (lf 2483200005)) (node (lf 12416639157) (lf 828759093828583472) (lf 12416639157) (lf 12416639157)) (lf 2023635) (lf 1080992560946429963)) (node (node (lf 84023517546404981246148614) (lf 137997836697608) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 15503909059) (lf 3293449) (lf 9150593952646429409308)) (node (node (lf 1351717) (lf 137999716040740) (lf 1351717) (lf 1351717)) (lf 48934106603593) (lf 3350935) (lf 8486340043499488362550)) (node (node (lf 8707709976289488437388) (lf 765688905285664780) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1892579) (lf 1026906483658555403) (lf 1008916274136809536))) (node (node (node (lf 9740205138888510980100) (lf 9150666041026793046100) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1414162721943142426) (lf 8121147447) (lf 9150395792063801491480)) (node (node (lf 48932092846103) (lf 137998105133068) (lf 48932092846103) (lf 48932092846103)) (lf 12175256454401242972170) (lf 3227927) (lf 8412670155297269645356)) (node (node (lf 126456052375714) (lf 138000118562858) (lf 126456052375714) (lf 126456052375714)) (lf 52232909840411) (lf 3473749) (lf 8412670160794827784246)) (node (node (lf 16174686381) (lf 7231979437793722482700) (lf 16174686381) (lf 16174686381)) (lf 1974473) (lf 1053941275965161483) (lf 1008923970718318656))) (node (node (node (lf 94568470126724) (lf 8634112179761805312100) (lf 94568470126724) (lf 94568470126724)) (lf 69823350956091) (lf 2056429) (lf 1026904284635594776)) (node (node (lf 102265051635858) (lf 1103472078725873686) (lf 102265051635858) (lf 102265051635858)) (lf 12396644407632368042000) (lf 3309863) (lf 900818886352961588)) (node (node (lf 1515697) (lf 138001460576318) (lf 1515697) (lf 1515697)) (lf 14832804045) (lf 3457381) (lf 9150666024534118629430)) (node (node (lf 1387139475112755220) (lf 6789149499130388987926) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 15906726061) (lf 128649974513671) (lf 123153758814272)))) (node (node (node (node (lf 1335429) (lf 954873080621727816) (lf 1335429) (lf 1335429)) (node (lf 1515577) (lf 828753596270444582) (lf 1515577) (lf 1515577)) (lf 974931) (lf 1008926169741606923)) (node (node (lf 14161207443) (lf 1130488177992351752) (lf 14161207443) (lf 14161207443)) (lf 55530236715075) (lf 991297) (lf 819740898383806492)) (node (node (lf 1278104) (lf 137999044821018) (lf 1278104) (lf 1278104)) (lf 1531270608053633044) (lf 3359031) (lf 9150593965840568942644)) (node (node (lf 26941055082509) (lf 828737101985120264) (lf 26941055082509) (lf 26941055082509)) (lf 15772475619) (lf 3449251) (lf 8634058113476532584506))) (node (node (node (lf 11074084997) (lf 8265105231896812109908) (lf 11074084997) (lf 11074084997)) (node (lf 16711622839) (lf 855785089639366712) (lf 16711622839) (lf 16711622839)) (lf 2056371) (lf 136347898544139)) (node (node (lf 118209782161559) (lf 137997836861448) (lf 118209782161559) (lf 118209782161559)) (lf 48933703852101) (lf 3244301) (lf 819749694476828716)) (node (node (lf 12148121765) (lf 1130504672680280102) (lf 12148121765) (lf 12148121765)) (lf 66526963769431) (lf 3342661) (lf 954863182198341686)) (node (node (lf 7449485359) (lf 882782497342128140) (lf 7449485359) (lf 7449485359)) (lf 16711999717) (lf 918828887084204043) (lf 954875276826345536))) (node (node (node (lf 109961364447364) (lf 1035945570495938646) (lf 109961364447364) (lf 109961364447364)) (lf 9224227824150620029082) (lf 7986798647) (lf 7822239225953552613400)) (node (node (lf 48932092846089) (lf 137998775795732) (lf 48932092846089) (lf 48932092846089)) (lf 44535388921925) (lf 3277083) (lf 1116987274044571692)) (node (node (lf 1368229) (lf 138000521052208) (lf 1368229) (lf 1368229)) (lf 1558295504352788506) (lf 3359067) (lf 8486466144289054965814)) (node (node (lf 3959873587) (lf 76971720130572) (lf 3959873587) (lf 3959873587)) (lf 61030076604459) (lf 102258876825611) (lf 117656200593472))) (node (node (node (lf 918828892453707908) (lf 1053967665586847844) (lf 918828892453707908) (lf 918828892453707908)) (lf 96114251527134608588390430) (lf 2007261) (lf 1116976278525181976)) (node (node (lf 1286173) (lf 1130500273559961622) (lf 1286173) (lf 1286173)) (lf 1728595) (lf 3244331) (lf 981883680853590068)) (node (node (lf 58827831877675) (lf 138001460871230) (lf 58827831877675) (lf 58827831877675)) (lf 69825498701915) (lf 3359083) (lf 954865381221597242)) (node (node (lf 1098981675319574692) (lf 828744800714293270) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 15906676941) (lf 136347495432203) (lf 1080990361923141696)))) (node (node (node (node (lf 106663500726404) (lf 9150593976835685220424) (lf 106663500726404) (lf 106663500726404)) (node (lf 35737953558553) (lf 7231979452087373643814) (lf 35737953558553) (lf 35737953558553)) (lf 679987) (lf 119855223881739)) (node (node (lf 29138736029701) (lf 1130494775062216712) (lf 29138736029701) (lf 29138736029701)) (lf 55531042086981) (lf 3195139) (lf 981870486714056732)) (node (node (lf 2617548835) (lf 1103483074781839396) (lf 2617548835) (lf 2617548835)) (lf 1098999269653364932) (lf 3178809) (lf 9150666023434607001652)) (node (node (lf 130304007577771) (lf 6789149491433807593480) (lf 130304007577771) (lf 130304007577771)) (lf 1876069) (lf 3187075) (lf 1008908579568877626))) (node (node (node (lf 13221798021) (lf 8855464092651374805076) (lf 13221798021) (lf 13221798021)) (node (lf 136901614280857) (lf 101160975990840) (lf 136901614280857) (lf 136901614280857)) (lf 9224480056518695862450) (lf 702645113209454616)) (node (node (lf 963870386017198226) (lf 1130485979237498892) (lf 963870386017198226) (lf 963870386017198226)) (lf 1477229061188648968) (lf 3211535) (lf 837764092986343468)) (node (node (lf 8412526040113556504708) (lf 137999850012710) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 53332287332425) (lf 3342667) (lf 1035927976698970166)) (node (node (lf 4228243495) (lf 76972122341388) (lf 4228243495) (lf 4228243495)) (lf 16711999689) (lf 1116987273641295883) (lf 1080976068271767616))) (node (node (node (lf 614411) (lf 8855491117547673960538) (lf 614411) (lf 614411)) (lf 12685107357) (lf 16577650871) (lf 819738703521300504)) (node (node (lf 101165338640520) (lf 138000118136852) (lf 101165338640520) (lf 101165338640520)) (lf 1495239061920104460) (lf 3440925) (lf 7896026217641687826484)) (node (node (lf 1515687) (lf 138000521347120) (lf 1515687) (lf 1515687)) (lf 137453652033690) (lf 3277151) (lf 9150566945342316298294)) (node (node (lf 12148170915) (lf 82469277843476) (lf 12148170915) (lf 12148170915)) (lf 13355938164155175485482) (lf 102263037575179) (lf 1080983764853276736))) (node (node (node (lf 1140957193) (lf 9150639029324633423974) (lf 1140957193) (lf 1140957193)) (lf 1564858) (lf 1810621) (lf 900803496814116888)) (node (node (lf 1279038238836817932) (lf 137998776221718) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 5839151123) (lf 3457325) (lf 1116991671687970868)) (node (node (lf 129204227498147) (lf 138001863524420) (lf 129204227498147) (lf 129204227498147)) (lf 12913288357932669026334) (lf 3506539) (lf 1026922976333267002)) (node (node (lf 34638441930775) (lf 738675006250450970) (lf 34638441930775) (lf 34638441930775)) (lf 62129856929895) (lf 954875276826345483) (lf 1117021358502264896))))) (node (node (node (node (node (lf 286725) (lf 8265060189303468556360) (lf 286725) (lf 286725)) (node (lf 105015777091735) (lf 828752496758816804) (lf 105015777091735) (lf 105015777091735)) (lf 13503584177088541573166) (lf 1117004865827602443)) (node (node (lf 5436219409) (lf 1117021358905032810) (lf 5436219409) (lf 5436219409)) (lf 4362543153) (lf 69826438225983) (lf 981868290106933272)) (node (node (lf 990895282651873420) (lf 1130496975293464602) (lf 990895282651873420) (lf 990895282651873420)) (lf 14698602707) (lf 3309873) (lf 9150503893848021368884)) (node (node (lf 128655344107691) (lf 16845094992) (lf 128655344107691) (lf 128655344107691)) (lf 6510338129) (lf 3359091) (lf 102263037624378))) (node (node (node (lf 1409392645) (lf 9150539935839179931724) (lf 1409392645) (lf 1409392645)) (node (lf 66524279119897) (lf 882798990419591210) (lf 66524279119897) (lf 66524279119897)) (lf 2007219) (lf 1080989262411497483)) (node (node (lf 47832447000599) (lf 1103486371437723656) (lf 47832447000599) (lf 47832447000599)) (lf 8412634141899923931268) (lf 3178761) (lf 7822320292945868685340)) (node (node (lf 12013887651) (lf 137999715794980) (lf 12013887651) (lf 12013887651)) (lf 12618104422856315822102) (lf 3522875) (lf 7896044233139708969014)) (node (node (lf 8707709976289488486564) (lf 693631310173995020) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15906676933) (lf 774704900767711243) (lf 1116994970625966138))) (node (node (node (lf 1122313) (lf 8855491114249139077204) (lf 1122313) (lf 1122313)) (node (lf 1414164371814629418) (lf 6308954192) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 8523817079) (lf 7896017195049270280216)) (node (node (lf 48929945346069) (lf 1103483073171226636) (lf 48929945346069) (lf 48929945346069)) (lf 50032947060803) (lf 3195157) (lf 1116987273641459756)) (node (node (lf 10847144912193109417990) (lf 1130507971483648042) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 66526963769417) (lf 3342673) (lf 7822338321638029361206)) (node (node (lf 11215908654132681342992) (lf 765688907433328652) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 2040037) (lf 954862082686615563) (lf 1080980466318344256))) (node (node (node (lf 81000834017446539126980612) (lf 9150666047623862812768) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1564735) (lf 2056427) (lf 918817891968090136)) (node (node (lf 85232590957989897477251082) (lf 16844931092) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 1062970472097415308) (lf 3211559) (lf 9150404814656219037748)) (node (node (lf 12416491657) (lf 134702523154488) (lf 12416491657) (lf 12416491657)) (lf 15101305045) (lf 3375461) (lf 1035927978309894198)) (node (node (lf 1387139475112869924) (lf 101160975794196) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 16175177963) (lf 123151745286155) (lf 1053965465221333056)))) (node (node (node (node (lf 548899) (lf 8265096218100487585864) (lf 548899) (lf 548899)) (node (lf 9076653869361651925142) (lf 6789194543922755797030) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7584210993) (lf 116556688949259)) (node (node (lf 1812127763) (lf 137997836255240) (lf 1812127763) (lf 1812127763)) (lf 1728707) (lf 1040449) (lf 1080947481909264408)) (node (node (lf 6375596055) (lf 137999044657178) (lf 6375596055) (lf 6375596055)) (lf 48933972254741) (lf 3424565) (lf 9150548929844295155764)) (node (node (lf 26941055131685) (lf 16845226078) (lf 26941055131685) (lf 26941055131685)) (lf 6778806339) (lf 3375481) (lf 9150539925943575281722))) (node (node (node (lf 4630683653) (lf 9150611993433217990732) (lf 4630683653) (lf 4630683653)) (node (lf 101717107974297) (lf 7231979457584931782704) (lf 101717107974297) (lf 101717107974297)) (lf 2023603) (lf 1117021358502264843)) (node (node (lf 84023517546408279848181766) (lf 137997836746760) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 1892567) (lf 3326217) (lf 1116978477951549468)) (node (node (lf 55528894341157) (lf 1130496976098770982) (lf 55528894341157) (lf 55528894341157)) (lf 66526426882133) (lf 3547567) (lf 8633913996089433210934)) (node (node (lf 3288719403) (lf 792710503452540940) (lf 3288719403) (lf 3288719403)) (lf 2023655) (lf 1080949679992307723) (lf 1080973869248479296))) (node (node (node (lf 9740205143287027277830) (lf 1080980467258097748) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 105016045559979) (lf 8523800663) (lf 810731504266543128)) (node (node (lf 31337759285257) (lf 137998105182220) (lf 31337759285257) (lf 31337759285257)) (lf 12175328519691929477130) (lf 3277079) (lf 9150539918246993887276)) (node (node (lf 11879637157) (lf 138000118693930) (lf 11879637157) (lf 11879637157)) (lf 1558297154224275530) (lf 3490133) (lf 8855392018564662329398)) (node (node (lf 1466419) (lf 855760899980902412) (lf 1466419) (lf 1466419)) (lf 2040009) (lf 1080962874132037643) (lf 1053959967663112256))) (node (node (node (lf 112160656171140) (lf 8855473108646722584676) (lf 112160656171140) (lf 112160656171140)) (lf 69823350956087) (lf 2056413) (lf 1035911484024553496)) (node (node (lf 119857237680274) (lf 1130493676490096662) (lf 119857237680274) (lf 119857237680274)) (lf 12396716465226405969936) (lf 3326247) (lf 918833285130879028)) (node (node (lf 1450121) (lf 138001460625470) (lf 1450121) (lf 1450121)) (lf 14832803997) (lf 3506533) (lf 1080963974583681078)) (node (node (lf 9002857885867424759972) (lf 747680007421476886) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 16175177957) (lf 128649974513675) (lf 1080989262411497536)))) (node (node (node (node (lf 1597573) (lf 8265105225299742343240) (lf 1597573) (lf 1597573)) (node (lf 35737953558581) (lf 828753596807315494) (lf 35737953558581) (lf 35737953558581)) (lf 974899) (lf 1053962166686400523)) (node (node (lf 29138736029715) (lf 1103472077786349576) (lf 29138736029715) (lf 29138736029715)) (lf 46734412161093) (lf 925793) (lf 8412535038512355262492)) (node (node (lf 15033663640) (lf 137999044952090) (lf 15033663640) (lf 15033663640)) (lf 1531272257522401300) (lf 3408183) (lf 1008905281033994292)) (node (node (lf 1351104630041640972) (lf 74772696432648) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 15772442819) (lf 3473785) (lf 8855419042361449857082))) (node (node (node (lf 13221568645) (lf 9150548947436481200212) (lf 13221568645) (lf 13221568645)) (node (lf 136901614297241) (lf 855785090176237624) (lf 136901614297241) (lf 136901614297241)) (lf 1859795) (lf 6641530511643681980440)) (node (node (lf 118209782145171) (lf 137997836992520) (lf 118209782145171) (lf 118209782145171)) (lf 44535120437257) (lf 3293453) (lf 8633895976193365557292)) (node (node (lf 11611185285) (lf 1130507971215212582) (lf 11611185285) (lf 11611185285)) (lf 66526426882121) (lf 3490121) (lf 963870381587300406)) (node (node (lf 3154468903) (lf 76970780164108) (lf 3154468903) (lf 3154468903)) (lf 1892581) (lf 1008900880973791243) (lf 963882476215304256))) (node (node (node (lf 106507) (lf 1117010363788755030) (lf 106507) (lf 106507)) (lf 9224218816401005428890) (lf 7986667575) (lf 8412535036313332006936)) (node (node (lf 10268893321) (lf 137999044263956) (lf 10268893321) (lf 10268893321)) (lf 44535388921869) (lf 3293467) (lf 819754092523339828)) (node (node (lf 12416589991) (lf 134701986218032) (lf 12416589991) (lf 12416589991)) (lf 12765570287405265141786) (lf 3473755) (lf 8855401025763917086774)) (node (node (lf 3959840787) (lf 76972122783756) (lf 3959840787) (lf 3959840787)) (lf 1630363545429098538) (lf 1053944574500093959) (lf 1008926169741606976))) (node (node (node (lf 139275) (lf 9150666049822886068324) (lf 139275) (lf 139275)) (lf 96114251522628260181950494) (lf 2007229) (lf 83571339952152)) (node (node (lf 15944730714125) (lf 1103483073842315286) (lf 15944730714125) (lf 15944730714125)) (lf 5839167571) (lf 3309867) (lf 1008905279020466228)) (node (node (lf 90068884478223274941366282) (lf 134703328346180) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 53332690034719) (lf 3391851) (lf 963872580610555962)) (node (node (lf 1098981675520925860) (lf 855766398478565398) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 15906676909) (lf 8456241163) (lf 1117019159478976576)))) (node (node (node (node (lf 872488965) (lf 9150611991234194735176) (lf 872488965) (lf 872488965)) (node (lf 66524816023607) (lf 855775194571587622) (lf 66524816023607) (lf 66524816023607)) (lf 1666396739890462770) (lf 1026943867054456843)) (node (node (lf 46732801155093) (lf 1130496974085505032) (lf 46732801155093) (lf 46732801155093)) (lf 97926090784102505085681668) (lf 3293443) (lf 1008892084880932892)) (node (node (lf 2885984291) (lf 1130504672546062372) (lf 2885984291) (lf 2885984291)) (lf 134155184283844) (lf 3359035) (lf 1080962875072053300)) (node (node (lf 103915460059301) (lf 828737103596027912) (lf 103915460059301) (lf 103915460059301)) (lf 195719848542276) (lf 3219847) (lf 1026922978078392378))) (node (node (node (lf 882795696314450053) (lf 9150611997831264501844) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 16711622809) (lf 101162452385848) (lf 16711622809) (lf 16711622809)) (lf 2040053) (lf 6715425574329711493144)) (node (node (lf 117659959222418) (lf 1130488178260787212) (lf 117659959222418) (lf 117659959222418)) (lf 1646789) (lf 3244303) (lf 8633913990591875072044)) (node (node (lf 1368103) (lf 134701315194918) (lf 1368103) (lf 1368103)) (lf 66526963769429) (lf 3375437) (lf 1053942375476887606)) (node (node (lf 7449468967) (lf 76973196083212) (lf 7449468967) (lf 7449468967)) (lf 2040039) (lf 94566456066059) (lf 1117004865827602496))) (node (node (node (lf 1155085) (lf 1053962168028708954) (lf 1155085) (lf 1155085)) (lf 12685058221) (lf 2039929) (lf 837753097870065688)) (node (node (lf 1269787) (lf 138000520839188) (lf 1269787) (lf 1269787)) (lf 1495237412451287052) (lf 3490077) (lf 8043600170231632674868)) (node (node (lf 1368201) (lf 1130507972423172152) (lf 1368201) (lf 1368201)) (lf 15101305051) (lf 3293535) (lf 981884782781349942)) (node (node (lf 12148170899) (lf 90165859352596) (lf 12148170899) (lf 12148170899)) (lf 137454793089250) (lf 112155286831115) (lf 1117012562409111616))) (node (node (node (lf 3288473613) (lf 9150666050922397696102) (lf 3288473613) (lf 3288473613)) (lf 1564854) (lf 1126034063100707004) (lf 9150539907251877609496)) (node (node (lf 156132597465100) (lf 137998776385558) (lf 156132597465100) (lf 156132597465100)) (lf 14430150867) (lf 3506477) (lf 98964502741044)) (node (node (lf 129205167038635) (lf 16844980298) (lf 129205167038635) (lf 129205167038635)) (lf 12913288357932668993566) (lf 3539307) (lf 1035930175722225722)) (node (node (lf 31339772698647) (lf 6789149501329412243482) (lf 31339772698647) (lf 31339772698647)) (lf 69826572574827) (lf 981896874993221643) (lf 128651317035072))))) (node (node (node (node (node (lf 548869) (lf 8855355999663247949896) (lf 548869) (lf 548869)) (node (lf 101717107859607) (lf 828752497295687716) (lf 101717107859607) (lf 101717107859607)) (lf 13503584176538450182190) (lf 112158642372619)) (node (node (lf 1204243) (lf 1117024657439916144) (lf 1204243) (lf 1204243)) (lf 1597507) (lf 1040505) (lf 9150611964845915668504)) (node (node (lf 4228112411) (lf 1130500273828397082) (lf 4228112411) (lf 4228112411)) (lf 14430134419) (lf 3326257) (lf 8265096207105371308084)) (node (node (lf 1053944578930204834) (lf 16845226064) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1843420) (lf 3391859) (lf 7822338323837052616762))) (node (node (node (lf 2483134469) (lf 981896877409255500) (lf 2483134469) (lf 2483134469)) (node (lf 66524816023577) (lf 93464394547242) (lf 66524816023577) (lf 66524816023577)) (lf 2056439) (lf 125352782102539)) (node (node (lf 84022336846697872777953286) (lf 1130507969201946632) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8412670170696942895236) (lf 3211529) (lf 9150539909450900865052)) (node (node (lf 15235113123) (lf 134701180977188) (lf 15235113123) (lf 15235113123)) (lf 135254360342678) (lf 3277119) (lf 8043618185729653817398)) (node (node (lf 8707709976289488486540) (lf 738667307118788620) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1892455) (lf 810733698323546123) (lf 963880277192015936))) (node (node (node (lf 9739988966106397196292) (lf 9150639019429028773972) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1414164371814629402) (lf 7382696016) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 8121147495) (lf 8043591147639215128600)) (node (node (lf 31337759301641) (lf 1130504670935449612) (lf 31337759301641) (lf 31337759301641)) (lf 58829979623499) (lf 3227925) (lf 94566456229932)) (node (node (lf 12282290339) (lf 138000118399018) (lf 12282290339) (lf 12282290339)) (lf 66526426767385) (lf 3391829) (lf 9150503894947532996662)) (node (node (lf 11216124826914795126800) (lf 792710505197600780) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 16712081609) (lf 981883680853491723) (lf 1117009263874179136))) (node (node (node (lf 95118293049477) (lf 1080987064327864416) (lf 95118293049477) (lf 95118293049477)) (lf 35738356244535) (lf 2056411) (lf 963853888912883736)) (node (node (lf 85232590957989897410068490) (lf 16844980244) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 53331750395977) (lf 3227943) (lf 819754096684089396)) (node (node (lf 1515685) (lf 138001058086968) (lf 1515685) (lf 1515685)) (lf 15101305037) (lf 3391845) (lf 9150639002936354357302)) (node (node (lf 1387139475112869908) (lf 104459510726676) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 15906726117) (lf 125351036977163) (lf 1080987063388209216)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855392028460266979400) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9076626847213796245654) (lf 7231952430489609371686) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 62129856716849) (lf 1053959967663112203)) (node (node (lf 10403111059) (lf 1103464381204840456) (lf 10403111059) (lf 10403111059)) (lf 1859779) (lf 991345) (lf 1116976278928293912)) (node (node (lf 6375858207) (lf 137999044706330) (lf 6375858207) (lf 6375858207)) (lf 1531272257522516036) (lf 3473717) (lf 9150566944242804670516)) (node (node (lf 26941055131661) (lf 630578715964833800) (lf 26941055131661) (lf 26941055131661)) (lf 7181492323) (lf 3408249) (lf 954865384040333370))) (node (node (node (lf 4630814725) (lf 9150639015030982262860) (lf 4630814725) (lf 4630814725)) (node (lf 136901614297269) (lf 882802289893998640) (lf 136901614297269) (lf 136901614297269)) (lf 2056419) (lf 128651317035019)) (node (node (lf 100615582834835) (lf 134699301928968) (lf 100615582834835) (lf 100615582834835)) (lf 126458200129730) (lf 3178765) (lf 8633886968994110799916)) (node (node (lf 10773132750418740527108) (lf 1130500274633703462) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 48934106603545) (lf 3178821) (lf 9150422830154240180278)) (node (node (lf 3288719399) (lf 828739301008375820) (lf 3288719399) (lf 3288719399)) (lf 15504007335) (lf 85770362912779) (lf 1117002666804314176))) (node (node (node (lf 13490004101) (lf 1117009264277127252) (lf 13490004101) (lf 13490004101)) (lf 105015911276715) (lf 8523800631) (lf 6863008534118911098904)) (node (node (lf 48929945329673) (lf 137998105296908) (lf 48929945329673) (lf 48929945329673)) (lf 12175328519691862294538) (lf 3293463) (lf 9150593961442522431532)) (node (node (lf 12416508069) (lf 1103483075587145776) (lf 12416508069) (lf 12416508069)) (lf 1558297154224275482) (lf 3539285) (lf 9150539923744552026166)) (node (node (lf 3691421747) (lf 882782497745174540) (lf 3691421747) (lf 3691421747)) (lf 1117024664420122824) (lf 98964502642699) (lf 1080981565829988416))) (node (node (node (lf 112161729912964) (lf 1035953267077333092) (lf 112161729912964) (lf 112161729912964)) (lf 69823216705591) (lf 2056381) (lf 1053925882802470936)) (node (node (lf 119859250954395) (lf 1130494776001740822) (lf 119859250954395) (lf 119859250954395)) (lf 12396716473473078755344) (lf 3162411) (lf 954862082686713908)) (node (node (lf 1515657) (lf 134702925807678) (lf 1515657) (lf 1515657)) (lf 14832738461) (lf 3539301) (lf 1116992771602710582)) (node (node (lf 1098981675520925874) (lf 7231952421693516349462) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 16175177933) (lf 131948912050183) (lf 1117018059967332416)))) (node (node (node (node (lf 1335443) (lf 9150548940839411433544) (lf 1335443) (lf 1335443)) (node (lf 31339772813337) (lf 828753597209968678) (lf 31339772813337) (lf 31339772813337)) (lf 811091) (lf 1080983764853276683)) (node (node (lf 29139004497941) (lf 1130493675550572552) (lf 29139004497941) (lf 29139004497941)) (lf 55530505183301) (lf 925761) (lf 837755296893321244)) (node (node (lf 1835160) (lf 1103473179177041956) (lf 1835160) (lf 1835160)) (lf 134155184283858) (lf 3424567) (lf 9150620987438333214772)) (node (node (lf 97318390292645) (lf 6789077433839769534472) (lf 97318390292645) (lf 97318390292645)) (lf 15772442787) (lf 3506553) (lf 981886981804605498))) (node (node (node (lf 11074117765) (lf 963886876946251860) (lf 11074117765) (lf 11074117765)) (node (lf 12416622745) (lf 882806687403638840) (lf 12416622745) (lf 12416622745)) (lf 1859763) (lf 7822122132363240767512)) (node (node (lf 100065759912082) (lf 134699569807372) (lf 100065759912082) (lf 100065759912082)) (lf 48933166948361) (lf 3326221) (lf 9150404810258172526636)) (node (node (lf 12148056197) (lf 1103489671985922086) (lf 12148056197) (lf 12148056197)) (lf 48934106505241) (lf 3162443) (lf 981884780365217846)) (node (node (lf 4228243499) (lf 76971182817292) (lf 4228243499) (lf 4228243499)) (lf 16712081639) (lf 1053936877918584843) (lf 1008918473160097856))) (node (node (node (lf 221195) (lf 9150593986731289870426) (lf 221195) (lf 221195)) (lf 12685107381) (lf 16712130775) (lf 8855256894083166552088)) (node (node (lf 12416393367) (lf 134701180551188) (lf 12416393367) (lf 12416393367)) (lf 42336231399437) (lf 3326235) (lf 7527091336166825705524)) (node (node (lf 1450151) (lf 138000521101360) (lf 1450151) (lf 1450151)) (lf 137453719216338) (lf 3490139) (lf 9150548930943806783542)) (node (node (lf 12282405043) (lf 76973196525580) (lf 12282405043) (lf 12282405043)) (lf 1630363545428901930) (lf 1053944574500093963) (lf 1026940568519524416))) (node (node (node (lf 385035) (lf 1080989263351119972) (lf 385035) (lf 385035)) (lf 12819316918) (lf 1941725) (lf 7822320290746845429784)) (node (node (lf 156132597514260) (lf 1130504671606538262) (lf 156132597514260) (lf 156132597514260)) (lf 6107603027) (lf 3375405) (lf 1053941275965259828)) (node (node (lf 90068884532267570048622602) (lf 134703328395332) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 69825364451415) (lf 3441003) (lf 981886979388473402)) (node (node (lf 1499191) (lf 882787996242837526) (lf 1499191) (lf 1499191)) (lf 15906480301) (lf 918844280247222283) (lf 126452293746752)))) (node (node (node (node (lf 1409359877) (lf 1080973870188331080) (lf 1409359877) (lf 1409359877)) (node (lf 66524279136281) (lf 792726997872017450) (lf 66524279136281) (lf 66524279136281)) (lf 2023669) (lf 1053965465221333003)) (node (node (lf 46732801187861) (lf 1103478674856214536) (lf 46732801187861) (lf 46732801187861)) (lf 117111478853765) (lf 3318163) (lf 1080949679992602652)) (node (node (lf 2886000675) (lf 1130507971080994852) (lf 2886000675) (lf 2886000675)) (lf 1761367) (lf 3440955) (lf 1116991672091082804)) (node (node (lf 95119232770189) (lf 828737104132898824) (lf 95119232770189) (lf 95119232770189)) (lf 195719848542244) (lf 3416479) (lf 1035930177333149754))) (node (node (node (lf 73735) (lf 8634112170965712289876) (lf 73735) (lf 73735)) (node (lf 1116994424628740248) (lf 882809986475393086) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 2007269) (lf 810731500105793560)) (node (node (lf 1253401) (lf 1130493675819008012) (lf 1253401) (lf 1253401)) (lf 13490495625) (lf 3260687) (lf 918828887084367916)) (node (node (lf 56628540137507) (lf 137999850127398) (lf 56628540137507) (lf 56628540137507)) (lf 66526426865737) (lf 3457357) (lf 1080963973643763766)) (node (node (lf 7449600047) (lf 693631313395269644) (lf 7449600047) (lf 7449600047)) (lf 1892553) (lf 837768490630152203) (lf 112158642372672))) (node (node (node (lf 42334217805837) (lf 1080983765792981082) (lf 42334217805837) (lf 42334217805837)) (lf 12685058205) (lf 8120901689) (lf 8633913979596758794264)) (node (node (lf 50029725442067) (lf 134702522892308) (lf 50029725442067) (lf 50029725442067)) (lf 130305886822541) (lf 3522845) (lf 8412535051706494795828)) (node (node (lf 12416589989) (lf 1103489673193881656) (lf 12416589989) (lf 12416589989)) (lf 14832853205) (lf 3318163) (lf 8855464076158700388406)) (node (node (lf 12282388627) (lf 828753594659684372) (lf 12282388627) (lf 12282388627)) (lf 137454793089194) (lf 116553870213131) (lf 119855223881792))) (node (node (node (lf 5435957261) (lf 1080990362862747750) (lf 5435957261) (lf 5435957261)) (lf 12819316918) (lf 8523735135) (lf 954846692342661144)) (node (node (lf 10537361549) (lf 137998776516630) (lf 10537361549) (lf 10537361549)) (lf 14698586323) (lf 3522861) (lf 7822320306140008218676)) (node (node (lf 129205167022243) (lf 16845094986) (lf 129205167022243) (lf 129205167022243)) (lf 12913288357382577635358) (lf 3285391) (lf 1053944574500143162)) (node (node (lf 34638307581975) (lf 765696604014723098) (lf 34638307581975) (lf 34638307581975)) (lf 69826572574823) (lf 1026932871938015243) (lf 1117024657037197376))))) (node (node (node (node (node (lf 286739) (lf 9150503904843137646664) (lf 286739) (lf 286739)) (node (lf 105015642742935) (lf 855774094120435748) (lf 105015642742935) (lf 105015642742935)) (lf 1974385) (lf 1008922871206674443)) (node (node (lf 1543675923) (lf 1103458883646619656) (lf 1543675923) (lf 1543675923)) (lf 5033730115) (lf 1040497) (lf 9150620972045170425880)) (node (node (lf 6375596059) (lf 1130504671874973722) (lf 6375596059) (lf 6375596059)) (lf 14698569923) (lf 3375413) (lf 9150539922645040398388)) (node (node (lf 128655344099490) (lf 16845095000) (lf 128655344099490) (lf 128655344099490)) (lf 6913040483) (lf 3424627) (lf 8633995063081749282874))) (node (node (node (lf 4630618117) (lf 9150593979034708475980) (lf 4630618117) (lf 4630618117)) (node (lf 11511056563710617616408) (lf 93464797200426) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 2023651) (lf 126452293746699)) (node (node (lf 84023517438318590189256710) (lf 1103489669972656136) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8412670172896167501956) (lf 3227913) (lf 9150548916650155622428)) (node (node (lf 8338730055520019054755) (lf 137999715909668) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 53332287348821) (lf 3309887) (lf 8412553067204515938358)) (node (node (lf 8707709974640019669132) (lf 747674506507747340) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1612353544697692198) (lf 85766202163211) (lf 981894675969933376))) (node (node (node (lf 79791760533807327459983364) (lf 1053958869493825620) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1414164371814563866) (lf 8121147479) (lf 8855247886883911794712)) (node (node (lf 48929945346057) (lf 1130507969470382092) (lf 48929945346057) (lf 48929945346057)) (lf 58829979607107) (lf 3162391) (lf 9150485875051465343020)) (node (node (lf 15503646887) (lf 138000118448170) (lf 15503646887) (lf 15503646887)) (lf 1794139) (lf 3424597) (lf 918834387998048310)) (node (node (lf 11216124835161333678096) (lf 828739302619283468) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 2040049) (lf 1026919677798285323) (lf 116556688949312))) (node (node (node (lf 112711552966797) (lf 1117015861346893920) (lf 112711552966797) (lf 112711552966797)) (lf 35738356244511) (lf 2056379) (lf 1008889885857677336)) (node (node (lf 120409073885339) (lf 16845226004) (lf 120409073885339) (lf 120409073885339)) (lf 62127843418185) (lf 3260711) (lf 8633913994989921583156)) (node (node (lf 1351817) (lf 1130511271360757822) (lf 1351817) (lf 1351817)) (lf 15101304989) (lf 3424613) (lf 1053942376819408950)) (node (node (lf 1387137825643986964) (lf 107758045659156) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15906726093) (lf 126450682822667) (lf 1117015860944044096)))) (node (node (node (node (lf 1204357) (lf 9150539933640156676168) (lf 1204357) (lf 1204357)) (node (lf 9076653868811560468630) (lf 828753595867791398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16175169712) (lf 117656200593419)) (node (node (lf 12013723795) (lf 1130485978969063432) (lf 12013723795) (lf 12013723795)) (lf 1613893) (lf 991329) (lf 9150395794262824747036)) (node (node (lf 15100780697) (lf 137999044771866) (lf 15100780697) (lf 15100780697)) (lf 1531272257522515988) (lf 3522869) (lf 8855446060660679245876)) (node (node (lf 24741897609229) (lf 675614712372822024) (lf 24741897609229) (lf 24741897609229)) (lf 15772459235) (lf 3424633) (lf 963872583295090746))) (node (node (node (lf 9463472261) (lf 1117004866230616140) (lf 9463472261) (lf 9463472261)) (node (lf 12416639129) (lf 7231979461982978293816) (lf 12416639129) (lf 12416639129)) (lf 2056403) (lf 131949851967499)) (node (node (lf 118207768879251) (lf 137997836812296) (lf 118207768879251) (lf 118207768879251)) (lf 1646665) (lf 3195149) (lf 6863008545114027376684)) (node (node (lf 12148056227) (lf 1103483074916057126) (lf 12148056227) (lf 12148056227)) (lf 53332287348809) (lf 3195205) (lf 918834384642506806)) (node (node (lf 4228259887) (lf 855760899175251980) (lf 4228259887) (lf 4228259887)) (lf 16577781927) (lf 900814488306286603) (lf 109959619084352))) (node (node (node (lf 13490135177) (lf 9150593984532266614870) (lf 13490135177) (lf 13490135177)) (lf 105015911211163) (lf 7986798679) (lf 819738699360550936)) (node (node (lf 48932092846101) (lf 137998105427980) (lf 48932092846101) (lf 48932092846101)) (lf 1679437) (lf 3195163) (lf 1053936879261270060)) (node (node (lf 11208532105) (lf 1130507971886301232) (lf 11208532105) (lf 11208532105)) (lf 1558297154224209946) (lf 3359063) (lf 954863185017077814)) (node (node (lf 3959857203) (lf 882782498684698636) (lf 3959857203) (lf 3959857203)) (lf 1925227) (lf 1080963973643681803) (lf 1117010363385823296))) (node (node (node (lf 112161730035853) (lf 8855491123045232099428) (lf 112161730035853) (lf 112161730035853)) (lf 69823216705567) (lf 2007277) (lf 1080947480969347096)) (node (node (lf 119859250946194) (lf 1130496975025029142) (lf 119859250946194) (lf 119859250946194)) (lf 12396716473473078722576) (lf 3195179) (lf 963869282075672628)) (node (node (lf 1400875) (lf 138001460740158) (lf 1400875) (lf 1400875)) (lf 53332690034775) (lf 3457383) (lf 900822184887844922)) (node (node (lf 1098979476296319140) (lf 828744800177422358) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 16175177901) (lf 131948912050187) (lf 125352782102592)))) (node (node (node (node (lf 1597587) (lf 963880279876485192) (lf 1597587) (lf 1597587)) (node (lf 66524279136309) (lf 828753598283710502) (lf 66524279136309) (lf 66524279136309)) (lf 811059) (lf 119855223881735)) (node (node (lf 46731190542357) (lf 1103473177297993736) (lf 46731190542357) (lf 46731190542357)) (lf 55531042054213) (lf 794689) (lf 900805692213428252)) (node (node (lf 1335331) (lf 1130496975964553252) (lf 1335331) (lf 1335331)) (lf 134154714497220) (lf 3522871) (lf 1053941277307781172)) (node (node (lf 97318390292621) (lf 675614716802023432) (lf 97318390292621) (lf 97318390292621)) (lf 8634112179769926238370) (lf 3539321) (lf 9150593969139103825978))) (node (node (node (lf 13221601413) (lf 9150593983432754987092) (lf 13221601413) (lf 13221601413)) (node (lf 16711622837) (lf 882806687940509752) (lf 16711622837) (lf 16711622837)) (lf 1728691) (lf 9150287705672744402968)) (node (node (lf 117657945956498) (lf 137998104690700) (lf 117657945956498) (lf 117657945956498)) (lf 48933703852041) (lf 3162383) (lf 819749698637578284)) (node (node (lf 15369412773) (lf 137999849963558) (lf 15369412773) (lf 15369412773)) (lf 66526426882073) (lf 3195211) (lf 1026920777310011446)) (node (node (lf 7449468971) (lf 76971719688204) (lf 7449468971) (lf 7449468971)) (lf 1974503) (lf 1080958476085461003) (lf 1035940071326974016))) (node (node (node (lf 352267) (lf 8855473103149164445786) (lf 352267) (lf 352267)) (lf 12685107373) (lf 16712130743) (lf 9150404799263056248856)) (node (node (lf 12416393353) (lf 137999849668628) (lf 12416393353) (lf 12416393353)) (lf 44535388872717) (lf 3375389) (lf 7822239241346715402292)) (node (node (lf 12416508041) (lf 138000521216048) (lf 12416508041) (lf 12416508041)) (lf 1126020867820241050) (lf 3539291) (lf 963870384271835190)) (node (node (lf 12550840499) (lf 828744798566531092) (lf 12550840499) (lf 12550840499)) (lf 1630361895557480490) (lf 1080966172666970123) (lf 1035947767908483136))) (node (node (node (lf 9961448981879765155846) (lf 1117018060370149476) (lf 9961448981879765155846) (lf 9961448981879765155846)) (lf 12819316918) (lf 1941693) (lf 9150485864056349065240)) (node (node (lf 156132597514252) (lf 1130507970141470742) (lf 156132597514252) (lf 156132597514252)) (lf 6107619411) (lf 3440941) (lf 1080962874132135988)) (node (node (lf 90068884532267569981440010) (lf 134703328641092) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 12913153249393756520478) (lf 3457387) (lf 1008908577555349562)) (node (node (lf 34638441930791) (lf 82469278318614) (lf 34638441930791) (lf 34638441930791)) (lf 8855504637150434525356) (lf 1053952271081603083) (lf 1080992560946430016)))) (node (node (node (node (lf 2483101701) (lf 1117002667207360584) (lf 2483101701) (lf 2483101701)) (node (lf 35737953542169) (lf 7231979454286396899370) (lf 35737953542169) (lf 35737953542169)) (lf 2056437) (lf 123153758814219)) (node (node (lf 83417800140907063963435012) (lf 1130500272620437512) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8412670172896167502018) (lf 3326211) (lf 1116978477548437532)) (node (node (lf 11476967587) (lf 1103489671851704356) (lf 11476967587) (lf 11476967587)) (lf 52232775720983) (lf 3473723) (lf 7527109351664846848054)) (node (node (lf 130303739125901) (lf 7231979435594699227144) (lf 130303739125901) (lf 130303739125901)) (lf 1603336999258325028) (lf 3383707) (lf 1053944575842664506))) (node (node (node (lf 188423) (lf 8855473099850629562452) (lf 188423) (lf 188423)) (node (lf 1531963) (lf 104459510874174) (lf 1531963) (lf 1531963)) (lf 2007253) (lf 7379508360984463310872)) (node (node (lf 13745439023113) (lf 1130496974353940492) (lf 13745439023113) (lf 13745439023113)) (lf 1646729) (lf 3293455) (lf 1053936877918748716)) (node (node (lf 10846928735012479320070) (lf 137999850258470) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 48933972287513) (lf 3490125) (lf 1116992771199598646)) (node (node (lf 35737416622125) (lf 738667309669056524) (lf 35737416622125) (lf 35737416622125)) (lf 16712081637) (lf 98960341893131) (lf 981901273039798336))) (node (node (node (lf 80999653353768227677749252) (lf 1117012562812010586) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12684992669) (lf 1693419988264353848) (lf 837753102030815256)) (node (node (lf 50031738724379) (lf 138001057775636) (lf 50031738724379) (lf 50031738724379)) (lf 129757137707204) (lf 3178789) (lf 8633895980591412068404)) (node (node (lf 11879620745) (lf 138001057923128) (lf 11879620745) (lf 11879620745)) (lf 14832853197) (lf 3342687) (lf 9150611981338590085174)) (node (node (lf 1482805) (lf 91265370996756) (lf 1482805) (lf 1482805)) (lf 1126029664987136170) (lf 117653516058635) (lf 1026943867054456896))) (node (node (node (lf 3288473609) (lf 1117019159881777254) (lf 3288473609) (lf 3288473609)) (lf 35738356228145) (lf 8523735103) (lf 9150548914451132366872)) (node (node (lf 12684861581) (lf 1130493676758532122) (lf 12684861581) (lf 12684861581)) (lf 14295916739) (lf 3178801) (lf 8265042163909842763828)) (node (node (lf 102266125508770) (lf 16845226058) (lf 102266125508770) (lf 102266125508770)) (lf 1843297) (lf 3309935) (lf 1080966172667019322)) (node (node (lf 93696104730989123407855638) (lf 6789149506826970382372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 69826438324327) (lf 1053954470104891403) (lf 131949851967552))))))
set_option maxRecDepth 524288 in
private def p15746 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x119c04c417588c6119c0c5409394fa052c04f80931212118c233812102ea062e0c586ba82eb11b42348151034502660af877c81272404020814b120a29f448481af013e11b4232846908c6119c1338a550f221aec2ea877d04d609fc39581bf120e13a42728229045e15742c486e70cba126c27881751206061c08b811f0352044403388d30f0e0264049890b05860032133ca7d1202052c4828909013e099c041890c84cf057c0fa8041035e118c253826904ce06fc274855d097e18b403b41bf8082118c23381be894f01042318467038614042c484e5037f29ec09f8a9d1205054e0a681a2829729f40a58431084a054c484815f02d22b220c5c6cf04d21afa0afc4631586118c3b382690e75054e0b48a7908621094105814b08c6057c39d87fb04da054c47b415f88621094105814b08c6057c13482650ecd057e2188425041623dc0a9816108c6256c236841f086210940f586df044211843b2415392b607ec0aa8932829711b420f8431084a118c2338a550efa29f40a98a7902d2082c395826b11ee256c0fd821312661b9c0a581ea82a705a40c58908813f29f40a9809f02be05a40df41c184d61caa0dfc90908c6119c3be818b94aa10c4212846308ce09ac564872a82bf2954236841f08621094231846714f205a4105872b0efa09ac47b895b042607ec373893302a207aa0a9c09f14aa10c4212846308ce29f42618a7902be054c4a7818b0ef9054e23184670efa057c53c8a5508621094231846702a6062e135872b02b2083a0a9c1c1037e06240ae8a7908ce118c2ea85d311ee250c0a9818b1266247408e816302ee229447084f1157a02fc2c484a70089057e0c4815d14f22954218842508c6119c105877d0e5609ac0af894e8987027c53e846308ce242448284c3120e09fc3be44c3920a119c23181890306240c0c5816511fd027e53e809e831f073c0f1409f953e063c4a78169153e027c4848a790986122c560418f953e24240c4815d02bf250c0c68ac6813f2a7c0af851b0b3e141c0e88ac5013e145a0a9c14d02a624740c5894e813f07d4549818902ba250c53c88f703f6027c0c78ac682bb118c2338abe813f256c48e81e302c60574452894f00fe2af453c88f711c2021c05f809f154d145e0fa8a931266145c0a8891c8a2f145c0fa8a930312118c2338015030a250c0c58155129d2b1e54a88c6958b07d454f846704fa242254fc46315862a7a55fc185002a145a54fca9f04c610c42128463159609a45638ac514f22afa565ca9f04c6130c53c8ac4958f118c563823115512b1e231873a82bf10c4212846302be098c54f824903a2073c5628a79098609a45638acb029a083c39d4acb94f211b420f8431084a118c10581ed0dbd2b1e236841f0862118c37a873b045207aa562c18908c6119c0c18902953f098c54f8ac5158e09a45658165159610c421284630e7605441044acb88da107c218842511fe062c482816903d62b2448384630dbe07844694ac784c6118c3b38ac711fe062c482816908621094564c15504112b1e1318431084a118c0b28209120e052c482827f0ff52b162318ac2953f118c54f8ac384da09943fd4a9f94f2098c2618269153d2b0653c8431084a118c55f4a9f94f210c42128463153e2afe105873a953f29e426184630e76118c11884850ff1130e218842508c61d9c10582310ff6074e248888282bf091412381d3039e130c53e8189121222940af88c701fa2a7a0afc18f031a24740af894e898729f44848a7911ee2a5446388e100f202fc55e803d008a027e252859b0986119423388e1013e03c40764abd803a238255dc90307a2242a529ca5311212ae610180b4922f124436248bd922e22f445f4ab78b12139255ac8ef11b2226c559c0bf01492ac603f807b1111245e0c8818d122d2abe2c484a6954f01045534aad87a224da555c59f0a352aa63fc84850ff522f60c588bc954f007402244af8b3612ba53aca75038911f623e885a954b0ff41fc885a9547166c27745038a061392550c4b70b3212b254fc02f00d12a7608b8186953704740a04a99857e014254bc015030d2a1602280010149146626485038b1212ea24ec49d0a05089e01f81e10182089c0528519098f16642634a71808a01dc53884a289a315f4268412188ce118c090818689c32a142704a9581fa2a2a549c46704ed2a462cc84e0951f166c2674a8d897601da545c46708ca03b2273c4cb0afa139a544c0a5008a2a1e2638a858b32128a541c4cd023a04fc540c49d09d115ce2ce857294ff13a403b849d097d29e6233846514f129f6233827894f7047409f4a79811a03ba53bc1c314eb01dc539c4ff14e3166425b451788ce119407744a18942145a537c0b1041929b606f80f48a1316742844a6b888207540f645118b3e1442534c43f05f60dac18a4a6785ea0c3a0ffc0a303fd161e2c3841a89b313642a3c5910a8d15462a8859f09ad29962cf85508a9f167c2a7450b89b216442854397802a005c1cb4a6387ce0d7c16f4a618652297e179830c8337047c0cd817e94bb0714270859909fd094e233825294b7034c0884a5986ca0b8252bc6c304ae1e0252ac46308ce1e7a529c8a9069222c2528c36d04be11ea527c58d0acb16742b24a4d86ca11ea525c2c506a1292617f83010031291e0e8826504850d2e1b782f70695) (q (ReplayFast.packedGroup 6 0x6240e141bd801600144aa400b94fa002a0d3c269038d002e0d3800508d2103c04581bd02421aec13381050015099e23284630402250c206837c8017015401e8077097a15f42ac84b90b3614dc27784cf096e16642518121000a11a4207808b01b6119423382730932002a0dec1b708c61194045800508d2103c0d3858f00aa00f423381bd040225a4206885914ea0f440c48183128506f6045800508d2103c231846704ce061c0c1811703120b1c49f81bd12790b1e02a803d00ee12ec2c484e5011629dc09f81f5094d099e02a803d00ee12e42cd853709de133c25b859909460014234840f0116036c232846704e606f4005c97f1296099c163800b0f260b9c16441bd88ca1034241885c834f0014234840f0116253c4ac81a7000a048449681bd020a022c02a803d08ca118c233818712ae045c241854510b60fe442e437d92d20f4442c400b8116015401e800a834f11942318467034e25643c8879507f61e4a172c46508c6217442c83ff10ad0a1623284670482120c3ca427388ca118c2338949131609042c2897c800b055400241b7820a041c4b7400594fa0012096c4bf00ed0016002896b020a00140458055007a119423184670b1e01dc25b8599095a128c26f8983130a120c3ca8241128e0a040ca81870306006c49181170312140c096805f012a2392071c59b0a6d002e0728001009100160458055007a1194231800b12de041c4b4858f040201dc25b84b90b32166c256853701c600140db847d128506de2318467032e060c463818905a6018a071c4cd0592250c1698197118d002e0458055007a119423381050b1e01dc25c84bd0b3615f429b855904e6038c00581b7048213343ca848312f906de235846508d206dc241837905ca0b244128945032e0b820dbc97d12920b240cb82d31199002e01e808b00aa04142c7807701c612f42be8559081609cc15b82af097616242728285001606dc18e82ad074a05020dbc10506fa261a071c4b90b3613bc267810500aa25fc0db82c701c5102e082893d093224fa139c4bd0afa156425c859b0a6e0414045827301c6102c24cc48307060de2205c1050116015420540e38972166c29b84cf020a022c02a897f036e0b2412082cf05a20b4c0718979119e03c4035c03700d5102e356897d099a25221bec48306f909ce25b8599094609ca161c0770a32029a140c8cb032e251a13ec2b305d109ce01e8005009106de25d858909ca12dc2cc84a31296048449f82630b1e00f4231846709e604642818187027e02f400a81f503fa02d447e40dd835e06e4496408b81160374040898281bb022c4be80dd14fa25ba06ec08b1316037409085d512910376045898b00aa041401e81bd00ee12e42cd84ef127a03744a483d1048204740bb40dd8116262c02a8105007a06f403b80dd12ae102c0de8077096e166414040dd8972166c24c84b70b3212b40458055007a118c23381970306061c4668189022e006c0db805f05860374006420194fa25c20dbc01b00c5022e1a4897b010225fc0838055007a119c3ad8945036e01dc25d84bd0b1215f426484e50a4a09cc35f827d03ea1d9c49b820704021b3c4af808b018a02923b3c03d14f509ce1a4897f12f611a4120848304e61d9c0aa840e8ecf119c3d0840d02aa2542139c241020e06dc2418273069211ac49b81fd03ee1b3c4af80d5070a04523adc34912fe041c02a803d08c6119c0908187126e005408b811f0376248403b801f096e12ec2cc858909461394022813f017a07d405a827d0d9e07f44b4428189fe0a02356c03d08c6119c0908187127a047c0dc86ad124d1b9e03f807911810a0614081c68d5b01dc00f86ac8dbf23f44b8808b04820392260c4c100ed1756120846308ce1752367c8fb069223e235dc1b50d751afe4b7834912d11aee4a181b712e11ace03b86ad896e166425180488cbb024c55d8912899b0f4416641b5836a1332316caaf0a8117561e8847f0f3d0b1e0da82410012002c07282c702ed174e27881af1285167653981c68b1f163c0dd81bd1265163e49f81b912e116161e887908a8b29fc0a0447d87a211f228dc59d0b0a106a0b9c05f02e613a2253c46508ce129c132826b0f29145e23284670e6a1f7413687748a0700f42814507955e1402025c03d0095140e00f804489e7252c0ca892889e306d40d5894e89db007446b44cd837a252a261c96903f2257a254c03d09521574274813f000e000c54444a9807a12a42668a84897f140c0a144a788ca119c3ad82690e49126e2ae84f284cf099c4894195823e0652133c2411295065e2318467032e060a0e0caa100ed06fe25c8076834f2504120894e832b118c23381950309062e55784b082eb11b4234846308ce061c0d341738aba12ca0afc55d0935054e2c8858e829b12fc03b414b921229e447b411b8b3a151204fc1cf03c902660e782448127027c0a58a7d0132024a076c16d1149026604c8a79129e1194231846701de03b454a801501e2231c470805300f6008c02f84ad0b3213b40c388c700a6253c236841f086210942348463128606940d581730d7e047408d8933123a0534105895b03da1acc10986ac813329e40a9809908da10c42128469041e082c090814d034605d20a9c46d08621094234817502be083c105812102a5057e231846702be070452a409988c6) (ReplayFast.packedGroup 6 0x1ec53d818d02e500160058a9500b2036c218842514f20374105809301aa11b423480ed000a0b14021812101160694044803f021203840a788bd02ae07e448d88df118a00a403d81b482af119c35886af04d21ada070c00b01aa036c0498043024211f2044c46d08d204840d2805908ce23d447888d1117223bc13f802300f6063407086c50d7209bc0da40438016036c218842514f203741058093152a11ac234808905c2010a06ec0d5001629e40008195115225a44a888f902ae058c06e803f126e24840fe8119027e13a42ae84b3152a2a2c46480f100a601ec0c8802500bd06560b6819482bf00340af84e8832b000445280ed80b22a2c0788a9514f2000444f888f1562222444581af007e042401180ed0382017a076c001031206340ae889a81c3048423182810bd10356005846508ce03bc00a80e101b6024c0b580d481c3118c23381868087010c00240898112069a06ac0011152226c1e888b280870b14021408983f207f4498404381121cba005c0010016010c0ad88908087002c00080430016056c00581210002099c459404382b62292005c00b1202010c484890508621094488891309060384104890704fe0352070c00102da2242005c00b12d20004452893308da107c2328431084a25bc1a480d70412256c0b3891d03d623840f086db0de207ec10c88f701a6191206bc00101d903560fb874081130654134874680ef01dc206859c8017010c0008431084a0224454895112fe25f4241816d0412257c005827f0e81022602180010862109406b819d011222c449e816d0412259413f81f7040102260828431084a0d242418197000a083c06a816d00aa0004088811501e20dfc44583790112157c070852909a9099e000889b14a60a1445840d781ba041402a800108621094459893f131601041a48197000a035c0b181f5041e24a452d8119022a03c409f837f09d21574269855b01c20ddc042831d016d080623f8740828301040a0419d8002067444f41bd897a01da0cec19d12ad06de1608050833b0d240b68197886210941048004832b119423184670e561c94162871e80870004021816b1121010e000804300aa119c0ce8463030606240cb8195020a05ac00088a9000222640208001113222ac44a888903720094169807d036b070403141a791da07dc47a419d833a19740b5800108ca118c23388a5115222cc12083d114a61e420cec00102d6226a021c16b1149002e49b81f712bd000653e800b12d200040058093008624cc0a1c12112860f4410040438002002c0a58043021625ba021c0430016253c000814b1212238405f837d154e128c2cc84b7035a016401e8076814b1034175400b8002024c005812104ce29e4163800b0242099c021837d14f206d401e80a511f2238c4a2801d017e015c53840a580160484133804306fa29e40da803d00b201dc000809302420a0401e84b70b32128c05283d1037a2362052c4b70b32128c01e81bd11cd002e000800b0086163c24c837d14f2102c2c78043093229e42188425041e02940ae805908ca119c077808506fa29e401e8077096e12ec2cc8589094613240d38273028613b447681b711ad050e02c803d00ee12ec2c484e5096e166427f84ad0312000404981c514ee0fe4253854502860b14001811903fa018c475819d117109ce01e88f111b609cc49640a588ca119c077808514f20294173449980022414485890100b2002c03f803d00ee12dc2cc84a300fe00044698aa7019a243a140c28111f911f64a8894107a22562205c93711f2238c0fe80bf09510df654a86e6811713c42e989408087000404980430402022c1e889688117010c04542e7807a23f44a5893f021207f454181a6814b119423380ef010a29e40008093007a01641e8892b11b223bc05f81fd014a132c2be84bd00ee01e4172ca95117d099e000865c8087055400082e50016119423184670b1e243453c80ef002a02140c3826700850b960aa80010016163c040846508c6119c1728a7901de0054042818700870004049803d0086015c03b84bb0b1213240d383d1126e23e413988e2834f00f447e88e704e624fa021c03d0086069c49588ef00b207f403b851915690b960408001012600f4231846712262aec4858195032e060c02c88ff1176062403b801f05a62a8403142c7821223f447c828187a223ba139c1fd1565099e00080790102232c54a890c837b00740dbc0bf0089022e000846508c6119c484808b1285069e000846508c6119c485894501172a5c077400b8212043447d8a791221000653e808b000201fc03c808108ca118c233895512d6261414082410f220f444bd4005894e145a000ca7d037a002c002808b00aa00f40db80010242174c03b84b90b36133c0d3896b036e015412080e50112239c1428272834f002c0008121128d000600581b7037a015401e858f00ee12dc25c84bb0b32166c2c484a309fe133c272826712d6022c2c7846508c6119c120879100022ab449f4001836e0154045824101ca0004042846708ca1e5401e8a7b153601140fa81a7017a02d436f4267801625ac0058939001606dc02a803d0b1e06f4002808b04cd069e232846308ce0ffc1fe81a70f21099e232846908c6251c207898504ce0e9455282e484cf01dc25b859909fe118c233812d0a8a07d408b84a7030a))) (q (q (ReplayFast.packedGroup 6 0x17ca1a5c0590c1a0d2c30943f18256064a1dcc20108ea016402980570c3a0fa41f285b30c3604ac0c984f509f6299413982db051e0a64303816300aa016417882fd06a21842100c20107d60fc430084870c09080610085fd07da188c24386248403014c02b8201077210541f683e70c5216dc24c812b094e15ea20ac3b900a6015c30085b107c604ac2ff8193097a12621dcc3ef07ea1802100c4150402165c1fa85f5079612343014201882a014c02b812b032613d410084990b1e0e1c23e848d0b320ee42fa83e70bed163e02b80530256064c27bc58f09ed166631583e70c05165e20a85af079612342dc4533813614ca20ac415090e16ec1fa8604882b015402c805300ae04ac0c984f709ea0c6c5328201073a0e8424c8415052e0d442cb83e70c1212b430945978bf612b42fc4591851e134a2bac5750b22172a2c7c31b073915d61f585c707c6172424c857506360e241f685c1073615e4142847500aa016414782990b86163c0b14591890e17322c7c2f105fa0d442e2458986560bcc1904587813a18fc19e8648889f0d8c0ce444b889e111c225887e8b0b033c4c744e789ce1ba4111866089cf0884112863e8157139c0554583823206e409f4581850e0b44164457f819601122bec08d157115de1f38393029515c601b8068818b264c06289d8836f00cc0db430d86d2058a125c2f50619066e125819a8adf0b7415142b981fa03aa137c45f04de0ae2031c19100c515a608c813e8acf05c45234561825607a410483a08abf117c0da858a84df09bc2ca454b8232152a2aec12b0741156e1c3839a85d7124c175455987e611ea2aac28109af026c189423388ae08cc07044cd899a135a0e0c1c10535154622b80e086c30d8423d454b835a0d622a0c2570349050608c81bb02810dde17483770a81151601780508a870d24072403f807e042c0a6453f8aa203da07dc05d01f514f617f82a28463115c11880e08a570a5c209c3890735104620884130a5514ee11584de8a730a541cd44d984e615aa07dc0fb09b20c4229bc389073a1336266856c8a1b0a04186436d86da0b82104c2090a1914d61b184c288a70e241ce41ff88a607fa299c2f3065a0c3a298c38902e214be16283d68a570c3c294c1e505ce1532293c23b0a311496128851e8a4708241cd44a18942165a28cc45501c1145e01b806c8247048c09284388357015c0d5814c86f70e041bd451580620142287c48509221fd227fc4f909fe121c24587fc89ff221424a880089fb121433e44f9891a121424887fe89e70e241cf44f185a60b444d844ef936e031c4d044ed80360b4c03044e986920b22272c2b7056627d21bec02b06f90b0e01f82c289bf075412e814289bb093c0bf422d88ae08b407042398472050a26dca1303f227aa26bc387073913561b1847a89a70d8c0b144cf8606065225bc3e308f50a9e25b82da853f0a7c00982a6899b0b9c0f144cb8aa6083c16d44ad86ba12b2264c11b0aca0e6c20a830c86eb0a6416d435386ea0d4a123c269048d131609b81ae84171164105417385f605ca261c2fb033912fe0ea81ae897b080427a44bb88b202c410543d587f60f5225cc5470a390e3e1c7814a896f080429d44ad85fa0632254c25708f503e604e80f8894f0b1c0c9449f9556135a0bdc17b032d09260e782488933016402b838907ad11f62f3848b0c4d11b617a835086bf0d7c0ca446b8722052a234c08d01d10b8e1fa82e288c30c0c1ad818c88630dac23d428d851a0a2c21c442586ca0b7a20fc1190a06138409f441b83aa03b20c5c18b00c1102e25581f105dd09d61f38196836706cc08e805700822a340a68ab7093609d21f0c387073d0f7e1f1819687bb0b5c03043db887611ea1bec30b014109d609f817703ea09d21bbcaaf009109d611f827483870a241524101838a12540e1408981fe040423d405f80f606b40128119032204fc27184af0112017a1acc0410a8904b6020812c84fb020413e4049807a0122022c03d0089011e01e8046827f010409f406380a6018a072c05501c9017e029805e814f00fc05340a9807e02a2055c03f01550b2602c82c885970164165406180a601820bbc05702ed0b3602c82cc86af16442c343558b22145218dc5910acd0c662c484c4862f166429a43158a56148a173c52b0a1d0b1e29584fc858314ac26e42858ac21552140c5610a9509ce2b0853e84df158429942678ac2136a128c5810aed089e2c0856e841f160429e42098b0215a20dac59f036908062cf857083e714a42af41f18a52150a0f7c5290a6107b62ae857e83d715f42ac41c18b3614ba0dac5830835003624f800c835f11040f741a7888207c20d2c46704a1067621f8314832f118c1ef419588ca0d5a0c6c46506a905d621f831a82e710fc18b4163887e0c620abc46307b9053e23183e08297118c1ed4143888207b2090c44103e503b622081ea81c310ec23040dd88ca0d6206ac001115d024e286858109f1022e06980b4811303c452d40438aba149a005c5290a7100160058a7901ba0354233800511f2130c4a8896912be09fc084800111521194077808511c6089c0b38920800b002c06d8093000a050c0058a95000a231c54588e10046036c0a5803f01aa253c06e895b00022294232846701de00540788059126607ec021894302ba059c0ba4043835a) (ReplayFast.packedGroup 6 0x884325472384d209ac391465f84ca197a398c77104da1cc2396c26b04d21cb23bec7db06e21f9a3bac36707b51d9e1f4846308f51d6e22288508eb30fa412f84630e8f0d9c23d472b84b2050a340c7470e560cfc19486808e8f20d433e833510211cae40b832d0cf11c963d783330fa11c6e38d849509161a2a38dc66f090e19ca33bc71b0cee0cfc19688148c4b189422d8217065d1c7e346833f103d1c6e419867b066a203a33bc677065219fa38bc73b0cda028c3e547138a6a166a388c3890a71192e37d82250c9515fe246857e8663116c1988225043a1b4a387c437033919863308a4a8e0b0a2415646ff8c420cc437c82190dc51bf62c6845e8deb124424686c08d7f0a6435f46f3903a122c3d546ed8d86122c36846e9903e1b9e24587ac8dbf181c2cd46d78916125442e46cf8fba121c3ec46bf852e201a35dc36b03391ae6400821f0d191ade3ed82130eb11ac60978135003108be22c822f14dd15d62ba824a8d5b159435684528cc3198427946af85320a5c40246ad8252069a0c9c12b0326024c0f442c7825615740c982c70ad914de09585368d530c442ba84128c0304ac300400d83e60032330ca650ac519762ba83a08caf0f1c1bb46458a8e092a299c09b0a650d3617a834c8c7701b4081462785ea292a312c2210e610d0e42a82f5106d0b6616c87010e220ce438342d98c4a0b641a186fc8c4b1bfc19e870489cf139c3808677043e1eb2198c6210c7618f410d8648865f1c1c376821b0dad0c9e312832706620cba312c6270c4a1912313c831106e0ccc405462586560cf440946218c42189c312464590320ca4427432f90660cbc40746398886112422287628c57112422387328c4f0884109821f0cad189639f82150ce1188610b82230442193a30ec3ef0951094e0c082528c37293c22f4615892e1aa2309c7bd00ba1b12308c2f30a1b0a5c295850d0ad5183624784910fbd122640f8489103118262e0860786ce0e12302c87709161fb2264c29909910b6e07982da8a5314a4189460389221ef22e4c5c90ad511461c681cd08a206d2300c1cd03c514ce29485328bff0734109812b03c5136616d84d9073d00d601a80708bfb116c1a945fb86b60f6a2fcc45b03a517de38b848b0de917d624289168bd3017416d45e7890a211a0f3c2e703cd175614c84128b83170427ac49109e9174e2b5856d05ce0a040f384190621172614083128b8f111c3e845c5878e0d4a2e1c29907351706355848b0d3d16ee3dd848b105d16e624b84890be512a623384a88b6b072420745b381de040a2cdc59b06ed16c62d8848b090a1f6a2d8c7dd0922217a2d7c5af090e121442445af9096123442643538b5e122c1a945af8f8e1244426459f8b3e1254248849710c5167e2cf848f091a1f922cfc7fd09261f9a2cec3650709074e554848b03a5166e1e385978b2e16662478491090a1fa22cbc5970916125c4334597900212243f345898b12163e24881a08b131c7424586f886971624247834a8b131c4424b86f88aff12443fb457b86ca0f6a2bac2810ad507962c685090236079420c830e8a87210c1fe883c8a0b0fec1ff883e89f7027404d863886630cc41a1880889eb121435044a7887613fa240c48b09221e8a23fc47f0f8e121c3e1447f89161254425447587f221021ecc38d07fe0f621bbc475092a125c1bb447588ea122424387e488eb1ffc24987e887ef0a5c53043eb892a125c38743e58de6124c37b43dd842203821ebc3d7090e125437d43d78e36122c37b43b9890a123438d438f8e3a121c38c40f5813a03d21c1c79909161dda1bbc86509161f9219dc3390676206a1a9c4850f890d3e24287ee864f0ce419d832710290d2e242871285b30ce419d870084031be40d0c4850df50666040837682fb111c2c44063803a15fa012c02500c504e6083854281ef01f41ee40e785ee0d4a03ac05500b2242a039c3e5071d00462ba805500b2014c02b841500220f8c1f483e50b6e188c095819309ea2aac12485d700e6270c4de824f13aa039c4e5407380220f8c20a83e50c4615d41f485b702560f3c039801107c610541f286230aea014c02c805707d216dc095819309ea2aac12485d700aa05f403a8a0913f2093c50380e788fe18ba03ac035027101ce02c80530402015c2db819309f609cc16c84f5155609242eb826714ca01542bd83b900e6039c30a8383069d01ce02a805301ee16aa008c4150aea0804167805500b2014c02b834b0022274c4e189bd034201cc1fb83d70a3e09242eb824f13961204317407380a6015c02c89c3040201cc03a818907e6066431189c5093207142bc850504e607c416d82d9052a0bbc1c089d08343004402a805300b226f402b89c313a615d41f783eb0302060c08f824f137e272c4ea84830c4a04ac2dd40118aea10541a581a104020b3c037805500b2015c00880fd13f90046167806d002206020d0c20100e601d402c805300ae06241f983ef0342067c3118a27143a12642bc81c504e6141416d82d903e20a5417783811449039e23b847501ce065421b82528697080423a805900a6015c31484a707d61884095819309ea13ec532827305b60a3c14c86090af60ee40b182fb05fa0d2a124c05500ae09222bdc47507090f5e02c805704a20f5c1c684bd876611f2253c62907de16d220ac487092a)) (q (ReplayFast.packedGroup 6 0x22d40a483ad075e10e2045c9bb06e606c40454373934e06ec4dd4203936e13bc06889ad040609ea009c01300a105fe040817e84a713bc4c6419b80fe05fe01f898c82770c7c4db40e3881a022e0aa89aa807f05fc4dd819b0376059c4d28119027601044d98059137226d4041840d007e26c4278816d011604fc27184eb156e038c0f88a8d0b020dcc176403f934a046409d81b702da034c04589a1027e2a0401f408b83ea269c4d681fb1342022c069800f1531093604786cc838b10340e2419b82d626aa0bfc15b134d01260408048822f06b40208359029a152c53a8117023a07b44d28189135210040cd84dd02fe0f3c126825288e70204206840b0095018e1f781c900c511a639c879d04ca1d8a20fc7610fde09943cd441d883a1cdc1368778883b09ac134872687b71ce413582690e510e3e195865f0ce50cae1958658860b0c14396433b8f8a1a7c04e86f88283140c270814085df020415b82ef0c5a011a197c0370d490cae326864e861f1d3c3c682650f8d08363c7875704ca1f420f0c6b1035d0696179832b061d068617a8097061d040e1fa8a5081970fbc1ed406384b604c40d1404f89fa013c21d843f0342018c33d821f0f89018e0d080bd03c2040c02780cb04221074211843b087e11043e2832f0426018a0d0c04f0136027421d80fd08760cec0a3c10f0b81018e53780b102a2056c0314103809e10ec21f84411066040c385404f809e124422081a080c7224c0d2889300c623a2027c20d0422085c110848d028e0f243e6804f0e79051e1108621022a051c106c44108761bfa0a3c41d0846084453780cb08de103c21e843b028e0f32054c4690649018e0318087150e02a2081c625013619fc0878102822b12143e840cb822a032c20f81e104221074211843b02c20554474820d122a0e3c0fd8754883f084420e84230876110438586ef0436055410686d88197045406580bd00be10ec22080d3130222b404084730e161bbc10d816102aa249449d841f03762622239c05f03c20584492438f842e088439940cb887611040b0847301960e3c0f0870b044a1bba239c43b0882190c33f82210cc904562398701022911ce0aa816102d6084402f8423017a192c4c0893b115a2494040850309462a443ca827b12d90e3e0b588928207040c42741a5810201fc4a94103892e1f3a067c41703c5017e02f86c7019e026c081848500be1b1c067809b02060cf433c83c90fc9040e21d80fd8d1a122c33840cf88761104067851707920e3a067c441067a0d04323863e80bf1b1c21f850100be19f421d843f090a19ea02fc4fb0d8e108c239843b087e033c06180cd0afa213402f8545114222342d780fd040606943b888a280bf11c4239843b0882040c02f81f50c6515f621f858680bf11c4239810300be05b4446888702b205940b4857d112e224c44e88a3037201ec2c1405f91e62284461816b02ce056c4a6891900be24ba319c23d0f0e23ca2d7c43b088208f44504587868a12144084501879210ec21f85ae89f71b1c21d843f09f61a3c280834509fa025435183c90b5d13f6220843b0b1113ee363843f088210ec27d84fd0b0e190227ec6c709f610fc04e84fd0a0113ee21f8441087618d431b8633090a13ea2c3c5870c8f110421d864907921234323468f887611041a0809b012e1a3a3c9c12b09991d3615a82b712e91a9e04087928c4b10ec22086a6865f1894197874d04261f12380c47107091b1e19d843b021e170421d843f0882162404e83528d4f1c2c21d843f10660274353433b8876165a16cc441087610fc16c843d0d8e04ac41d833b10c11a9621e843f0385145e21d84410c920cfc3804501887610fc22087070cf6025435244318916214a03bc08300ed0fce21f825f086101b621e808905ba0fcc28b402f805e01b2080c26d03a2090a03dc19100f62adc280810082c70dac0b1441b8452106a3bdc4850ce51ce63fa877b04da1ce21b4c36902e9106620c83208fcb123434547d98036011a122c1d1048901de0d880768f5b07bc25a46d58f5a1cbc11086d48f5b086c10b86ea8a67073410b85328f5709540d347a186c60e12359c4790339029604180a4830700f435940a782160c7c0534125830605fc092814a8f3f07f451941cb80fe01220dac1cb036905ee1f4817a82bf04640af85828f330974090402580f60092267c35b099d031612a80c48b0f025c2c3479583ee160a3c9c2b30042011a04fc09d013d1cee12d847a8e6b076c0a146f189221cea027c04f0162036205fc0c113c6267405f89f08dcb1b943a082170df51b6e36d86f1042e1cd236dc22104361b6a3c8c76d1002084c38e46ff890a088a310c4850922085c3a043318dfe188419846e58436088437246258c4a0cba340c7f5071a1fea33bc677090a1a023adc2f506211936134864c8e5b1cb4400444b88961d6a233c485092219ca12cc46704b21d1a3c5c2ff02c503de01380f6823f047c0c240c583ae050a060c0c5019603044cb4787811a02d2053c087014d1b2e36586d08e5b1e8c132876c860b1cb418247718f8a09a43c546cd812210e2365c88302e21e8a0ecc1d903b60062363c6c70d9a0ce436543058f0209b439f41dd88b20c140ee84388d730dac524819c8c971164537406780ce0db2111c2230c961ae438e42238ce6200411186fa8c97) (ReplayFast.packedGroup 6 0x5d422780390a7908ae1fa80488443110412e808a842f132437e42078912124424787a88343037c0d084b90489081640786bf1035065e09786b10726065a05bc24d016d010e387804284070d0404b813e83e710dc22741ed870e148a0f5c3ef009105d61b58174834b025c0d241e1890628fa0e5c7ed092a21ca0cbc465087205e6184830700310426242833a81570fa41ca8179032d005608481fd015600520dfc37106de205a0dcc303064906ae1e584fe8273096c0988120823b04e408e41898452137a09fc2990b92170a089c2e10ae20b7a07ac3870a7102a623b840e8133097c0d981cb01ea044c30a81b3039602a408980f5037e095c23c813f0f2e215406f84c3106e0d0c04e80990a3a14842a38267050a0c4407c846d051e0b5402d82e3104d026606f809910cd04fe24b80f4822706cc12f8527022503d60df81e1039606cc054825f08f203d43e9869b0fce1f8426187c105ea027409f83c30fbd04fe1c383cb0f520a5c09f831081eb02a412f81bf03c2072c23c80f50fb61a643eb84c30f7e06243ea81ab07961e9a0d5c387013a0ce414b813f0625062607a80a903960f0c3ed40f583ae124c23c80f509860f1c3e140f5837e072c12f82570312124c07a81ab0d3e0f1c34e41ab89260274533854d058229b452b83c70efd03d624981bf0366097c12b833901ea146410881ab03721dbc1e2877e835706ac1e2869c81eb06fc0e581b30152097c0c48a570d3e037c0f5834d0aae0b0407a41bf8366096c0df83e504b606fc0d983ea837f0f1c0df41eb8efa20020f0c3bb03af06cc2cb41cb836616620dfc1b304b60d2a0dec51d052e19120dcc0df013e142c07a41b388f20e120d7c2fb09a502a6230859704be095c32b8455060602a426741ab8d2e0ce434d41a78daa1c0c3dd82130e89065620e841e813309a404c40e981d2065200ac1b90029066e1f1814a815b1084056418787da1092061c0790fb1029e06180a682ff116c0bf418386c605d20c0c1d70e5505fe221844a82ef1b6c35b870c815b109c21a842d0159057e1f783f2829b07440ff4149887e135209fc5230a9103ee14c82f3012e03ea09dc13b0dee1c6410d86e0827704ec39e82210ed104ee10982170ff904e609c887b07fe220209cc3fb07fa21e2096c6e50f21047643f888507f2220a08bc7c7013a1a82083c0df04ca29b424f8244820b10ac07040e583a2146a071c02705361eb403040cf8256159428480cf0739037613a843306bd0346357880d052a2082064c45b0b3d031e14c86a8818310dc17f830103c102fe1e98525048502b614682ac81231c8c399408d87da2932045c463096d02160ea822b035d01de0ea822b0975019e12d8131083500f605f803d00ce275c066899480cf031c0618990809710f42ac404988821cea021c25d034d00fe1fa8066807b030406480d10b090086195838f04d609b432d401f810e07f40af400783ae1eaa001c03f131a022c4da89b91376000c4db82b7070211ca001c003137204344d7803f04062632001c9b50116007c4d381ad007e26340cd80031362008415980070305000e045801f134e06b401f898d033600f41448003151a001e02c89b28007012455b89b50116007c4d3819b137626cc2068059000e0ab41d28003022e26ba003c03f131a00f4045819b003e269c0d689b300b206fc547804b13520c7403b89af04f609e40fa823f049e04fc4d180070086039203bc08b003e269c0d6819b007e263401e89b300b213040f989b9136a26ec241837b136d012e4da808b003e269c0d6803f131a066c01e8057023a06ac24d81ed136626ec1e8840d00ee05dc2018269036626ba024c03f131a022c00f89a7055e012a005c02105660122001c08b003e269c0d6803f131a066c01e800b06b204b400181f503fa29c404289a0803f26d4045819b007e26340a889a51372007c4dd840d0119022e04589aa811f0eec27f408b82c226944da817f007e26344dc89bb136e007c204808a811b26dc045c2b70702102c0244085817a02d2025c1ad0336002c5578ab70096023c05e84ef03ea02d2005c00b1342022c04289b9136626d4085805902fe024404682c28123002c4d0813b1371023e0e58003027d023601f8252808726e41a489b2802b07f409f400b8086269c048800b1352023c4d7808d134626e44d989bb020e0f440d9400b811a268c00581071371002e04689a300aa022c02189a7008206f4268808f135e021400a89b30016061c11f81391371002e4d9805501160104260800b151a2abc1e78073015a0d244dc40ad802e003c16682cb050e0b3c4d882a3055e0af44c682030095023e047809182fe26d2047c9bb011a268c0828043134e010402a808b011e06f40f58091063a02344d18105137226dc241837b1369024604689a300aa022c0828043134e0104260800b002e26e415689b3057626d41a485811361023e4dd8043134e0104046808f079e0e944dd89a3020a0154045814d03da101424189b8811f02344d1810504c6010c4d38041011e022c00a80911352047412080ad02ee0f444d940ad80aa022c55181be8123061c2a08180808702344d18149040e26bc0828205135a024405681f500aa022c4dd89b3136a26e406e817f01c60d24241861710ba1a0c0a683c70086217c1128270829302440478015116e)))) (q (q (ReplayFast.packedGroup 6 0x5bc06d84cf01ba1f3c3dd814d0a26159407a83c9049906be0e88801089a084406f82450a3a0d541ab814d05ea1f3c0d5c53506a5054e0a180070262006c11a82370422003423183e3021a12143f7874108921a843c18673076e1fd40a9851d048a036c06f85b1099e1f4417183370481054e3a084490ce6054c18d835508be156c1718341051e06860d78352830306843464007803605940034143803608dc2cb4131803608dc27f41218f0607443a04105860a008419b809081f71a3407d86d0807311842d8401b80720f1c0eb801a81df0bec1828021032a156c31c834506760b32047c00d0da2003444187a31002159c3b6408b8de601c624384950f5d00e600d81b306ed006e00d81810b361104047827700e2023c1e4859b00360d9c220808f0116041409b8131021e03bc08f83c704ee00341828039024103be2cd8441011e09dc038859b020a006c0a1813502620d9c0ed846101dd048614f824d0cee06e2082c7990035023e0d5808f020a050a047c08f079a04dc09040ef81de18ea0e3c1c70a0a150a048c20d012209b43918772838f212c23a8846827309944e7403d8fe6122c43f401b80360c2401e4123890a1b9a076c2750f49006e00d8139007903860ec821d1075006e07083c7078203842cd82770882006c038c0050119006e103859b03e603841e4824d053e01c413b801b001a0a3418281d9139203b408f826a81db07644b3844101da10dc215812304d5006e00d8151849e181200dc24d007a166c0f9829f01c21104045835b054a081c038840704ee02f412a812106a60a5c4e48a2f02ce05440b0899f143228ac00d8283038d095612682fb04aa097413182970aea16c2152c3b701c10a36006860484d7287c134c6cb04cb170424586c300ba1eea11cc4950fdd038601e84ff01c210ac11c425d860a0cf412ac30f0e6209a41358720840f04d409041b9947a288410381d90372087614982971055076614a8297104500f601e819b8796061a01ec21d018a00f205ac4870e7900f60a1842b01c2048409a813704ba070c0908143026a076412e8255016a00f40cd800d01f9095609b824d04ee0a3401e802104ca19dc51e8a3304aa054414b81fb0ca10a360ed80b904cb0aa41e6415788ca055a131c387073603d414b83490e8609943d8425d8b3607ce0f9814283370e4c0cd42558d0a0a3432941a190be1db40d0884c81f7214c4178877109a03ec35541a18d5606843d1422787f20c1a0fec9ef146207f450840b58e6a02d2112c0170549087628a8120843727dc2728996838f06b40e341fb843607ec3cf89f083f707ec0fb89f28437136c50d41c780fe071c2838044840f2114149882c83731e240b886c882fb0a5c32e83f68163116405881b8801b17e400680c78b3a1662006c4f9092205f42cc800d021e118429a83c1090a116c1a987ef09ea1ef42d885d505320bd416285630ad6031c532827305b6189a0ffc46506c105f6248817c827308d409c417d89f20f04127845b09fe12140ff87d1036a05f20ffc5fd03d71e842cc41b586661842006c467001a0d140d2c37b0455061e1e484fe81cb11941ad81ea801b124416585f908b613fc1e084f9049e0034248844901ca117c2c685650a5605f61e4822a827b12143de400d8bfa124400680e5843a1dea006c00d069e112422f858d0aca104c14781af0b31003607286f101ca061c1a582c101ca04f422f858b0a9e00342f384910e2e05f20c3c4910f9504f610d821d0cd9039624884850fa20394006845b09fe0d4c17983c10456143412740e5859a123407283c9044903961de84850fa218ac22f858b0b1a046c246800d08b604f41a982f307921fc4337838d034a03943bf8187000e06d409b87ea830f097412a8694827b123409e82f3030e0f2418941878cd6114431e413d87921f0a086c44104c5003622d81d3001a0b342428491043a19ca006c00d0083116c016c3c109fd0036166834b0582117c2c6856506f6081c115824f08260a3c1a582c108be162c2a785110b26089c2c685730aca1214246848f0922114c209871106b200b400683730fe1003624c8389008219bc3e685ed074e04f4006404189320e2402081870f6501061d38041027a00340c38662801b028c0ff832106460be417b810d001a0de2103c58b0a9e16342b2848f0922116c103860d0cce1f24209871101460a3c3da832105e20c321bdc3c909f10dce0c387b686e30fbc12d843f06c6052430e827700090dbe3c582ac80f706b403d401f8082007a1afc491091a1fac06786f486b30a441c5839a86a30edc27f41b5871206d21a6c48f0fc506d617981b50d590d0e1a2834286970edc27c4349852e0a543c243438666199219dc21d0c350896112821b043a19ba112c73d044a19520ffc0a3083207fa195c0e50b190c4e18986f6864b18a424c8622862714cc3e64309846a0312183c3fb10d90bee1ed84688583111416042e38e821f443c1814d0ce50b562488114859b1244165c4850e810b0622384490ea10a8e04e8528851b086c10e866884eb122c40b427189221dfa131c25d0e8d094e248861309e9093e248834e83bb0e5c0ee415786b611ea092c12502ad021609a8084849b08ac37442418942117a115c48509221eba0c2c3650455048e0918184847f073426640438a7e0d4201cc36b0086) (q (ReplayFast.packedGroup 6 0x942598a17093a06c40e2400b938200c44cc82d7004e01f40058199095607c417540319382041401889ff05ae05ac5058025096a07c40528a16820b02f454c40e385ae038a066c0cd142504064cc8a13019a277205cc2af00261c1415680170172086a036c0030b1100a61938029087e05d417f8089006e01b42b740ff835a15a207dc077066103be38282de818f04ac06340e987da103a06fc12b07c1031e00186e281630b4413e400f801e0892009c013055901de06383c1016201dc12740b181620f0406340dd855a0a2c0c640c78422154427f40b180ee02c41e38604816301dc1088551039502a61fe8870812f0a740b1407780ee115c1ee407780ca025c03b84ff076e0f2400180b1044602a427382970b12122c2ad86710ad60cfc2aa40b18d0e1fcc10f8714815319ec3e2821f0e0d025e04b8233030d025e054803f0466000c2c48065012e166c05483b704660e6406e803d0dda0e1c09580c7016216742d880c105ea0e7c2b58281062202740a340c781ae031c0be812281bb08cc1a940d788621f3a063c81f02fa214a04bc7a1012d02a611984fe812f08cc2cb40658006019404b40858886171a032c0c70b32043c000404d80ca021201fc3ef0b6900ee0328133009a0a7401d4039807200fc03740398b3200341f3846300de00e405481488073000c06b845b00de00342cc823d00720f9c06e896304b1037600683e70249035e2cc810f00dd02a61f380ff06d901be0378485013f116c001812c80df000c27c806f000200341f385b480df12141db80d680c70a5c0314021876e1fd2000c041049e037c2cc87a109221214000845b08ba0d44001845b06a61fd41c380b3027d000606f80030002116c2428021087e163c24884ff0b2e13d41b1861d0d8a094c037855d058e15ac0b78273089e12b42f484330b620f7c16281d280df116c14a818704550086242849100dd000624880210b1e027c22d84850f061fec0e785370d8a13fc2cb83ef079202a411583b70a6a000414a817f0e4a09ba04fc491090a1e0c35087c70ff61754104809e80431244231802107d20374054c45b09fe165c0a481c901510376242806f88b61f1c27f806f07920cf41154021890a0984074802108b61bec0e7835101b90086231848f00421ddc1f1814881d3121437d86c50f8e02cc14c856081bf121430140dd8fea1e4c36240d788b6124416685890fea035c36240db8006163a014c6bb064d007e014801e81af04ac11f40c584121572059c1170df5025e22d86fe80df116c2c4835300de13d2042c36b001e16ca037c09d0822079422f406781760362031c33d049500d621c81271491006e3dd87f9058a1f6a003c05d058a1362001c00307760d44001c0030462001c00d84ff0006019c1148a6b08f20fb4089401b806a001e0038189003500d601a8007018900d601a83cb030e00d6003801b0462001c04b80350882006c181846514d612fc23c813700c607740744063803612fc09a845903aa11040cb80b304f2082a01ac0070036025c01a808514d612fc23c812f02f2063201ac063000e006c033806f01ae03ec060829f0cee12fc01a813881af001c00d81d5098902fe1e1802c812f001c00d822d012e001c00d8067097e04dc03784ff00c60f2408f8035053e02fc060c0e1040902fe0e985b10b760b144e682691445018e00380630035025e003801b0462001c00d806709fe0f8c092409185321982037c06f00ce000a037c04109f20edc00380c500dd018e060806280df000c0378189022101be27c806f07da000c29d80df0b31023e29a859680df07ac03740778f42165a037c003031201ba01cc485092200e2037c003011e01bc03b845b0b82093c242849106a61a043de82030ce501de13c8076811f01bc22d837b0456093c242849106a6074c0da87d080df13e41f18007018a0492031c6b314d500e633983410f8d00862468270800f08a4001c1310782000c003801b046e0c14248801b000e000c11b8305032a04c41db8485046a00843de83c9049a0a5407740218e82001c3c18121000606540988143003608dc182800d076e0bec1c38639046a084401087dd14c60a3c1e480ef04990086182802100720d4c29a81050122117c17b832a80730d0417a855e8007050c00382770262006c11a823700c602fc00183ef01ca0dc41e480d70916060438f884c800702fc03181310286001c13b801b046a08dc10880db0f461a3443b876d0da2000c1b380d704420fb40478883105e147428f835504a20534298885308c2217a001c01b046e1db411a868d000e1e8c10886ab0006023c28e8355029a214c06e80388007006c11a82370d1a1aac368876d000e1e8c0988211020220bc02e80dd0b62000c04b84ad06a5000e037800282030f8c06fc3650225037608380df012e09141a9851d0a6a0d540a6885281af035c08640db8916018a05fc49100c7050c0038131003608d411b81530ce21fb439f878103a202fc03180e506e20f240b787db0f8a0934121833f037902fe0a18131017e118c1f1810d01b502fe00d823702a61fb4361873f000e1e040e8880102621fe41c48171017e0ffc1db87f281b7054c00d82370d3e1fb400387810e7e08d43388131028608441db87f3070e06bc2d880db0a3a0d540a684610f9d036e3c088010e7e1fb43388101048a) (ReplayFast.packedGroup 6 0x11fa010c35f0771007e2428491091e1fa403b801f09220214023845e803f124424280210a6a007c3e3402189f201dc242849108be1114010401f867a0692008c011003d01160228962809316c41e386d6808b017c46e4043821202ca013c43307bd00460088491002212142f94011802201a41e380488023009c00884950b6e0f1c034402780d2010c0138495008a0184029805707e2024c2ff4045808a0f1c2e74045878e08cc2d040278086000c013806900a6015c0128095092a064c0304043800601ac0344027804e010c00185a48087009c2d380430022009c2d1806900a6015c1e083b50b5211f41f8812b070e13da021c4950b550046008802700aa016402980450c3216b4039860b05ea010a039c5b9008a187c01385ad0022186402a805900a60d8c261860f05ee010a022c5b9008a122c2f14045808a0f042458049882a17ba022c01100e601242dc804500f2122c02a805900a6179403a807e80f301a421d805500b2014c0738553041e01e43b38363091617941ba85dc80f3015402c80e70aae0c5412d8257091616fc12485d0808b0fa40348027008a015402c848b0bb615ec12b809900fa177c290828501cd012602a8059009215e4142807908da039c245807f8bba14d42ef4079802201ce24585e0809301a402c8057009201fc1ea83d9064a0ed423e4049878201242f584950c51012602c805707b212f2008c04900e6012400885cd01ca10543174011809201cc03c80490bb2095c0ef8069004e011400885fa80f3012401385ad095a012402a80530c16020c290826701f201e2041c049049201e600185cc809316e403c83e900d210ec013804500aa014c24585a70bc60d6c25480490ba216fc124852104ce03e425685dc80f301e403fc48b0bd501e603c841500fe020c04485b9010d022602a80570bae091c2f7408780aa015c04382470bc603942df40878b7a03941c1408380fe01e4124848b0ba101fe20a805900ae147c128849907b211f403483b3076a188a03ec027008a17442ed85e3049206142df40798916095c0348027008a10542f780cb06b601e2013c02700d317c42458630804f009c03440798b72178a034c5b900d101d62368299099501ce2dc861e80d3178c245861e804f01a412f80730006009a039c05900a6232454a807480d3014c02b806900ea05741724069800601a2035c495078e172a034c1b3004d01861e383c30c4501165458074804f00443ba401988660c0417e82ff015605ec0228018804b02f41088025042a009c28c821900ee0f1c1e583bb01161bbc19a80a301710096013802500c2087c03b874080c30f1c10f80770169009603b80bd00461b4c1e384950049014603f81ad14ba03fa026c0c50c01012e36e809d0d25011e16a83330349011612f804c808301dc096403188b600c201bc077013d00ce04d813e805300a435a4031804600e200dc00d003605dc0d382c50bee084c3b2402b83a616ec16285b08053031c3af4027817a008a012c0030dc1008e00180fa803b01dc09d400f892a1daa005c2bb0e090026004800b05762832005c9dd14260c2c005802b1332283c004801d055e009c5084009805626640048a0d019a00245068a0f001e0b44508400f801e002c004817313ba2834509830b0cea00ac06c80af141e28541438999003a0a6c29681ef062e12ac16484e901860d1c4fd82b91381003e5088a0f00122834015899900160acc35380b109460c5c2c081bf1429002601589991262003c18e87051422285450980b7056e0e0401180f1001227041dd8028801f00c4012800f1422283c144802b1332284c15b8a150702200c0118a69020100c60158999142202044ee801d00160b3c50982b7008e038c2554025942200ac4cc802501d9003e01580b70062277423085350066270452c8009074603c4079800f01d627ea019c53500620d944978931006e0b740e18089126201a404c804a80630dfc01589991422277400e800b0062101c1778a128063285c01580b70a6a1464155829f00e6010408e402b942600ac15e803300a2034c4f480a513ba021c5078a1100b2002c0b58a17141606c404182c302162852015c2bf13ba28340158a0f050e28441688a1306160ac414d852d098e002c018867501a627a40538a14806328345078a1114260ac41688369030600c44014023941e2774005801d010202c40238a0d095607c417482cf05a601aa004c02313ba018404389e9020a0022011c99913ba284403e80230016011425284af09da283a030ca13142201f44ee80230016283c1698061096212d418c81f1014201e44cc80f706720bb40b58a0b081a285a07bc9dd004628445098a0f05a601f403084b501c707c401882e880f30adc03c40099422283400482b1142500265088a0d0016277450980f709620c6403e830b06fa0024071410581a606da080c2cf05a60a8401b89c0816f0aec50a8a0f0e0a28444cc808113ba00741bf800b125e24c450982b7008e03b4255831f03e227a41d583a905d202dc16782d3021e01ae03589c081631a9c31680b0819b0ad45094079818601e40c540a5863e2852018c3811429009e35382d1050e0704252400b9422002c05e8101057e1512005c00b141a277405e81b7019a2662012c2b71425002e4e0807d05ae002c159899902ce05ac4ff8a0b0322))) (q (q (ReplayFast.packedGroup 6 0x28b413f80528057181c088400783360064003402780f2011a011c071092a01c40138752802f00740118111055a005c033402784261c22000c3bf0001008e2a88000804308c4000401f84760002009c3b10001003e245887c801b0004009800f0006003410983c707ad003e0008013001a01dc00f83c7001d007e245801380020eec00f8013001a01dc5228a4304f6078200fc0010336004c1e187ef003a1c140038a4100c2011a00ec5190001004e0cd80010776000428c807100f2001c023400d80020f2c00083bb000228e4006801d133500360ad800902ce280c00681f500260ab413d8017017607f2006c001000e0f1c51d81bb0ad2004c3828a35078605ac0068a29003e01ec4e340138002149c009401f8026007c15680ad0aee01540a7819f005d007e2938000801b003403081c68027000400c801f13361464009401f8002006451c801d809228d428c8704800f001c389870506dd006e00283d680330eec000400780020d8c32b4005878e000601681870b2e000c2c48151000a00c436f80390b8200ec02e801b000205bc163400580620162000c00102a213fc02280390032074c003800480330004013844e800313fc010803f000616241a9848b00020f04020854d02a20b9c01886df00b2006403940018b2e0004027801f14be00742e04021808e00c4011807105e600840018201007e0f040a886df0256010c2e9802b062100fe1a983c102a20f24030401d865a007200fc09d003d00c601f84fe804713fc000c0010045007e17983108033007c04e8018800f0e2402c80650076001c2e04005800a00c40ce405780e6082406f4049856a015a01ec29100ad00d619f805680630d7402440238782054200dc29500ad000627f85970046074c01a8049007200ec00081ab0062006c279856b0712136414085970eb6018c0798608807316742cb403588c2165a011c0310b2e118401140318b2e061c02b828f052e0682011c023011e0d4a011c04907c6006c2cb80030b1200d404e85c100ea00c41d0856d05ce063c2408022806b174c3ad802b873e153420b81e68037165c0c38057073200ac23184ff07c6019402c80990a6a006c034803906a61704024803500da02743ad83b70a9207b401e402b89fe074c0948597030e015c032805907de026403480490392068c0d4816f00b600ac074803a803b043c00e4065825601b2031c2f5012100ae1c482c50a5e0a541534001800200aa01ec0010079016600086ec809f000406b403b800216ea01ac00101c1008e000878080430004361401f80021c7200cc6ab000313e41e08000801b013c02c400585fa0122000c24f00fe0004006801f0b1a159403180050046006401a845307420a3c0104035825201ac006801f0b1a15cc2b28063000a0bf40248437086610bc214806500460e24388852f00ae05bc01d8a49028a00d2035c00500c6008c03583ef003215fa035c023000a10bc1f98062804312440c1834c801b018c0028023001a00640374005800a008c03f800100c60e64010800d012e02ac35c400580c601fc000836b0046097c00f858d0aca01ac040815f14fa0012040c0630afe03242c8841280c7008c031800d0b32006c037406380c613e2032c49100fe04f2031c01f0b1a046c1e4805700ca018c0244065804601fc000825f00c901fe22d84ff004607241fa840e804713e403f85f5000602040118077019e163a011c08108b600342cc810f08c60f8c011810d0b1e033c2fa40818732163400f83c9004101fe03f80db025617d203fc00300de007c2c685090aca01dc22d839d082e078c2c4406380c6011a03ec29300ad01e6194805680eb077c08780fa80cb0fbc0324073825607a2038c07300e20f1c3e64073822a1f3a038c4870fa1006e00d875880d7006c3b34035803600d2034c01b02ad019600d81fe8073006c04640378036040a018c01b04b100862488021095a019402b824f008e0cf40188039042e04f2018c44308921d02010c057049e01240108047067a018c1408595090a00dc3a0844908bd0086127859900de043c001801b00ae093c2cc806f001a1d642cc85350c56116c011834308be16342848565006201a407a8021076e143a034c72f0dd6180435e4045852a0112030c29700ad01262d88049078e1b3a02fc2b100ad006e253801b08de103a022c3c900ad00a60258748804b1a2c04d884a803b119c07e401b82d61084237801d0296006c022816911410076012801d005211c423780ef00bd009600d801d08e211bc0b4816b114211ac022802500bf006c00e843d087610fc14f80c1114d006e00e847108de006c012c2e1065e0b7a00dc029003a11c421e8421087610fc2378441053e05840b48155029601844b9895d00ee009402f83a501ba006a030c43d087e007414f80570e9a0acc4c0405f92ea247c49a897701020502022c0770019007600e8169008900761e48441087600742438040805300a4253404f809e0ffc1fc887480b321a4113886a809f02a4437402982d610ec014802302d222841e4896100ae0adc4b1402982d2058418e80291232013c46a40298876016402f81c902aa05a41e4843d005209ec38082d912da258c0fb893a80bf0164210846f0296003202cc155084608ba02bc24d00e20f1c379405582960e4405640538d22027436940478b8a) (ReplayFast.packedGroup 4 0xa40178009005a0354002819b017e006c0e680250056011c3f58061004e007c36080370d3900ae0e6848b10ea00ac04d802380c2008a012c00700360734014802f005a00140cd80bf004a20e4414809b00fa008a012c007005200bc016800500360e1c012804700661ee2012c007003600140cd802f01a2073401680110916212c012802280530014014402f890e00b4002819b003600bc05f8238805f001c02380610ab615ac14084d7005100b6002819b005600d4014402b800e011a014c0110e3500360068056804f00340264023801a14a200fc00d054500260b68008803b0594004401782d2002200ac1590011004600f8008801b0844004400b890e1fd2004c0210b3600ac00b827b000e066c05f8003021e005406c800b02ce056c004800d1466278c4f88a0503f60044023803d009500360cd805f00190056087819b003200ba005c0bd002e09ec003819b01b2059c0ad8009001628dc4f68a01145e046401380148017007400c800a802f001c0cd80bf002e167414f40178056043c0018005017e066c003801d0046009c023827b005a018400b816b02b6034c0fd80290e6e278413f89e4802f066c00c8016805b00ac0878003000a00640cd8007003a008c013804704f628f4016802f81a6005a016c9e7000603644fa816b03f2)) (q (ReplayFast.packedGroup 2 0x2a002c019000a0024006848b000d003601080050916004400d800910da1d8c0068688800f001c420400580320014004800a800b002400280190fe1003604d8035039a008a004c007017e008400d819b000a002400b8015003a00b40178029003e1d743a5809b00c200344f089db132601444ef401f800e) (ReplayFast.packedGroup 0 0x19b0006002400280010026001c00787f0800f00140098009092a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15746 : (runProg 6 (evenMask 217) (s15746,get4 s15746 0) p15746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h64 h74 h79 h80 h84 h96 h99 h103 h108 h116 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u103 (R u99 (R u71 Z2010 71) 99) 103)
  have u101 := (R u103 (R u99 (R u71 Z2016 71) 99) 103)
  have u111 := (R u103 (R u99 (R u71 Z2021 71) 99) 103)
  have u119 := (R u103 (R u99 (R u71 Z2022 71) 99) 103)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s15746 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5652 u96 96) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1372,Z7523,Z1372,Z1372⟩,(R Z2848 u39 39),Z4543⟩,⟨⟨(R u7 Z341 7),Z5869,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u64 Z1615 64),(R u64 Z3221 64),(R Z4875 u127 127)⟩,⟨⟨(R u80 Z693 80),Z6244,(R u80 Z693 80),(R u80 Z693 80)⟩,(R u121 Z2119 121),Z3547,Z5361⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R (R Z6674 u104 104) u108 108),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,Z2459,Z3830,(R Z5519 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5714,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1407,(R Z7656 u108 108),Z1407,Z1407⟩,(R u121 Z2951 121),Z4679⟩,⟨⟨Z462,Z5990,Z462,Z462⟩,Z1760,Z3339,(R (R Z4990 u96 96) u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z6380 u101 101),(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2213 u35 35),Z3595,Z5421⟩,⟨⟨Z1118,(R Z6884 u74 74),Z1118,Z1118⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z4039,(R Z5585 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5782 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1461,(R (R Z7808 u104 104) u108 108),Z1461,Z1461⟩,(R u126 (R u121 Z2998 121) 126),Z4789⟩,⟨⟨Z549,Z6060,Z549,Z549⟩,(R u116 Z1860 116),Z3390,(R Z5244 u96 96)⟩,⟨⟨(R Z940 u20 20),Z6452,(R Z940 u20 20),(R Z940 u20 20)⟩,Z2258,Z3691,(R (R Z5442 u96 96) u127 127)⟩,⟨⟨Z1196,Z6961,Z1196,Z1196⟩,(R u116 (R u84 Z2705 84) 116),Z4271,(R Z5610 u96 96)⟩⟩,⟨⟨⟨Z269,Z5841,Z269,Z269⟩,(R Z1547 u96 96),(R (R Z3120 u108 108) u128 128),(R Z4826 u96 96)⟩,⟨⟨Z621,(R Z6136 u74 74),Z621,Z621⟩,(R (R Z1974 u101 101) u104 104),Z3498,Z5324⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z6550 u104 104),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R u126 Z2384 126),Z3763,(R Z5498 u127 127)⟩,⟨⟨Z1302,(R (R Z7124 u74 74) u108 108),Z1302,Z1302⟩,(R (R Z2771 u101 101) u119 119),(R Z4439 u96 96),(R Z5633 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5663,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1389,(R (R Z7556 u101 101) u119 119),Z1389,Z1389⟩,(R u64 Z2886 64),Z4575⟩,⟨⟨(R u1 Z392 1),Z5956,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u99 (R u65 Z1689 65) 99),(R u64 (R u62 Z3267 62) 64),(R Z4897 u127 127)⟩,⟨⟨(R u7 Z722 7),Z6260,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u121 Z2128 121),Z3564,Z5387⟩,⟨⟨Z1076,(R (R Z6698 u108 108) u119 119),Z1076,Z1076⟩,(R u57 Z2512 57),Z3854,Z5545⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5740,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1422 84),(R Z7692 u104 104),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u121 Z2956 121),Z4711⟩,⟨⟨Z517,(R Z6008 u101 101),Z517,Z517⟩,(R u99 Z1805 99),Z3357,Z5040⟩,⟨⟨Z864,(R Z6400 u119 119),Z864,Z864⟩,Z2244,Z3613,Z5426⟩,⟨⟨Z1128,(R Z6889 u74 74),Z1128,Z1128⟩,(R u116 (R u99 Z2642 99) 116),Z4099,(R Z5591 u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5786,(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R Z1472 u30 30) u61 61),(R u57 Z3022 57),Z4797⟩,⟨⟨Z556,(R Z6080 u101 101),Z556,Z556⟩,(R Z1893 u39 39),Z3425,Z5271⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z6484 u111 111),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,Z2310,Z3712,Z5467⟩,⟨⟨(R u84 Z1221 84),Z7001,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u116 (R u84 Z2711 84) 116),Z4299,(R Z5618 u96 96)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5853,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,Z1557,(R u126 Z3197 126),(R Z4832 u96 96)⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z6178,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,(R Z2052 u39 39),Z3505,(R Z5340 u96 96)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R Z6580 u101 101),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R u126 Z2391 126),Z3780,Z5506⟩,⟨⟨(R (R Z1314 u30 30) u58 58),Z7217,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R u126 Z2807 126),(R Z4453 u96 96),(R (R Z5637 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5671 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1394,(R Z7592 u104 104),Z1394,Z1394⟩,(R u57 Z2940 57),Z4623⟩,⟨⟨(R u65 Z428 65),Z5968,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1715,(R u64 (R u62 Z3277 62) 64),(R Z4953 u96 96)⟩,⟨⟨(R (R u80 (R (R Z805 u72 72) u79 79) 80) u96 96),(R Z6284 u111 111),(R (R u80 (R (R Z805 u72 72) u79 79) 80) u96 96),(R (R u80 (R (R Z805 u72 72) u79 79) 80) u96 96)⟩,(R (R Z2161 u46 46) u58 58),Z3572,Z5401⟩,⟨⟨Z1088,(R Z6738 u74 74),Z1088,Z1088⟩,(R u121 Z2544 121),Z3861,Z5562⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5754,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1429 84),(R Z7736 u104 104),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u121 Z2960 121),(R Z4731 u127 127)⟩,⟨⟨Z529,(R Z6020 u111 111),Z529,Z529⟩,Z1829,Z3375,(R Z5209 u96 96)⟩,⟨⟨(R u84 Z901 84),Z6412,(R u84 Z901 84),(R u84 Z901 84)⟩,Z2248,Z3641,(R Z5433 u96 96)⟩,⟨⟨(R u7 Z1139 7),(R Z6893 u74 74),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u116 Z2694 116),Z4211,(R Z5598 u96 96)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z5810 u127 127),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,Z1496,(R u57 Z3033 57),Z4803⟩,⟨⟨Z566,(R Z6104 u74 74),Z566,Z566⟩,Z1925,Z3446,(R Z5312 u127 127)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z6512 u101 101),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R (R Z2320 u46 46) u61 61),Z3733,Z5476⟩,⟨⟨(R u57 Z1248 57),(R (R Z7023 u101 101) u108 108),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2735,(R Z4371 u96 96),(R (R Z5624 u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5859 u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1578,(R u126 Z3205 126),(R Z4836 u96 96)⟩,⟨⟨Z652,Z6192,Z652,Z652⟩,Z2083,Z3521,(R Z5344 u96 96)⟩,⟨⟨Z1032,(R Z6600 u119 119),Z1032,Z1032⟩,Z2404,Z3801,(R Z5511 u96 96)⟩,⟨⟨(R Z1339 u74 74),(R Z7253 u108 108),(R Z1339 u74 74),(R Z1339 u74 74)⟩,(R u126 Z2815 126),(R Z4463 u96 96),(R Z5644 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5691,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1400,Z7597,Z1400,Z1400⟩,(R u57 Z2947 57),(R Z4647 u127 127)⟩,⟨⟨Z454,Z5980,Z454,Z454⟩,Z1729,Z3319,(R Z4983 u96 96)⟩,⟨⟨(R u1 Z814 1),Z6362,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z2187 u74 74),Z3581,Z5415⟩,⟨⟨Z1106,Z6808,Z1106,Z1106⟩,Z2560,Z3866,(R Z5571 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5776,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1436,(R (R Z7759 u104 104) u108 108),Z1436,Z1436⟩,(R u121 Z2964 121),(R Z4750 u127 127)⟩,⟨⟨(R Z543 u67 67),Z6036,(R Z543 u67 67),(R Z543 u67 67)⟩,(R (R Z1842 u35 35) u52 52),Z3384,(R Z5222 u96 96)⟩,⟨⟨Z915,(R Z6432 u104 104),Z915,Z915⟩,Z2253,Z3670,(R Z5438 u96 96)⟩,⟨⟨(R u7 Z1146 7),(R (R Z6898 u74 74) u111 111),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u116 Z2700 116),Z4247,(R Z5605 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5832,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u126 Z1536 126),(R u121 Z3060 121),(R Z4812 u127 127)⟩,⟨⟨(R (R Z596 u74 74) u108 108),(R Z6124 u74 74),(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,(R (R Z1948 u46 46) u54 54),Z3454,Z5318⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z6532 u119 119),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R (R Z2347 u101 101) u111 111),Z3754,Z5486⟩,⟨⟨(R u121 Z1270 121),(R (R Z7049 u74 74) u108 108),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2745 u61 61),(R Z4419 u127 127),(R Z5629 u96 96)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5864,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R u126 Z3209 126),(R Z4848 u127 127)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z6212 u101 101),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u57 Z2099 57),Z3531,(R Z5350 u96 96)⟩,⟨⟨Z1056,(R Z6628 u119 119),Z1056,Z1056⟩,(R Z2425 u39 39),Z3808,(R Z5515 u96 96)⟩,⟨⟨Z1347,(R Z7314 u101 101),Z1347,Z1347⟩,Z2826,Z4515,(R Z5648 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5656,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1373,(R Z7526 u104 104),Z1373,Z1373⟩,(R Z2849 u39 39),Z4547⟩,⟨⟨(R u7 Z344 7),(R Z5871 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u64 Z1624 64),Z3231,(R Z4882 u127 127)⟩,⟨⟨(R Z703 u74 74),Z6248,(R Z703 u74 74),(R Z703 u74 74)⟩,(R u121 Z2121 121),Z3550,Z5371⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R (R Z6680 u104 104) u111 111),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,(R u64 Z2462 64),Z3833,(R (R Z5520 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5715,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1410,(R Z7661 u101 101),Z1410,Z1410⟩,(R u121 Z2953 121),Z4683⟩,⟨⟨Z503,Z5994,Z503,Z503⟩,Z1761,Z3351,Z4992⟩,⟨⟨(R u65 Z854 65),(R Z6384 u104 104),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2214 u35 35),Z3596,Z5422⟩,⟨⟨Z1124,(R Z6885 u74 74),Z1124,Z1124⟩,(R u116 Z2598 116),Z4055,(R Z5586 u127 127)⟩⟩,⟨⟨⟨Z141,Z5783,Z141,Z141⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z7843 u104 104) u108 108) u111 111),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u57 Z3019 57),Z4790⟩,⟨⟨Z550,Z6062,Z550,Z550⟩,Z1876,Z3413,(R Z5245 u96 96)⟩,⟨⟨(R Z942 u20 20),Z6460,(R Z942 u20 20),(R Z942 u20 20)⟩,Z2259,Z3696,Z5454⟩,⟨⟨(R Z1203 u20 20),(R Z6976 u101 101),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u116 (R u84 Z2707 84) 116),Z4275,(R Z5614 u96 96)⟩⟩,⟨⟨⟨Z270,Z5850,Z270,Z270⟩,Z1553,(R u126 (R u121 Z3155 121) 126),(R Z4827 u96 96)⟩,⟨⟨Z623,(R (R Z6148 u74 74) u101 101),Z623,Z623⟩,(R Z1975 u101 101),Z3500,Z5325⟩,⟨⟨(R u84 Z1010 84),(R Z6554 u108 108),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u126 Z2386 126),Z3775,(R Z5502 u127 127)⟩,⟨⟨(R (R Z1310 u30 30) u58 58),(R (R Z7133 u74 74) u108 108),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R u126 Z2800 126),(R Z4443 u96 96),(R Z5634 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5665,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1390,Z7578,Z1390,Z1390⟩,(R u64 Z2887 64),(R Z4587 u127 127)⟩,⟨⟨(R u1 Z398 1),(R Z5960 u74 74),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u99 (R u65 Z1700 65) 99),(R u64 (R u62 Z3268 62) 64),(R Z4902 u127 127)⟩,⟨⟨(R u7 Z723 7),(R Z6272 u101 101),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2151,Z3566,Z5388⟩,⟨⟨Z1077,(R (R Z6708 u111 111) u119 119),Z1077,Z1077⟩,(R u57 Z2515 57),Z3858,Z5549⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5741,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1423,Z7697,Z1423,Z1423⟩,(R u121 Z2957 121),Z4715⟩,⟨⟨Z518,(R Z6012 u104 104),Z518,Z518⟩,(R u103 (R u99 Z1808 99) 103),Z3359,(R Z5056 u127 127)⟩,⟨⟨Z882,Z6404,Z882,Z882⟩,Z2245,Z3620,Z5427⟩,⟨⟨(R u7 Z1132 7),(R Z6890 u74 74),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u116 (R u99 Z2647 99) 116),Z4111,(R Z5595 u96 96)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5787 u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,Z1475,(R u57 Z3030 57),(R Z4798 u127 127)⟩,⟨⟨Z560,(R Z6084 u104 104),Z560,Z560⟩,(R Z1895 u39 39),Z3427,Z5275⟩,⟨⟨(R u84 Z997 84),(R Z6492 u119 119),(R u84 Z997 84),(R u84 Z997 84)⟩,(R (R Z2316 u46 46) u61 61),Z3713,Z5470⟩,⟨⟨Z1235,(R Z7003 u101 101),Z1235,Z1235⟩,(R u116 (R u84 Z2712 84) 116),Z4303,(R Z5621 u96 96)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5854,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,Z1560,(R u126 Z3198 126),(R Z4833 u96 96)⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z6180,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,(R Z2053 u39 39),Z3506,(R Z5341 u96 96)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R Z6584 u104 104),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R u126 Z2393 126),Z3782,(R Z5507 u127 127)⟩,⟨⟨Z1336,(R Z7223 u108 108),Z1336,Z1336⟩,(R u126 Z2809 126),(R Z4455 u96 96),(R Z5640 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5673,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1395,(R Z7593 u108 108),Z1395,Z1395⟩,(R u57 Z2941 57),Z4635⟩,⟨⟨Z443,Z5974,Z443,Z443⟩,Z1723,(R u64 (R u62 Z3278 62) 64),Z4960⟩,⟨⟨(R (R u80 (R Z807 u79 79) 80) u96 96),(R Z6292 u119 119),(R (R u80 (R Z807 u79 79) 80) u96 96),(R (R u80 (R Z807 u79 79) 80) u96 96)⟩,(R (R Z2162 u46 46) u58 58),Z3574,(R Z5402 u127 127)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R Z6744 u74 74) u108 108),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u121 Z2550 121),Z3862,Z5563⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1430,(R Z7737 u108 108),Z1430,Z1430⟩,(R u121 Z2961 121),Z4735⟩,⟨⟨Z535,(R Z6028 u119 119),Z535,Z535⟩,Z1831,Z3378,Z5218⟩,⟨⟨(R u84 Z902 84),Z6416,(R u84 Z902 84),(R u84 Z902 84)⟩,Z2250,Z3658,(R Z5434 u96 96)⟩,⟨⟨(R u7 Z1141 7),(R (R Z6895 u74 74) u101 101),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u116 (R u84 Z2696 84) 116),Z4227,(R Z5599 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5816 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1498,(R u57 Z3034 57),Z4807⟩,⟨⟨(R u80 Z577 80),(R Z6108 u74 74),(R u80 Z577 80),(R u80 Z577 80)⟩,Z1928,Z3447,(R Z5314 u96 96)⟩,⟨⟨(R u84 Z1001 84),(R Z6514 u104 104),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R Z2321 u61 61),Z3738,Z5478⟩,⟨⟨(R u57 Z1254 57),(R (R Z7024 u101 101) u111 111),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R (R Z2741 u54 54) u61 61),Z4405,(R Z5625 u96 96)⟩⟩,⟨⟨⟨(R u7 Z302 7),Z5860,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1579,(R u126 Z3206 126),(R (R Z4837 u96 96) u127 127)⟩,⟨⟨Z657,Z6194,Z657,Z657⟩,(R u57 Z2086 57),Z3524,(R Z5345 u96 96)⟩,⟨⟨Z1046,(R Z6606 u101 101),Z1046,Z1046⟩,Z2405,Z3803,(R Z5512 u96 96)⟩,⟨⟨(R Z1340 u74 74),(R Z7261 u108 108),(R Z1340 u74 74),(R Z1340 u74 74)⟩,(R u126 Z2816 126),(R (R Z4467 u96 96) u127 127),(R Z5645 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5696,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1401,(R Z7601 u108 108),Z1401,Z1401⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4651⟩,⟨⟨Z456,Z5984,Z456,Z456⟩,Z1734,Z3325,(R Z4984 u96 96)⟩,⟨⟨(R u1 Z817 1),Z6364,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z2188 u74 74) u108 108),Z3589,(R Z5416 u127 127)⟩,⟨⟨Z1107,(R Z6843 u104 104),Z1107,Z1107⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3868,(R Z5576 u127 127)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z5777,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u84 Z1440 84),(R (R Z7762 u104 104) u119 119),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u126 (R u121 Z2992 121) 126),Z4784⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z6040,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,(R u116 (R u99 Z1847 99) 116),Z3385,Z5231⟩,⟨⟨Z917,(R Z6434 u108 108),Z917,Z917⟩,Z2254,Z3671,(R Z5439 u96 96)⟩,⟨⟨(R u7 Z1148 7),(R (R Z6900 u74 74) u119 119),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u116 (R u84 Z2701 84) 116),(R Z4251 u127 127),(R Z5606 u96 96)⟩⟩,⟨⟨⟨Z247,(R Z5834 u127 127),Z247,Z247⟩,(R u126 Z1544 126),Z3071,(R Z4813 u96 96)⟩,⟨⟨Z599,(R Z6128 u74 74),Z599,Z599⟩,(R (R Z1949 u46 46) u54 54),Z3456,Z5319⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z6536,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R u126 Z2377 126),Z3755,(R Z5487 u127 127)⟩,⟨⟨(R u121 Z1271 121),(R (R Z7091 u74 74) u108 108),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2766 u101 101) u119 119),(R Z4427 u96 96),(R Z5630 u96 96)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5866,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R (R u126 Z3210 126) u128 128),Z4866⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z6224 u111 111),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,(R u121 Z2112 121),Z3533,(R (R Z5351 u96 96) u127 127)⟩,⟨⟨Z1058,(R (R Z6656 u101 101) u104 104),Z1058,Z1058⟩,(R Z2426 u39 39),Z3809,(R Z5516 u96 96)⟩,⟨⟨Z1349,Z7322,Z1349,Z1349⟩,Z2827,Z4523,(R (R Z5649 u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5660,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1375,(R Z7527 u108 108),Z1375,Z1375⟩,(R Z2851 u39 39),(R Z4551 u127 127)⟩,⟨⟨Z387,(R Z5872 u127 127),Z387,Z387⟩,Z1659,(R u64 (R u62 Z3265 62) 64),Z4892⟩,⟨⟨(R u7 Z719 7),Z6252,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u121 Z2125 121),Z3551,Z5375⟩,⟨⟨(R Z1074 u69 69),(R (R Z6688 u104 104) u119 119),(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R (R (R (R Z2501 u104 104) u108 108) u111 111) u128 128),Z3835,Z5532⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5731 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1413,(R (R Z7674 u101 101) u108 108),Z1413,Z1413⟩,(R u121 Z2954 121),(R Z4691 u127 127)⟩,⟨⟨Z514,Z5996,Z514,Z514⟩,Z1762,Z3352,Z5019⟩,⟨⟨(R u65 Z856 65),(R Z6386 u108 108),(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z2238 u108 108) u111 111),Z3610,Z5423⟩,⟨⟨Z1126,(R Z6887 u74 74),Z1126,Z1126⟩,Z2613,Z4059,(R Z5589 u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5784,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z7845 u104 104) u108 108) u119 119),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u57 Z3020 57),Z4791⟩,⟨⟨Z554,Z6064,Z554,Z554⟩,Z1879,Z3415,(R (R Z5246 u96 96) u127 127)⟩,⟨⟨(R u84 Z945 84),(R Z6472 u101 101),(R u84 Z945 84),(R u84 Z945 84)⟩,Z2262,Z3708,Z5462⟩,⟨⟨(R Z1205 u20 20),(R Z6986 u101 101),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u116 Z2709 116),Z4283,(R Z5615 u96 96)⟩⟩,⟨⟨⟨Z290,(R Z5851 u127 127),Z290,Z290⟩,Z1554,(R u126 (R u121 Z3156 121) 126),(R Z4829 u96 96)⟩,⟨⟨Z625,(R (R Z6152 u74 74) u104 104),Z625,Z625⟩,Z2041,Z3501,(R Z5326 u127 127)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z6560 u111 111),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R u126 Z2388 126),Z3776,Z5504⟩,⟨⟨(R (R Z1311 u30 30) u58 58),(R (R Z7141 u74 74) u108 108),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R u126 Z2803 126),(R Z4447 u96 96),(R Z5635 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5669,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1391,Z7589,Z1391,Z1391⟩,Z2888,Z4607⟩,⟨⟨(R u65 Z424 65),Z5962,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u99 (R u65 Z1701 65) 99),(R u64 (R u62 Z3275 62) 64),(R Z4903 u127 127)⟩,⟨⟨(R u7 Z725 7),(R Z6276 u104 104),(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z2157 u46 46) u58 58),Z3568,Z5395⟩,⟨⟨Z1079,(R Z6713 u74 74),Z1079,Z1079⟩,(R u57 Z2518 57),Z3859,(R Z5550 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5748,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1424,(R Z7708 u108 108),Z1424,Z1424⟩,(R u121 Z2958 121),(R Z4719 u127 127)⟩,⟨⟨Z522,(R Z6014 u108 108),Z522,Z522⟩,(R u99 (R Z1815 u67 67) 99),Z3372,Z5204⟩,⟨⟨(R Z885 u20 20),Z6408,(R Z885 u20 20),(R Z885 u20 20)⟩,Z2246,Z3632,Z5429⟩,⟨⟨(R u7 Z1135 7),(R Z6891 u74 74),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u99 Z2655 99),(R Z4119 u127 127),(R Z5596 u96 96)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5788 u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,Z1484,(R u57 Z3031 57),Z4799⟩,⟨⟨Z561,(R Z6092 u111 111),Z561,Z561⟩,(R Z1897 u39 39),Z3428,Z5296⟩,⟨⟨(R u84 Z998 84),Z6494,(R u84 Z998 84),(R u84 Z998 84)⟩,(R (R Z2318 u46 46) u61 61),Z3715,Z5471⟩,⟨⟨(R u57 Z1239 57),(R Z7010 u101 101),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u116 Z2713 116),(R Z4311 u127 127),(R Z5622 u96 96)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5856 u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,Z1566,(R u126 Z3199 126),(R Z4834 u96 96)⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z6184,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,(R Z2054 u39 39),Z3517,(R Z5342 u96 96)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z6586 u108 108),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R u126 Z2394 126),Z3783,(R Z5508 u127 127)⟩,⟨⟨(R Z1337 u74 74),Z7249,(R Z1337 u74 74),(R Z1337 u74 74)⟩,(R u126 Z2812 126),(R Z4457 u96 96),(R Z5641 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5678,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1397,(R Z7594 u111 111),Z1397,Z1397⟩,(R u57 Z2945 57),Z4639⟩,⟨⟨Z452,Z5976,Z452,Z452⟩,Z1724,(R u64 (R u62 Z3279 62) 64),(R Z4966 u96 96)⟩,⟨⟨(R (R u80 (R (R Z809 u72 72) u79 79) 80) u96 96),Z6350,(R (R u80 (R (R Z809 u72 72) u79 79) 80) u96 96),(R (R u80 (R (R Z809 u72 72) u79 79) 80) u96 96)⟩,(R (R Z2185 u74 74) u108 108),Z3575,Z5410⟩,⟨⟨Z1103,Z6754,Z1103,Z1103⟩,(R u121 Z2551 121),Z3863,(R Z5565 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5760 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1434 84),(R Z7743 u104 104),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u121 Z2962 121),Z4741⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z6030 u74 74),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,Z1833,Z3380,Z5220⟩,⟨⟨(R u84 Z904 84),Z6418,(R u84 Z904 84),(R u84 Z904 84)⟩,Z2251,Z3661,(R Z5435 u96 96)⟩,⟨⟨(R u7 Z1143 7),(R (R Z6896 u74 74) u104 104),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u116 Z2697 116),Z4239,(R Z5601 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5821,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u126 Z1533 126),(R u121 Z3047 121),Z4810⟩,⟨⟨(R u80 Z578 80),(R Z6114 u74 74),(R u80 Z578 80),(R u80 Z578 80)⟩,Z1931,Z3449,Z5316⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z6516 u104 104),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R (R Z2342 u101 101) u111 111),Z3739,Z5479⟩,⟨⟨(R u121 Z1265 121),(R (R Z7026 u101 101) u119 119),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2743 u54 54) u61 61),Z4407,(R Z5626 u96 96)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z5861 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,(R (R (R Z1600 u79 79) u87 87) u96 96),(R u126 Z3207 126),Z4839⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z6196,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,(R u57 Z2089 57),Z3527,(R Z5348 u96 96)⟩,⟨⟨Z1047,(R Z6610 u104 104),Z1047,Z1047⟩,Z2413,Z3805,(R Z5513 u96 96)⟩,⟨⟨Z1341,(R Z7268 u108 108),Z1341,Z1341⟩,(R u126 Z2818 126),Z4471,(R (R Z5646 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5706 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1404,(R Z7637 u101 101),Z1404,Z1404⟩,(R u121 Z2949 121),Z4659⟩,⟨⟨Z459,Z5986,Z459,Z459⟩,Z1753,Z3326,(R Z4988 u96 96)⟩,⟨⟨(R u1 Z823 1),Z6368,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2189,Z3593,(R Z5417 u127 127)⟩,⟨⟨Z1108,(R Z6844 u108 108),Z1108,Z1108⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3875,(R Z5580 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5779,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1443 u96 96),(R Z7772 u108 108),(R Z1443 u96 96),(R Z1443 u96 96)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4786 u96 96)⟩,⟨⟨Z546,Z6048,Z546,Z546⟩,(R u99 Z1848 99),Z3386,(R Z5236 u96 96)⟩,⟨⟨Z932,(R Z6440 u111 111),Z932,Z932⟩,Z2256,Z3675,(R Z5440 u96 96)⟩,⟨⟨(R u7 Z1149 7),(R Z6926 u101 101),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u116 (R u84 Z2702 84) 116),Z4259,(R (R Z5607 u96 96) u127 127)⟩⟩,⟨⟨⟨Z267,(R Z5836 u127 127),Z267,Z267⟩,(R u126 Z1545 126),(R u64 Z3090 64),Z4822⟩,⟨⟨Z606,(R Z6130 u74 74),Z606,Z606⟩,Z1969,Z3458,Z5321⟩,⟨⟨(R u84 Z1007 84),Z6538,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u126 Z2380 126),Z3756,Z5496⟩,⟨⟨(R u121 Z1277 121),(R Z7097 u74 74),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2769 u101 101) u119 119),(R Z4431 u96 96),(R (R Z5631 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5867 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R (R Z1605 u79 79) u87 87) u127 127),(R u64 Z3219 64),(R Z4867 u127 127)⟩,⟨⟨(R u80 Z680 80),(R Z6232 u119 119),(R u80 Z680 80),(R u80 Z680 80)⟩,(R u121 Z2115 121),Z3534,Z5353⟩,⟨⟨Z1067,(R (R Z6664 u101 101) u111 111),Z1067,Z1067⟩,(R Z2427 u39 39),Z3823,(R Z5517 u96 96)⟩,⟨⟨Z1358,(R Z7337 u101 101),Z1358,Z1358⟩,Z2830,Z4531,(R Z5650 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5661,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1384,(R Z7533 u101 101),Z1384,Z1384⟩,Z2878,Z4563⟩,⟨⟨(R u1 Z389 1),Z5954,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u1 Z1666 1),(R u64 (R u62 Z3266 62) 64),Z4896⟩,⟨⟨(R u7 Z720 7),Z6256,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u121 Z2126 121),Z3563,Z5380⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R (R Z6692 u108 108) u111 111),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,(R u57 Z2509 57),Z3837,Z5538⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5736,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1415 u20 20),(R (R Z7675 u101 101) u111 111),(R Z1415 u20 20),(R Z1415 u20 20)⟩,(R u121 Z2955 121),(R Z4707 u127 127)⟩,⟨⟨Z515,Z5998,Z515,Z515⟩,Z1764,Z3353,Z5027⟩,⟨⟨Z859,(R Z6392 u111 111),Z859,Z859⟩,Z2243,Z3611,Z5425⟩,⟨⟨Z1127,(R Z6888 u74 74),Z1127,Z1127⟩,(R (R Z2637 u35 35) u52 52),(R Z4071 u96 96),(R Z5590 u96 96)⟩⟩,⟨⟨⟨Z163,(R Z5785 u127 127),Z163,Z163⟩,(R (R Z1471 u30 30) u61 61),(R u57 Z3021 57),Z4796⟩,⟨⟨Z555,Z6068,Z555,Z555⟩,Z1888,Z3422,Z5256⟩,⟨⟨(R u84 Z952 84),(R Z6476 u104 104),(R u84 Z952 84),(R u84 Z952 84)⟩,Z2295,Z3710,(R Z5463 u127 127)⟩,⟨⟨(R Z1207 u20 20),(R Z6996 u104 104),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u116 (R u84 Z2710 84) 116),Z4291,(R (R Z5616 u96 96) u127 127)⟩⟩,⟨⟨⟨Z293,(R Z5852 u127 127),Z293,Z293⟩,Z1556,(R u126 (R u121 Z3157 121) 126),(R Z4831 u96 96)⟩,⟨⟨Z635,(R (R Z6168 u74 74) u119 119),Z635,Z635⟩,Z2042,Z3503,Z5336⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),Z6572,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u126 Z2390 126),Z3778,(R Z5505 u127 127)⟩,⟨⟨(R (R Z1313 u30 30) u58 58),(R (R Z7148 u74 74) u108 108),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u126 Z2806 126),(R Z4451 u96 96),(R Z5636 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1393,(R Z7591 u101 101),Z1393,Z1393⟩,(R (R (R Z2928 u104 104) u119 119) u128 128),(R Z4619 u127 127)⟩,⟨⟨(R u65 Z427 65),Z5964,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1712,(R u64 (R u62 Z3276 62) 64),Z4950⟩,⟨⟨(R u80 Z797 80),(R Z6280 u108 108),(R u80 Z797 80),(R u80 Z797 80)⟩,(R (R Z2159 u46 46) u58 58),Z3570,Z5400⟩,⟨⟨Z1082,(R Z6731 u74 74),Z1082,Z1082⟩,(R u121 Z2538 121),Z3860,(R Z5558 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5752 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1428 84),Z7733,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u121 Z2959 121),(R Z4727 u127 127)⟩,⟨⟨Z523,(R Z6016 u108 108),Z523,Z523⟩,Z1818,Z3373,Z5208⟩,⟨⟨(R u84 Z892 84),Z6410,(R u84 Z892 84),(R u84 Z892 84)⟩,Z2247,Z3633,(R Z5432 u96 96)⟩,⟨⟨(R u7 Z1137 7),(R Z6892 u74 74),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u99 Z2659 99),Z4207,(R (R Z5597 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5800,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1487,(R u57 Z3032 57),(R Z4800 u96 96)⟩,⟨⟨Z562,(R Z6100 u119 119),Z562,Z562⟩,Z1924,Z3443,(R Z5309 u127 127)⟩,⟨⟨(R u84 Z999 84),Z6500,(R u84 Z999 84),(R u84 Z999 84)⟩,(R (R Z2319 u46 46) u61 61),Z3716,(R Z5472 u127 127)⟩,⟨⟨(R u57 Z1242 57),(R Z7012 u108 108),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2719,Z4359,(R Z5623 u96 96)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5857,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,Z1569,(R u126 Z3204 126),(R Z4835 u96 96)⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z6188,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,(R Z2055 u39 39),Z3519,(R Z5343 u96 96)⟩,⟨⟨Z1023,(R Z6592 u111 111),Z1023,Z1023⟩,Z2402,Z3789,(R Z5509 u96 96)⟩,⟨⟨(R Z1338 u74 74),(R Z7252 u104 104),(R Z1338 u74 74),(R Z1338 u74 74)⟩,(R u126 Z2813 126),(R Z4459 u96 96),(R (R Z5642 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5679 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1398,(R Z7596 u119 119),Z1398,Z1398⟩,(R u57 Z2946 57),(R Z4645 u127 127)⟩,⟨⟨Z453,Z5978,Z453,Z453⟩,Z1726,(R u64 (R u62 Z3280 62) 64),(R Z4979 u96 96)⟩,⟨⟨Z811,Z6356,Z811,Z811⟩,(R (R Z2186 u74 74) u108 108),Z3579,(R Z5414 u127 127)⟩,⟨⟨Z1105,(R Z6760 u108 108),Z1105,Z1105⟩,Z2556,Z3864,Z5570⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5772,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1435 84),(R Z7744 u108 108),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u121 Z2963 121),Z4749⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z6032 u74 74),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,Z1836,Z3382,(R Z5221 u127 127)⟩,⟨⟨(R u84 Z905 84),(R Z6428 u101 101),(R u84 Z905 84),(R u84 Z905 84)⟩,Z2252,Z3663,(R Z5437 u96 96)⟩,⟨⟨(R u7 Z1145 7),(R (R Z6897 u74 74) u108 108),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u116 (R u84 Z2699 84) 116),Z4243,(R Z5603 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5829,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u126 Z1535 126),(R u121 Z3048 121),Z4811⟩,⟨⟨(R u80 Z589 80),(R Z6120 u74 74),(R u80 Z589 80),(R u80 Z589 80)⟩,Z1937,Z3451,Z5317⟩,⟨⟨(R u84 Z1004 84),(R Z6524 u111 111),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R Z2346 u101 101),Z3741,(R Z5480 u127 127)⟩,⟨⟨(R u121 Z1268 121),(R Z7043 u74 74),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2744 u54 54) u61 61),Z4411,(R Z5627 u96 96)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),(R Z5862 u127 127),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,(R (R (R Z1602 u79 79) u96 96) u127 127),(R u126 Z3208 126),Z4847⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z6200,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,(R u57 Z2095 57),Z3530,(R Z5349 u96 96)⟩,⟨⟨Z1049,(R Z6626 u119 119),Z1049,Z1049⟩,(R Z2423 u39 39),Z3806,(R Z5514 u96 96)⟩,⟨⟨Z1346,(R (R Z7283 u104 104) u108 108),Z1346,Z1346⟩,Z2821,Z4499,(R Z5647 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5707 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1406,Z7652,Z1406,Z1406⟩,(R u121 Z2950 121),(R Z4671 u127 127)⟩,⟨⟨Z461,Z5988,Z461,Z461⟩,Z1759,Z3327,(R Z4989 u96 96)⟩,⟨⟨(R u65 Z843 65),Z6370,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2196,Z3594,Z5420⟩,⟨⟨Z1112,Z6848,Z1112,Z1112⟩,(R (R Z2585 u54 54) u58 58),Z3881,(R Z5583 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5780,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1447,(R (R Z7787 u104 104) u108 108),Z1447,Z1447⟩,(R u126 (R u121 Z2997 121) 126),Z4787⟩,⟨⟨Z548,Z6056,Z548,Z548⟩,(R u116 (R u99 Z1854 99) 116),Z3388,(R Z5243 u96 96)⟩,⟨⟨(R Z938 u20 20),(R Z6448 u119 119),(R Z938 u20 20),(R Z938 u20 20)⟩,Z2257,Z3677,(R Z5441 u96 96)⟩,⟨⟨Z1184,(R Z6953 u101 101),Z1184,Z1184⟩,(R u116 Z2703 116),(R Z4263 u96 96),(R Z5609 u96 96)⟩⟩,⟨⟨⟨Z268,(R Z5837 u127 127),Z268,Z268⟩,(R u126 Z1546 126),(R (R Z3095 u52 52) u58 58),(R Z4825 u127 127)⟩,⟨⟨Z609,(R Z6132 u74 74),Z609,Z609⟩,(R (R Z1971 u101 101) u104 104),Z3488,Z5323⟩,⟨⟨(R u84 Z1008 84),(R Z6548 u101 101),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u126 Z2382 126),Z3757,Z5497⟩,⟨⟨Z1288,(R (R Z7103 u74 74) u108 108),Z1288,Z1288⟩,(R Z2770 u101 101),(R Z4435 u96 96),(R Z5632 u96 96)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5868 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1611,(R u64 Z3220 64),Z4874⟩,⟨⟨(R u80 Z692 80),Z6240,(R u80 Z692 80),(R u80 Z692 80)⟩,(R u121 Z2117 121),Z3545,Z5356⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R Z6672 u101 101) u119 119),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2454,Z3824,(R Z5518 u96 96)⟩,⟨⟨Z1364,Z7491,Z1364,Z1364⟩,Z2836,Z4539,(R (R Z5651 u96 96) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15746 ok15746)
