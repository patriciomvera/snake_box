import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s31007 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116557292929048) (lf 57349) (lf 57349)) (node (lf 1318945) (lf 123158187999296) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 7969741118750436147220) (lf 4765294659) (lf 4765294659)) (lf 15772442819)) (node (node (lf 9740061028098951421958) (lf 15704580202) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 26940786663461) (lf 105561170149440) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416455883) (lf 7674755362948341383224) (lf 120410416455883) (lf 120410416455883)) (lf 2023603)) (node (node (lf 10805715081) (lf 1053965465221333003) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 1103469879702585366) (lf 16040468655) (lf 16040468655)) (lf 1712333) (lf 3227927)) (node (node (lf 48930482233365) (lf 8265006121918684200988) (lf 48930482233365) (lf 48930482233365)) (node (lf 66524816023593) (lf 1103500669518282826) (lf 66524816023593) (lf 66524816023593)) (lf 123709622509781) (lf 3342667))) (node (node (node (lf 1335429) (lf 1008892087766876188) (lf 1335429) (lf 1335429)) (node (lf 123708011454621) (lf 119861129461846) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042086981) (lf 7969822184643240591382) (lf 55531042086981) (lf 55531042086981)) (lf 13355938164155175485482)) (node (node (lf 112709673787525) (lf 963872583899070522) (lf 112709673787525) (lf 112709673787525)) (node (lf 90068884532267569981440010) (lf 1008926171352268890) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 44535388872717) (lf 1693419988264353848)) (node (node (lf 12013723795) (lf 102258474024984) (lf 12013723795) (lf 12013723795)) (node (lf 12953460911) (lf 1103496268653133856) (lf 12953460911) (lf 12953460911)) (lf 14295916739) (lf 3326241)) (node (node (lf 102814874558611) (lf 15704342568) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911211163) (lf 6494001586253917896712) (lf 105015911211163) (lf 105015911211163)) (lf 14698569883) (lf 3227993))) (node (node (node (lf 4630585349) (lf 6711214091) (lf 4630585349) (lf 4630585349)) (node (lf 15235063971) (lf 983140) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 8781478929385495396384) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15906480301)) (node (node (lf 647215) (lf 981896878281670732) (lf 647215) (lf 647215)) (node (lf 24741897609229) (lf 1103483072902791176) (lf 24741897609229) (lf 24741897609229)) (lf 8707800064226900869260) (lf 3227907)) (node (node (lf 116558702747780) (lf 102261426962456) (lf 116558702747780) (lf 116558702747780)) (node (lf 34638441930775) (lf 1103486373450989606) (lf 34638441930775) (lf 34638441930775)) (lf 9003002018649834406084) (lf 3457325)) (node (node (lf 1279039888305586188) (lf 105564659515436) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691405495) (lf 7674512144379207122956) (lf 106115691405495) (lf 106115691405495)) (lf 1843419) (lf 3359083))) (node (node (node (lf 7231862348606289805445) (lf 94567329103916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 94569074278532) (lf 8265060184905422045248) (lf 94569074278532) (lf 94569074278532)) (node (lf 1777861) (lf 7010591501604692099110) (lf 1777861) (lf 1777861)) (lf 1958097)) (node (node (lf 7600842271574581133446) (lf 117656804704342) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1062944631225090188) (lf 1103489670241091596) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1695947) (lf 3260685)) (node (node (lf 963857191810515078) (lf 123152013983768) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015642742935) (lf 1103500667773452336) (lf 105015642742935) (lf 105015642742935)) (lf 14430036119) (lf 3350935)) (node (node (lf 2214846491) (lf 12214648886) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 7231952416195958210572) (lf 1581121) (lf 1581121)) (lf 6510223393) (lf 3408249)))) (node (node (node (node (lf 548869) (lf 9060532248) (lf 548869) (lf 548869)) (node (lf 53330676293661) (lf 12885884992) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624713411) (lf 8781478922788425629716) (lf 13624713411) (lf 13624713411)) (lf 195719848542244)) (node (node (lf 221195) (lf 983051) (lf 221195) (lf 221195)) (node (lf 26940786663433) (lf 1008918474770874444) (lf 26940786663433) (lf 26940786663433)) (lf 129207314784459) (lf 1108019663920054450)) (node (node (lf 14027071633) (lf 128649974808587) (lf 14027071633) (lf 14027071633)) (node (lf 12819226791) (lf 1103483073842315286) (lf 12819226791) (lf 12819226791)) (lf 14027432081) (lf 3162395)) (node (node (lf 31338296188937) (lf 954857684640038952) (lf 31338296188937) (lf 31338296188937)) (node (lf 12886417590) (lf 5534689829625983565832) (lf 12886417590) (lf 12886417590)) (lf 123159866687700) (lf 3244369))) (node (node (node (lf 1597575) (lf 94567328481320) (lf 1597575) (lf 1597575)) (node (lf 1008911880453079196) (lf 128657222615126) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14295802051) (lf 6789149501329412243482) (lf 14295802051) (lf 14295802051)) (lf 131407411765419)) (node (node (lf 95118293049477) (lf 918839882200645639) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204227498147) (lf 123153356193888) (lf 129204227498147) (lf 129204227498147)) (lf 114912724082829) (lf 16376496348)) (node (node (lf 7748434236364146507923) (lf 94564845453336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460881) (lf 1103478676735262756) (lf 12953460881) (lf 12953460881)) (lf 14430134419) (lf 3211559)) (node (node (lf 120409073901723) (lf 963886874261880872) (lf 120409073901723) (lf 120409073901723)) (node (lf 104466155389082) (lf 5534689831825006821388) (lf 104466155389082) (lf 104466155389082)) (lf 14832853205) (lf 3440987))) (node (node (node (lf 4630683653) (lf 9329115176) (lf 4630683653) (lf 4630683653)) (node (lf 12013887651) (lf 7896071254737473241142) (lf 12013887651) (lf 12013887651)) (node (lf 14564253893) (lf 7231871364596804927524) (lf 14564253893) (lf 14564253893)) (lf 1648378493627121710)) (node (node (lf 1302673) (lf 112159246712908) (lf 1302673) (lf 1302673)) (node (lf 1351106279510409228) (lf 1103492968507588616) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 1695823) (lf 3350935)) (node (node (lf 47830836387863) (lf 1008918473160097816) (lf 47830836387863) (lf 47830836387863)) (node (lf 65425170161703) (lf 1103496269055787046) (lf 65425170161703) (lf 65425170161703)) (lf 9003002018649834291348) (lf 3260721)) (node (node (lf 86322065875085) (lf 119858310889516) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372719) (lf 7969669056758351577100) (lf 106115691372719) (lf 106115691372719)) (lf 1843359) (lf 3162479))) (node (node (node (lf 581639) (lf 12885426187) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 8265096213702441074752) (lf 56628003282983) (lf 56628003282983)) (node (lf 14564335753) (lf 7674674288259443916838) (lf 14564335753) (lf 14564335753)) (lf 1941681)) (node (node (lf 3288473613) (lf 1008926172627337306) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 1103500665357533196) (lf 3288719399) (lf 3288719399)) (lf 1958095) (lf 3211535)) (node (node (lf 18143619768341) (lf 94568469331996) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651925158) (lf 1103492971728814136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 53332287348821) (lf 3227973)) (node (node (lf 4228112411) (lf 112162668904506) (lf 4228112411) (lf 4228112411)) (node (lf 4362592289) (lf 7674737324360576057356) (lf 4362592289) (lf 4362592289)) (lf 15101272273) (lf 3539321)))) (node (node (node (node (lf 548875) (lf 10470088732) (lf 548875) (lf 548875)) (node (lf 87046201075363972919820304) (lf 13691191372) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161600707) (lf 6272586621870053474326) (lf 14161600707) (lf 14161600707)) (lf 13208400242012121219110)) (node (node (lf 1269899) (lf 918834388870463542) (lf 1269899) (lf 1269899)) (node (lf 31338833158153) (lf 981901275053113428) (lf 31338833158153) (lf 31338833158153)) (lf 8634004080183119200394) (lf 8121147479)) (node (node (lf 1543675923) (lf 128651921129578) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 1103500666028621846) (lf 1450033) (lf 1450033)) (lf 15101206673) (lf 3293467)) (node (node (lf 1269787) (lf 12482723880) (lf 1269787) (lf 1269787)) (node (lf 1573049) (lf 5903633718300100444168) (lf 1573049) (lf 1573049)) (lf 190221619183642) (lf 3375445))) (node (node (node (lf 1335443) (lf 102263909990440) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 128657491050586) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 7969822186842263846938) (lf 117111747289221) (lf 117111747289221)) (lf 1071986469458493610)) (node (node (lf 7526974222789667537028) (lf 105562445217856) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6862972516324592599178) (lf 1103458883646619656) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 130305886871693) (lf 1958079)) (node (node (lf 83418980732527781374738436) (lf 14227767320) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691405347) (lf 1103490771363348516) (lf 3691405347) (lf 3691405347)) (lf 48933972254741) (lf 3326247)) (node (node (lf 8043618172539944263818) (lf 117655797940264) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356244535) (lf 6124985642184786214924) (lf 35738356244535) (lf 35738356244535)) (lf 15101305037) (lf 3514795))) (node (node (node (lf 11074084997) (lf 864785695783780396) (lf 11074084997) (lf 11074084997)) (node (lf 55528088969251) (lf 981884782378696758) (lf 55528088969251) (lf 55528088969251)) (node (lf 1712327) (lf 7674638258362913259556) (lf 1712327) (lf 1712327)) (lf 16040943823)) (node (node (lf 1433739) (lf 981901276328181844) (lf 1433739) (lf 1433739)) (node (lf 130303739125925) (lf 1103463281961631756) (lf 130303739125925) (lf 130303739125925)) (lf 5302214727) (lf 3211529)) (node (node (lf 84022336846697872777953286) (lf 1008922871206674456) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957927) (lf 1103489672254357546) (lf 101717107957927) (lf 101717107957927)) (lf 12618104419557713788950) (lf 3359035)) (node (node (lf 121506840682637) (lf 11543707692) (lf 121506840682637) (lf 121506840682637)) (node (lf 105015911309487) (lf 6789122472035066576908) (lf 105015911309487) (lf 105015911309487)) (lf 1794255) (lf 3482023))) (node (node (node (lf 1630343) (lf 14362435670) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 963875880219361344) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 7453313361573549899818) (lf 1663051) (lf 1663051)) (lf 811091)) (node (node (lf 5435957257) (lf 119853613269003) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 1103469879568367636) (lf 4228243499) (lf 4228243499)) (lf 1513262256791076880) (lf 3326223)) (node (node (lf 18143619768329) (lf 116558702215196) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653868811560468630) (lf 1103492972131467326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53332287348761) (lf 3211591)) (node (node (lf 12819112095) (lf 123157785346106) (lf 12819112095) (lf 12819112095)) (node (lf 106115691323553) (lf 6789095454835348815892) (lf 106115691323553) (lf 106115691323553)) (lf 123709622460577) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918820095219302428) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863954589) (lf 14227898452) (lf 123705863954589) (lf 123705863954589)) (node (lf 8338874188302428700867) (lf 6789149499130388987926) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1630363545429098570)) (node (node (lf 42334217805837) (lf 1053942377691824182) (lf 42334217805837) (lf 42334217805837)) (node (lf 1400875) (lf 1008923972329013334) (lf 1400875) (lf 1400875)) (lf 1679437) (lf 7986667575)) (node (node (lf 10403094675) (lf 963856087935844376) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 1103500666297057306) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 5704933395) (lf 3211553)) (node (node (lf 85232590831888008332066826) (lf 14362001448) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629402) (lf 7969714090555602108424) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 14832853195) (lf 3490133))) (node (node (node (lf 1089541) (lf 117656804573224) (lf 1089541) (lf 1089541)) (node (lf 87650737709102135901454371) (lf 128657893703776) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12027664488512300269574) (lf 7231952427191074488352) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 15906726093)) (node (node (lf 647185) (lf 954875280248963148) (lf 647185) (lf 647185)) (node (lf 8633913991695749628042) (lf 1103469878763061256) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 121509793800333) (lf 794689)) (node (node (lf 954848892909928580) (lf 15704342552) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824099) (lf 1103512761596231716) (lf 12550824099) (lf 12550824099)) (lf 117112149942421) (lf 3195179)) (node (node (lf 18143888236565) (lf 8053882920) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732417495893935570974) (lf 7010429357724455305228) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 14832738461) (lf 3457381))) (node (node (node (lf 13221601413) (lf 981879285827190828) (lf 13221601413) (lf 13221601413)) (node (lf 94569074278532) (lf 1053942376416755766) (lf 94569074278532) (lf 94569074278532)) (node (lf 1630345) (lf 7969822192339821985828) (lf 1630345) (lf 1630345)) (lf 16040943791)) (node (node (lf 1695879) (lf 116557293224020) (lf 1695879) (lf 1695879)) (node (lf 130303739076749) (lf 1103473177566429196) (lf 130303739076749) (lf 130303739076749)) (lf 14027448519) (lf 3326217)) (node (node (lf 84023517546408279781031942) (lf 117654455762968) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 1103489672657010736) (lf 101717107859607) (lf 101717107859607)) (lf 14430134471) (lf 3162431)) (node (node (lf 990879889489084556) (lf 116560447045686) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819325087) (lf 7231889365801174908940) (lf 12819325087) (lf 12819325087)) (lf 1008926177661403294) (lf 3506547))) (node (node (node (lf 22541666230281) (lf 15033171979) (lf 22541666230281) (lf 22541666230281)) (node (lf 95668720124038) (lf 1008911876493148224) (lf 95668720124038) (lf 95668720124038)) (node (lf 99739700883462732043010058) (lf 7453367412465659838520) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2007251)) (node (node (lf 9731940489) (lf 123154362826848) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 1103489670777962516) (lf 7449600047) (lf 7449600047)) (lf 15101206735) (lf 3277077)) (node (node (lf 48929945346057) (lf 128653330300956) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772715033) (lf 1103496271069052996) (lf 31339772715033) (lf 31339772715033)) (lf 66526426865689) (lf 3342663)) (node (node (lf 1302683) (lf 112163071557696) (lf 1302683) (lf 1302683)) (node (lf 106115624206496) (lf 7305649324896429572116) (lf 106115624206496) (lf 106115624206496)) (lf 7181475939) (lf 1138712))))) (node (node (node (node (node (lf 90117) (lf 117656804573208) (lf 90117) (lf 90117)) (node (lf 35736342749213) (lf 12885721152) (lf 35736342749213) (lf 35736342749213)) (node (lf 5033730115) (lf 7305739396888977145876) (lf 5033730115) (lf 5033730115)) (lf 15772442787)) (node (node (lf 79174032212100) (lf 15704612970) (lf 79174032212100) (lf 79174032212100)) (node (lf 31338833174565) (lf 1053947873974894656) (lf 31338833174565) (lf 31338833174565)) (node (lf 129206509478091) (lf 7969903268128231079992) (lf 129206509478091) (lf 129206509478091)) (lf 1859795)) (node (node (lf 11879456905) (lf 1053965467436007520) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 1103472078725873686) (lf 11745452199) (lf 11745452199)) (lf 14027432081) (lf 3277079)) (node (node (lf 31337759285257) (lf 864776898415689756) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023577) (lf 1103512764146368586) (lf 66524816023577) (lf 66524816023577)) (lf 14564384981) (lf 3457357))) (node (node (node (lf 1597573) (lf 85770967482396) (lf 1597573) (lf 1597573)) (node (lf 123708011454609) (lf 123159664394326) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042021381) (lf 7969903249436533407766) (lf 55531042021381) (lf 55531042021381)) (lf 131407546245323)) (node (node (lf 95118293082253) (lf 102263910350906) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816082665643) (lf 1053962167626055770) (lf 102816082665643) (lf 102816082665643)) (lf 1495237412451287052) (lf 2007277)) (node (node (lf 14161207443) (lf 117653515862040) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 1103500666699710496) (lf 106114751766673) (lf 106114751766673)) (lf 14295916691) (lf 3359011)) (node (node (lf 120407060603027) (lf 983080) (lf 120407060603027) (lf 120407060603027)) (node (lf 102816351084699) (lf 6789149491433807593480) (lf 102816351084699) (lf 102816351084699)) (lf 14698504347) (lf 3277145))) (node (node (node (lf 1409392645) (lf 9060532264) (lf 1409392645) (lf 1409392645)) (node (lf 11476983971) (lf 983142) (lf 11476983971) (lf 11476983971)) (node (lf 14430036163) (lf 7969930276531855818784) (lf 14430036163) (lf 14430036163)) (lf 1957999)) (node (node (lf 81605370723245044590002182) (lf 1008918476045942860) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 1103486371437723656) (lf 26941055082509) (lf 26941055082509)) (lf 8707854109071898132620) (lf 3252619)) (node (node (lf 30238247673875) (lf 918839882200645656) (lf 30238247673875) (lf 30238247673875)) (node (lf 31339772698647) (lf 1103489671985922086) (lf 31339772698647) (lf 31339772698647)) (lf 9003002018649834406036) (lf 3522861)) (node (node (lf 88521223397525) (lf 112161729380396) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691405487) (lf 7969660049559096819724) (lf 106115691405487) (lf 106115691405487)) (lf 15101255887) (lf 3391851))) (node (node (node (lf 73735) (lf 12214919222) (lf 73735) (lf 73735)) (node (lf 11544076420) (lf 918839885153534016) (lf 11544076420) (lf 11544076420)) (node (lf 14564237449) (lf 7231952430489609371686) (lf 14564237449) (lf 14564237449)) (lf 1958065)) (node (node (lf 1187857) (lf 117654589980683) (lf 1187857) (lf 1187857)) (node (lf 1062946280693858444) (lf 1103490769752735756) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 16040714443) (lf 3293453)) (node (node (lf 963870385950048390) (lf 123153356161048) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802505322647) (lf 1103486374658949176) (lf 135802505322647) (lf 135802505322647)) (lf 16577650839) (lf 3547567)) (node (node (lf 2214846487) (lf 128655075131446) (lf 2214846487) (lf 2214846487)) (node (lf 35738356228145) (lf 7453313345080875483148) (lf 35738356228145) (lf 35738356228145)) (lf 15101305049) (lf 3449251)))) (node (node (node (node (lf 155655) (lf 128651921014808) (lf 155655) (lf 155655)) (node (lf 53330676293657) (lf 123158993305676) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161584323) (lf 7969885233938512265236) (lf 14161584323) (lf 14161584323)) (lf 1603336999258325028)) (node (node (lf 352267) (lf 1138808) (lf 352267) (lf 352267)) (node (lf 31338833174537) (lf 8043744303011894837332) (lf 31338833174537) (lf 31338833174537)) (lf 129207314800843) (lf 2007253)) (node (node (lf 14027202705) (lf 9329115236) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 1103489670912180246) (lf 16040452263) (lf 16040452263)) (lf 1843409) (lf 3195163)) (node (node (lf 48930482233353) (lf 1008900880973791272) (lf 48930482233353) (lf 48930482233353)) (node (lf 12886417590) (lf 5903624711100845686792) (lf 12886417590) (lf 12886417590)) (lf 1794139) (lf 3260753))) (node (node (node (lf 1204363) (lf 1105960) (lf 1204363) (lf 1204363)) (node (lf 8265006124671624773776) (lf 14362280022) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 117111747289283) (lf 6789167515727921758234) (lf 117111747289283) (lf 117111747289283)) (lf 129207851638955)) (node (node (lf 112711552835717) (lf 918839886428602432) (lf 112711552835717) (lf 112711552835717)) (node (lf 129205167038635) (lf 1053965466160939104) (lf 129205167038635) (lf 129205167038635)) (lf 121509793849541) (lf 2023663)) (node (node (lf 1220629) (lf 12214255640) (lf 1220629) (lf 1220629)) (node (lf 864788446912544912) (lf 1103483074781839396) (lf 864788446912544912) (lf 864788446912544912)) (lf 14698569923) (lf 3227943)) (node (node (lf 120409073868947) (lf 1008922871206674472) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816283967642) (lf 5682263784414951669772) (lf 102816283967642) (lf 102816283967642)) (lf 14832853197) (lf 3473755))) (node (node (node (lf 4630814725) (lf 11543863340) (lf 4630814725) (lf 4630814725)) (node (lf 15235113123) (lf 8265006136212335362102) (lf 15235113123) (lf 15235113123)) (node (lf 1630405) (lf 7453250307880231714852) (lf 1630405) (lf 1630405)) (lf 1648378493358686254)) (node (node (lf 1433745) (lf 112159515148364) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 1103496267042521096) (lf 97318390292645) (lf 97318390292645)) (lf 5436465227) (lf 3547567)) (node (node (lf 47832447000599) (lf 112158239719448) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407855654) (lf 1103500667102363686) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1761367) (lf 3309873)) (node (node (lf 121506572230805) (lf 123156845821996) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953575607) (lf 6125012663782550487052) (lf 12953575607) (lf 12953575607)) (lf 14698602703) (lf 3285391))) (node (node (node (lf 1122439) (lf 12886040640) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 954868682172563520) (lf 56628540153895) (lf 56628540153895)) (node (lf 1712265) (lf 7969822193439333613606) (lf 1712265) (lf 1712265)) (lf 15906513073)) (node (node (lf 5435957261) (lf 119855827943514) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 1103512759985618956) (lf 4228259887) (lf 4228259887)) (lf 1712209) (lf 3244303)) (node (node (lf 13745439023113) (lf 100066027552796) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 1103496270263746616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 66526426882133) (lf 3260741)) (node (node (lf 4228112407) (lf 116560715481146) (lf 4228112407) (lf 4228112407)) (node (lf 35737953509409) (lf 5903633724897170210836) (lf 35737953509409) (lf 35737953509409)) (lf 15101272225) (lf 3187075)))) (node (node (node (node (lf 286739) (lf 10470121500) (lf 286739) (lf 286739)) (node (lf 87046201075363972919787536) (lf 117661971955796) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235342531) (lf 6789122477532624715798) (lf 15235342531) (lf 15235342531)) (lf 13208400238163494748198)) (node (node (lf 1400971) (lf 981884783653765174) (lf 1400971) (lf 1400971)) (node (lf 31339370061833) (lf 1008922872817385556) (lf 31339370061833) (lf 31339370061833)) (lf 8634058124478226456714) (lf 8121147447)) (node (node (lf 1812111379) (lf 128652189565034) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605737) (lf 1103472078994309146) (lf 35737416605737) (lf 35737416605737)) (lf 1728595) (lf 3326235)) (node (node (lf 50031738724379) (lf 12885426216) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 6789077433839769534472) (lf 1531963) (lf 1531963)) (lf 190221619118106) (lf 3391829))) (node (node (node (lf 1597587) (lf 112159514787880) (lf 1597587) (lf 1597587)) (node (lf 2617548835) (lf 14630715482) (lf 2617548835) (lf 2617548835)) (node (lf 954875284410613892) (lf 6789140497428692369440) (lf 954875284410613892) (lf 954875284410613892)) (lf 1062978719843958954)) (node (node (lf 7527046280383705464964) (lf 105559961894923) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633859947400709554314) (lf 1103463281693196296) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 114912724033677) (lf 16510730430)) (node (node (lf 117108525670547) (lf 14362001432) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550856883) (lf 1103492970386636836) (lf 12550856883) (lf 12550856883)) (lf 1531272257522516036) (lf 3408169)) (node (node (lf 8043618171440365453450) (lf 119854821228584) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356211759) (lf 6272559594774731063308) (lf 35738356211759) (lf 35738356211759)) (lf 15101304989) (lf 3375461))) (node (node (node (lf 13221568645) (lf 918828891312324652) (lf 13221568645) (lf 13221568645)) (node (lf 55528357437477) (lf 1008906378800791606) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027382921) (lf 7969786163542802956324) (lf 14027382921) (lf 14027382921)) (lf 16040943791)) (node (node (lf 1695883) (lf 1008922874092453972) (lf 1695883) (lf 1695883)) (node (lf 130303739125901) (lf 1103466580496564236) (lf 130303739125901) (lf 130303739125901)) (lf 7449731147) (lf 3227913)) (node (node (lf 84023517438318590189256710) (lf 116556286296088) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107957911) (lf 1103492970789290026) (lf 101717107957911) (lf 101717107957911)) (lf 14564384967) (lf 3473723)) (node (node (lf 121506572181645) (lf 981879284820557868) (lf 121506572181645) (lf 121506572181645)) (node (lf 105015911309471) (lf 7969732107153134878732) (lf 105015911309471) (lf 105015911309471)) (lf 1794207) (lf 3359091))) (node (node (node (lf 1122313) (lf 14630469643) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952419553286) (lf 8265123235300205346880) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 50033081294923) (lf 7969822195638356869162) (lf 50033081294923) (lf 50033081294923)) (lf 1666396739890462770)) (node (node (lf 3288604689) (lf 1053962168901124186) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 1103472078591655956) (lf 7449468971) (lf 7449468971)) (lf 1513262256791060496) (lf 3178773)) (node (node (lf 31338296188951) (lf 117658213859356) (lf 31338296188951) (lf 31338296188951)) (node (lf 1515577) (lf 1103500668712976446) (lf 1515577) (lf 1515577)) (lf 66526426882073) (lf 3227975)) (node (node (lf 1319071) (lf 12483067962) (lf 1319071) (lf 1319071)) (node (lf 106115288670369) (lf 6789122476433113088020) (lf 106115288670369) (lf 106115288670369)) (lf 1013430876934635680) (lf 9060024331)))) (node (node (node (node (lf 1106053) (lf 963856091224653852) (lf 1106053) (lf 1106053)) (node (lf 123708011454623) (lf 14227914836) (lf 123708011454623) (lf 123708011454623)) (node (lf 1613893) (lf 7969741119849947774998) (lf 1613893) (lf 1613893)) (lf 1630363545429098538)) (node (node (lf 80999653353768227677749252) (lf 100064887242806) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 117655798071382) (lf 58827831877675) (lf 58827831877675)) (lf 44535388921925) (lf 2023639)) (node (node (lf 12013707411) (lf 1008892084880637976) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681310224) (lf 1103472079396962336) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 6107619411) (lf 3244321)) (node (node (lf 85232590957989897410068490) (lf 14630469672) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414162721943142426) (lf 6125057697579801018376) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 14832853147) (lf 3359063))) (node (node (node (lf 872488965) (lf 119855827861544) (lf 872488965) (lf 872488965)) (node (lf 11208532131) (lf 15033368672) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106338197510) (lf 7305739403486046912544) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15906726061)) (node (node (lf 253963) (lf 954875280517398604) (lf 253963) (lf 253963)) (node (lf 1417261) (lf 1103472077786349576) (lf 1417261) (lf 1417261)) (lf 130305886822541) (lf 3162371)) (node (node (lf 116558702747794) (lf 983064) (lf 116558702747794) (lf 116558702747794)) (node (lf 12550824083) (lf 1103475378334548006) (lf 12550824083) (lf 12550824083)) (lf 121510599237781) (lf 3244331)) (node (node (lf 18143888236557) (lf 128650914381864) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732417495893935505438) (lf 7231790286609372577804) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 8265136760400524181660) (lf 3539301))) (node (node (node (lf 11074183301) (lf 981879286095626284) (lf 11074183301) (lf 11074183301)) (node (lf 11544076450) (lf 8265006138411358617658) (lf 11544076450) (lf 11544076450)) (node (lf 14564335813) (lf 8781478931584518651940) (lf 14564335813) (lf 14564335813)) (lf 1958125)) (node (node (lf 1433759) (lf 116557561659476) (lf 1433759) (lf 1433759)) (node (lf 792728653582860428) (lf 1103475376589717516) (lf 792728653582860428) (lf 792728653582860428)) (lf 1712335) (lf 3178765)) (node (node (lf 100615985488019) (lf 1053959967663112216) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669479) (lf 1103490772168654896) (lf 135802102669479) (lf 135802102669479)) (lf 14430134423) (lf 3244351)) (node (node (lf 990878240020267148) (lf 117659958689846) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292335) (lf 7453250294686092181516) (lf 12819292335) (lf 12819292335)) (lf 1843297) (lf 3539315))) (node (node (node (lf 79790579942186610048679940) (lf 15033524320) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100066766635142) (lf 8634085138372831739968) (lf 100066766635142) (lf 100066766635142)) (node (lf 99740291179273090748661770) (lf 7674728341350577111096) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2007219)) (node (node (lf 10805715085) (lf 123152013983755) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 1103490770289606676) (lf 11879702699) (lf 11879702699)) (lf 1712335) (lf 3326229)) (node (node (lf 48932092846103) (lf 10469965852) (lf 48932092846103) (lf 48932092846103)) (node (lf 66524279136297) (lf 1103500669115629636) (lf 66524279136297) (lf 66524279136297)) (lf 66526963769369) (lf 3162443)) (node (node (lf 12819095703) (lf 116561118134336) (lf 12819095703) (lf 12819095703)) (node (lf 869299194036617376) (lf 7969732111551181389844) (lf 869299194036617376) (lf 869299194036617376)) (lf 7181492323) (lf 105557411430407))))) (node (node (node (node (node (lf 155653) (lf 119855827861528) (lf 155653) (lf 155653)) (node (lf 35736342732825) (lf 12885737536) (lf 35736342732825) (lf 35736342732825)) (node (lf 5033746499) (lf 7674674278363839266836) (lf 5033746499) (lf 5033746499)) (lf 128658095751330)) (node (node (lf 1138699) (lf 983047) (lf 1138699) (lf 1138699)) (node (lf 22542605918217) (lf 981896877006602316) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410282221763) (lf 8781623057767711047736) (lf 120410282221763) (lf 120410282221763)) (lf 1859763)) (node (node (lf 14026940553) (lf 6845923339) (lf 14026940553) (lf 14026940553)) (node (lf 12819226795) (lf 1103473178237517846) (lf 12819226795) (lf 12819226795)) (lf 15101206733) (lf 3293463)) (node (node (lf 48929945329673) (lf 1008892086491807772) (lf 48929945329673) (lf 48929945329673)) (node (lf 66524279021593) (lf 1103500669920936016) (lf 66524279021593) (lf 66524279021593)) (lf 15101272279) (lf 3178833))) (node (node (node (lf 1204359) (lf 1053928084040663068) (lf 1204359) (lf 1204359)) (node (lf 864779649745649808) (lf 14362116182) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 11953868503918561476612) (lf 7969930271034297679894) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 131407411962059)) (node (node (lf 112710479126669) (lf 1053944576715079738) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204361732267) (lf 123152148234336) (lf 129204361732267) (lf 129204361732267)) (lf 114912724082885) (lf 2007261)) (node (node (lf 12013756563) (lf 123151745089560) (lf 12013756563) (lf 12013756563)) (node (lf 12953460909) (lf 1103473179177041956) (lf 12953460909) (lf 12953460909)) (lf 14698602707) (lf 3195173)) (node (node (lf 120409073885339) (lf 1008906378532012072) (lf 120409073885339) (lf 120409073885339)) (node (lf 104466155454634) (lf 6789194527430081380360) (lf 104466155454634) (lf 104466155454634)) (lf 990912328639266970) (lf 3359067))) (node (node (node (lf 2483134469) (lf 9328967720) (lf 2483134469) (lf 2483134469)) (node (lf 12013854883) (lf 15704457322) (lf 12013854883) (lf 12013854883)) (node (lf 963883583311200390) (lf 6494001601647080685604) (lf 963883583311200390) (lf 963883583311200390)) (lf 61030076833871)) (node (node (lf 1187979) (lf 112159246549068) (lf 1187979) (lf 1187979)) (node (lf 1351106279510458404) (lf 1103489669972656136) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 8707854107422429315212) (lf 3260675)) (node (node (lf 47830433718291) (lf 105561169854488) (lf 47830433718291) (lf 47830433718291)) (node (lf 34638307680295) (lf 1103490771497566246) (lf 34638307680295) (lf 34638307680295)) (lf 9002984002601856041108) (lf 3178801)) (node (node (lf 88521223397517) (lf 116559775957036) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691405471) (lf 8781316788803793485836) (lf 106115691405471) (lf 106115691405471)) (lf 1843415) (lf 3441003))) (node (node (node (lf 188423) (lf 12885426183) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 7896161332227578953792) (lf 56627600613411) (lf 56627600613411)) (node (lf 1613961) (lf 7305739406784581795878) (lf 1613961) (lf 1613961)) (lf 16040730801)) (node (node (lf 1140957193) (lf 1053959969609433174) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 1103492968776024076) (lf 1433647) (lf 1433647)) (lf 1695943) (lf 3326221)) (node (node (lf 963870386419851398) (lf 128650914381848) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 135801968320663) (lf 1103489673193881656) (lf 135801968320663) (lf 135801968320663)) (lf 9076770979996205891734) (lf 3178821)) (node (node (lf 4228128799) (lf 12214796342) (lf 4228128799) (lf 4228128799)) (node (lf 35738356228129) (lf 7674674273965792755724) (lf 35738356228129) (lf 35738356228129)) (lf 15101305041) (lf 3473785)))) (node (node (node (node (lf 155659) (lf 85771235426332) (lf 155659) (lf 155659)) (node (lf 87045020344130017658339344) (lf 13691027532) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15235326147) (lf 7674755343157132083220) (lf 15235326147) (lf 15235326147)) (lf 195719848296484)) (node (node (lf 614411) (lf 837769595577647158) (lf 614411) (lf 614411)) (node (lf 31339370061861) (lf 8265105231896812109908) (lf 31339370061861) (lf 31339370061861)) (lf 129207314768067) (lf 2023543)) (node (node (lf 7674638256168252833928) (lf 128649974824971) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040583343) (lf 1103492969447112726) (lf 16040583343) (lf 16040583343)) (lf 15101206673) (lf 3244315)) (node (node (lf 48932092911641) (lf 94566053412904) (lf 48932092911641) (lf 48932092911641)) (node (lf 1515702) (lf 6789068426640514777096) (lf 1515702) (lf 1515702)) (lf 50033349713947) (lf 3293521))) (node (node (node (lf 1335435) (lf 1138728) (lf 1335435) (lf 1335435)) (node (lf 1008911880453079184) (lf 123159932829786) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14295867589) (lf 7453313352777456877594) (lf 14295867589) (lf 14295867589)) (lf 1071986469458690250)) (node (node (lf 112711552966797) (lf 963875882702389312) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167055019) (lf 128650914381924) (lf 129205167055019) (lf 129205167055019)) (lf 112713566560397) (lf 16577847487)) (node (node (lf 46731190542357) (lf 12885426200) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466419) (lf 1103486373316771876) (lf 1466419) (lf 1466419)) (lf 14698569875) (lf 3260711)) (node (node (lf 6862900449933387776138) (lf 116556286296104) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855786745484361882) (lf 5903624713299868942348) (lf 855786745484361882) (lf 855786745484361882)) (lf 14832853149) (lf 3490139))) (node (node (node (lf 9463472261) (lf 819749699509993516) (lf 9463472261) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 954863184614424630) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277897) (lf 7969759141945038684196) (lf 13356277897) (lf 13356277897)) (lf 13503516619794991923246)) (node (node (lf 1695889) (lf 963886877550231636) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 1103500665089097736) (lf 97318390292621) (lf 97318390292621)) (lf 5436465223) (lf 3383707)) (node (node (lf 47832446984211) (lf 963886874261880856) (lf 47832446984211) (lf 47832446984211)) (node (lf 93696104730989123407855638) (lf 1103478677137915946) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 48934106488855) (lf 3359031)) (node (node (lf 88521223348365) (lf 11543543852) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575599) (lf 6272586616372495335436) (lf 12953575599) (lf 12953575599)) (lf 1794263) (lf 3309935))) (node (node (node (lf 1237127) (lf 14228185172) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 8043744292016778559552) (lf 56628540203047) (lf 56628540203047)) (node (lf 1777801) (lf 8781478932684030279718) (lf 1777801) (lf 1777801)) (lf 1712305)) (node (node (lf 2214731785) (lf 119853479051275) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 1103464382010146836) (lf 7449485359) (lf 7449485359)) (lf 12396644407632502292496) (lf 3260687)) (node (node (lf 31337759301653) (lf 102265050841116) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076626847213796245654) (lf 1103500668310323256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 48934106603545) (lf 3342661)) (node (node (lf 10805829787) (lf 117660227125306) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389105) (lf 6789077440436839301140) (lf 106115691389105) (lf 106115691389105)) (lf 15101206689) (lf 3219847)))) (node (node (node (node (lf 548883) (lf 819740903416971292) (lf 548883) (lf 548883)) (node (lf 87046201075363972785569808) (lf 119860995244116) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 14161633475) (lf 7969714098252183502870) (lf 14161633475) (lf 14161633475)) (lf 1925227)) (node (node (lf 1663115) (lf 1008906381418037302) (lf 1663115) (lf 1663115)) (node (lf 10920724719606218145828) (lf 981902374564741206) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 8634058123378647646346) (lf 7986798679)) (node (node (lf 1812127763) (lf 10469212184) (lf 1812127763) (lf 1812127763)) (node (lf 91880723694654925561987088) (lf 1103483074110750746) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 5839167571) (lf 3440925)) (node (node (lf 50031738740763) (lf 13690830888) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576050203) (lf 7969669054559328321544) (lf 34638576050203) (lf 34638576050203)) (lf 1558295504352788506) (lf 3424597))) (node (node (node (lf 1597603) (lf 116557292929064) (lf 1597603) (lf 1597603)) (node (lf 2885984291) (lf 15033204832) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 6789149504627947126816) (lf 1630279) (lf 1630279)) (lf 1071985919098699946)) (node (node (lf 7527046286980976582794) (lf 1053947875249963072) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8633913991695816810634) (lf 1103464381204840456) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 121510062301325) (lf 991329)) (node (node (lf 117108525670533) (lf 15033171992) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388643) (lf 1103496268921569316) (lf 12282388643) (lf 12282388643)) (lf 1531272257522515988) (lf 3522857)) (node (node (lf 8043618172539877081226) (lf 123152013983784) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638576148527) (lf 6493920523659648335884) (lf 34638576148527) (lf 34638576148527)) (lf 14832804045) (lf 3391845))) (node (node (node (lf 10000375941) (lf 954857688062918700) (lf 10000375941) (lf 10000375941)) (node (lf 10773096719422698307588) (lf 100062404050998) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1777863) (lf 7231952429390097743908) (lf 1777863) (lf 1777863)) (lf 1958095)) (node (node (lf 1302663) (lf 116557293060180) (lf 1302663) (lf 1302663)) (node (lf 97318390243469) (lf 1103469879031496716) (lf 97318390243469) (lf 97318390243469)) (lf 7449731143) (lf 3260681)) (node (node (lf 84023517546404981246148614) (lf 981902372551442456) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091751) (lf 1103483075587145776) (lf 105015777091751) (lf 105015777091751)) (lf 14564384919) (lf 3506491)) (node (node (lf 720662262378037388) (lf 1008900881242652716) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819325111) (lf 6789149493632830849036) (lf 12819325111) (lf 12819325111)) (lf 1761487) (lf 3391859))) (node (node (node (lf 22541129293829) (lf 15033171975) (lf 22541129293829) (lf 22541129293829)) (node (lf 88859811120685952352403462) (lf 981890279936835648) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829174317131) (lf 7969822198936891752496) (lf 58829174317131) (lf 58829174317131)) (lf 2023669)) (node (node (lf 5436088337) (lf 119855828107354) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 1103483073708097556) (lf 4228243495) (lf 4228243495)) (lf 123709085573325) (lf 3195157)) (node (node (lf 48930482233367) (lf 123155772080156) (lf 48930482233367) (lf 48930482233367)) (node (lf 35737953558569) (lf 1103490773510832196) (lf 35737953558569) (lf 35737953558569)) (lf 66526963769429) (lf 3260743)) (node (node (lf 10671579287) (lf 128655343566906) (lf 10671579287) (lf 10671579287)) (node (lf 106115624272048) (lf 7969714097152671875092) (lf 106115624272048) (lf 106115624272048)) (lf 1859683) (lf 9060532235)))) (node (node (node (node (lf 1138821) (lf 981870489734168604) (lf 1138821) (lf 1138821)) (node (lf 106113677893777) (lf 128657088397396) (lf 106113677893777) (lf 106113677893777)) (node (lf 55530505150531) (lf 7453250300183650320406) (lf 55530505150531) (lf 55530505150531)) (lf 1630363545428901930)) (node (node (lf 81000833945388945089052676) (lf 864793392365174842) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 1053959968602800214) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 44535388921869) (lf 2023607)) (node (node (lf 14161191059) (lf 85769960259608) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783085) (lf 1103483074513403936) (lf 106114751783085) (lf 106114751783085)) (lf 14430150867) (lf 3277089)) (node (node (lf 102815008792731) (lf 15033172008) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276715) (lf 6493992579054663139336) (lf 105015911276715) (lf 105015911276715)) (lf 121510733373595) (lf 3424599))) (node (node (node (lf 1409359877) (lf 119856096297000) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 835684) (lf 11476967587) (lf 11476967587)) (node (lf 12027736550504384708614) (lf 7453313356075991760928) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1941709)) (node (node (lf 385055) (lf 963882479503720524) (lf 385055) (lf 385055)) (node (lf 26941055131685) (lf 1103473177297993736) (lf 26941055131685) (lf 26941055131685)) (lf 8707854109071898132676) (lf 3187075)) (node (node (lf 116558232961156) (lf 954865381221548056) (lf 116558232961156) (lf 116558232961156)) (node (lf 1499191) (lf 1103478676869480486) (lf 1499191) (lf 1499191)) (lf 119311307415701) (lf 3309867)) (node (node (lf 15944730714125) (lf 100067101294636) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732417495893667069982) (lf 7305577262904345001996) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 15101288663) (lf 3359079))) (node (node (node (lf 13221666949) (lf 1008900883859898412) (lf 13221666949) (lf 13221666949)) (node (lf 94569074278532) (lf 7896161328929044070458) (lf 94569074278532) (lf 94569074278532)) (node (lf 1712325) (lf 6789167522324991524902) (lf 1712325) (lf 1712325)) (lf 16040960209)) (node (node (lf 1695903) (lf 981902375571374166) (lf 1695903) (lf 1695903)) (node (lf 1062946280693907620) (lf 1103478675124649996) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 16040730831) (lf 3195149)) (node (node (lf 118209782145171) (lf 117655797940248) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841239) (lf 1103492971191943216) (lf 105015642841239) (lf 105015642841239)) (lf 118211661586583) (lf 3277119)) (node (node (lf 990879889489035404) (lf 123157516910646) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12819292319) (lf 7969759128750899150860) (lf 12819292319) (lf 12819292319)) (lf 6510288977) (lf 3252619))) (node (node (node (lf 9739988966106397196292) (lf 819211) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 100067236438150) (lf 1008911877701107776) (lf 100067236438150) (lf 100067236438150)) (node (lf 99740291233317385788735498) (lf 7969876246530466807864) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023651)) (node (node (lf 11879456909) (lf 123154631262304) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 1103496267847827476) (lf 11879702695) (lf 11879702695)) (lf 15101206735) (lf 3162391)) (node (node (lf 18143619751945) (lf 7084369465202851627036) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524279136281) (lf 1103512763743715396) (lf 66524279136281) (lf 66524279136281)) (lf 12691792317210438565912) (lf 3195211)) (node (node (lf 1302679) (lf 117660629778496) (lf 1302679) (lf 1302679)) (node (lf 106115221553312) (lf 8781388850795878055956) (lf 106115221553312) (lf 106115221553312)) (lf 6913024067) (lf 105562444922904))))) (node (node (node (node (node (lf 286725) (lf 9060515864) (lf 286725) (lf 286725)) (node (lf 53328528777241) (lf 128655746220096) (lf 53328528777241) (lf 53328528777241)) (node (lf 13356277955) (lf 7969822183543728963604) (lf 13356277955) (lf 13356277955)) (lf 195719848542276)) (node (node (lf 106507) (lf 1106040) (lf 106507) (lf 106507)) (node (lf 31339370061863) (lf 1008918473428697164) (lf 31339370061863) (lf 31339370061863)) (lf 129206375243971) (lf 1728691)) (node (node (lf 11879587985) (lf 128651921014884) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 1103478675795738646) (lf 16040452267) (lf 16040452267)) (lf 123709085556881) (lf 3326231)) (node (node (lf 48932092846101) (lf 837764092583575592) (lf 48932092846101) (lf 48932092846101)) (node (lf 12886417590) (lf 5460866824533992112136) (lf 12886417590) (lf 12886417590)) (lf 15101272277) (lf 3211601))) (node (node (node (lf 1335431) (lf 85771236081692) (lf 1335431) (lf 1335431)) (node (lf 1008894837821505680) (lf 14362132566) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 11953940561512599404548) (lf 6789122479731647971354) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 131407411962027)) (node (node (lf 112711552868493) (lf 102263910498362) (lf 112711552868493) (lf 112711552868493)) (node (lf 102815948431523) (lf 1053965465221365856) (lf 102815948431523) (lf 102815948431523)) (lf 121510062301387) (lf 1941725)) (node (node (lf 14161240211) (lf 11543085080) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 1103475378200330276) (lf 11879686289) (lf 11879686289)) (lf 14430134467) (lf 3162407)) (node (node (lf 102815008776339) (lf 112158239719464) (lf 102815008776339) (lf 102815008776339)) (node (lf 104466155454618) (lf 7969822176946659196936) (lf 104466155454618) (lf 104466155454618)) (lf 15101305051) (lf 3391835))) (node (node (node (lf 4630618117) (lf 128652189450280) (lf 4630618117) (lf 4630618117)) (node (lf 15235080355) (lf 7822284278442500816950) (lf 15235080355) (lf 15235080355)) (node (lf 14027382981) (lf 6789149506826970382372) (lf 14027382981) (lf 14027382981)) (lf 13503516619794991923246)) (node (node (lf 1187975) (lf 1053954472319729740) (lf 1187975) (lf 1187975)) (node (lf 1351104630041640972) (lf 1103490769484300296) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 8707854109071898083468) (lf 3318163)) (node (node (lf 30238650343447) (lf 963882476215304216) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638307581975) (lf 1103492970520854566) (lf 34638307581975) (lf 34638307581975)) (lf 9003002017000365523092) (lf 3244337)) (node (node (lf 121506840682651) (lf 117659287601196) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953575611) (lf 5682272791614206427148) (lf 12953575611) (lf 12953575611)) (lf 1843407) (lf 3457387))) (node (node (node (lf 319495) (lf 12886007872) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 8043735284817523802176) (lf 30239724216359) (lf 30239724216359)) (node (lf 1777873) (lf 7453313359374526644262) (lf 1777873) (lf 1777873)) (lf 1941713)) (node (node (lf 2214731789) (lf 117657073287254) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 1103496267310956556) (lf 3288719403) (lf 3288719403)) (lf 16040714439) (lf 3162383)) (node (node (lf 7896026205551422750854) (lf 10469310492) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7010591510958326464662) (lf 1103490772705525816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1777753) (lf 3195205)) (node (node (lf 2080595991) (lf 105565599039546) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 7969822179145682452492) (lf 35738356162593) (lf 35738356162593)) (lf 15101304993) (lf 3506553)))) (node (node (node (node (lf 286731) (lf 774704907143184412) (lf 286731) (lf 286731)) (node (lf 87046200935750735069642768) (lf 128656551526476) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624729795) (lf 7969930269934786052116) (lf 13624729795) (lf 13624729795)) (lf 61029808136231)) (node (node (lf 1155211) (lf 864791193341919286) (lf 1155211) (lf 1155211)) (node (lf 26940786647049) (lf 963886876543598676) (lf 26940786647049) (lf 26940786647049)) (lf 8043708269824413548682) (lf 8121147495)) (node (node (lf 1204243) (lf 8053899275) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651750) (lf 1103496267982045206) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1712273) (lf 3277083)) (node (node (lf 48932092846089) (lf 12214255656) (lf 48932092846089) (lf 48932092846089)) (node (lf 12886417590) (lf 7969660047360073564168) (lf 12886417590) (lf 12886417590)) (lf 190221619183690) (lf 3342673))) (node (node (node (lf 1597579) (lf 100059182333963) (lf 1597579) (lf 1597579)) (node (lf 1008911880453062800) (lf 14630551642) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14295801989) (lf 7674674281662374150170) (lf 14295801989) (lf 14295801989)) (lf 1071986469458690218)) (node (node (lf 6346382602072256233604) (lf 981890281211904064) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129205167022243) (lf 128650914381926) (lf 129205167022243) (lf 129205167022243)) (lf 121509793849485) (lf 2023615)) (node (node (lf 10182728842672787832836) (lf 13690830872) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3959873587) (lf 1103489671851704356) (lf 3959873587) (lf 3959873587)) (lf 1744981) (lf 3309863)) (node (node (lf 8043492070650799079562) (lf 1008923970718318632) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564735) (lf 6051198665889813790732) (lf 1564735) (lf 1564735)) (lf 15101305045) (lf 3318163))) (node (node (node (lf 10000343173) (lf 837764098019508268) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 963870383869182006) (lf 1351717) (lf 1351717)) (node (lf 14564335815) (lf 6789194542823244169252) (lf 14564335815) (lf 14564335815)) (lf 1958123)) (node (node (lf 1302667) (lf 981901276059746388) (lf 1302667) (lf 1302667)) (node (lf 95119232770189) (lf 1103512759717183496) (lf 95119232770189) (lf 95119232770189)) (lf 7449747535) (lf 3178761)) (node (node (lf 47832447049751) (lf 981901273039798296) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104703966975552176150) (lf 1103483075184492586) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 47834326425623) (lf 3522871)) (node (node (lf 121506840682645) (lf 11543560236) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953575583) (lf 6789095450437302304780) (lf 12953575583) (lf 12953575583)) (lf 14698602655) (lf 3342703))) (node (node (node (lf 1368199) (lf 14228217940) (lf 1368199) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 8265105220901695832128) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 972891882010476680) (lf 7969786166841337839658) (lf 972891882010476680) (lf 972891882010476680)) (lf 130857723101360)) (node (node (lf 3288473609) (lf 119855827959898) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 1103466581033435156) (lf 3154468903) (lf 3154468903)) (lf 1513254010252525584) (lf 3293455)) (node (node (lf 48929945346069) (lf 105563585773596) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651826838) (lf 1103512762938409016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 66526963769431) (lf 3162439)) (node (node (lf 10805829783) (lf 119859250413626) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389089) (lf 7969669061156398088212) (lf 106115691389089) (lf 106115691389089)) (lf 123709890961569) (lf 3416479)))) (node (node (node (node (lf 548899) (lf 918820094950866972) (lf 548899) (lf 548899)) (node (lf 106113677910173) (lf 123159530176596) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235375299) (lf 7231862349700968775702) (lf 15235375299) (lf 15235375299)) (lf 61030076604459)) (node (node (lf 1155085) (lf 100062269456395) (lf 1155085) (lf 1155085)) (node (lf 10920724715757726105608) (lf 1008923970986836054) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 8634058124478159274122) (lf 7986798647)) (node (node (lf 10134659219) (lf 954848888546885656) (lf 10134659219) (lf 10134659219)) (node (lf 11215841098488869093392) (lf 1103492969715548186) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6107603027) (lf 3178785)) (node (node (lf 85231410240267290920763402) (lf 14227767336) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814629418) (lf 6789122469836043321352) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1558295504352788506) (lf 3473749))) (node (node (node (lf 7158066364012550996100) (lf 116553870016523) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 15033221216) (lf 2886000675) (lf 2886000675)) (node (lf 56630687883331) (lf 7674593220167616217120) (lf 56630687883331) (lf 56630687883331)) (lf 1941739)) (node (node (lf 253969) (lf 105562445381696) (lf 253969) (lf 253969)) (node (lf 8633913990596238000266) (lf 1103466580228128776) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 130306155323533) (lf 991297)) (node (node (lf 85771907383428) (lf 819224) (lf 85771907383428) (lf 85771907383428)) (node (lf 12282388627) (lf 1103500666968145956) (lf 12282388627) (lf 12282388627)) (lf 12544182333624451366932) (lf 3162411)) (node (node (lf 1286173) (lf 123153356161064) (lf 1286173) (lf 1286173)) (node (lf 96111964126363120197550110) (lf 6789068428839538032652) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 14832803997) (lf 3424613))) (node (node (node (lf 11074117765) (lf 963864887317676076) (lf 11074117765) (lf 11074117765)) (node (lf 88255274378863047984037892) (lf 100063612026934) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564253833) (lf 7305739405685070168100) (lf 14564253833) (lf 14564253833)) (lf 1958063)) (node (node (lf 1433735) (lf 116557293076564) (lf 1433735) (lf 1433735)) (node (lf 130304007577741) (lf 1103472078054785036) (lf 130304007577741) (lf 130304007577741)) (lf 14027448523) (lf 3293449)) (node (node (lf 84023517546408279848181766) (lf 1008923970718318616) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015777091735) (lf 1103486374122078256) (lf 105015777091735) (lf 105015777091735)) (lf 119311441649815) (lf 3522875)) (node (node (lf 990879889489084564) (lf 105565330604086) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12819325103) (lf 6789167508031340363788) (lf 12819325103) (lf 12819325103)) (lf 1761439) (lf 3424627))) (node (node (node (lf 22541666164741) (lf 15033491552) (lf 22541666164741) (lf 22541666164741)) (node (lf 819750800901554310) (lf 1008911876358930496) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979623499) (lf 7969849224932702535736) (lf 58829979623499) (lf 58829979623499)) (lf 2007267)) (node (node (lf 5436219409) (lf 119856096542810) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 1103486372243030036) (lf 7449468967) (lf 7449468967)) (lf 14027448525) (lf 3227925)) (node (node (lf 31337759301641) (lf 10469802012) (lf 31337759301641) (lf 31337759301641)) (node (lf 66524816023607) (lf 1103492972534120516) (lf 66524816023607) (lf 66524816023607)) (lf 53332287332377) (lf 3293511)) (node (node (lf 12819095707) (lf 12483231802) (lf 12819095707) (lf 12819095707)) (node (lf 106115624272032) (lf 6125057704176870785044) (lf 106115624272032) (lf 106115624272032)) (lf 6913040483) (lf 1105944)))) (node (node (node (node (lf 1204357) (lf 981870490002604060) (lf 1204357) (lf 1204357)) (node (lf 123705863938193) (lf 14228062292) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042021443) (lf 7453313350578433622038) (lf 55531042021443) (lf 55531042021443)) (lf 1630361895557480490)) (node (node (lf 81000834017446539126980612) (lf 918836587893719098) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 1008926170010091610) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 42336231399437) (lf 16577650871)) (node (node (lf 10403111059) (lf 327704) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 1103489671583268896) (lf 11879702701) (lf 11879702701)) (lf 14698586323) (lf 3293473)) (node (node (lf 120407194837147) (lf 819240) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911276699) (lf 6789140484234552836104) (lf 105015911276699) (lf 105015911276699)) (lf 14698569931) (lf 3178841))) (node (node (node (lf 2483101701) (lf 123154631229480) (lf 2483101701) (lf 2483101701)) (node (lf 12013838499) (lf 15704342628) (lf 12013838499) (lf 12013838499)) (node (lf 12027736550504854511622) (lf 7969822190140798730272) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1941677)) (node (node (lf 647199) (lf 981896878013235276) (lf 647199) (lf 647199)) (node (lf 26941055131661) (lf 1103478674856214536) (lf 26941055131661) (lf 26941055131661)) (lf 8117504253868195217548) (lf 3195139)) (node (node (lf 954848892909928580) (lf 963872580610506776) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638441930791) (lf 1103483074916057126) (lf 34638441930791) (lf 34638441930791)) (lf 121510330671253) (lf 3326251)) (node (node (lf 18143888187405) (lf 102266124582956) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732412989545260630046) (lf 7453151215494289850380) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15101288655) (lf 3408231))) (node (node (node (lf 13221798021) (lf 94567060521004) (lf 13221798021) (lf 13221798021)) (node (lf 11074289796) (lf 1008908577824047162) (lf 11074289796) (lf 11074289796)) (node (lf 14027366537) (lf 6789194543922755797030) (lf 14027366537) (lf 14027366537)) (lf 16040960177)) (node (node (lf 1695919) (lf 117656804687958) (lf 1695919) (lf 1695919)) (node (lf 1062946280693907596) (lf 1103483073171226636) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 13893198023) (lf 3244301)) (node (node (lf 819742003734659206) (lf 119854821228568) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 100617327796375) (lf 1103496269726875696) (lf 100617327796375) (lf 100617327796375)) (lf 16577650887) (lf 3309887)) (node (node (lf 1302559) (lf 12214632502) (lf 1302559) (lf 1302559)) (node (lf 7084410014100092207262) (lf 7969786150348663422988) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 53332287299617) (lf 3375481))) (node (node (node (lf 9740061023700435124228) (lf 1138788) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 819750800901554310) (lf 105559962189888) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113813212455107) (lf 8781532985775163473976) (lf 113813212455107) (lf 113813212455107)) (lf 2023635)) (node (node (lf 14026940557) (lf 123152148201483) (lf 14026940557) (lf 14026940557)) (node (lf 12819243183) (lf 1103500665894404116) (lf 12819243183) (lf 12819243183)) (lf 15101206733) (lf 3211543)) (node (node (lf 31338296188949) (lf 7896071240443822080028) (lf 31338296188949) (lf 31338296188949)) (node (lf 35737953443865) (lf 1103500669249847366) (lf 35737953443865) (lf 35737953443865)) (lf 12691900403601495457816) (lf 3244363)) (node (node (lf 1564831) (lf 119859653066816) (lf 1564831) (lf 1564831)) (node (lf 1597507) (lf 6789149498030877360148) (lf 1597507) (lf 1597507)) (lf 6913024035) (lf 112159246352408))))))
set_option maxRecDepth 524288 in
private def p31007 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ca6f6c09103f237726f5c23b1bd30c2c13cc06f04f1379e0f780e09bcb00d421947398e720a8264bc093192d1bb626d866e81871bb40614de3809a01ac6964de180a2329a6efc051199d136608584d901c137760858ddb89b60382041c0270042020a6ecc727013d37566ea815e9baf01b40b08dd5803e343237cc7cb0df1374e1f3820c9ba30f841164dcf8116359269cc76f0d9d1b9e0618d390dcd1b1e031808d0d8e36da3f7c0630fdd37362028daa9a97352c0614d1785de345a6e5c7710efb1fb43be4dc981260bec0704493812a124a6e3c06301861b9c3f586cf00fe001c6d24dc5864e03826a6c107044d1dce0618d4d02a51bae06186e70dd61fac3ee86cf0ee601f40048438892f025424b4dc380de0bf40704dc19ad6084a6dec1e9011236f26dfc3470e5d36f608a8dbb868e3592377c60f0ddd36e601d809e8ddf030c37787af0f9a192a3f7c2890fdd36de2658063080a10ea6dac06308751fbe3f78d169b6336c4061474b8f5e1d2c18d4d1f9a3e030a6d9c50901c136c63758d6900fd1bc637880c29b5f018c0b881529b5b0f841954dab8c2e11f21d8c3b1041936a66b487889aff05c46bf4da78dce030a6d2cd1904e11fbe662831a8fab1fbc3ea86729b4708f41714da180c60a1401f807a9b3f0c941fc4d9d9ad21d1a6cdc17101da0a24174872e9a570f9c18d472f80c635543d7872f04de004c0038d2a9aab018c36b87051aa9352e6a582728ebb1f2c3ae4d31818634c41094d9985760caa6cbcd4f0e1934d600c80c31a6a1afa39ec7af0e79365603681fd0aaa05823b4c7dd0ed1364e11e82de9b23045c68d47798ec21de2393c7270185363e02b82cf1b1b08f412c46e98dd2030a69bc395018634dc0cb4d8b807a018c07681b900fa1bd40974d899ad6083213bc23b04ed361e03180e5013601f46c2cd690dbd360e08a8150853b0e5414e4d8181160a726bfc06301da078c10681511a9e1c6a6bec06b009e34326bdc78f0ec21b926bcc0fd05aa0caa6afc08f01fa0b546af47a78fde1e9a6bbc6ef01851e4e3f787929aeb08841fc4d738a0a19ba688c0fb1a211bd637a87ed0da135c626e80e08d9303e43644d1b80da07ec68d4739818634d439c47378fd61cda6b7c1ff01c135b611b860f04e91cae3ee872a9ad71c6c6b4c7dd0da5359e0b8820c9acb01940618d4d02b11d463f887509ac704242f8822c8dbb1fb436e4d618c1234863398d210f65357e02b80ae9abb1fb439c4d4b9a961caa380c0670e01350e0f081bb01860274393c6e70fd61b6a364c08f009a02ba363c77901861b2437846bd8e4e1cbc35e86c70d9e1ddc6a14d5b8dd6030a6a1cd4300fd35663ee87729aaf1cbc3d787768e0308dc13846c380ca03bc149817701861b9c37586bd0d861b3c3808d5580f600140a84d53809e020a6a8c09509ae03826a4cd490185353e3ee87009a9b1c046a5c7dd0dd535263768cb902a1351e06186ef06323516363874a9a87002421d4d11811e073468846fd8fd61bf26a0c065007e03b40b88d3f80f6344e0618d130d9d09de184806f06aa09da387c7cb0e1d349e69387269a7b079c0a84d3b8fd61c9a385c7ed0e1534e635e878509dd1dbe3f5876e9a6f1c2c69ac7ed0dd134ce38b820e9a3f347c3774d319a261c5a0d8c091036134be064832a9a5b03e4041472d822e057a381c7030f961cb2695c15100f634a637e8d278fd61b3a692c7191a471fb437a4d218fe21f4a131c09304c532ce04a8cb29a3f09bc68ec6c70e5d1f0e3f787c29a370d5c0af4d198e5e030c36386ee84c70c1415a425b84b6008413141b5812206d268bc23704dd06d608f81b49a2b0c5406187451a271fac3734d1180aa02ba687c2870c21343608080829a1702440da474f8d1610b42da85408d971b2c3a74247848a091c3444d09814a131a683ccb5006d1d363f8874c9a0b145c29a434d82960d323ebc7d70ce5340e284866e8f2b1f8c3ca47ad8b8e33b23d2c6550d651b3636687a50b1d0e662c883990eab1eb43d887549a031e4467fc7f10f4933f6083832a99f719d43544cf9844217ca67bc59119eb19cc3d487e30fad1e6e3f8879a99e70e9c1d48339056533c6673868899df0fe4676c32906420382675c51b0b2133a633183f899cf00c4019860499cb16e4052821f03b1338e12583070565338634c85710296154266fc6771931337618282b099b70c0c1594cd98a2a14ca66bc23f047a0eaa66ac3a70756024c11e83050565334e1e383a699a315842ac8128999f01ac0818082999b046c09b4c9d881e3272665c09509be103c24b4cc9822e04da663c1370062097a662c7270fd61d12661c4e503fa15842ec47598fd61d62660c0cd01ba089a65fccab196e159265ec009000a0004266854d0872054c65dc77519731f2c3814cb78d3632aa65ac23f04821a22659c4e1092d32c627480e0995f16c42614cad89b632ae0f985d8995304040f78226994f0404652c06b0105328e08b8138845f16c42634229845e03241144ca18c821aa264fc4ed0ede1fac3c24c9d812a137c2474c9b8bca1aa2252c0950812129426b848e993316e43544c97860e0ad264ac2430561324e23b861c8f6b1fbc3da4c918c82323e2d886a88a1b11dc2ca44f989f214340704c8d824e06ba645c5210a4600da644c243060609fa643c51b0b1d) (ReplayFast.packedGroup 6 0xefe1ca83be9dc7124c24b8409045d3b8602d825e9dbf1b743b84edd88763b6e69c807e9db313940f685591d82168410f85d89bb707cc0848dda8faf010c03280e71dae1f5c37e86da9daf06fc04d4ed585d60f9c1db4ed385d60f9c6bb875f076d3b46074849f008e027a767c5b303b93b36020843b1d9734e403e4ec9809a02c2763c0910b8e17040708025035d3b160fa811f03593b0e32084c49d8316846464ebf8d361aca72bc09b1cae083a75ec1f502bd3aee0f5834702a13ae608c81ed038606b275bc0eb008e128404f4d1f8112019c17a81e91a3d3ad601f807e9c23180c7084eb380661112758c6050d113abe32f86a89d5b041c68881cd00aa0b5c05881411d5716d4754c68b0d513a9e04781da882716dc3544411882610443444ea58ef210e269bc08b05e234da39cc08b05e20e5439c4ea38b6212f26c1c3471b061c0c13744b785ae12da750c2ff06553a7e17f810707e20caa74ec2331b42349e693826e9d3713942224e998056057a74bc5ed04593a5601881369d2700ec2508e9180fa3a3e6c2809c9d1b01f436c8e8b8f1e13c2744c6690d513a1e0fe815e9d0b12842774e838c6e1aa2740cd1b1cff007c6524d338dfa34ca73ec1fb05fe0fb41ab83de9cf718dc73cc64f0c61379e0368de69cef036c112466b8cd61aa273ac2f31ab539ce0ff83de9ce30e540f481969cdf0ccc1d54e6d8c7e0b821e2c3c501c139ae17f81ff1bb939a631e8c98996307fc6584e678b0614743a74e658bbe13b2731c4010871398632880e09cbf152c0b04e5d8c7a1aa272dc11702cd39663b086469caf1b7438c4e5586c60d743444cb1861a32c2729c6f70dbd394631b86329c9f1c240cc4e4d9ad201f2725c4a1013939262ef820e9c8f054c65c80189c8b07447204e4381f60892720c6670d5138fe07f81d3096a02c271ece2d04dd38ee3d886f10d9e1de403f8e39801210e23abc7b11a6519ce3ab86729c6f14c40984e358df20062719c407088938c665a82609c5f35a403f4df181de37c2716c33d070d38ae200843a9c530fbc1c344b7896e02ca713c63b05b938961c983e107bd388e369807a9c4303fc25980b29c3f18ec16f4dab9b561b5a206c1d10d51102e206840b0d11387602b82d9097602ca704c07b1a5234f26fbc4bb0d5137c626784ee9bb30b643544dcd809e32926dec13d1b7316dc0ec4db59b3605826d7c051194936ae6a283169b4f05c469e4da580aa38226cdc69f06d10dbe019816086cf0d9c340836e9aaf355c21d4d8b810e37626c3c0671b49352e0338d4a9a87039c6a14d6d851237da6a9c0f709dd1b1e26886c68fdf0ba43f746bd80d21af26a0c1e31a810a76045829c9a5703c42764cc785d634aa3f8c08d1b551fb60468dcc8fd70bd46de47e380d235b23eec1131b151f6e0438d868fb3016c66347d783c637c226cc07109b11f4e0f18dae8fa3078c6cd47cf899a36d23e6c0871b7101fe031807e80f7018c03d407d80c601f2040c0630101065e044819684df019c137409f810e027a14fc08b053d06660448198833702240cd443d80d210f221dc0690875026e043809a88f7023423d443980d210e2220c069088110fe034843e84eb019c13a427180ce09c2139c06704e50566032815882a701940a9415580ca05520abc06502ad0546032815088f3023423c409d810e0272150c08b054111f6046847c8f9701b46a947c98fc61f5a3cec7e30f391ede3f187b68d831f7436047a18fba1e8237bc7dd0ded1ec63f58da68d771fac35d477b8fd61f223b1c7eb0ef51d5e3b187568e871d8c3a147358ec61cd23ccc7b10f311f1e3e887c68f071f443c147b98fa21ee2362c7f10d8908e63f882388f831fc43e047bd8fe21ef23b0c7610f9d1e3e3b0878e8edb1d843b647af8f5e1f323d1c7cb0f451c763e5871c8d7f1fb435f47678fda1d9a392c7ed0e4919ce3ed86728e471f6433946c58fa619ca11cc7230471006636280188d831b0400c46bf8d7e006235dc6bb0031362607680631b11386e1ca81e905e20eda70cc3050c9e0f1c15c4d1780ce345a69ec11500ca34f2709c1e11c25338e0498ce299b7024c66d4cdd81263372666c05b1999123e04a848e8167023c0594491812a124224ac095092909fe037827e84f701bc13d427d80de09f215cc09305710ac604982b08567024c15942b581260ad264ac09319290ade04982b68a871a2c2a1415f80da057a0b2c06d02c9059e03681668163023c05840af811e02ba05ac08f0169058e036816282c301b40b045498d1615222a2c68b0a89150634585408a8f1a2c2a34c8d812232320d7c091035d06b604881ac836702440d94c8980de3222704c1cd1c1134360368d0c9c2f062c1074d899b1201ea70ac1ef0e5b01b43964e138112044c0dc81969c23180401b4e0f8c721aa2369c6d30fba1d1c18d47418fa21d02706c055026d382e1448d2a9c1303ec04780b1015e32441134e0780da07bc0af4e058c820b72701c2eb01e60f9c18a4d2d809a01b46964dd580da07bc6ea4d0d809a3432700c6410979360e0f48067068e360a656c5ed195937fe0f985eb044d37f617583189bf717ac114444580e211126fcc53b02811d7e3d7875e9bef03bc0bb872e9beb0d0c39747818ec21e02384c7eb0e1137ce04380e90586011404d4df1822205a40a84def8066)) (q (ReplayFast.packedGroup 6 0x190405682de8f37007c6f7479184a60c4c164475398ba319c30b8c6c87333e141a0c38d0682229c44680d1005a09fc418837b073209ac4514399909e023c00e8093005a31745ea82c104ba311a1cbc7910f3615421a0c80d065e1fa41c68e99012a023c049886107321a2c43788f7102a232c5eb8913053611dc60e8bdb18e20d0404c8397104e1d4c2db86a90f8e3e4a40ac5b50d1639721ccc7e911b6205440c8861101a0e3474c8095011e18f428084c30b5616e447b882703260e645eb891287330cbc0498091053630ac60883410731206604a80910a26145c77388f6902b3a641c687e9101a205442488cb11b62184017801d005a242c219825d0842094c62a8c170686312240ac0d1101f00b413f480d91361fa640786b5109a1fa440a8895101a1704449480d8326023c049809117ae226414d8bcd01323e8444847e99d320e3440786b50fd2213440c88210b5e203240cc86f0d16213440c86a90b6a20ca40cc86f0c6e18f440f47e99d320e3440786b5109a02540488bcb1032209441e8bd712060a6c3f4819311d2169433c86a9011e00bc00e80930c7a23f421988c3084202645ec483d871a3a642e08f9910672f5c40fc833103e23cc14d883c9067024c04888c11066231c14d8c2a903f0344047802d0122026440f482581a2023c016809111a63e642e088bb11a202640c9881f84fe2f1a40cc38d104220367cc85c11032207c406882517af18dc73c480d812a024c14d880c97970e3440786b5109a02540498bf10b4e16c45e5829b17ae207c40c880d88ee20346384bd78536024c048883d118230ac419c37b106520f604a808f012602645ed8bd708ee0dec41e4bcb901e1ad44268bf10b62169c3538c2c978f2f3c5e38343179530b66168e7911e530b61c68e79118e30b41bd884697e31a9c1c6882117e216ac47481930fd239e448147e98126024414d87e918552fc61c687e91042230c04c88d3011e00bc00e88fd086610845f0485d88421c8e39187990a65214e047802b003a024409e81da909b3e5443d483f8b72130a414c26b1851203e426838d101e0dec414480f907e203c35a8fa310a5216e5f98bf103762eda429c6b510ba214c61681930b82216a616c095011e02445e78c2d093a142c6174fa390ba3e862d88f998c7a3e6241fcf95107d3e7e2c385409f0b023c04983251f093e5604780911f293e762d7858111653e6e3d78d76918320640c988c090ff20b4129887e9f330254047850509853e5e1298f7e91e723cc4124f958b6608840ec4f8f88ee163a437c095012216a47c7481390261fe4096886e869b1a641a64c4b88ee312a7c9c63d0c6e242c46589131f2317e414d8dbd88ee187a0eac08f005600740488dbd03a93e3e28f85a49f1b1a9c0ec4f8b8a36143274cc0cf1d313e26047801d012600b47c3c25f05c13e1631f82de9f071ee43034f8184a63c6a7bfc5f90c1123ce0c988f29cf302540498e78907f1ad442e47e986f620fa365c6cb0fd120361bd880c9efb00ec03e8d850f993dee327866e9ef30c0c7bbc24304f13dd669481509ee70bf47b34f7180b202ca7b7c751072d3db6124824b0d113dae344824b07553da604582e71aed3d9e11d82789ecb134420284411b9611f27b1c10707e60caa7b0c4d3080a183c2204f5f8c1e10fa7aec1150ee5314607780f118a13d6e0bc81569eb303f416680b29eaf07dc1d081ac9eab041c7a9c1f101c13d460838f4f83e603827a6c2fb05963d2e11e82b09e9307c417f83f107bd3d1e79a80e101220eaa7a2c49d09362eea765cecb08713d0e5e1817917513d0631a8639091d3cfe08480fb178138b61f78e2c9e7b00ec24e809c9b2f044c0b58d969e77016c09e4f3983ce04540cb4f3785fe0f7a71bc0491c6d3cd6049830501c11bd629886f500f93cce092839f0b9a342a798c111022a2eaa37ac6f502611dce03287729b2f079c0cb8d9702a53cbe02f80369e5b0c8c32080a705bd3cae1738235057a0a7a794c1f5023e059a793c1f707420c141ef4f2587423372791c2d701fa02ca790c3c106660e9278fc5b9015a077278ec3fd1cd617ca78dc5f70c113c6628a85690a693c5e3de87b29e2b1ed43044d618bee3582789c5af0d513c462d78540828304640d6413b8282007c09d4f0f8a3e1d3a786c5bf09213c2e28f85409e131edc3e24f078c761aa2782c0ff01653c0e3d5878309453bde2d4851f0a8537163c987b50c0e19c4299490d8a3e151a482c69f06d5151628e854491ff142c2f948f18f8e187a459c51d0a851fd611083f68c3b1d9c3c345978c3a165a2f2c31f1b89165e2cb85e5121a1eaa2f2cef711fe171c2e485970f561f1c48287f5010a17943378ced11e222ca30ec5970f561f1c30e45979dee165c47f490f8cae0382478c6b7121d238e10f821901c1165e044808d0b82171447888e30a36165a780c2ab0c5d3bfe15583a49dfb0c943374efb847a0aca77cc08d01163bca77bc6b5121d3bd635783a6921b1f1c3fa8085120a243433a890f0d6e1ad445988ff0c3a1acc0ff83cd09f2171c676866e8c3b023404586430c9e1872486c7c70d522416046808b0c6e24144868ef38bf2187a778c63f0d51187630e890c9ddf145c2ca4eed80ce1ddc6ac8d1d1ab6003c1384eeb811a134c3d84ee9811e03ec0704ee78b561692772c0590161) (ReplayFast.packedGroup 6 0xccc418506386660f441d250618b523aa282fc5a90a3e017c02d8546a0bb3f9414a4efd8c7e3bf282dc51515292a0655486b9150141662848d098b72342253bc6b50d6e29da6e2c4211b8941162108bfda08a1e5c2994bf9819a037c1954bf797ee2ff43078bf8a0af00c4159505581f602ba829c2991de5414621086068f8b1f143db8f811339413e1be892ca09b3e044d1504b8aea28da824c1071cee0caa823c687075941163dc882489470264251504386660f041d3504180ae02c281fc6b50d6e2602555caab14f71ad453d4a8994c61ae4544501789ae405a81ec4d7092140ee2108cd8a073103c26f8490a06f219c35b8886a06b0e940fb81aea063032481850338d361a22818c1af019a00cc24b502f8f8a1edc41247558eaa0e6a555ca830d722aaa816d02d0d6a1adc500502d94761ae4504502b948a40a635b8a06a04f008c12f502587222caa811c5e50cdd407e2718307203d40864488594a03f0ae401a8496a03b07d480dc11f035d340628b8eef1a0214ca80cc0f70dcd23c647887aaa02f138c337501586460b8a809c7c90f8a187a808c7c90f89403e0f68224a01b07b40704a7b8d6e29ea535c6b90d6a29aa805c24306060ae2804c119027d25362b7894ca00f07b411550058aea15a451550038aea15dc49d490b81e2242a72bc0e71cad34de0f48d368e7307a439c500181e23f4a7c3c6a31f0d30760788c1c97e30a2c5f848cb810e232a7ffc0f70635385e0768e169ffb07fc79943bf85e20efa763c1f91d8d360e17a8d829d67139c7594d6d85d235b26a9c4cf1aa51b1e07886c68fdf03bc3f74ffb8d0a0e9a7ccc0451f3120ae145882a9f4b019c7d2437f86e60dfa44ac383112920c634588309ebf13547af4e4b81d6392a7aac2ff1ea93b5e0218ed69d2703ac749429d85e20a72663c0f3198d1fc626987f08fdb13443f647e385e61f8a3eec17d0fb91f6e01d87da9f3f16bc7cf4fe1848a3f827e7c05f1f9d3f362658fcc9ff307e47d74fbf81fa3efa7d1c0431f4539762dc8e5c9fef07bc0b04ebd823e3af225bc0ff096d3a060818e808f9b03943e648c783f2231a760c1f91d8138fe02a8e3e99c7189c6714c95860632527fac60f17b53fce274830701c13fc630785969fdf08ec13f4fed8b0615027f5c3cb11a13fa617e827c9fcf0a5c78d8fe58f6a1cca7f1c031003e097a375c6eb000600447654fe186a209ea7efc23b04f53d067a0862e9fbb03bc5ed4d299a5201f27edc0ff0169380e15e8e0297b738bc5ed4fd984660a0c13748a3846e228a7ebc05b027d3f562d78542918f049c4634fd38bbe13c27e8c23305ea09ba764c0f91d91328e0278ca29f9f0b2c6c6414183f205027e6c403093611e266dc24319b5121e31c8601090e18b24b3c96712d2094c4bb4fcb820e0894116832b1f9316cc7784fc7812a01b41b2835f048e1a2420b80369f8b008c2048bc894d33f14534856b14f93f162b4856f14d53f0e33e86770d06091c7e0c2fd04f13efe166861d80b202ba2b8c4a1008e03ac26684010ae2398c3b88d590ece1e24212857709d915c6250804701d615b42b884250c3a13b27dec089022a079c69a4a938ada15c42b98a929f77100426684a1008e3adc6c586df0292356421c4bcb8c1e2f2a7dcc5b903b93ede2da85469f6b07140584fb38a2e14ca76fc2331dbd3ec62f4858b0bb13ebe2d181ae9f5b078c07987729ed3360439e8f689f570cf47934fa989561aa212cc01b004e09627d3c5ab09853e8e0df8fa29f4b022c11b86be9f47039c04e45378086039c29b4f9b8b6a14742a347d1868e1f427ccc2c3013d37de25c8df69f2708cc1374f5d846e361a380c2ef0e013a761428e9c9dbf0a046084edd8d421b143ef4ed58eea356465c8d5b001a054a6a1c0891a853b363be87289d330bd46df4537837e14da73cc4890c59397632080ad098d396620284789ca7079c7ae4537813a394c09843978d3214541cb85369c5f005c0038edc9beb12642194def8bee181a6d0c32507f9050e0a381431a6933de367876f087131c676f809c98ab1e3c2774c4f9b421b3c13687b0989310047664c2f8ece1092616cb9102f62e5a5c4c17317112fb60b48b9297d72fac0c4817102fa2fb25f5cc2d17e605dc5f54c2d82d6060c6094c2b84ea1c0c0ac4c2585960caa408c3c707f11fde40887f690c716b4354482b85120a14627437f86fe309443187f706f220aa1bfc7f710560dfc4334c2580de01b41e5836698473294010827e983b1b543ba8439001201f260bc1e51da930461748d8697e305dc6fa4bdb8d7a09c2126c6830d0e09325ecc2b906660e9a5e6c23317970bdc1384bc9827a04dc5e3c5b70a81242e27689039c5e1e22479c0dd019a08b2474c4ad11a7102424748d18d3a1aca465c2ed01d2356a463c5a11a15230e0f3811502b1230629384170d1122ee2d18c9c91470bbc13a489b8392050239fc29f1cb21cfa44ccf9b0c8d22561bf89a291271a242718625082e1242448c7c70f5522367718cae90db05841b8484f926e25dc0968a1890232044096886c904723540968822909b01b40b0802b01c121260378279005a038241ec57302962f24612849d184520ce197819319ed20c628e88278d3e1a22412c5f90c0d20860f88f34903f1a9c40cc1d903ae0154059480d8bf21ecc3e086188fd3))) (q (q (ReplayFast.packedGroup 6 0x5347ca82210e820f1c1d283f906420acc01387ac872f0e5c814888d066619ec19683970bf2256435b8e690c1627fc4eb89f90a2e1a4c42e460b8cf639a4305488d872e256481486b70e8222440a68c7713fe3404433c9f910ce22324b0c14d0d3a0f542e2907292b30e5c47ec6b713f52236734863d0cea1e4444647958fc21a82391c5170a2a29b21cbc723072d197e1e383f90cbe1aca391c67b1cd20ccc196814d0b82287c5088a4513ca28cc21085f90a2e1c8c34b8a428c170cec343814d0b6606942d285bf213d0e5e1cb85c5029914ce4e28253132d06760ce9074859342dc16445078efa1e1a1cbc741112205340d08c770b6614cc110895b078e41a41fc83a505f60acc0108027006a0e5c7ac813d03b90e5e0c882210b8e038424b80a50a0e3ee420d812b072e23c42c887a90f2a3ecc547860b14990e5e5488a9514a20e5c4af474187b206741d345338e8214cc50f8a111a0240aa305d0c312a514ce4488aa31522274c54a8a850bf2145421085330f2e1ee4305825313651d060a6895911e239a43518740911b14142e380e1014a22323c8c3d70cae1aca3a0c5b3143e221c50489d10a0a23f40c885910f521eac3ca87411f66106c26380970f22268a4acc891146523f61d383ab19ca0f642e38f3491f3238c2f948f18a2e146c54748c987ae41f41d245078b6613d425f80a50b8e038227ac50709ea0382448c5c102991e762db8542866325842b98a96829b0cc44648aa711f223f4554814d0d1629dc4ad83c71cd21e740c881a5150e1a0434d8aa5153e11dc1d28a970bf60a6428d88f08a1b2244286491193be0df449b48d98ade2362464c6b5119123662bd895891930cc4520479d878e256c359819d11b10cc648888c90f3a1a0443d8877066240b2488c1a512b640b2464c6b5119224443ce89130d0229d45558331878e256c1988a6294eb23240d2895b155529a635a8a4491eb33b41fe48c98d6a17e40a68a69205a29d41e3895b1d7e02440c8819d0baa190c47a88c91507186453fc8910b2523262ea83c71d7e11dc40a88c9218123d647a90c094eb1734534c79d205a42f43408a63878e431c4ad48f191e214324d2c38d07e924965348a6e8f8b24941be89a48f3b1e7451c814d0d161e744e5902d078e334c73483a5034a282c14c8a37145a11dc3e28ef28f3b1ad40a6868b0f3a147453a902c8f3b41a48168a6319a606444f28a2b0f3a24ea53ac3c70d3641ec75f4a63829a298c5194a6ba12222545044a63834a0e9c345851f11ef1abc7b548b38b0622ca46dc501084718f4263414d829a28d435a842291b319548604423948205360a68423205a256c1e38ebf012206742ea8877218122de6bd84ec88471ad446d814d0846236435c88b691b3053446d895b1d7e02440ce85d5110e430245bc8f70a2e173434d88b715061acc32b864319e606442c888d90f5619ec3e383a5053229fa47bc5cd1542173447b88f50d360cc44ad48db8d720f1c50448d98bf229d473486b314c6190c77744238d6a108a442d02f217115461738f688847053434d88db11b229ac4ad83c70663067435985d5218105360a68a23205a0534211833112b606940ce85150ad628e45fe90450836282c2dc863d0a0242c425e4423829a28ea198ca17029b40b4834895b034a06440db86b5029a1ad48378a4c829b28ac5198889110a29144f290050a2a33ac2fc8699218642642a887a9083e108c0a687950f920cc478c50c78d66067432a85d8a18b15e42b58956a1871a64861506f951e2a444a98a9320dd430e0a58550a183195c67690bfa0ee038267ac51b19e91b3636687b2a17b06944ad4eef88ee3bba0d0c03103410e5e0a58396a17706440eb4cf599ea321a85cc5f90c353dae7b59066a16f1d0c3dd50b584a6247a53fc61b0bf217ec53f50b384d61842837c14b0d32146c2a8cceb20de1542858c4e10bb13bbe77790af9122186284ecdcd08dd426684e9098a0a706446754d0188ee10847d98d010f2e06443e3905307551e7628d879d19d542b6208844494c31adc53050ab83ae0764854c0550279429e06f8307214b3afc2ec50a389c2124a850c4d70925427e2488023027a425a84ec7a90f2a3eca84dc3550749256e1e3895a9c6b13842484331866238d409746bb8d761d9421340198e1e006284cc5170b21425e0eb81db01f602ca84ac5170a19413e2ad868886ef42541bb904ea12b263c1c089d6a12728041bb89dca12324ac4968377127541d60679074a11f42041d24c77812200b48334c75984231ac5d38c75187e1f4463b4f299e52059c06d8cf2a11b05841b3508b8d261a444ed5089a11224d42b98a22a11315ec2b78932a10f0e9c1d480932101421604880930751075606280cf045a07520d0c1a120cd41a683881a120e241a40ce8160a10703342ec508186720cec01b4ea781223a9a83fc6930d2229224adc3a9074e024c340907e928f256c23b8946a0ff0f1c67983a920fb0c1c359506986660f5434e906906e11e963d285d8a0f70e946718688a0f304c4692820ea0ef08741fc486d87820ccc436507581b607fc6795073874a0e9c66d819d034221b2838c33307aa0e9a670c33307aa0e923cec7a90f3a3382837c79d0f5141b602a80ae95432a8435c8a74a0d700cc0118136a0d3336c1d2506787560e9c18282b2a0cb) (ReplayFast.packedGroup 6 0x151a7f6c51d1fd93a8e2828ea2a1db1a940eb50eb837e2f3a874c30904fd3fd626a8ff4a1cf153477150e581ca01fa871c1e501ea1bc2870c3070571437e2da8548a1bb430c1e488d0a19b2eec5d88bbd1843135411984011ddd2f3e5e881b9179d2e9e1298a40901f203c0704b95807e43325c9c03f00f905ce6108b9302ea05cc5d34b9398422e4c0c68b949843062c0c481711841436e13e827906b6091a754c5af1d51436601d809aa1af04540a950d588ba17ca869cf6d0561434627085a311a5433e27088d299bb3db466e4d9d9b3a0c52866c28f00f5432e2a6857ca19300ec03e50c7879624aa861c1fd02c92e260bf820117d62e245c64be9899e13545f44d1581160b9c15e8d14a17b1db43724e4981ea392263ac11f18e942de027813ca15b137c2078444a13f3bb421d8d878022005c6c35099881238d284bc63f05b942462448ee6a11b045c0b1507d861609f26d5c0ef1b5601fa83ac4cb09dd41ce34185a5082e38d2837c4e1091d405e64585408ca3405c328862c9adf14246b745298a5215927ccc5f90f721f1c7cc86089553017c5544fdd85d23f72834cc8f044d419e0e481ae9b63018c6d84c6f807a044c0dc80ed033231bc03e4fe19fc21114856803506b609ea82dc4cd0a9a398a822c09306060382817c4d1080a10e2748c49f1d21092e15a82b1049618b280fc11f1ff11bd601e86f4a02b100429884249fff03bc03f4ef58d02069477a4d6b81da08346b5807c9f8b3c5c3094fbb88c2151a7d9c7b50f863c6c7ccd0b9049e0a6416e4f018c763c0260ec4cd183936963518da49ed70bb47ff43bf83d20efa6b6c3431ad93b8e0b48ee292b302b44ac488d8b5a22327b4c629203d3ca60748f989daf039c76b4f0b8b523c2a78cc1171fed3c3620a8fc49dab01947dd4c4f80ce313a0a1c065028539360b78e4c86730ce41d24d4980ca3522769c1e51da513060328ed4897f130435384be9ddf183c6ab8bca9dc7078c5f34ecb808201f23e9c171183a32e43e98015000a3b2a729c0891ca53b3e0288d068647182c0a6431d86460c740704ec3878e0fe4191895a988706e424d8c429ae304246b84e4b8d660c1c46483a9024a06ba710c2231a5d243e32a890e9b6b0c047a84d2f879e0f340704d0184460fe2679c0a3202933ae04780950989339604880950b4933560ae836c990b03e405945cb8b5a172a637c70b0da1314e1108ece8b9716942e581f901c131360f68d0a952307740ec81191e75149e02e813c8833149c20c489585c20b8c18f82b88cbb197444a8a9097db194c63e866e858b0a6c1624b8d97d62e5c5f68b8c97bf024404983aa955302545544bdd83fe0e9a5e9cbd318de2f7c1608c5297a72f4c15e82c317b92f4e5e982bf1899209e52c882699070314068832a904f14944134c7d85f60c043174c7785f60ac263ac1f502c131ce06d8d2e98b3011c72542b7847a0ada618c37913c92ff6821838c97eb198c3174bef83ee342a554c409006d1f1655487c4973f2e7c5fa8b8f02e22fba5f3c11102a52e9619282e2973f2e7c5ca817d18292e7e0b4816b17312aae1c68da095530e1449a4aa3860a0ae2531ca6313a12a8630b829e953b10542474a9786da0da40fd8160952b0c2413c4a91925a0e144c94921872a2482545cdb506cd14b62d6852d034638d42d24a8591e2416c54849d3807a01f2415c9d3173e20ac6234a7593f60e044cb4a6d86da29ae091868894c727dc14d8a4494b30cd452c4a5180b238824e9ca5113a5296619b803694a30a3c1408ba2949b16dc64580370266150a41fc0ad107d274e62f882b17491bae03486ea912b22541c0891e9367046c08e868892c30cdc1b449598b723b0a39cc2370e71253e05181d891f30e44846489186ee29aa433c0a305bd1eb6327862e878b0f0c1e2461f8c76182e2d986a888ff028c19182de872f0e5c2b5857912a90e5e4a7857315150e2e6578ee308fe32ca00cc60b0c3e0ce41cb814d0b661a1c3d68543026a098400c833307160ddc62c8867112123de7438564912305342d986870a82150c09a8429206e4202433c093011e212c63982c117cd187e1cb80190d160534734861f18ee1d044b0889107160ddc2e3849319061adc81589ff08ee219a448c5870299068614c81a0911b06942d2461f829a147c0d29067006a187a32eca09112a24ea30fc5b31e1a16920d0c4710c3d00661cb868b029a16cc35487ad0032068434386810672150c3c886b30566197444683a8834305342d9868b0d5200642e28c7703420e9c1d289611e52336c448867f0a8615040e1838b14d617cc335845f18e922461d28c77029a16cc3c886b30566171c32e802711f10066345814d1cd217141ea83d900320cec1ce85c102ce171c358849313a500660a685b30d1600642a1895911ed006600c814d0b8a0f541ec81a102ce22443458e690a4214e424a86b113660e844e9c38b14d630846428c8318e6185c52c8a9d029625924d9c14d0b66419c0109096803305342d985c507aa0f640d0816711221a2c73485410a92148424a838b14d630846418c7d011a100c00c8959838623fa00cc065036e0e4c66a9067186231641188f39022a012c00c488d838617ca42ec5f30b8e238a3d6c14d0b0e0e5a32fc3c707490e5e1cb860b829a08842d9860b0cf61a0432f86a88c17)) (q (ReplayFast.packedGroup 6 0x7340584837804a00ac41f85e50992095c08b8b0902322c540f3808922863f8c595803f021e00c4352867b0d160c9c18f83250576245458e8171106e04ec0ec82cd07562d3c1ef8655067a2dbc1798d48922b1324345813b1d5a08b40db8adf0bb613f404d8b6b1d161b9241fd1431fc62cac01f8257022e2c24012802b006219d433d868b063e0aec06e883f02e204ec58e81b71eaa07341b58b6315be09fc072809b167e1b7c14283470e563f4241fc257022e046458a8fe31656450c018831f03fe20de58486750cf60dac5b1827f167e0a141198d8284af009401580310cea19ec33c8327063e0c941c8865d106e24540948b0904ae03840fb836b16c609fc4958347167d095e41b9143064a19741c88fe3165620fc5b6866d16d603c412b4915906e0c941c8865d156e047c48a81ef16e9245658a8b1d21da06e448a4b75864a19741c8883f16da0c9c2f5822c906f450c192865d07222adc41f8b6d00560c9c18f816b02fa2c2458e8de70bd623ca20ec1ef1ac5095e8a1803f0992043c019801f00621a2c18f82bb08aa01f436786d10db234ec3c784ef093210cc331827904ae2d0c24d84e1168d095e392803f00c61a2c142823304ae2df45ba8421083a20dc35f4b7d97962df424d84e1170545261c4889116d920fe192883f0a96061c55bc3910cba2bd241fd143064e0c7c192863f0cda159c0878033003e009401586a5156e17cc7a881f309c220fa746c0f11d1920fe34583910cba08945b58af5036e20fc07881850dea10cc5b2501ba036061a55bd01b156d450e00f8327064a451280dc68b203615a42b78a1ea037450c80d5147871222445605145994a36b28a1c56b147545066bd84eea27f3de47b982e0920b0e444824dad872219745604d7f806a008c7c34beb8d1604ec11283910cba2c740be8af4972303c45c98ecb165d2e2e3b984c1002a10e25c4c125035905b65f58b8d17122e2c0b68b90876304540b880ed007606ec1d8809b057636b46bf43b1822a1b7c36d86e11a9e1c2438e8d3d0762065a89ec4ab0b32433a89dc5150ad614d289cc517025a14d245ac6b717ae22d26dcc08f012236e289bc58711fd39b604780931cd944d600e802d04bd42be2c38fd48b1f11dc857858e9933190464c5133811e0074049802d04be0b6a898c0d1019e0d041ef512f8b4e1692737c093012239ba896c09501263942895c1bb041d44a66ac843aa24f1de487150c7a10a0e6280ac0370356421a588c2e101fa02c20c1cf791f8618ba0bfcb11030e40540c1817f164611b455c5015a02a2c441b9865d123e0fdc1bd90c6a23b155463a501592762c440c1817f02561a2c50f812d223a25ea588cb11202a1a2c50f86a30cde222c49d812d12f61974443821d042e243a88bd117143d2c46588865ca2471adc496511f890618b2588cb11126617148924b11830e405488f881306e60fd40b6818316222b34080806d0d4632c4337511fa02a1a2c88f85eb0b11447e2c2911f2246449635a8934a24716141be91218d6a277288fc37307960fd288dc05f04bd445e2108a10a02b197433183f10cea1aca802c1b718e12ade3458ab71425400e2d18caa9d4f03c40778b5e99cb2cd43368b28956f401451145c3933a28d412989ca8a670b5412d41878ace1a948018181030a3a9c2bc857b030e2ae480d846b0be5061e2b390031d4e15e4672857b030a06040c3881302561a2c3518ab71bc6378408090152036446c427911703e6170c11280df0a660c7417145338d1614ca88dcde30442446c1c88adf08d6116488ccb6b0ae22d9a80dc68b142d4056080912122452ade8018187030a2b041c8816f156a3a9c2bc857b030204ac80a911703de0e443458971142e16f450a901b17fa2adc0c989eaa02b1a2c88f8a169d4f06140c081870d163a9c88c9015143d448e6528de100a62cba88ec6a5223a0772890cde31bc22b5c2358459166a15c4598511982561a2c88d8531143d3a9e88c8ea6a237447c1c8911aa23f0884629911d9bc62ae288dcb6508ca2b0285fcefd0299400e3458931200624cc2e289349a730c7485f4d219a7240ba672c68b19ca2332303c5f71a42181a2e1c5c301c144662bc812d12f5445e3458933145615e45095115814e0b8a2bfc57d0d6a15fa889c76f0ec9327e2668c9f205d44462568432a21f12cc7724c7181d640bc24e8c70a04307ac5f34c9381e23b2a5a8c23d155100be0178c92955f1a8c33b862f16a22d0c5bb8b7516fa185c3078aaea02b15dc51d4ea78d16287a409c12b0d4a1a2c4094ce58cea19e403680710ac9324e352868b0d46007404a84c30865204e75388129507012480a40d38d4a19e40698ce50bb119c65418477192619c48104a8388ee2a0a1cdc29b0735443615582af04b942ce34b90b2a21707e44ad507b87463b0483d510982323fe2883c0a305c5104e3458412a20b10542cf8496a2070f1c1fa51018202089a6dac4e91b692f760fc8bdca1ff09ac197834aa1fb00ec6d84ee184763b8287dcb95051e367283cc11103c641e287cc6a705bd405e2db9016990b013464250f780ae3c1287ac05d19911b3628b85f90842181c23b86cca1e73e742d7858121e301742a04f8f8a363e3a875c05d026d309e31d82ab07520e9434281251ff218ca5e7d0eb179e06f461350ef8952015478245478b6e) (ReplayFast.packedGroup 6 0x15340f88b67107f139441f4ad5966e2c0c5988ad515e52b7e12b8bf48faf035412b868b064a1f5c19e9147216e19b419287d7067a22441c48af505762fac56f80d5228e080412b8b6b16ca358c5844b659dae1b943c786e10e3a06fc07388910712078c0b48e492292115c2318b6716ca365e2668e8497d70c943eb833d01aa2faa3ebc7d7064a0354193831f228a008413c4d7989ce35e26bfc23b04bd35e66f4803508891f5e06a83251b5a1f5c1008257064e0c943e58d639b2a1a941c8865d156e2db447f901a99cb078c2a6815697eb1a2c85b4b13899a3f4a3ebcb13064a0e4406a82570cea19ec345832505760db4448914715be2c243eb90b715e92c4e06a86750cf60c94589836d17d7378c8a34b13864a0e4206ac3250722035220ec4cf1d19035620e82cd011e035412b868b064e0c7c1928b1317062adc32e8b4f17d62c245fa8229045a406c0db81c503e22db458a8b630b120e542a58d9697eb2fd433685db02d600fc5b58e8d1ea213340388b6697eb176c0b5803f099213f47468b6a97d7023c6f381ef11e617140b04b83839a2baa589cb830d4a23fc3458257083a42a4192865d163a2adc06a8b830bb60b34193863f0cda2dac6ca8b0903c605f40768b930daa1b6438e878f041e13cc0db849916252e0e20e80d504ae1a2c1928ae7163a42a455b901b16da2e0c37e868b0b1236542a58ee316112e0e076803f0d9e2e0c5b6818b17252e0e36780ed0d16162403e81710aaa2c22589c6771dca02c45b280230cda198c5b5862f1c6a360c5b44ae7864a197220ec32516ea2b9c193832505761f6c0db868b0722197409d841d156d2b9e57380f10c7e035401f8327064a0aec1c8865d16ea2c4c04d86df1ad201fc142913f167d2c4e32e83910d1606dc5f5813b156e06fc0b58b1d03de2c22573c325072219743368b6a936b1ad44da4ad58a9a061a20ec1bf037a2c748078b1481ab0354192841d16e920de02f8432883b107406a8ad5059635fc89a883704ae0c9c18f832505762c4c57384a116712b9e078868b1efa1f3437283910cba3cec5734b1381e21a2c02f843309323df43e686e5072219742938ae7956e1e3c0b584ef161213246f3441d81aa2b541658d7f106e095c345832505761074589805f086612642808ae716fb03947be4b1381aa2c4c3368ae696270c9412b883715aa107415d80e516263df220ec68b0722197479d8ab716d606140b58b6d083a2c22589c0d5064a2c4c5bac3910cba2b7a589c49901aa2b541658d7f064a2c4c71a8b21093e2ce61c8865d16c92c861c8865d16d12c4e16586770c7e2fd256ac32515a70e4432e8b2a81ab035456a8ad305aa0b3431f8b13015a198c2258b21165d2c4e06a8ad515a60b54166863f162602ac02c8b2f0cc62c8659386770c5e2ce481c84cf1666100c5714b1381aa01c456a84eb15a60b541668b27011620dc03186a5064e0c7c31f80b10932198c2258b39097a133c17984df0dce077c77440d58cc60352575c055027d035656a82d51662133456982cd164e20dc193831f1672035406c8b330c2e1014575849915fb2b642774aeb922a3b9423081c5039a2cdc13c8b1315e60614592803d022601f47d286d081b301643458d6281ab0b541668b27167218fc33b862f15aa2cc426684eb15a6023c41b8327063e0c94597840115c62ccc575802900de035406c8b250922183c72e8beb18912bae2708f5095c7126c6c1861715b31e1c3be847a95ab0b541888ce495a70b5418880f119c920de18f8325106e03b40728b1b1af22b5241bcafd0cda095c345831f064a0aec41b8b3516f22c846bc82cb00be2df45738d7f1bea3df241bcafd0cda095c3458325057620dc5c18ad3163e2b845be87db036e06fc7eb8af895a70b2c6bf86a50d160c9431f805f0866130c5ba805f04be08ec11880270d160b2c6bf84330932095c19282bb16fa2b8c7eb8f7d15b62b6456882ef007a01f436786d90e6e1e3c14f84ef1d16185405f8ad31966162c6374ae38d1635fc21984990d4a0c9415d81b703b21f6c56d8ad91d161e246b4872b01020a2c56f866308960e245758ae3067a1f8a745c4ef099207e441f4b838d162c6c5978ad717061f6c0db81bf15e6017409f483795fa1a2c16a8b2f00b220dc6b1c409222120de57e82d5165e0c9458d8b8304ae1a2c5998d6300fa00f441b4d6389961b643c7900108c22cda57ec66d064a106c0208b7515fa0b5459a8b8300fa35a436c87891ac637966c18b329ac70c9416a8b8300fa1b3c3848b35059a2c9c12b868b0c7e1e3c2708d631bca126472e80ab09de04fc7fc84cf15e62c4c59c8e130d620e545964de58cee2fd42494d638b16168c58981e10d1631bc8548af295fb0c943368b750082106c12b86a50d1618fc2638afd15ce2b5c1658b7d1afe01f436c878f1ac613a46c18ae5091e162c2d18ad303b207846378fd715a1360e24d90749ac719dc575862f099e38d4277849b15c92bf612b83250576010457e8b351d6e1b7c6b4807d170706248124afd80821a2c5be807d0fb61b440db81bf0dba3f5c75b8afc96fb1a2c0be8f3b156d2dd61c8865d1639245634580211bc920fe193863f0bca3724047913505c120de2938af284af0c941c883250cba095c8a1801f004a00ac193883f0bca20dc07880ed01ca2dac58e8adf09ee)))) (q (q (q (ReplayFast.packedGroup 6 0x22c5f5517f81b63d9a8becda7175545ee644808b17653d062cf8f41220945e66528b86a2ef139c22250cd83f6059a807c2eb05f22ed45e2810b09ba370a6bfc66d17810d9608182fd01050ce67e184cd05fa03c419c900f007200fc6bf8bae867301a45688d691ef209e413e8bb3006209141b083650d122ee48ab81df03d22eac2d083391a15403e7be82fd1ee609f48a88bae9fb3041c6f34fd389963786201847a9bab05545d680f5086a11b42328bc317764334589804b080203d426680690f121e3c6ac905b1cc62ea42a58f7903fa2ecc045823505e61b04378810f22e6059a0aac459177a3f645e291751fb22f140aa84cd0cc22f020aac4651776403c5d88fd9178a3ddc7e98e6302aa1ddc5d48d1d1baa0cf46f0823304de0a048bac663176937866f08bae998b0e540cd4c2b83d601941a38c2b1ab63594395801304e930ae006800f1855230e07b82e506120c145d88bb3179e3a145d78701198a3bba381c2e505fa0bfc5d88bb9046e0d1c13a8703118545ce0f181e522e32ea41b08bb894d70484535516f846a0bbc1428270a2d7132c2668bbf177a1584856516982062e1c0838bad02162f0407180cb22d62ec48b4916d04f145a60838bad02062e1c0b881e30116018c0718b930d9e35a43d8915705e645a28b6cad1099613345df8bbd048e42b28b5c08b02e2078c17782851a823a6426791699772459e3588bc4a2cb05c4712c15f1751360617382bd21f638946c0516388a22f028b0c45922222ef21f2c06b020603821dcc33d07260f545dc83e50771457e1c9915d836e06b28adc1e505d61ec28accbab072606b28abc08b05e2356a8aac4cd22a7132c5de90ad177d45461488285176e0d645d84f2f88163cba8a7c06f15a22e5403d8baf007208ec020803708162eea8a6c18f229545161f181eb176e0d645d4511181ea01a4265808d228a2ed47bb91110f12356c0f181e117522eac08f8b13229736545e1514588ca3d145dd810301ea132c2368ca51786007c73287891ab240bc82d854b1752450e0fe8160a2233564817854b2222078c0f08ba918ea2eaa888cf7700d2023426580f50f621e1423680f509962f0c8888e649eef0b9417382e917663ddc5d8511188ca3d12854c4e9178941d65da828f01ee0bb47bc8317209f0af45d94ca782023cfc5c3828f0e4b00fc7be425582ce2ea20bdc4cf178905568078bb105d201a4236846517862eec2008155176e37846538baf007211ac11982811782133407b905b1f7a1dc43bb8bab0e4a3474137833d068e2ee412a83ef1e4e2eca0aac2e902f60a1c1a1846b1782416c3ba8777197234740aa801304dd403e7ec8bc502020c2c041c08304f13f663218fd91752413c8078bb4a09f11945dd84d51fa6398c3bb8d1d0202377c6528baf00423f0421a8ad11762433417b860f04660a0c13a8bb7068e0fcc5dc82ff1f9707c47e5500f82023294080846517763f4c26a806b004601445d7900f176211ac7318bc10ee2356407b8d5d0f1213bc24c883f03e6138471a9045204b18547958bb2a01f0a04540860f0eee34745e64fd99b7e2f140808465177610046eb81ef1fa6135421a8ad108721ddc68e900f176a377c6538dd5175e007419e869f204a037c7e583f107e62ee45db82f91fb22ec41af8fc3209d40960358dc31b922ec486682151765403e5e284d51fa604042328bbb080210e46ac878903de03dc6ea84f10bb63fac1164fd788022eea7e9c54b1fa62ea46ebc1ef1bad3f4e2a68fa588da2f0a7bec0f100fd3d7618384e30c52124424980350b3a3bc41594eef857a0a0418b473f85e61cfa76bc08b1eb93ab619e8e8b97663c9c5d54e8585020a245d78b871d032f3c6dfc46b17812f3e17b860f09aa03dc6b18b8708da37845e18bad16261e243c68d590f5e10ec32383ff080a2f3c30a8bbf09c230342484d678c1e13546ac872b0876005c5e54d6381ee0bdc1448ff49aaf168c6654c2d975a04340f28cb1177130565d48f431b7d303610081e303c22ea45d58fb9203d2fd656886a8979f004417680f7099a01a437886e70ec22f3c3244beb9ef22eca5f4c28f175d2f3e24c8405177e0ffc30a8e3486f30f9c5dc407589aa183c11b808b05ee019c777843b0ee21ddc6ac8d1d0fc60cf403a83751ab501d60768075175a3e940878e0686eb3af45d581e103d22eb47148bb8842b11945dd845908d62ef45f4860f0802355c2328bbb01160bdc033860f0fc61354200833d1baa2eb410a8bb71d022ee4235843b224e2f0210ac33d1baa2eb42328bbb0802019c1bc837508d611b45e08bc30876177c07a87751ab21c743c48d5b042a39940f081b7107e407c5d54a818c1e100426a844084ab08d415e8254903f18f440f46ed81c2243c3764383925e27e41c18a1094ef29dc540485b979e216a123c5590abe091a5cccbeb173230fc0bb8c1497d730b40bc818f18252d962fb861295cf03b46b34adf957e0f9c5614903924e25a409689c49123146c2c7483f907e303424f8bc0907f128424d8bbe8faf03c44818d8284af05c40ab40d5864a03546d6832504ae1f5c23691488faf0c9412b889107121f5c58e8dd516122b7c57a806b030e15345b381f3107d095e192839115ce095c2368b6c84af2b7c5738af50fae2c740358257030e152c7fb87d7163a19d433d8b0906d6) (ReplayFast.packedGroup 6 0x20c0398171021a0ee45db83551772403c1f383bd0eb635a45ca43b982e2078c19e830b01060a4c1f58d550ebe0ee45f5815119721b545cacb9504892fae0b881e3021e0014798915d1b11095e0f5806504da05c488291290d9e35a437e825702a2152c0068fd7178a35e45de84cd22ae2faa894c26d00f9441601f8fff9ee62eba7ebc4cf05f2356a616cbb903ca2eb40838c2c9a3f019c11b826d05160cfc68f8d1717561cac8ab81eb1752047c8a680809e83019c5d9808b17721b3c69d87b1185a2edc145833f1a2d30b65dc81eb175207a45d5811f03ca2eb4041837507e60d4c0b0822d074a16f4685441d85123ffa030cbbb177a10042668069012a09b404184e10cc62f1420e8bad00c201ac08183e51b86372417f8bb117662ee430781e52252455a030c09509c2198c5e2841d175a2ef45dd84eb01062b445c3846f0672183c5d88f7305fa370c7e18baf00c23de47f48279176600c401a91691e823f1c5d4433988021334034826d189210ec0c481710ef22edc5d485550672430c63a8bb106ae2eac17b8bb90112438a20ecbbd099a09b4275808302aa041c5c3846f1b8617ac5d8860f05ee2f6c145822d07e62eda1bcc26d06f22c4c5de43799776177c22c8379170e2f14020818b08390de62ef820104da13ac038831108b2112c5c3810d1776062c76586d50db21c743c78f75012a30b4658837904253dd613684eb177e20fc26584ec9d7703b40c5807c95430bcc5504dc78c1e34a67bc8bb099cb032c270865b0c5244143558f6d05c60aca260c4c1087109a668e88a28107461c5e0826d19ca2ef40418bb103fa07fc0fc81f317522ee45d58bad068e09a45c381711b4e308e65c86d5192909a66728bbd1b8e020c5d89187178209a40ff8bb903fa2ea40f98bad03f23cc46728bbd09962efc20784cf178a09b42ef81751d761c1c3c784f3093232742e7917684d346448c38bc104da09a46948b8718462eb48c780831762019c8c38bc104da3dd40ef82f51ab61cac6728bbd068e09d400984571a9205d45e14f75811207e45d54dc788ae2f0a694cc23175a461c5e0826d01062ec46e38089000600345d581f503ee2ea45dc81711a523aea6e3c08317623dd45e28dc705d245d26e3cf75178a461c5e0826d04d2020c5d881df1b8e0a248ba4f75a30e2f041368ce5177a020c5d8806703be3f5c17b8d5b1ad2325676591889847461c5e0826d04d2020c5d881df02aa07bc0f681f1170e2ea45d58f311772022417a83471b8e35241448fd7176a261e3318bc484db03c407a8c9484d333945de826908b22e1a134cf7501062ec417a826d04d22ee48be898718453dd66728bbd231a3dd48c4c44b17753dd68c480831762019c0ef80411d963dd4367826b0dfa1ec4044800d175605440fa8ba8a31b33948c6519380822eea672d18f230e2f0426680831762077c6728bc303e62eb407a81ff03f22ee45d58f3105ea0d1c0448d4902e238262368b8699cb461c5e084cd01062ec42a68ce5175a05540f681f1170e2eac5dc80f10fd533968c38bc101ea3394383878f162533960ba8083176233940ff8e089fa30d1c7e85187a30e11ac5c35187a322461c8c7c1fd1751461e8c38fd7231719845e2518781062ec48c3828922fd461e0418bb103be3a648c1c0ef22ff19b45da517d83e207ec5d6817117513dd68c480831762019c0ef8d3f01122eac0fa81f71ee93f867b682b89eeb30545dc4e09868e2ee2701c0f301de32565d68155170d308e0f881fb03ee2eb48be8ba8924303bc1f182eb21f60edc15d82bd17660e4c64a408383fa020c5d48155175a465c611833d232a2ea2041c083178a2ea45c38fd71242380c7f0498799721b5404042459ece2eba041d193019200846528083170e2ea40b8918e810708ec1218bb3048a020c5d681ed03e22eac1d68bb9072a198c16dcbb3175e2ed416d82bd130d248606d8279175a07c45dc81ed1756020c122824312422eca701cb87010603b40b88e09178a464c11d8243175e2ecc01f807b0dae35143588e03177138265c391871c1200fc8bf8bae9c1305c4041918301da077c704807b001a3dd2704cfd700c6020c0ef80ed2306382469f8bab05f207dc5dc4fe1970e020c06d918903f207cc5d58bad01da3d9c8c18e09007e2eba611c0c901b6308a041c0db01062e1c7f08fd7178a3d9c8c5519782ea3e92041c0c901b6020a8cac155175a11b4232845908d62f0c5dd8bbd1782339465d905a9fc3077c06d8b871ece09e47bc827d175e462c5d9833d051e45441488bc501160bcc5da8ba9176e0d543368fe117822eb48b680f103da3cc46a4519381b609e28c7d18f232307fc5dc518f970e08ec8c58243176609141d7918f175a07b45d58921875a24828c7c24317662e1c11d918b175e00fc076807b0dae3514701ce0322e9462e5d7828f22e93f5e8c48fd703e62eb27ebc0db02e206245d48bb71fae2ec41ac827c9faf462c0b88ba908aa2ef407681df00c607ec5dc82f903ea2eac0448d5b1ab2463c2308fd70875463e307918d88aa2ef28c5d187231307f47a1518789aa133c5de9185889e2f028c1c33d01b609f27f0c0db1fc20cf413e4fe1970e03b45dc80dd01b62b448bf8baf051e0a445da8bb70cc62f148c18bbd04f2091c7f0518383be0be426a81f917563cc40448d48a303)) (q (ReplayFast.packedGroup 6 0xbf45d98bb9176a05ec38843b787762ef40338ba9004a00ac0188083099213542668bc517820c2c6b88ddd04fe038408283b9170d065e1dd8bbd00ce2ea404481e7021e3cc46b2854d178601946bb875f0dd21c2c76983b7032e2eb41f081b71bf51c461dd8bbd00ce2ea404481e7021e3cc46b2854d178601946bb875f0dd21c2c73883951c3606dc76983e11bf62eb2387c2ff060a2ed45d98e0305123b5a326c0671752009401580830c990eee1dd91628c9b39ac0858bb91b860d1c5d843bb806613942228067175213ac136855308b22e1c7a183bb017e079c5d5844b17763b2c36c878f09de126445d883e87c7010413687d709de2efc24c88ba877700cc27284450aa6019c22c8b871e8609b42a58ba9021e308c0a942db9c06325210ac21500fd0a76144841d042b001c13741c19aca05ee19e827a80f31c443af873d0e1a1cac11b8347053a09bc1898e1a80cf00cc03c8bc500ce382c5de4123845a2eb2033c12300f22f141858bb1060e2ecc11b801f01960c045da80c3023e2eac1868bb9072a04841d681c1021e00c416d806703361c4439e817a80cf007c09180cb00f22f141858bb106022ed47988ca5170e019c70181c1023e2eac044858b042a1b4437484d1099a2efc5e0841d094a464a10ac12300f22f14180830d0242047c18383ad17562ee45d98395003e032c5da830b1762030c16d8237006235740bdc29d05760972061c28922f101e60bd87290246030c5da82fd1762019c08f8bab05fe2ee417d8bb3072a08dc09083ad0382022479891050dd20eec5de860f179608545c3807912810eee09180c3176a0bf45d880670382047c5d580891e6205ec88286e904da458a0bdc11f1756048c0618bb505fe2ee417d8bb3072a0bf45d882370382037c798810f0066357438582a10336185430b858b092e2efa061c12301be00cc018817b1762030c5de844502ba09ea061c11f1756048c0bd8bb106122ee41818bb3072a070470180891e6219345c3806309aa030c3ae870f176e0f8c1dd470f80620d6413d464d8246032c73f417b82f60a247428b870c4f11645de458d9c06183c76f8e81175d05ee0bd84cf09aa44321dfc451177905ee70181c100ce047c5d580891e62356c09180df006605ec6b38bbc8383048c06f80cb023e2eac7988033004a00ac05b81e103d22eb45dc8cb102aa3d541848bc5170e2ed45d8828902f63fd45de417b8ac21112091c12302f62ef2091c3bf178a048c01580250106070407080e31eea2ec408f8bab1e62183c26a858d175a078484f458d81c612560aa8ff5170d05ee0e08033088a047c0908cd0824700ac012808303820384071812317723dd45d88067023e2eac0448f31092a2ef4225845108b211545dd8bc1170e2f0c0208289176a3d545d681e11d761b3c3d886b102f5125601580250106070407080e302462ee47ba8bb100ce047c5d580891e62043c01983bf178a183c74284d5176a0f947aa810b170e2eb45e0828b03c22edc0618d770d8e39f438787af177e0e4c0cd858b0c9a185424b43bf82460d163588bb88383048c5dc8f751762047c09083bf03820d142728bbd21522ecc7428bb5042a2e1c1458bb7075639f21a2c34509ca2ef21a2cf7517620efc0e08bb3215208dc5e5860f0e621de41a2840507d313845df43bf84da2f041df9183170d0efe1368dbe838313240918bb91eea2ec408f8bab1e6207040f08bad09d213940aa8bc5177a2e1c3078bdb05162edc1a4c35706e907062648f751762019c08f8bab01123cc456880c31aee356c38787af1ab213a45e281c109be2ef4307834508022eec1a486150c8d0d26087803300620ae415983930336162c24a86411f510d16264843a8383047c5d580891e6213247ba8bb100ce13a45e28d5b1ab22efc2728bbd0c1e101421d41239a9613a40158025010603843a4870f1a96137408f8bab03d20ebc7ba8bb10242043c019803122ba048c5df916b201e32cc5d9858b1989048e0198d4b09ba047c5d58f3103d23dd45d880670242048c0158025010603848ae87490eba1c3c1d7810f00622b44313900f17661aac1ca8d37077e1a240cd83bb06920d142fa858d0f921c541f481c08c4f019c56886150d561a243138738a2d7019c30a86290e731ce45d9515d9c162ef42668bc122ba13445df515d8a12193c71a4e0b8ac245da3a4cd4b09ba047c5d581e91eea2ec403380891e62030c8b58d4b023e2eac0f480891e623dd45d8806709ba030c015802501061324070874917823cfc6ee8105175a2ed47058b86a2531aac344510da2c62ef226ec0250056020c071826d01c213745e04d4b804a00ac0418d4b1e9b038c13680e109b62f026a5cbc5023e2eac0f48f751762019c0448f31220a356c6ac8d4b0a9615847af8bbc9a9744140198e9b1a962ef213ac275002e10ea6a5d0c31eea2ec43078067023e2eac0448f3103d235dc68e83af003e00c419e88a304ea352c5d982331d0a2f645d78bb5221a3d32882c121023e13542698bbd177e3344856500f874e0ae2798cf3105ca3dd601882789e632ec46c4c2f517720bdc8b34d55810605825f5c16117512e565ca8ad1048d2b6626784eb177e20fc7ba861708062b625cac0351d351d6e30b8bb289b3133c26a84d317822ef45df809509b10ee65d681e3067a038c0628bb50616) (ReplayFast.packedGroup 6 0x2eb45c3807700f219945da40778182020c03b80c386023772060c095177e13441df407980de01e45d84077975a2e1c5da80770992020c070807917621ac41dc8bb907ce2e1c03b8171017203047f78baf21f6322482740798fa20d1203bc30b061a2ec43e88bb880cf2b4401983bb177a01e45d58125024e019c26484d509a22f145df85a3092e1894894406780f22eac0338ba91e62043c012802b010601dc0618159178a065c27480e102f62f0479f8ded020a2eb45da8b8702e23eb20bdc1a302f62eb20d1c1a3018605645e28197076e01dc0e08bb107762ef40338ba900ca3cc4012802b02aa36d45c38bb51c7608543bb87791a3a1b6414e8147010108561dd8bbd02b22f1403b865b09d201e45d58033205e10e45df84010b46123c5dd84ab17e9068e0ac8bc503822ec4012802b02f62eb40aa8db5170e0a245da417b818605645e28197076e01dc1dd8bbd00ce2ea4798810f03c61f4c3b99197170d056606183b700ee01e45d583bb177a019c5d4801f004a05645da8ded178205ec5d687d3199e2e1a0bdc17b018600940ac8bb500ee019c5d481c117620edc79883bb177a183c6158bb9005605547a883f1170e13845fc8f5f050a2efc3bb8baf0f5e0b2c3ad864682f7030c1dd8bbd03822ec430783b700ee019c5d48f3102f6078c24a8bac82b30eec5de81c11762183c06183b700ee019c5d48f31004a00ac742817b03c62eb40aa8ddb170e358c5e040c380ee07045d883bb177a019c5d48f31018605640d18bc50c1e30ac5dc82ff060a2ed45d98e8511861c045e087310ef23d845408bbf094a2eea0acc0df00ee07045d883bb177a019c5d4810f016e09b47018bc1176a193418082fb02b22f145d987050c1e09a20d1c07703822ec40338ba91e62043c186830717722ecc0f583471b9d030e03b81c1176201e45d5806717523cc408785a3177e023406181a3178a0c345dc81eb1b75068e06180791756168c5df858b00ee07045d883bb177a019c5d48f310c1e30ac7b28bb90c2e0c145d940c381be01dc0338ba9021e02dc1368e0317822ed4326830105f605645e28bb30dfe1df426e407783822ec41dd8bbd00ce2ea4041854b0a9a2f0c03b826d1c060edc5e08bb501be17a4326830105f617645e28bb30c1e228c76684dc80ef0eec5de8067175215345e1854b03822ec403c8bab004a00ac03b81e303d62eb45dc81550bd61ac45c38bc50186376c5e08d63176a3d441f888f2818717ac06580df19560f340d1900680ef07045d883bb177a01dc5dc80c305fe0c141868bb517662f1404582370c1e3a1460840c38186065c1398bc48187019c5d481c1176201dc5dc83bb177a019479886f10ec2030c358864b1789030e307916680ef0eec5de8067175215345e181c117620194798810f068e030c1de8bc5032e356c3748d491ad21cac13a843700ee0854704407783822ec40338ba900ca043c13286bf00ee382213ac06717523cc40328d5b0e5635640e08bb1077609d45de43bd83822ec41dd8bbd00ce2ea40328f310c1e1c54139c3bb177a07047f88bb0818707045d883bb177a030c0458bb3060e3fc45e240c3877a2ed406581c11762019c5d480651e62007c6ad872b04e62f141838bb30186345a139c3bb177a3cc43078e8504e50ef60e08bb107762ef40338ba900ca3cc418082fb178a2ecc307808b1a32228a0e0cf7506062ecc1858bc501163cc417e8bb51c06019c5d4806506122ee40f586f10f0213743d887171aee1d7c06f810f0062020c23e8bad07ce07040f5854b0bb2176c109814b0779137603c8bab07762ef42c585a30fda2efa23ecf7506062ecc0458f3105fa2ed47018067175201941848bb903d61bc43c0830b178a037c03c8bab07762ef423e854b0a9a2f0c2f5844119562efc2c587ec88fb3dd417e8bb51c06019c5d48309177207ac1818bb301163cc4087803103811106270900287cb176c276419780f22eac0198031011602345d98197177d066e31490e0832f138c31482b90356125a0bdceed1b0e110203cc0790b1a2f140bd8bb100ce2ea40f3808907762ef4798810f004a00ac041830109ba065c07083e5020e042c5c38bad178205c42668d49068e0d120cbc58d215101e60338ba902f62ec403c8347032d01e65da8079032f2ee42c6916680f301e4701858d178a05ec5d880671752079c04483bb177a019479880310106066c3748d770fd61c440cb877d0ebe152c2a68bb307262f0c27482b90c2a18a45df840508fa162c2ec85eb077a0f9c5d6419b87762ef40338ba9004a00ac04184c9099a03845e081051e7e2e1c3e88bac80f3380c2c68bc502f62ec40338ba903ce0eec5de8f31021e00cc06f830d060e2ee45d98347072a01e4388819b09a2162c5df8659092d16360bd8bb100ce2ea40f3808907762ef4798860f09aa1bbc3818bb51c06163439c8b87068e1c3c5dc47038dde037c1dd8bbd02f62ec430780671752079c087808305f60bfc5d98bb90e060e541a3854b0a9a1f8c39c8bc30e5209b43858bc11f62066a377c3b700ce2ea40bd8bb107762ef426a81e71e62022403286ee8e730eec5de84d500ce2ea40f38f310112019437887791aee34740bd8bb10c1e09d238acd770de234743bc8274876f009401580831e9905ee018817b1c063f045da417b876e00c47ba83030612))) (q (q (ReplayFast.packedGroup 6 0x2e1c031830105fe2f145dc8c2d1fad048e8bf8bc1176a01d4038831700c22e1c0418123175e095c5d987011a761b3c12c82f7177e0254070830105fe2f145dc84cf1a3d0bde0918baf04ae2ecc5da83170e0234ec367825922fe2f0403a807100c22e1c04184cb1a3e2ee417f884501c109665da84e500e9095e8bf8bc1176a01d40388061170e020c6e48fcf09be2eec5df819580821f5a091d17f17822ed403a8071062e01845c3808302461b3c69d916f179a2ecc5e284e71b91048e0308725170d01d63368257177a0c5c0308b8701062f0413684cd00ea2efc6db8d590f12048c5d980931b862ec433184ef178a3d1417b83bb1f9e0a145d74123977a0c5c0308b87178201d45df8db70eee347412c819517620bbc451870102461b1c19e828b17520ce61ba8bb6832b096414c8bbd062e01845c38bc100ea2efc6db87710efa095c041806f1f860bf440781591b8618d47908bc501220bcc30b87ed17561b1c0ca88a484b301d45df8bbd1782095c041825917620bf4424425985320c5c0308b871b6e1ddc68e87711aba08dc17787010d8e0a2c3318bb7178a30b455082ff1b31095619e834704a9048e2668061170e09b4031829905de2f6c1458bb707da2ee4616834722ae1cac451407584ae020c04a8dc317622f045de8061170e198c5e282f707760a145d78075064a096467640758cc62f145e0866915a21aa40308b8705ee0eec1428baf073e2ecc1458bb7099a09b418b8083227a2eec2008c4900ea3d0c2f1833902450e7e17d8c2484af2ef418b839f0d4e095c331866d178a2f041dc913f17610ee615d84c900c22e1c17b83bb050a2ebc1658bb3046e0ee21ddc061170e09b47fa4257862e13240308b870cc62f143368bc104da095c35e8e2f17962ec47b98baf007e3df4367876f1b6e0fa212bc061170e19b45e0826d17f21324031806701060eec5d88f73175e0a445db83f307da2eb45dc825703ca32248b28bb3172635a48ab43bb80c22e1c17b828b176e0fcc1f68bad1772079436383e887731cfc30b83e8873f2b4474443178cc62f1418b8bb10c1e0e7c5de43b7a2ca2eb21cfc31717620e7c3318bc505ee114422a844b1776139404180711b922ecc0308b8700822f041368bc3062e2ec426783b7012a42b4070856105fe3d0c7a0807c876f2f040418ad90bb6177c091439f862e2ec40308b870106198c3368321178a2f0417b860f177a01c422a844b17862eec02084e51b9203845d9839f012a2b641f885df17590e7e5d98bb900c22e1c228845517822f0c13684cf1e82347c75d8bb707e62eb218bcd7f1ef22ecc0418663178a0bcc17e8849048e2ef42648fc304da13843348e51177e101430b8317227e2fe218bc061170e3dcc5d7803f05fa09e41188fe91ef2018c5688f21134245441488ba9176e3ef486d88c71755091e17e8246831b0af418b415585da356a030c62700c22ed47bb846b178209b40aa8bad031a2ea47d282db899a078c0ba854d05b600445c542db82ea0b6a030c46508d62f040aa8bad08b22ef48888061177d06366df837902aa2eb4033808315a206340f281e117722eac2b08563177a44445df84e1181a168c2478d0b073e23020c6c379031a2ed423283b70ac201821dbc155175a45845df437980ce35520c6c627031a11945dd427b9ab2397c21c418d88da10040aa8bad099a3ddc1368bc30bbe0de45db818d07d609ec1098bb10e3e0a1c3a5437980d205545d68067010605840af8d1b0a960cf45dc843907ce1dd46ac871d0eba356c1088c17011206dc8ac427b9eee05545d68bc322222efc20084cd00d209b40c683eb05b62ea413d8baf051a37545e2907d1ef245cc68a8bb285b7078c2a684c084f7019c035809500a208ec01b841515a23f1c7ef4277899a38aa13acbbd176209d45d784e9178a358c6ea8b8684eb2f3c8544247972a09e20abc08309ca055c17e81891091055e22a84e515a22ed413a84450a9615841238ba91e860b6c36786fd04f609e419e830902ae07ac5dc427584da00d41ff8407081e2eec5df84cb1ef237a45d98ae31789062603380830216041c5e08bad04ea45940c48257176d09d67f48f73175e00fc0838bad02162f0403180e3019645cc12b8bb7052201ec6b482791ef245b45d9915722d245c212bc33d06b20d545d48257177109a60658f67175e09cc367876f04d2032c7b38baf04e61b643c786cf0e6e19845e084cd205e10e45df83ff0cc62ed45d780e3019a2b442778499092233948124273807e038c75d807f175a0a3c0838bb484d3019c041854b0a9a2faa132c28905d2380c03380831ad21cac040829d1e86085619e815e83832eec02082890fae2efc36c878f0d9e1bf42b3828905d2380c856844b0a962eec1bc8bad0ac22ea40d18bb9038235b47ad8e2d176d070605f81e707c62eaa0d1cba903d630520cbc4d505da380c0cb8bb30116068c5d88e851fe9068e5e182771fbe2ee41ac8ba91e8615340f58b8a832f0bb470181971ef23a145d841979fea34a20bdcf57175501e60f2807882b30c2c42441278c760b8a060c40509a61dbc21d860f176240bc2a580690ec61cdc0468067010603045d987ed0c2e162c0938bb505fa09e411882a107260e546858baa824f019c0418e030f6207ac5f540c1880a134c3b78dc7087501e61f3821280ef) (ReplayFast.packedGroup 6 0x6368bd8189977206240c68bb0838317ac2204197994e01d20c6d181067a03045d481eb00ea038c0658061170e018c3d88d5b0d9e1c5c6a78197029e06345da8bbb048a0c5a0cbc0c1175207ac03a80e300c22e1c031806701062f0479f810b175a2ed46d383e71da62eac8af8ae6831b03045d481eb00c22e1c031807501c61ec4367833d018e03140338ad109d6053c5da810d0d862edc1a8835b031a329c5d7418d84763cba0a7c14f00e9062619e80c117522ee40f5807501c601845c3806303123a6474e8289175e2ed40a8c00d0f623524367800500f9003603a80c11752038c0308b87011600345d981511f9e32e45dd86d51d95062619e80c117522ee40f5807501c601845c38f4302e22eb479f8107176a0a240c48bbb08922ef412a8003001e349c20e418980820c5c6d886cf001e34ec137414f80c206245c340c1818201d40308b87031a0de413a814f0ede03041bc854b1ebe261a0a7c075018201845c3814f031b06245d8414f8d9e01d40608107175a042c5e083790a96038c0308b87029e0a141458baf176e06345e1818b1d962eec7e78bb308960bbc5de84cd0dd60d24616418d8aaa0de20a7c0750182041c5d6837901c601845c3814f0aaa2f0a0a7c18b010103061bc8275176a03045d882e900c22e1c14483790a96053c367876f1a7606341238271002e10f20c6c3790a96053c367876f176a03045d882e900c22e1c1448d3b00ce020c5e084cd0872005c10a826e829f019c041815f00c22e1c5da80c117620a241bc807501c6031c062806715a21a7c2ad8555178609cc03f8081175e010417b8cb51e5e2eea060cbb506f201d407180c500c22e1c033808302be1a7c1ac835f176e0a4c06086cf229a453a060c259177a2ed43ac808300ce057c1ac8bb706c22ee403a80cb1ece2ebc8a58061170e00fc14982eb067a01d40c7826912422f1405d9173031a3cfc5d64075832e2ef42728265032e2ef403880c1176201d40308b87010609b45d481eb03c62ee45d68f351766053c0a38f430fde17ac6e8414f832e2ef40308b8700ea03045d8828904ca09b45d481eb1772020c0388f351766070418186cf1a76345c0a78922860701845c3807501822ec41448e03010107061818bc1032e2ef40308b8700ea03045d882891c060cfc2a98bc31e86020422581c0867f065c13ac561177909961818bc104ea065c5de807100ea03045d882e900c22e1c1448e0300ce020c1328bb3067e2eec02083171b621b3c046800f1a762efc13784df067a3cd41ba433f832e0ce62258bbc84cb09d403a80c117620ba40308b871c06018c0458d5b00c22e1c03a80c117620a241818bc11ad20c5c5dd8197177a1124132431780823df2181c197077d0bde0308b8700ce020c0c7815f06a62eda13ac197177a458c03a80c117620ba47018061170e0a24136827503462ee40cb8bbd00e2133c2658bc5177e02546584275832e2ef42a99185032e454a136c197177a096603380830ac205820a3c33d00ce020c0a38e2484af019c041854b02922faa123c60f2315065e0cb8bc100ea03045d882e900c22e1c1448e031fea462a0cbc43500ea03045d882e900c22e1c1448e030106358c13a84cd178a065c5d98093060e03840368ba9048e1fcc12ac0630f62356c6d88e3b0d9e1cac0038081029609ba0cbc0c1176201845c380751ac62f140cb8344848f019c0418ad103ce078c5d58bad0cb61aa40e382378b3606ba0cbc0c1176208dc04584cd00c22e1c03a82e90512380c03180670106065c6ad8e3b0e56152c12a826e832f13340308b8700ea03045d882e90512019c04181eb1752065c13787311a761b3c20e800902c2152c752419783d62ea40608bb1067a0cfc19c418d80c22e1c2678e0304b103060c6830b178a01d40608bc106062ecc045830917720b947018061170e091c5d78197099e380c0308b871fbe095c12ccf7d1b621b5c8a28d451ed5095e11d803904bd065e0308b8700ea0a4c5db8e03031a0c2c1818bb30612091c5d78fdf06b61aca060c18d06062ecc1858bc500ea380c0308b87048e2ebc0608293176e11442338197177903061818bb301160c245dc830b178a0b947018061170e114422e8bbd17761354200804100fe36c436781e903ca1dbc0608bab175a10e45df85ed0a961102123c03f051e01fc36b8d4502450636037807500c22e1c041818d178235445df8247048b0a3c1224247831a2f04037808308e2136c82280e1176619845e286170cc2199c3188846831b01d41888061170e020c7b38baf007e0a3c7be86d71a8a41d4854884882470b9c0c64075976a01d409182471761048e8bf8bc1176a01d4038808304b2048c26784cb178a2efc180809501c1048e5da8987176a0c5c12b8bb305de45fc5e0826d00c22e1c03181230116356c39588a3067a096403a807100ce020c17b8bbf012a038417f837597720d1c71242f7976a0c5c12b8bb305de45fc5e0826d00c22e1c03182f70247096412b8bb3046e01845c3812305162edc5da807500e20c5c04180bf185a0bfc1f680e10cc60cac04a8bc505762efc30b873e85ef185c045889884af2ed403a80710106095a091cbb500ea01c4041812304af13946e4412382462edc8bf8bc1176a01d4038831701062ecc380872b04ae211427280e084af2ecc045826d00c2)) (q (ReplayFast.packedGroup 6 0x28a434886a10d6e0dcc5038ced11ea38841fa447da0be38c2220c5d101c110f62e5848b0b9e038221bc5c909f110c62da8540882b30d460c817117450fae62e839518c10fa623b850d0c310f8e2fb9050877f0f1c1a243bd865e1f521ddc4cd09dd0ee60238425217a02721dbc25b04be18fc6c9439f9c2239421bcc4cd0fa50dd60f1820e86c30604724435f830238da1adc17d18dd0d4e2aa90c286a341ac3028ce7004204da1a4c10720d10d1e2eb890e868b0fdc1fa83439b6a1aca0d6c1f903590cfe0658e76867303ec05a43178c9e3faa05cc7710da210e405c807c8607327423782f789ae123a168c1811c92349471b42c982261bd214ecf7d099a33da13acedb205d09ce06280cf045509c631f906084df04640d741ed823207b40d7426d81f609a602a80b084cb193c75f4259a12628ea12bc6391cf109562448e7a848f18fc40f42458742231a121c2c90c1108ce31e8c8e842b193c35941c7a0863c841e0811f1ef20dc20d1c6531cc1065e78a8732831b10c47db41899fca3dfa0bdc64105c5054654981510af215ec546417389ae12a42494157812a13847a741519526054454c415589fe08ba0a8ca930aee2a3a0a7c1ed2201048e091896312a615a44ae414783f242c2093c1f91a15048e09190c512a1048e2ba894c81830c941fa40bb82e62e62041c42d21bd020637b813080f715ac81d40778c760aac3194075861a3d4a033c13b1719018608c9066801f03cc0aa400d80c2003c006807500ce2ed408682ed2315019e033814f1761019e6c4800c801f003403a81071eee2ed2006c0c100ea038c0308b87001a003c5de807701023cfc8aa84cf00ce2f145d8855303460d1203bc077176a01845c3828900f62ec2040c06100ee01d4086800d001e0efa03dc077176a01845c380bb17d101de00680750196020c26c898680cf003c5de806102ae2e1a007c0c1175201d403084cd09aa2f0479f8077178900360308b8700f600345d8800f00ce0d545db829305223ffc5da406780ea032c13e400f801a2ec403d80c1175201845c3800f02ee05c45db8bad06aa38a2007c06701021b5c6a280c11752079c5d5807b001a2ec40078189176a02ec5d781231766090c1d08f25024e402a091c07501c6048a05dc07501963d9a033c07b001a2ec400780c1175201d40718061170e018c69f8005007e35245d7833d032d003e033808315a2022c046808917662efc5d5824307423c948058d0b0c761674354400d80f603045d4807501c6032c0308b8700ce020c0068151175e08cc0e386cf0daa1cdc69d871d04de0cf41a18bb7001e06345da8d81176602ec1f083ef175a078c5738d41036e02240bd40bb80c22e1c0418151175e08cc03a80e3019601ec00681c70d9e34ec137833d001e1cdc0c68bb51b022ecc13880c1175202ec7938c4f03ce2eaa007c0c1175205445d78233001a071c3678d3b04de0d0c5db807b00ea038c0308b8700c605c40a38bad0f620fbc00741c782a22ebc0308b87007e003403a80e300fd054600680c1175201d40638061170e019c0a88171175a3cfc0e386cf062e2eec10a87310e561de4122808b011a2ecc5a88bbe848b01845c3807501822ea40b88bad1e7e0c5c5dd8f4301c6018c6ad825708922ef471c8f7c842b003403a80c1175201845c3815102e22eb479f81c70d9e085403d8177176e0fbc71e421580c22e1c0038f7c838f01ec0308b8701822ea40a88177176e05c45d683ef001a01d4071806300ce2b4469d800f0f62051c0f3826f1a2e2eac1188bb31eae3c940e382d10d51003e0458089001e2ecc5d58fab04dd0546006807501c606345da815107c21b4c006808082a306345da800d00f603045d4807500c22e1c05d815103c62eb479f80810db21e3c10a8bbd1ac6459a10ac07501822ea40f18bad1e7e079c5d5800d019a031c0628061170e019c5688ed9042a0f8c5dd421580be101c01b8cb50abe38ca040c07501c601840408b8682a300340a88074817703045d4807501c601845c3808b011202ec5d98bab1f561cba0c6c00d00f603045d4807501c601845c38107175a078c5f8872f176e0cf41f6818901160224745418981822ea403a8107175a078c0a8c0e300c22e1c03187b10d9e0202006c07b01822ea403a80e300c22e1c0318289050a0a2c5da8baf176e042c08383ed17822eb40b881e3001a1ec46ad86cf1ab23b2c0a88bbb001200146a4826b0f9e0ce2006c0c1175201d40838bad03c601845c3817101160224756800c82a301d4071806100fa2e1a03dc0c1175201d40718061170e018c5dc81eb00f62ed40838bad02e206245d883471d3a05445d7418980f6053c5da407b831201845c3807b051e0a2410a8baf04762ec203dc07501c601845c3806301822ea45dc81eb00f6356c39587b10d9e06345d88347053906360c48061170e063401f8baf032f08ec03a80cb04fd06360c480c117522ee40f58061170e018c03a80e300f61ec436780cb00ce020c69f9165175a3fbc0cb8bae80f706245dc80c1175201d406580c700ce022c0468003001e2ecc5df818d175e08f45548bbb042a01ec3678d3b048a3fbc5d84245868e09ba10ac075019601845c3828904fe2ec203dc07501c601845c3806701060c5c03d8f3f076d06360c480c117522ee40308b87051e06345d88347105d) (q (ReplayFast.packedGroup 6 0x6c5eb864f0c7a19d433b80d5042a1bd4328866f03fe0c146d94817993219d406a88a50fd208f440b881b8572438418286b2902f006c64c80d522661fa433b86750c7a193c10a8651054a35bc33742c5858a3dfa405c641015a0b82162c2c50f75202600d85c709f2408a403c3050496167c66e48058656200e07e81d886ff39ec1bf86f4900319f410a40a1803642440d584890c6e0e841cf8631196214240508fa68fff1e0434447f7867604da3d3c5a910de41cc3c0c01b1c2119660a3862c88570f5c32c86b286ff1804837434b989a0772133c63d045d097600d808f15d600dc64580d7885610c2063c3f11f9501c608b816080df29ac0b0406d88021092035c281157900a61978267076a0d2a013c17102d22aca00dc37f1216221c35a88770a16006c44085c1005201ac34886a10fc21ed43c987a700da01bc46a883511ae3c6c12780271f022152013d037004e1c0477e8e191b3d01be0148cd91a0a106c03780710b660522038c02900e240ec40b87fe80e3208c403406f907a1c12036c7930f6a23bc467883b100a23ac66c8dc5103e3e0420d88bf103a397442c406b910200a428588cd1006238446e806d0d1e118435088df10721f843da87931b8a3e0489c88bd10ae397440d401b910e1ad443b850b121640dc06b80c700e201ac110801b0ace11bc20d80290d1616bc21685c11d8e01bc47088df11ba22f43548def0c7e18dc3d9885712b623943e08f91114101be44386b510ee242c01485af0d1615cc40488070ffe20143548def0c6e1ecc4058cff1f1d00a644c88030ad6200200dc8870d6a097443b90370442142c063807100d6006c6ff846e804b2bd4354401b90ee009400d81390a1601c4037806b0052009c230843309321fdc12f8b8f181630046078bfb099a1e0212ed037110e1ad443b82210a16242c06b80c700e201ac00d80270d1616bc2c3846f0b82106c21680b110861aa431f86370cd2215c12e82b317a5210e00d9037110e1ad443b8221018e02c434886a10fc21ed43d38843118a23ac3548f8f0c6e241a421d0371bde1834421824f04a61bbc42f406d910201b4035802500362e7c47f85b30271242e44386b50b8a21da45cc56d19b1169e2d38e82902f22e445e881f102d23ce2d4890c918f34ec367841c9187133421c48c18b160662452c0ad02f5228e05b807c913315e42b988cc850f0a1c5ce488398ae311c3078c5a8bfb142c33745cf8bfa173a440c5af226d212610e894e908f147c64648458d120e8c86943bf878e42141df483f860a1cba41ec471190d20be19789dc903f04b489d4347868e34bc75f480f87aa08523facaa70536297a3f9cec90d9216c470044c181224032162c743058900465c580110981167e2cf84e115391fbe1d28d0a8fdb132c24e84ed1af6027a0a8c5870b5e1522091c15102451fae28d8a668fc70f9c6a347d78ad615d44d747d5899e13c23e9c1f30be51f4603b84e31e011f3e288866e8f9318ec30182a90c5d1ebe1558e1e8f5b024c7f94781807e0a14485477780a610ca3b9c4cf20311d8604582e71ab51d7e38a8dcb205d1876261861d09790fa628d819307d11d7606680dd04491d6e78c85f28eb327fc4b7819313cd1d2e0fc81b08e6303ac398474989c6123a39fc02b026d04fe0198023027d1ce639c871a8e7b327454e85648e73353c3124731893a1cc2399c51d1e211cc62658d8a85eb24ec4bd812d143d0bc617a82f118b91cbe340867b0d0e3f82395c121219906b60d685a48c4f078431341c7866e071a1adc1e106b50b6e07a82da8e5303d4589471f83e63a5a328c6370ca1199e06d86668e2b134472c471189363f4a387c4cd1cc51c1631e8ea28e0703948644701864a425a069c0cf01a51bfe01d90e48deb18dc3d646ef8c7e2e92136c1cd04d907b60e181ec8dd71474879402f811e00ba0dac1f503691b4e07f910e8d8f0f5c72546c380d63b3a35ec33714d91aee31f88948ccf0f34853465b8c6e2fb2326c25b04be08f487c464b81f63b92323c0fb1f69051e2d181468c6b016c683462781ce44aa312c1e721ad18662d885f2846f0afc86c41f783ee3cd20e5c1f90232072c11b46178b4632ca2ffc3070c523bea184c30904f917a631f84128b9f17dc2ff86ba8b971a5c87f4437886e29a451c459d8c7e0c941db8ba48b2316dc7f6434d865e0d322c6c5b31e3a1fd2273c5b319f1052628b8d050b2204ac85d41458292051469a44dd8bee42ca26cc5f709571084255903a886f142c21b448b87b6234221bca45086e122c3378881110617242e384d88917163426e8567148a10dc2e085c5146228a42738a1d09161f843c987a719b2321c20d84711d46283c03d8a3e8b1b29142d785b30b62169c2f185e7143a25e45078a310a2e1714514856b09161f843c987a719b244ec6438c430b21137644188810be607cc52284dd121d139e2d78a451102220c2e4890f0b0e17cc26ec22320511366676902889573e0c3cb4495814e0e2a21bc5c10b8a10dc6568494886f171451485c70b921a9c4408883205633b41fc88f5075e0f341e583c706e610dc4f189f50be60cbc34c8567148a1a843ef874d069a24e224ad02b0bd61714514863d0b8e170424985c9141e18fc44088830446088449c890f01c202d45228feb21ba20f44f1448b9102220c2e285c90b8e) (ReplayFast.packedGroup 6 0x24d203dc07b086d146634786a080f701ec35b89d6883f3fa483e866e84a30a245d8407b8d6e1a4c1bb86a10fc21f0c3c987b5071e01ec5018ef91efe209440f804b0a96161409d899312de24b443289fb04a204b420f8535180e146423384550d7e30146018771118516163498584903f1a4c1bb86a10fc201ec4fe8793178625bc496881f13f52f0e34983770b0b1a843f087b517861a2c81685af1de101ee34983770d421f843da8bc300f61a4c35087e10f6a2f0c816858522923f225e1ca031efe06864c98253138101ee34983770d421f843e187930f6a40b4501863f0bf23dfc412824f0836068475489fd13f201ec4fd49e38bae278a5ddc0f50e652d4635a8a34947f03945dd41a78056069a51cc63d14710f4e1e98a3e930f0f1c4c344958b8212523eac0f70fa908de072823694bb03d452e437981da0de229cc53916a1099e28282668e3f042438f452d806614b241fc39d107d1cae1ae872a828b01940a24bc180d238ea1d8c1e907612efe1d0907a95c7132c5714bbd80663c323b9c2ed0ee51b1e06d86c69777011c7484bb981d63b52292c03d1c9910f6292843c859306141644bb781e6456a54bc2e71ddd243e842890e94bb1334732490b85123f72405d0851215068640581a112b124fe35b89f8927b24f42b58579127d24f649e857314b9206631f8ea889232a5c40c8490976b15cc28d8edc94cb159c2f98122918b0f641eb88c48fd71fac53248d99d7e1754483433191b20cc20cfc0c9033d0e6e197839a82c7058c84685231fa92e7e2c38f0b1e1e16fc5cf84290921265e4ce8575132d2ece2c1854497630ba46d54a558d261a3c52a4baf975a1a1c5ee4bad835216920d3c033003e242c46b82a3034e0382123c0c9042e07e41234bab8baa0d1c064821d11bd254e358895291eb0d142e383cf11ea237a50dd04b14350df64c7837d123d1d56197875496272c4c16e4ba981f60b7a5d2c38d077d2e7e54b8ef6973b19047554b99822e450a513c6910d1e289a5cac6910d1e1adc5384b8f81fa09a24d4cf7913512e3618e8d009717015c02d81dc90b7216c81f4b8787b6195c4684b51823a149a4d4c27905fa0b723ebc7d713512c4e82082de95cf142427b80e095b31a746708cdb07592b462fd858e9367339c4d948e58852239240cc4e1152d067e10b85ad033e2062554c24b0c612a5e28f85a9035a04642d24a938d6a170a436d043035221b2547c937070a267a546c3dd07b626ae27d850f01c126a64d4856f13550f461e883d301c121261998849074d291616e8a4505bd2a0606a8c7294db43c42a14a6b99fa17ca499c933126215cc50949338ad615e449948ff8b66228447f447d8a3e11f2534c1ff01c1208e27c882301c1299e2748fea875b0ccc1ea83710b9231d40b083ad00622f6252fcc7506e12486274892088fb1a2c23e46bd8d7a2a5a1e2c3c512151cce0b490788b0316043994a598a0a1862526c0ad0b7207622c6c2211f2a1632522c05704bd28fe19981f9074d201e3278637100e085232cc64f0c6e099410a86810cfa19641d34a398652340a518cd9f0c9e09946568efc945316bc3458e828eab0a6c809450d8a3614322cac4770a36064c3aa8594892b171c24a450d8a1a3e423d6c4f90f59201e403837e943b1ecc3e090b8941f0a6c77945498b6e15240ee80591e45281e00d86b293eb087410b8cab003606941d449e38baa03824d7c3f1068526864d089af093a126c5f049af98f212845f149a197ca320424f8c7a930f0f2c898890686970d2c0ed497987fa25761e5838c92a717244a78d0111dd06761e3908511c2085c6cf819c92a3170434e9043038e17240d74651878e421483b8651068f17541a34651878e42141fc90770ca2085c77a88ef0d6519461e3908507f241dc10b88ef0f4a429433e84db0ca242fa4a7c5c710bd1e961e387a49047088c2f947ad8b66208a00dc01b0f59130600d84c0877f006c1df4635803618d21a1c01b068510f600d843c83ef006c0fb458d803616321a2c01b06890e7e00d839e82af006c0ab494d803633ba0d1c01b03450d1e00d83469283006c6a8493980363cba491c01b1551030e00d80c280eb006c03a46ed80361bb2490c01b1a71243e00d9014921b006c80b490b8036423a18ec01b0639241e00d8d2e91eb006c71048ef8036243a475c01b1b69209e00d8826878b006c1e248e58036293227ac01b09e9238e00d8a5891c3006c86048df803623d246ec01b2101235e00d90869043006c41048d580363722467c01b1ea1233600d8f34918b006c7a348bf80363d522f2c01b0bc922f600d8ee89143006c4714899803632c2443c01b1cd521de00d8ddc90bf006c67640e18036038227cc01b09f100de00d803690bb0aac1bf48598c860ebc75f48578c9e3c0415586851cf6051c1d548558f7e42ca424cc7506d5208e00d885c8883006c31e864f17ae095441188430ba60a942f28d030881210e31e864f0912095412b824b0cfa20ee182821490733f6c05a80fd0cdd20d600d85ad0c9e18dc5eb8e830cea19dc2e882150c5a34bc2d18329043a43b442481d921de19ba411c01b01be033406e84408f2b37143ca449580363e84282863d0b921794337864f092a243a400c6b10cdd129e00d8f85064a18f4327881d0cde1aa428484f7094e34bc400862c903b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd341258a671fd60c5c0ce86430796265464b819f09261fd415a88e1042e33a215ac84b086e21fc4b4419f833e16b4470886f10a5092e1a6824b0c7e0c947c28cf3134a0f3c4778a4e849726541a6824b0c9e0ad4162814d12c50b163278976856b092c327834d132a053432b82b50caa2664327814d073219540cf883511dd092e4ca834d0496053416283af1256266a4bbc14d06820e345d5492b886e25dc495499b932a2d424ccc4930feb1ad42e189d5150e2a7c55387f5189525de60286b51f2e27c43d9882f05363dba4b1c92b2116448460286b513e228dc4178976906b087446f42c5829a0d044d286b31d7e0c44346883516a224ac21b85f9058a26fc4de89c3138e27241978c14858b094c1628c0a906b067c5f0424b932a0d345eb88350c6e258c1e783cd078e2f6c42f863706fe138412549638c6e20d44d286b30cb219f44b18bcf06fd26561a68f95132a0f2c7f58a670b9223824cac9610699259e7ca895292c33e544f983cf0442171c46f434d869a1bbc4b383cb14ce2e1c4b08d9e92cf0d34436892b069a1c046448c0690db3e144368bc5155521b62858efc8b2b0f1c1518d9f03e622f432a84db1df90d362ca834d12ce21b449583171fd6190c21b8c0504a6287435a829b13e121b634e833320860efc1e981c7135a06bc2e6886c92cf0d342e085c51fd6190c2ca83171836247e21b85f9123e25a44b38253132a26644cd83e9132125a650e880d053627a423b89ee923f270c4b489c713920fa44df434d869a24ac1a68595123e301435a89f113ba20bc3498a3712ef17dc7c0826b14ae1ecc3a687bd0d8a0d3c2e5854f1445247e49583c70cb210dc4ad81910ce225dc6028f970f661ad467f8a0b14463e2c516434d939e306c4c889df131e1a4c1d785c51332247c2b9834c93bf306c50649cf939e1a4c34789e0939f277c21b8c1b068216544e78f970f721f9435085670b8a28341e783cd126616bc5fa4a2590be19ba506c34113e7171c2e4885f1349273e2e289bd137e0cbc21b85f9138e273c5cf8927176a27224efcc1b068217244a7850b1535273e4de89bf139e271c4e289cd865e17dc62245958b2a2d424bbc3c7210a06a45f089a48ce31a6c5d245959886306c2ca8feb0b82190c4e68a0d12ee10dc4f98671145d237e1c688de8b2b310c60d89cd141a25dc21b89df13e60a6c1978a3d0b8a28942ca8b9f145d28f66218c1b13e6277c1978437147a17ec52a8a19188a17145124c458ad6145476e4c1b878e42144a88c45129e03741c68c1a988b0e348814c438c6e3aa418b85c52116289450c856b0d421f843c9884f22751f465668b61051e2cda03bc0770fa2123a616cda10182330407d882098573bf43218f98984b1a2c31d8f129847449c21c4c1ba18e0fdc10d885e982f00c40d74b95972a1a8252fc33314be0e9a3f6c0eb0fd9305623b8cf497db01545f64a618d6a2982608c69d0429303e2cf862c869716dc00f81350695124624888f292c307cc45e436792c2450c1b343fd8c960ff21a2c3cb0d3a0d12606c46121a9302e35a89f0980f0c943778ec9071a20aa602c6b5139530061e3865892571ad44ce437d86fa0dec1c2892a97f728840c98972978b086c5e24bf58b8e208a248d06b09212fc60fc80e094d719b463e8a6a97db218413480cb057126b67bc909a8aef15dc4d64beb8816245a338c29b0ce12fa62f28bda97cb378c6ef82de97c70324841495f92be11dc4a54be18ba2217a5edc64f135619ba50eca1d1efd2f6631f86b11011072e0e583a6922f32d475848598c7e245a2e5c5cb10b21372338c1930ce12a6e31b8f7a94af1a5c1358fc51f0112d67b6881a863f190418e8f2d014e368c40d43058c7e032c18f830516260b7c25a866e8e9f161c3a748558bf23ecc42a4a319462193c527c3cd079e1f5e4d58efc8d331a64527869514ad1a6634b869915351f1635a87c48ad31f5c4db89b10ad226b25e9c64f0c6e39ec316867d10752c4614983f894fb254c359498589ea32ba41dc2631076260e7398214861709fc874830a84c7325c13186b28c6318bc3188601091d258e355906f0c5925160d1862e923b025406285010c3918462fb86108c0f1084303420b8c72323a102c205123a082c4c2491d928a08144c1452b8d92118c0aa420984122472246c1a50b5a14ac24685a4914f3c5c304486196220b72117c8610536229a103c4ff0c7208ba102c207040a29f2104c963041225125e7c03518ed1b2e4a486b51295063e66588f7006632ca0bbc17718d605e460c4177831e05dc60d434d8d421b2c1a64bcd86420fb415983a4979719f43594bc5844623ba54ac2e915292f0e0738d3097630f343764a9581de0a2471142938196036c113428b85260a441458c44901b20347bf4a71807a00ec006421381da084a1b6ca9506d928062d88a590a0a28043e98e42940314141c546918d1e1a44538430b86161aca3cac56b0f2924b631e892d1263024c04782e0925b18f434d85d50bae1e442f2911501c1246631f8f88922f39b42f2910701c1219652c8d1104cd20fe34090e1107e1aca3f5c0f100f91c8e39187ea8e9f16bc0418f0f0e9e10b427f8eab0a421f4c2f98da5196612fa03dc6b7125a1adc03d857310ca17144fe486580f615ec500481f922e15ac48c46bf8d163bc22c2c9310aea) (ReplayFast.packedGroup 6 0x11160d187d6879f2a6c10a81ff15cd0f26472890c8693054403d80a10b720d2405683c90f5e035477843c98692205c05043498a020d220cbc67f0d06065a1a4c15100f602841a483c90c72182c33b865b0cf63e8454d87410f5a171c37a88d508c234221e4c15100f602841a48fa10c722a6c3278c7317f20f2479b8461042a416433e88d512890d260a880a100f618e42dc8a9b18e62fe41a48e6919f6196433b8e9f0dea10ac79388048693210c79b82650bb105461be80a102a21a2c73483ce82a302841e785b9088a19046508f8919f619ec24183490c82337c7c48517042e087424a8151120d145e2dc86411f1233ec650867b0906337c0568f1f03b20464295851707f114ae5f786b104ad120e1e387411192248435943498b72190467d8f89069226bc24143498fd20d2445244838b7219040568f1f03b204642414445888a02841e785b904b60e3429586a915262caa295c63d079d145e67d86b303f20c0443b8d0b0b46130a24ac38d0181121e220863489072a4409e8021112911fe2c285790af6285a222c0a11f2a0f3c31e85050b92171c4a98a24888300d481343cf8142067414b9135064a18fc43689a50ca20f341e78bdb08821ab452744418c7e0c94376847f069308f440d42ab879e2ec214bc25b0339065e41d86f482a318e40d1911e81430df40cb829700f618e40a88bd701420aac6138e7b07b20f5c2418be88143065c14b807b0142054440e8495063e1ad484582970d6e296c525898114e629e453785f70a3620ca18fc64f04ca175c741830507bd05460a88297205902865eb864f0882095c341867d014208520a8c197063e10b42c3886502a10c7e0cb829700f618e432785050cde17140c1848717ae0c7c1c48bf918e611141e4852b0276240c2e5834902ca300c6048bff00ce183c49443c997f216c431c83c8863f18e432785050cde17142d88bd717f21adc18f87e1172a159c1e4ca5914d622fc5e5431f8f6a264c7c08a04852f0a5c40a8196852f065c1e4831f0a2e197c89086930b2a093c7bf87b30f721ef43f282970d41165638085950ddd0f2628b831f0cbe448434986b50ce619c41e446738d421f843da85c31efd145e18f8197078e4214119867514f90c7e3398517032e197c2fc861522421a4c18f47598c820c942808c2a863f1ad443d8a1713e220bc622831f144519ce0cb84950a2f197c28b83410bf2065c89086930d6a272c50b89f1053620bc6228a23068e28e4321856b8b86287228bc65f0bf217143ac908b0f8a170428b89c513d6284c50a832f0326146c33945178bf2145c19789bf13da15ac35087e10f2a264228bcc4513da271c5108bfb0a2e19ce339839a8f8b422c4de89d913b615ac35087e1131e1e563da8f968eb3422c4b6896b12e225cc1978c44863f0d1c2ea869b01920c7a32fc65f086e129c0cb465f832e20543ac44f58b62383c33a867b0c720f1c669865f11921acc0fc8ec70c5213d41118985097a3efc1fc47598eb21e5460084368f2b065c7d08321086d1d663ac8341032e10dc89086930c9e28e41a386b5142e27c451189cd146d1d6621b819706820c82309c21b129d0c86282864f153617242e38a390642038214bc9971436140414b45cb92060e3409d8af486ef00cc0d74197832e24fc0cb88090d6a282a14bcefd0c8613720cbc6b7032e0ddc0cb807b0486275c81685c104b63f8c1c4899310ba28147ef8759036620a20cbc19710121f120cbc243049e1ad440489dd10f621e443a825b133a172c1388a3705761a4c2fb8f1b04d6065c3d98295052e1ef407790b30c26190c17684d51dfa351c27d81df149e42922e5c99d13ba1a4c50b84210f2a183451187b30ce21d343de89f10b9628da404c24310da096a1e0c68b0b5e3bc412d42438d6e0f041218a028a1b1a0c60743e997da22521e4d0c5142d0f061e082430cb90f061e08243127d0ebe2e4864f17ae0eba1e0c24307920fa481683c10d3a0f4c1ea868b0666170428690af0d1209bc7fd450d87aa0ccc42383a689fb0f5460841cb87aa0ccc7f681cb0a890fa612186b7205a27ec2e289fd0d221e521e4c6b7079210dc2fc83c1048621ac4b789e709fa270481685c90b8a17045c385c70bca18fc4fe89ff01c20fa432187ce89fb279c81685c50b8227f44ff87590a190f2635b86150782090c1e488b509f90f2612183c107921a744b789c1205a094c04c85c10c6e193c403883915ad13f681685c90c9e0ebe5c383ae8793090c4c943c184860ddc35b83c1048627e21e0c6b707821a4c121807b205a18dc2e289fd0f2a3aa44fd43c1848601ec44786b5149618dc32785c10b8a41fc5248795148e142c44085c706fe19bc17d88ce8487090c1e08b50848706741b983c1079206741e088091fd6190c35a85c309fa267451b89cb141625d43d9868f0bee02643de8d0f048520260ce83c10f8913f62e18f1b146d0f263808c2d0ddd0f060ce837310120f044a885c50b823fac18b8643123e2a3a1e0cf850e021bbc6d080c10436088c1e083c901c202c427e80211dfa068c551480986fa06723fac249107d035e29080d6875f18fc40443ad8b8a2b621ccc5c507590d3627489f4858b03145c6425d80aa097215ac40315c5092e32a88e0818f0bfc063419f8b122db20cec34d04960f2c5338b87033a367c10b8858833b)) (q (ReplayFast.packedGroup 6 0x319a3bdc649018a03340658879186a233c18a8ba304ee31ac04f8c6901922cfc0bb818517fe01c408b85630ab6102c31a89348c93031406680cb10f230d44678c5f062a2e8c04f8c69093212742508c6718c6102484c90cf0c2a24a463684cf05da1e0438186cf0ef619223c0c315174609dc63580c5167e05dc0c28bff00ba247c08b87809253126404f8c69093a319c2508c63213244f4311887e923f0324062805d022e209a43fcb3f0d5121e618a8ba3007609dc635809f18d2177c75d818b0da21b5436c86dd0e3a1e3c3138c2910fe318c43c8499093a24a243cc09f18d2038c0648fa3013a13b45ff84cb10f121fe18a8ba304ee31ac01d8ebb0db21e3c36886dd013e31a42ef80c9094231643ca8fa310fd21be4378bfe862b0c5422c8c648e271134632431581f22f540808c3504ee31ac04f8c69018a2cfc48f8c6300a60c5424c849d18ce10242cf9099219e210c2c58c29037607843898199021e04543ff8c190ac6450a389c7130f1e1ca218ac09f18d213340808c3501f22f5413b8c6b019229743c487871ab21df436e8fa317fe248400484390a96153418a492181f22f540808c351f462ffc07180c9013a24840db89278376162c1378c28923f040461a80f917aa027c63480e30942011c52e87890f0e35643b486dd20b601b4541809d183214bc5ff81b7194509de236827691cb1ac46304277923e2f5404f8c6908aa319406680cb018a2e8c4728c35119e249c49a890b049e031406680cb186a233c62f809f18d200ec200893f0dbe1b946ac87690f1e1c3c13b84271aa61a543088f171e3524fe06280cd0196233c62f85eb0076038c3e6809d05760afc0db8c5d0452440c7a5493998aa1b6249acc5f188e1c946c28f28924f126448f8bd5013e31a424e8c670942318c84c80c5019a032c22a8c6511ca30d44678a9a91cb2f545d1809f18d21334071820111ca041438d87891b2e318c49384ed0c4e126424e892b985224a68688c66924f027c2f08c689243038c0648fa3013a1c5443f491f88aa03e407d81051222242a489c54b0aaa0de460c491181f22e8c63280e3008201f436786d91ad21e3c04f8c690ede1c3c2a580fb186a03f462f84cd00d2038c6c184f118ce176c0a38c29011207845db800f18c21ac46364105986a04145d1490d88aa3192485c46118c5240e15d82c3057e311c62e805f1b1923ce2328c6291cb00ec0398201013e31a40648d591ad21c0c75d841502fa31ac5ff811700e2152c387852718c51c965d182830e4a311a470c1bb1851232e04f8c6901c613c2224c44918d522960c28bfe911f112c631487f97fe21e64378c6690ef06fc6998ee290eb112c632486f836e06ec61481191f5d1ee67fc8c288a072df479482bb057e311c2ff8c5c862b01c460c409f813e19846364105882a05f42aa8b9917fd027e04f80ff88ce31aa04fc10b020a03fc5ea8109186a2e8c01d8ebb1ad2018c62f809f1852078446584d504071144632409f8da21b74367820318c6042c62f82ed020a2e8c03180ff17aa00ec0438109186a038c18a8bb70f6231840f18c19023e027c24f8c670b46407c0da81b7046e0e8462e409f813e027415f81b71eae317218ac4d509a6319463385031175080e0858c5f05da04145d1806301fe2f5401d8087021230d40718b3f088e319426a845b18d63aec36786d10dae2edc3d886dd1a8a31840f081e3185230643dc8c471be60b0c101828306291ee608f80c51d0e31d434f835d0f7224e2436c55518311ebe3d788cc90d71e14800486595ce3e9a3aec28b02a2244219fd05d1f010a361c6828c82531d7419f84c11bce04a2429c8cd140d206e4718d9a834f069c07081af05460ea23fac3470c9e28e2125c413048e092a131d00b170e1fd4533881b04c60dc40fe823d1b3e22f4377484b81da1d5a423c84f06920bd2421c5a320dd20fe26d8a688a4f14f4293483b80423a5241cc08b1ce920d618b814c887f398c21f8c7f0c1e318a419c94d043a0382417c9a3174e2742416c333135a297a143c287034120ae538807c904f0584413815e8d131a2465a8125124520a6034808d09a2356a140c2e905023e4a40ec6e5102f1e3c1dd480f822e102c31a41dd83ba076408c90b6834306845014283850620aa404c05f00b222520fdc1fb00e1121e89a8486900b054403d47e9811e025426147d78c1e242a15bc14d056d1f1633d83aa8107161c041466b8cd60b8a2bbc577136d1ee62ad85631969141e3ca85071f990b6687b82d919351ebe06580c907bd1e56265849b1a551d06020807d192603b461b441188223a6a37ac33719e11af634e83cb06cd19ce04390fc8b9719fc2e543859f76150a117c22f12250a2e145882d11160e143fc46718ace163409143818702290232fca75143d196645e82e2851b0a341fb452b8a5628ea2e1cba91625125634f86588703267c1c08a02868b08ec24a4291a0a628ca146cd4d07e90a2e1a2865c850f1ae42e1428385060a2c1438b9a85070a3414182911741196e85a89268cb30cdc66a43c98b060f2409a842f0a8d194609b88f28b971a0c34386bc8b0b22f416f424d849a15022bdcf6d10c115e634e880f100d14ae49a838513390d161b9834484c3016c13045118a2218f4052838a8a2f18dc4a2434ba22601b2054c0a9069512566f48f730cdd) (ReplayFast.packedGroup 6 0x311c5ff811b0d8505d60a08c3500060184342868101922cfc0ba806f18310d8e0a08c35013e31a41b18c1908c231ac1bc8874876706fc43743798a9a0de21b1c00300c204848a142498282000c03086850d02032459f806f0829050600180610d0a1a040648b3f02022e8c0a08c63049201bc15bc46102ed09260a08c63018a033406588cf18be032445e8bd502022e8c03086810d0e027c6348b3f0e061b3c39b82b7093212746338409108638d4614861506ba1f6c0de8bff0236017401b86350492311c7958c5c86bb018406580c505760b0c15f8c4718ba08fc02f88dd05610ade38186d10dba01843408687167e2df479482bb188e017c7184141818a033406588cf18be032445e8bd502022e8c03086810d0e027c6348b3f0942050461482b71d262df40de82bb05862ffc623805b1c610ade0a08c290192032c06688bd17aa027c63484a1010e04045d18063018a233c62f800300c21a143408687167e01bc60c817702d6079c2f58bff0ee62f8c08d8c6d0d623184175835d05760b0c15f8c4718ba08fc31a8ccd0562123415b435d813e31a403180610d0203243428b3f00de306401d8bb90e62319414ed0ad18cd050606480cb019a22f45ea809f18d2128406288cf18be04045d1800300c2014c3e68b7d0db605043b185eb17c6051c13bc58b06b90506635836302ed014e03086850d021a1c0658b3f05760afc13b400380c2027c634854b00a6318c00181411746324c36786d50db21dbc37e87630e3a1e3c3878c650aa615846358c1907fe18946308c29204207ac0928bff053a30d40f6858b0b460d767e68c66853b177c70b8795036e3fe463341418006014c631854b013e31a4071810301f2040414e8c5f17aa30d463280870942154c2b08c6b1832177c03281e310ee1dcc5ff8c6d009e050436f86e11a9e1e8438e86250afa0dd4614852f036e40220a0c0610d02027c6348b3f18b23adc0db81bb05760afc6148c5d177e0502001c003020230d414e8c650aa61584635817518310a760298c6301f22f54023809f18d212842a5870f0ee21df436e89208007014c6318061013e31a45d183b318ca133414e81210aaa3a1c635835d0ae231840018bd4853b152c0298c63013e31a45d183b318ca1c3c3b886dd0082100414e80610d021a1c06680c9019603142b28415117a233c5ea8283094224fa1d9c5530ac205da029c09f18d2014c16dc4cd10e909de4228c5c80a7152c030809f18d20324029827718d6154c2aa8c6518320b6c2318ba3183a32e41d942db88c601845d1816b17fe046c293427780a601842b382db174609dc0c58177030a30d41ae8e1517fd0b6e2b380610d021a1c16d844d0ac90b6e03086810d0e0d74090856111ed09de029806117460b6c13b8c1885b7027c63482db186a0ffc383878f20010ffe2a580610c4a3ff461442db8a96018406680c9019622f45ea87030d9e1bf416d8c19076718947998c2885b7018413bc35d02423a1a029c54b00c21a143408687013e31a406680cb018a2cfc630800317aa014c61a8101119e2e8c62f82eb04ee31ac16d81e903d630a460c856118ca0d8c38186cf0ede230c81783ff18ce210c344849912690d8e0c28ebd17fe0ccc75c42db974600ec043806101c636c4141823f223509de63080c5019a032c0298c35119e317c175800317aa04045d1803b00c6021c2a5806101c6154c2aa8c65183207ac00886f11b6205ac3bc828317fe40bc11f811b1246319a029cc61040209dc5d1810300a60fec16d831588c631aa16dc2771746040c62f83e705d607940018bd5010e152c030809f18d2032406285df05b606040ba8bff183215843968c6511c601a41ff8c2285b7021c3fd8bc284ef07940018bd5010e152c030809f18d2038c031803b042631ac2ef818b00f23aec36786d50dfa1ec438e82f10766189c70b8f5b185206dc60c83a31d89000e04f8c6901c603e407e80fb1746317c61a83e703ca084c635807900061dea109c5531226319203cc5df0316370475d4061813e31a43248bd50426318c0308079167e133c26684cb18da319463385590abe12b444940798c922f5413b8c6b062a2e8c07d8c350316027c63485df1d1a01842a5821318c619245ea80fb186a0c545d1809f18d2031459f803d007e2ffc623871118ca0de460c85630ab6203a030c21318c609dc6358315174619245ea80fb186a062c04f8c690bbe03f462f806301c603240628b3f0e223194266807918da0bb43ea82db1d1a1e1460c8003007a00fc5db87b102ca2ffc6238c6103c2045c1b18c29081618d42d0806080f3027c634871118ca13343248bd504ee31ac18a8ba301f630d407e8c5f00f23aec00188e50ef7018c5db886a80f3027c634864917aa09dc6358315174603ec61a818b0bbe03f462f80e30daa1c74358807918c11c46447821384ee31ac18a8ba30c922f5407d8c350316027c63485df01fa317c3a086d50db21c743c787d518da232c05f821307ce2392324c315174609dc635809f18d203243bd8c630c9205dc0c2857117fe31942b080708c931dec6318649018a03340658879186a233c62f83151746027c634870316fa1b3c36c82bb05860afc3b1878f188e31746f88efb18da1854314871118cd1dee32480c5019a032c43c8c35119e317c18a8ba30ef6240c5be47818996))) (q (q (ReplayFast.packedGroup 6 0x304688411b800e011461a8001039a2ffc08d8ba302d6061460c8c6b03de05040c0822c83371af40b241818aaa1af41a9417587c22e8c0788b3f0d5201640008e1d0976311c7b88f2305a6057e62f82831a2a31720a0c007008a30d40e68bff02362e8c0c285eb18d504e6026809a8237378c003409f800e378c00384eb008a30d459f8ba3013e046c5ff826d1a2219040a08177027212bc354414180aa073466441399a2201540e6826d1bf2380208dcba3030a04e204fc007008a30d459f809f17fe0614224409f9bee09b2003c09f18c6001c08d82b71745046e04f88f2818f11945d14007800e046c0638ba28237011461a81ef02c2007c04d40c7808a30d40038f1917fe027c631818508c231aa003c045186a07bc04f8c63018e1cb45ff80070aae31ac0c2810f889a2e8a003cbd5008a30d40f780c70e5a2ffc0218ebd185206f408d815f005601842a580eb18ca01a40038c7118cd001e0228c3503de1cb45ff80431d7a30a40de815f021e00cc00f80310002050463081e91a6e317417d88d7000d050617f8156818f027c63180c717fe11945d181850aaa31aa063c4950a96011461a811b013e318c5ea8b3f00ba11940a080c7012a319c0ba81b7026d05d65d180eb1e7a1b7c6ac844b205e31920a0cba3007601742a58409080e319c63290051991031e02e80c71035046e04f8c6317aa011461a8465174600ec08d81b7028231ac0bb818517fe3c640ba854b177a101c6338c7118c905d60228c350236027c631846517460504635818517fe05dc78c8e150d3e152c02e8117036e2f5401d844b18ca31c4633809511c614e404a805d167e18d43ff8935093242620b4c49d099604120a0c09f1215046e04f8c6308ca2e8c2308c6b02ee061487a8bfe820b03ac8a0809c813f2f54250841b09d6011461a8b3f013e04140a080c7023505060228c3500c2128407581410576450475b4141808a30d403084a101d605040db914118b105060228c35167e031c63080611746018c25080eb209213bc3c2878f0282086c03080eb010e217c4758c6d05f21ec40f581e9183230a42df901c8283011461a8b3f018e31845d18063010e35340ef86f105f2198c636411b98c202440498095210a30a462e84bf072a227a082c09f17462f5462f811b0ed2027c5d18c5f17aa041408d413988aa31aa08dc4a10dbe1dfc3c487cd1e52354c15d82bf188e31b462e823d0bfe0c1c1598c670c2a3f4a082cc5f1746018c25080470836021c0228c351ab235a437f8283051e04145ff805b023604e463281411e3215742ab8bc8828311540bb413997fe011461a8401099a10ec036870f084e1a54297854b0bee04e478c8f15038630643df8c2903ce1dcc308411b97fe018c0878117023230640bb8c2903ce1dcc22a8c650802133421d870f084e1a542e788a70c2104160228c35030a05ac6358c19121a1c3c2a58fe31fed027e5ea846d08b231ac2b88c6480c3133c4758c6c808b00040228ba300c230640b48dcd17fd026e0008ca480df12841dc4061808a2e8c0308bff030211b46354061808a2e8c00087ca808b0804039818b020a31aa003c0870562066c15d8c6d01360be43934003894222dc62c400180c2027c63480e30006050461a840b0002318c0228ba304921d0402086cf0da21b5438486dd0e3a05d4614800718b235ac1078bd50bb603f45f18c5f0b160f9c0cc8c61022a0ffa003c06f17aa050461a8175185206e45ff805500c2046c003813682eb0004631809f028201141248ba30e821b3c3b1800700c231a40648125035e3fe413b406f8002318c04f8141008a09245d187410d9e1d8c0038c3500c231a406481bb076630a46338125035e162c7e64045800e050461a8061019203e45ea8045037606fc6148bff1712013c3fb40458002318c04f8c6901f22f54250810318be3164372878f1aa631b4358809f18d203e45ea800118c63164370871d0206317c00380610006050461a840b0d0a1a0407180c9167e31841fd83e712fe083403783671832052c4be40078002318c0308003028230d4205809f18d2038c0db80071852011408180f918be2f547c680470942316468486e10dca1c743c78d5318da1ac463083fb07ce0bac45482111a86177c2668c6b00a7115c6324045800e30a40db800118c601840018141186a102c04f8c6901c62e8c124874100823a4c36786d51ad62f54384871d01fa083c62f85db07ce2f8c630858b0e56066408a8c18800f06dc0008c6300c2000c0a08c3508161a143408687013e31a407180cb167e001c5d1824900c61d047498d6917aa03f448880a3014a317c42288bb18ba319c2658760800f06dc0008c63028230d404f8c6901c6040c07c8c5f17aa128462c80530dc61b946a2878f1aa631b43588c6107ce37f2000c36317460c541b18ba301f22f540818c5f00c2000c0a08c350816027c63480e30192177c02281b703760ecc6148c6700a62e2426587ed07260e8c00080070aa23172022c17506c62e8c07c8bd500c2000c0a08c350816027c6348e490e421e3c1ae8045080e10246328c67093a29721aec09f18d205d40a08c3500c2000c2058e490e321b742ef8363174603e45ea810318be038c72b809d06ba12742048c66881707940f18c6107ff1cac60c404581f22f5403086810d0e031459f80450086) (ReplayFast.packedGroup 6 0x4540f68499013a1b6c37087090e3a06641ba858b186a17b41058ccb097d07b6004858d000e07b44a586b7128507b6250818188a231a2036c009008e06dc0c087750dc201b404e8c650932074e24f8c67207232740048b3f0b4d06060db80090bb6001c65c871d0c4a0dd461481c3186901b620080470bb6001c59f905b087240bc63480bf09aa319c2f68c6d186a0dd472b871b0e32353c36e86650c4a027462f8c2909320afc7ae8c5c80231c0c0728e8e8013074c0db8009000e00445ea846b0cda2e8c62f87db05760b0c12d8c468023074c08d800980220604631805d0422306463481ed18d600242ef8c350302318c003827718ca15342328ba300da30742c58cb90c4a30a42d18c670ebe02f424c820c850713a407040098302318c63480110506306416d800885070174108c117027900260c08c6303da31ac004854b0a9a0a0c632400980120604631805d002209dc632821103ce30a40e1900884ef0604447421183da31ac6348007197a054c36782110fd62e8a108cd7d0013060463184650011054e3b786fd087200540a9400998d230d40c08c6300ba07b46358ba304ee00241088bd4801303d40038001011e41b41348499095a319c04684cb09da1e243c38d690efa3aec5c98009188e11ec6af82cf0ea6317c44c877b18c109de5d18c69186a060463181ed18d6001c0db827b17aa072461481e11c921c6c6a7827718320de43128c650a960a0e2038e9a84f703d4003803b0e061b4436a86dd0e3a027479e8627093224aa13bc1b7174607b46358c69000e072461481e11c921c6c38c871d1ad21c2c75d80050332162c6618c65183a073e2a581ce84230044003900911c2246a0c0c211186a35f40008211186a07cc6348ba30302089a108c41b03da31ac63480010bbe084460c87cb174611bc66185610b16141c14e4211842209265d1821b809e026a108cc6903da31ac2ef80f5000e324c36a86d90e3a1e3c1ba81b7042613ca0f6cc69000207b410881de8427000424c84a104d22f52108cc350022084c2c441ed98d2242c0f68d7d174507b6008813b0303001c0db81cd0301074e008813a83033a4c5ea411b83a6046a036c007183a0de465c8c350c4a07b4614401180da31ac0088c690a5e060410d8c631e1609dc63281cf042209245ea4277800e11645d18c930db21e3c13b879505390926036821b1e16318c0c08c6b002231a429780070492319422c8ba319261b543d1857d04ef177c61a84e51955092610d8c6300da31ac0088c690a5e001c21a870f08de1dd43d1857d0bbe30d40f981cd2201086e0c0806d18d60044634852f000e10b4214846508962e8c632817717aa09b461a85df039e255a0bbc0070e061b5436c871d0f1e05dc2a68c191e3230d42ef862714ba30a424e884318cd05de00387030daa1e8c36786fd017a15f463385df186a3c644218177183106060368c6b002231a42978007167e152c733818118ca086c09a81330b2211942148ba3183a32e43d1857d0bbe30d413681f303862f5461480bd0c4a319c60c809520de1e9c413421b802201b40c08c651cce152c6358c690a5e001c000826917aa08446318465174630743d1857d0bbe30d40f9822684231c3c02384a1069506067338c690a5e001c000845908962e8c6318f0b0b2201046498c9d04d21b4463389a10ece06020e7c54d17323062036c01118d214bc000853d18c6073c24c806d03bf37345d1406d800e010464986d10ece01b448641cf802231a400386cb0a7a318c00084a117aa09b402a8269186a06dc0e48c29039e32945d141cf83c203d40038c930daa1c742f0820e808b324c24d8403185e1b42008c1cf0422319c0ef84671e1631ac6318045000e004410d824917aa127c4a4856f12950926022800100aa09a42f48f048437251c4aa41df98c6100c29780070a963fb471f8bd5008e127c21287650eda1dbc36c902f0e0631942298ba2802331ac633800708d611445d18c6509a2136c65685d9173230d40ef866d1832193c0768c5f0a9a31b41768010842303fc02284d7039e159c785848f153a3274019854118ca08442a5854d22863062108ce3f17aa3194631800708d619845d18c6d0e061354367876f1cc508361368bd4839f14fc08d4181880610920bbc6251851057e2a680bd9a421c0a022c5b50235001e59f8001008a30d40038c6902be2e8c05e817703de31ac0c28bff0a16089c0e78e40817b001c05e415f800e027a0a0cd7d1869046e59f8e40817b119c634409f88d631a2003c007013e378c5d1409f813e046c0038045186a000405e82270bde16c46358269114902f608d8007008a30d40f881ef042230640a08228813f046c04f8c65099a001c0228c3500022cfc0c085db042208940dd815f174602dc10680010236011461a8181042208940af80b7017a0f8459f800703760aec3548dd905ae317c1418d9d0e4908460038de3008a30d40f78c1902362e8c0bb816b17fe161c09d415f8302176c08d809f18ca13340038045186a2cfc10d81bb174603c40af820d9a220ce482a8bff0932007c02c816b09da318c60c8789080209ea0afcb3f000e046c0dd8ba301e20f8404f8c65099a01a46ec86a9188e0b4c16b815e83773b2465086c88303001c6f18045186a000408d822703de30640f88229000e2e8c0a0c16b17fe)) (q (ReplayFast.packedGroup 6 0x77c63184a10209077e23181cf98d2001c5d18e931215070e0018bff037a044c36786d10e121b740e18198839b000c5ff8c29037a2e8c072800718c63a4c16480ff18d1070e0018bff037a00040f48c6109c2208445f81ec823b1af411640f39f724072036c00317fe06e4089800718d6047471b806d1745003e000894109ae000c5ff870d1c26003c62f88d505fe0faa007c00317fe044c0f0870d0332162c000894102ee31b400380f3041e070c635800f089e3192007c1e1011201a426a800e8387176c2528c6300062ffc08984d7000e031c71b86f30ede1764661854b18ca13547314177800e0c041868c5f0136318208ec00317fe07841b08c6901da0b2463184a50b160d6a063c1e100062ffc0898c19018e2e8c076852505921c346318199022b162c25240c7800630645ff8113000e117c6318e370de61bf4873809d88a6319204dc0f31ba501860018bff000e07f40f981f9183230d461481b906e900266498da90f29000e0048003022a031c631809b1832045c04e8c69042604746518ba300c205da08ec5af0b021d6a04ec09d0405026e04e8c650302086c5d1811d023230a404e8c65018e318c003809b1926133c3678c6d0dfa3acc2a58624823b047461481c3049230d40638c63022a31ac00180090bb6001c06b86d50e3a189c7068bd48387031c6318115000600240008b3f03e617b42f38c69042635f45d1806101362f54267906d04d231b46ec801b1706093412e417795d62f5208ec0c7022a000c0048ec11e2204ea06bc0411d750276063811518d6000c00485db000e027429785af0a82047406b8c190a9a432c3cf876f0dfa40bc31287b918cd035e004809d0b5e031c08a8541023a16048a1409d813a00040048115018e10d427f909c813b031c6318003000e00041348bd5013a319c24f80d71832328c5d18a3f0e0602f4367854b0ec63c6438a8c3503fa249a06bc09d18ce0004001826917aa045463580070a9a02f40ef409d8002000c1348bd501ae31a408a8c6b0012176c003809d183215342f68c3502ee442461441778e72189a04ec0d718d2031c63180030012328c5d185ed03fa407c61a83b30139035e08a8c6b018e318c00180090bb60004266821301d6026c2768ba30f121f2c6ac905b1831031e063845d18d1031e2258c650006001c00080c70f1235a406b8c6702ee2f5438181de82ef12b413440c7889631940638177099a017400485db04362e8c0788df509d905de001813e81af04546358d59039e40ba063c115000600040bb80330812035c6338ee517aa127403080c682ef14bc63280030012001c0008b3f039a11945d181770f1235a43818bd520da3244134417781e2045463584cd0012176c0e184ed17aa12640bb41cd8a5e319408a8c6b099a00242ed80070a9615f43cf87a10ede1e248178c670b7a138483788e909322f5407584ec80c3001c38186d90f1e1b5438e86d10dba039400180090bb613b426784cb18da319c7fc80950a0630a462f862700c230d20e1c0030da631a400082690012176c0788086823719b462f41158012161c001813a8137000c00485db000e084c6498da91a55000e00485db000e06dc0018bd500aa07340e48c351852078408a8c63023631a407a820f0e3635a4649809b1745046e001811b17a904560018bd5039a30d40e48c2903c206dc0048115038607ee22f8ba28387176c00380ed041e1c6c6b481c31726311a0e1c4b3167e0b6208ac00317aa073400485b3022a2e8c23185f2822b000c5ea81cd186a072461481e10012176c00381b718d203d4107871b1ad2000459f8b93188e38743054087893212b43c084ec800700240db85db0006318c08a8ba3010e30d40e1827b18d1070e0e18c29010e30d408a8ba30012024407281b70bb6001c00087030da21b5436e871d041e079463084db03ee221c0f6cc5d046e317a0e1c087012e00242d9819103b1021e08a8ba30076000c63181b70012001c0e18219044230a40438c191e3216f42f68c690022126424e90cf18cd021e2f68ba301ca018c0438c6903da0b6c0a041ed9746001c36787028283079c00386fd0e121ec469e8f3905ca0ed419e839307be318208ac141022a00240018c6308c616cc10085f283a7078c1ba854d02a61c5a08ac00300db117c631404788be31a2001c00301ca039c0a08ba2800706dc00485db008e31ac0368c19022a11a422b8c6918ca13340014115836e176c0038ba31d2631a42f88c3506ea1c6c6b4870280db00242d981b7000e000459f87cb17463a4c7208c68808f06dc000806d1832011c08a809d985200242ed80071d261c0c63486d50e3a189c2f68c34808f01b460c8117083606dc00485db000e000459f81f5038630d404e8c65008e1264250849f18d2319c4a087cb17461c0c36786d51936168c3b7871d1a16428410782ad0c4602fc831843f0a96396a023c047000e000400881158f962e8a04ec1c3186a01b460c8047036e00242ed8007022a126404e86e10e3a083c0f28c610ac207ea08ac1c3186a024402381b70012176c003800103a6027436d86e10ec61c7410780bf03ca318427288bb03ee226463387531bc101b62b38047036e00242ed800700da15346328115038630d41ba87190dba027424c849f1176319a08ac0470836025c0db80090bb6001c59f8c2903ce) (ReplayFast.packedGroup 6 0x35c36786d11ad21d8c3b38425093e2f54047889918da20e43f881e103c6162c6148c19036a047c1e88e86812f11ac0084081802207ec0018bff007a07fc000801109b6233462e801718d63aec36886dd01022f540df8237023502063688d230d9e1cdc0018bff007a07fc00084db119a31740078c67000e023c52886d311320aec0db8c6d1542004c0974011802e31ac0018bff000e31a42ef8011174600f4746401180da2f5400b8c6b18d203d40078c6700062ffc0088c6508ca318c24d808109362a0a008c001011e226463681ff001e319c27288cd18ba0ad4008406f998e2edc3a2406d80062ffc0df8014802f11842338c63001e319c22a8c65000e31a407a849b08da2e8c64988170db1003e0078bd5012e30d40018bff037e02d2007c01709c202c46348097186a01bc631800f00062ffc036854b0aa615546328c19099a398c65d8ee280db025c61a800f00062ffc0368c65193a22ec2c5845718520d6c5d1406d812e003c0018b3f00da2e8c7648c850166178c0eb8f070b46428a059c06d1746321415d8ec9036e01340588c69099a01a404b8c3501ea000c5ff81471852075c044811303c216b42ec849303fe318469b8c5d0c523d646368c5f05f21f8a036c097186a000c5ff806d0bb6051c3ee8c2880db001c0588c6900de318c64986d50e3a13340348097186a03d404a800317fe000403080e105ca02cc61485a31086124c0198023082e01b2059c08903c206e442540b188ce003a04bc00f08ce003c634890d000e01bc63180b31746324c36c878f1ad203c403180b7012e2f5400080c718323fdc05881ef02ca007c614808901ca07a463083db02ad039626680950002356c17280e109c631b441c82ed18ba0eec62f84991eb1031e266800f016e001c0378c6301662e8c6498d6901e2018c00085eb028e055c61482e50112079c6ad40b780de318c00380b70d9e324c0598ba2816f152c0378c63001e1dbc387855318c902ce04b813917a9025e0378c63001e000c5ff80b30a96025c05b8c6508d231a400a80eb09421c3c26681b7037a3564614878907ca053a05bc09708ae003a04bc0b3012e003c5d180e508aa2e8c2a5806f18c6003c0018bff000e319441586cf0ede1bf473180bf17ce21b205ac00f08ce0052059c003001e01bc5ff80b3185206f400a8469039902ce0e0800e8163047c7fb406f88c2003a008c44d18c5003e007801117aa005e25884af10fd003e270800317fe005c614811300222f546358007000201bc631800f016a02cc64281b700462e8c71b82c9091e1bcc05b858b1c9d003e0018bff00de318c02484e1002e30a4089808900222f5400380010576003c011804d00ae123c71a8ba3188e162c30a806306b630d40ab82e5054a317411a829f0e7635a43608c930802080c634400f80de318c2cf84e100062ffc00b8c29022600445ea8c6b000e000459f80b1036e38dc3798709001e30d40e880f3092614b4839858b0332079c0f48c1918c23954703400f80062ffc63580171852044c0038e370dee07841688c69001e07f406340f3967e3c1a037c01117aa000459f8f71227a3c1c84c401780222f5404a800109c2168c0fc80e1002e06dc7fc81b10062007c0198125016202bc30b8eff09620a8c17f8a44802f01bc6348c6b00222f5427085a311d2318c0018bff0a6201240fc8001012a038400380f31832044471b86f30df61cdc3b7876d20b6319464e8d570932109400b81050e96071461a85df1775041630a82e507260ab41508c5c81e707e42d184e1012a000408f81b51d0e0ccc1e88a8a81031da43c48a5c80df00040088bd5095202542d181f9108605cc01980230c0201b668580b303463c02008cc6b00062ffc0038001012e010c0088c3501ce06fc00a84d700da30a42d181f9094a2504631853100de306408887330a6e176c24c81470d361cf2037c5a309ae03cc0da8493055a0dfa036c011186a000c5ff81bf002a31ac08981e1018e07f400786f706be01b46318719094a1c2c460400f8e36003a008cc6b012a000c5ff800701022e8c0728703002230a40de82c90386005408a8c62802302045d1800718d61c0c36a87a300062ffc2d18011094a32b4631854b0a6215fa008c5a3002207cc2708015036e323480f806f197d004604081f30002055c2708ba3012a000c20780111852168c6ab8105002a06dc64681af0362007c09282ad078a04a2082cd5703e602542f681470346236438f4011881e000c5ff81bd0021020604084530102113426f809700062ffc0008015036e06f461484c11176355c2d18207196e10ac3a5408188d6000c5ff8015036e06f4614901f00de168c2708ec1197d01be59f85a31ff2179c019906f1c1e32ca029cd2100f9005663480eb00062ffc021800700a631ac0828c630a62316403786df002a0202082cc6900062ffc021810502d2319a082c10500a631ac63481cf186a177c13d810e839f0414203810f002302540018bff0086001c381801109323274421858b038630a2082c05318d631a4075800317fe010c04b800718ca13340828499093a319c04a8409039e30d489e88430b3e433c61485430b16077c5d181c31055077e2048776839f13340018bff0086041424e8c670932001c2ef87290f161c7431388431851014e0e7805318d2000c5ff8043099a)))) (q (q (q (ReplayFast.packedGroup 6 0x19ec48c863d05be0e9405388990cde13dc46240178c7a16ac2d1848100861aa433d80d517ba0e9c1d588cd014e142400b4043890a12042d180950c7a00c400f833b121e2f741d588cd0bca029c7f182e2802f18f416f82e308460a9c4914015849e2872009c28b06fa30c4145837d13450046145837d1275003e64281dc8017015408c81c9026d002649d912300121fe47f589532249002649d8349126d001e192863f0796299c34e8b87062e367c0f982630b09000e2d885b304850006000888f001631ac0018bff00122e8c01e8001001e319c0038531008a0602005c4550001002622c8001801211ac5d1800317fe00f400081b70026003c6338c65080a002c61a8007017a02e45ea8d23038a30a4089812e801300040058c35036e00545ea8c690022005c0788008802f003c633801318ca40bc3bc86d90002002c61a81b7002a2f54008800317fe001c4e980099a1a2e8a000c013002231940058c35001e319c0018bff000e0004634800919522e8c01e80f100a500260008c69002631940078c67167e176c004801717aa03ac24e8c9e802f3b240dd84b90fe500260008c69001e319c63284d100122e8a000c00b186a17b40058c35002207bc00082268027002c61a801103de00040098227002e004c2a5800b186a00440f78b3f02ca172c0214009801630d40078c6700062ffc003803d01e2002403e8c630db21e3c2768499093a192c5ea404380063f54635800b186a07bc0078bff000e0004112816518ea410c614912f05ea207c1cb81931279005e009800b186a00046ff40138a96002c61a801103de004c0b285eb001630d4000811c8027152c0088013003e450a009c54b001630d400881ef0336152c0098017001630d400881ef000208b200bc1b7001630d400881ef00062cfc2d985ed02ca058400a846f0b9600cc5ea8385081a12ec21940138a96002c61a8dd7002331940058c350002306400980110a9a31ac6ff81b71bc62f5423480148023004460c800f18ce3194817800317fe003c633840509a2001c0008b3f0ee21dd43be8cb908f6189481086151852318404888990ea609141d086af0969004e60c8c65001e319c0018bff000e2e8c01e8013008640ba009cba300223064632854d18d6000c5ff803d001e319c63284d1000e119c63480f1127201f2008c00317fe30640078c6718ca13440038499002231a40098c63093e2f5400b8ba3008e153407f40478092398c021c7750ef232e436c88a317cd005e0018bff0222003c63384d1001630d4003804d1d92191c23481b7185231ac0f3854d1c6e054c3794013983200446348c6500262f540fd800f18ce001c22d815f18d5004e60c801118d2002c61a8b3f1c8a1b4a008c49900062ffc088800f18ce31942028069001630d404680070002127424d8bd518c601643258f710c8e06dc0e88c2903ce004407880f71746317c23182cd05aa31ac62e8c470a9a32f411a8e468023079c632800b186a003c63380111a9e20a417281f3117a13a463682ed05e6317c1668c5c8023079c0018bff001e319c63284d100d2002c61a808d000e2f9c2a68c6b03e6118c5d1803d00fa05d40a086ce8017003c633800b09a2132c6328c690022111c6314011802e003c633800b099631a42698c6d18d6000c5ff8011174600f475d86d50e3a1b443b386cf0e6e02fc26480010a62100c2128499093e11d42398bd506b6023c61481f9003603840618c5d02ee317c0db8f2b2082311a008c00f18ce002c2688c65099602ca005c01318da004463081e5002e31ac0078c67011a000c5ff800100162e8c01e80ed1d76020436a82eb05e21c7462f801b008601840fc8bd50bbe30a41668c6903720b245288c628017004463080970016011c1758c5f0cda000c5ff801318da00040088c61012e002c02382f1003607e461481b9022607f460c81e5002e31ac0038c690bbe0b440e9871318c5002e00b8c6b001e319c0018bff00ca002c0348c1918ca01b4634844d18c614c424d80b080db01a404e4047802631b4274801118c2079400b8c6b001e319c046800317fe00046bb87b11a8a1c5c0218bd5011e013402381b7037202bc61482bb03f203841808c5f07ce0c62023c1e5001e319c04687b10e2e001c724809e808707940018bff000e06fc036809b0cca317a009c01118c2079400b8c6b001e319c046800317fe0be40098c63008e2f5402180e700da07ec040c0630101011e0088c6105f2079400b8c6b001e319c046800317fe011c5d18063007a03b4040cd131d75011e0098c630022318417c801718d611346328069008e07940078c67011a001c00080f50bbe438c3ab878f036e021c77240138022318417c81e5002e31ac0078c67011a000c5ff853101022e8c0098065001601a460c8c650162126c059c45318d102c60078c670806000c5ff8049000e10943b2876b0ec61be423c81310b1606dc0dc901d1851004e0078c67011a005c635801118c2079417c80811746004c04bc0f5013d004e0078c67011a079417c80811746100c0018bff0a6201240038d5b0dd23bac37b87691aba1c5c2128499093e2f540268ec9190a06dc15d809b1c6e317c0098f5915423172040c06301da344c06b4011802e31ac0078c6700062ffc00081ff0022136c4668c5d0102318c02485310806025c5d1806301da) (ReplayFast.packedGroup 6 0x1a9c7338bb30b2201745c782e11912160405d85831e1641ac837865d171e090c094812d0216373205dc32500bb3fb435389310b22399c5d9804f0a3a160c785868b05c63b24134826d01921cb405d838f14620b8c1368269019209bc761869b00b904a632e83891342284202ac0350c76180c02a4127812604e208fc63b04be090402ac2a90271013e08f868b009e0154093869f0a3a2faa093cbb30b220d44418411f8bd2049c2c1851d02521504536811e8253049c2c18e67009e1a7c28e868b0d4e14fc0e5805c824f160c7338055009e1a7c28e868b116604bc418879d0d4e01e202ec05d07d1047e08f813680f3181448b805d804215ea02ac05502520cdc19a8333009e160c5d9859100ba04da02ac129066e0cd4199804f00aa16d43208ceb00f23e6c01b8137081e256202ac12900aa0cdc19a83330d0a013c2da864119d601e47cd8037026e10645268485024d04a60948335066e04d40478429006d04d619a804f06661aec12f8129866a0ccc027805f00b21aea02ac04f06660cd402a80790b06017203cc51d0c8202ac0c6805b1129017628e8a6d0d4e16dc4048545199a0fa202ac337066a1a2c02a803700ba3e747e4906a80bb2e7419a8333009e18fc20982930e5e097c430405590323e140ea8272809f013c03c83370c7604a42098136809f04a431d868b00ba016c02a804f0b6a19ac263404f8252016c03c805d0c761a1402a813505c6013c011868b0cc61aa4316853b060504e631787490c6504a6094842f176504d631d9060826318ec2094127866e0ccc093412980f20cd419b863b025224c401b812f88522eca094c079066a097a03cc58300f214742a2869f0d16047c21789190ffd01e62c181290d3e20c430180790c760a2c28e868b090e26a449887ff00ba013c02a86eb026a10c4170862b025b090c1148391023a000461c8c33172e30f45e88285093e269a094c0790d3e18ec28e868b090e24c43ff80550ddd01e641886030c761a7c0ae807907960dc477089a8824b0bd45f9411f82ba1a7c230844b0a5101e60ae833700621a7c03c8904823b0814104411b8192032c062832913562a6a08cc21707f104560f98282822708fc11e903519ad044609d8de31afa0772087cfe31e75041617180510c9903fe1848fe907e903d6096800881e722fc1a1408181e60cc449985af0d163bc4499874f04b6090c499874f010201ec110888081e7422440280f18d6e24cc2d785c90ace00242b98b870b8e21c441189fc8103159c07883cb1fd6088404040f18b921adc2b38b870f5a1ff42b988ac806700cc05ec675046500ce019867b0465029606585c70b8223fc0418510806708cc2e385b109fe1a8c3f480bd0b920294019808381960f3c23080fd04cd00ce2d884ff0b921a8c3f480bd014a020c2e0838b08c200cc25e40a58d4603b2019c5c70b621a8c3f485c10196032405280fd079e19bc24b86b112a600d40198ab7072209e45458846817b16c427f85c10c321f4c2e382330d461fa407680cb0446041c10f83cf017903b647780e10d660bfc33740eb9efe10da073c31304a60cfa05dc0bb00110396600814c809b013471a40d797ae1fd2063d12d0a2d030e5308a88817f422c34c40bd8c7a280205cc5c917b102de34e8398816b08841a640b381920b1204fc03f118e0a0204ed02d147602740a88a34813b14ac51d902d013e28dc3478a35013a0c5c40a843708fe1a843ac87e48163175432782150bae0c142f283ce814f0f742f2409f9476027c51a80a10d3a029c05883d3205a02744ad81c7002e06ba053c09f146a028427e80a6813f28d48168151106a027a058ca350142029e816809f93e23fac321800713960c5c21b829b0ad502765058a3b10f60c5c21b83cb1fd6190c51b809d0836108450b824b0486093c50e880d053211dc7908491145902762fb8def0f661f0418b8feb086e190c30d82991e4227c4003829b1395026e145815104b1025e28e83c8810f107c00040819b7216dc34584e70c1635d42a480c3026a07e425b81d880f30e441b6406185ea028442740538c862b44521404d802e32ca004c93b2246002449789370932013449d801102a206746708feb062e093c14c8643143a10da026c937093224ec0088151033a0126003825a808f257c4b2401385160df2008c0130021010e34f8046802f005c12d804304aa01242d5863d090a185c3e286a88093005c31e804304aa012403c85ab00c2014c28480db107e013203cc63d0b562472029c06115ce010c12a85ab0c7a005c354906300a60f0c32e838900f601b64178b2a80cb196c49b4061802e18f40218255009216ac261861d01fa19bc35880538d5219ec1d2404d8352411c5d64049834a1f14191404787220da2021c043091216ac31e85a3002e1aa44ad90710cba0e240238b2a808718f42d580430d51011e41786b70341010e049863d0b5619e433d8675175a010c0238fa6808719e42d58bad0cea19ec0498043008f232457340459566406c56640438cf222343458ee703562bac00b86c9074216ac31e861d097a038c07e80fb07f216ac2308c0d050e2cb45798b1b15762ca459a8b37007a07941f38078802f18f42d58017175e1aa448c80d500860b8c16e80a70546006c573866e8087005c31e85ab0d5224645d7804305460b3c432404381aa)) (q (ReplayFast.packedGroup 6 0x290c520869d13ca1a3405989f7065e181a043ca41010a1a74521808713a228240d089a30cba039a044c0bd0d3a054452180b50d3602142e08a8502421a3433a868113ca222c5208a33086e142c0b49117142205ec0a980891dfa0c94321885513450226508847713a202243aa808d13ee06446694153886e11dc5208a2b13ca02d431f815282f719d4305824704421abc2e3894c82d3060431e860a817b021405e816882eb02f404241698d3a054452180b50d3602142e08a8502421a344f28a2b148228cc88b8437142211dc043815393a21d544fb8009117215b43cb80190f06128c4bd40878a16290c31f83890cba06840434151806601ea090ca1f006623f2042c12d010902ce33e8681016502d62fb85fb155902160428a1f016a290431f89a300221a7452181a10d3628ac4f285f709562844280841f00020e2425383251dfa10dc3218854816b1a6c5158515148602d450884d9148102d64e88a43134602d43db8150816b274434e89e514861a343d480b5086e17ec816812113ee0cbc36287b302a33e0452041218d3628ac34080170522334a05ac63d0d3628ac33e864f04ae18b441e8a3281673bfc3568f00810b1a6c091405d878e421404285c10442088c02e86b30d8e045202ec085078e02cc02e408583e603fc05a869b010a17341df8151024216520a8c0b501fe0f1c842869b135e02140b489a4816b0f1c05a869d105a212205ac3c702a202d402e86b282a30f1c0f9828c8283183c00040ff8282046c07f863717ae0c5c1e38f49055503fe07f821482830fbc0a982148197162423740c980260a5a019c033025901764d283f301fd00ce02e8961006501760198feb12ce04b2019c033062e1d7402e80330a16193c5eb8efd06420a5a02ec15116a100ce09681a7031a1714040803302a229540c08243078205443ae80610d421f843c98d05143100ce02e8a6700922e1c2e482431f4200cc070885f0191017606583c7034e05044ad816f06e60a5c0ba805d035e09bc01882b30066199a0bac0cb0282442a0b7c3c702dd05061e3814102df03fc1df414186e6032c1e39085052e13d460040cb819617541e390850bae0c741fc81a70d361b1c4f180fb02de0efc090c17517f9032e0d38121078e42141928efd1b3e05ec5e280ca82430f1c26d83250a1e05ec0a040cb82a61e92064c13b0d1641ac41d8121034e032c06481ab17c616bc77884f90446098454d85f3048632cc29e8704835704ec41d804704c2205412141a988ba2a6a0d3c5c10259069633086b28343279413589a283370c9c88a40a791a2029c337414d970e03843768a6717f1022e32e8391011504a603d812881bf036c06f83cd0cae429204ec6b5013a053414585c501e22e520a6c28b062e05340408a270d41053635a85c50139021634d895b078e17340a686c70bae06bc82b805c80df02140374145810a05120ccc0851781064e0428fac828702140a1418f810a1b9a0aec15d16d901d66d0832500ea208431f8efd0a02170a0c6c177146505ee0f9881082ef05dc0bd812c8233198c08c417b82f608847ca89530b92171c7f588de82f705ec1218fa106420606019874f027505ee517817b009205420bdc0b302a228ba052cb870d3a18f428085b90fd217242e380a501c105de35b89fe82eb3f8c0d7416f82f6090a0b4c69d0666120a0b2c18715f5057e0af82c105862d320afcb27057e2ca20aec18715e9055e855813a82a71a741c680ff8d3a0fd41fb90c70c26055c4d1869d002203fc000815702a609ac4f241578d6a004434e80ff02a6055c000826b02a2294a0abc69d02a226d20a9c69d1486054452186b51549053e26d8bf0816717247f583cb14ce1a7479083170666232400d80b30759050684281a6824b2bfc559817915d901760d881af003e017204cc007071902362108f032129022e09d8229023a0492044ca1112f602644e8408591121adc4448153011602140af889702ba1a4c04640859112022c0448869010a05440a08feb0d6a254c480408b829e21a2044c08b111221a40448151112e1a4c0ae8153011b1a8435a80810b8a23ea045c88910d202240a8815d049e021435a88fb06420672044c15710d20224046808b02be21cc7f583170c8610dc53f90b882bf055c4348089011a022c4768feb062e190c48485970bf629fc310415d9112225c1bd884082af0574444886902a2055a0aec8890516054c43483170b9a020428c859682af222435a85c111f5054e43487e110fa22240a887c31df20c5c21b414f862e22240a8887c82833dfc7848ef88273166c838413589523c12054c6830a46147c290805500ee02a401b412f8c9e17542e682650bae18c442e87ae81371ad404d412d8d6a027208cc1191065048600e873e821718f46b9405d90160ddc1d44047808e0c94023805d085e399c02785e9071a0ff42ce40979b260b8a023c819008d01e626584f0808f29dc2f48e67012e09c402e89190c7e013c1c7865d085e10a42c1851d0d1608a408e8c3f0d7e14fc5f980790d360c7c0c784b5008e21840b78cb517d6304c090803680f318fc46e869b10ba01e48194097923218fc733804f0d16028403d85b7012e0aa43e4865300aa3abc433843c81770b2c5518b11057101762c8805d0fb22eca023c38f0cba08a403d8047023a30f202ec04f1fda) (ReplayFast.packedGroup 6 0x19ec01c83710ac2034201cc005001a26948a3400588a2001200fc38916c5001622a844b00f2110c0028b7b170a010401c808f032a007c5c04039801a2d84351825b068a0aec1288b4a800b001403c8443003f007c2e68cb2803f00343518f7a800b01e42a5800d0d4619bc22584551d4e035434580051bd63de401c800f05ba1e246b48083105e012a002c187001a3a9c345801f0f1235a4002807d00fe0494087806a800b00140074039801a112c351866f0d1637ac7bc82dd010620bc59a8de5165d007e0068ea7003e096c15d80050072027c0068b5f1b062d7201cc00d019d001635186a5097a061c0068039000a01041db8b5916f22d0c5bb8b0b15f209b426582e902f2064c58f40a3801a028c067cb5904a22d0a051c00d1d4e028c04fc251168e360c5a4401f801a3a9c007806b019e028c00f806b00fe1b5c6a286cf1a761bf45868b33168e05e4312809f152e3f4454a8b17067a2d4c5b883e11e4d033e0068ea716f22ddc26585dd09e101e6006844b08aa3a9c351866f01aa1a2c8bb8d79215a1104007806b00fe1b643c780db0ad20034753800f00d601fc36c878f01b6176c06e801f00f22de200fc00d1d4e01ac03f86d90f1e028c6c18b49166a2c3c174825102f2033c15d801e81bb2c340bc800881b72dec5c28d831701035600686a303fa1584228866f01a30dbc8bb40cf81de388a064c289033102be0068b4105122d5a051c00d16be2afc0ca8b5c8127020c4d8408f801a1f4203dc00d1d4e03dc55f406b80f601ac55d8289164901ae147806a80f7003455f8b29050a2cf2039c68b004d00ae00686a3047600aa038c00d02be2b7456b82bd15b5019608488208097003459480ef083a01f40088b2502f22cac1c68359160500b65628ac71576308455e400f801e2b140258aba8057291412d401d80be003434586a304b6110412f84330966025a009c68b0702197c2108382801f010401f8b2e801b004c33d8bdf01a2033c062808f00560074049802d0122003c3458f8719060d0419e806507e60fb44098ccf02c204f457b8af115662bb400683b115dd019600e8093005a023c7c3867b17be320c1a0828b226a1a94351806d0cda1fa40ce40258022062414a401f8d6e20ba009c00f0cea19ec0088013003e009406d83f307e201ec1b4836b05fa3dd40b04025820e2a04112401f8026019400f8107001e2a046d6822d072200442f58b6d00121a943518179030a2c2478c802480cb0044007868b07e6037200fc011001e1a943458ddf08ca11b422c846b1afa378c0ed8c7515aa007c03283f30ce22db2032c01107222ce45ba911916d9007e06a806480271a94345801f0026378c0ee4013803e01c4007801300e62aec0048081963603cc06440738112035441740138022003c009800880e31a9434585331521004e0098070803f007c345813b00e6020c17a4073801e1a943458ab308da11ac5328afe80c300441c6807a803f007c004868b0276004435286a300c22bc40128171071a0d64576406180221a2c030816b02fa020458e401f801201cc345813b001e028c00f858902462c8c0be8afe814719d433d816d01460e4200fc6a50d1604ec33685f308aa3034008800f0d4607f48a180710062007c12f8391015e0c04274884d063a03f40aa819d05ea039a057c68b0276004435180d5065202bc0aa819d01e1004e5608b1d0d4a1a2c351801302fa07d4012811702ad01c658e86a50d462b04009817d00e2009206ec2210ce2067a06dc0dd01b619d433d83f307e23f6410b836b00f503ce58d838d0d4a1a2c0be808715e607d40ad81568193021c0be807115e5021e345817d02e22bb40878b028027004c584406d84b601b203dc6a50d161a8c09d8086804f020c4174013958205c458e400f80f6040c01380d50a961a9433a868b0cf219b4232866304b611b422c85650f96004c0ae8d2d0722108c1f980c9001e03c6521882f05ea2fda009c25b002605fc073c82f15e5028e1f683710719021e030802480f7009c043865d01aa096c5698dad072220bc032807b020e2c740b8818b161215545b6407b8cee19d433d86a306563a8463e836900f5021e06a86770cf60ca412d8033068e20bc049912d17be08bc593402781aa0d947b982fd0d1609f413c828b004200c409e808715762b0403283591ec62ad40138ab8810f021c044c68b0105021e14580d5105e00245698b2b15e605f40b583f301030d64580401981020062042c1e5031d020e09680850b8200cc0018083013a1f943e380870d6e02247d08e6f116a2274458885111563e4445740898066000c0428083013a1adc4fd87e70f321f7c67f8b870b8e16cc2e085c5114203c40a48176810f2e1c2e485c70b6621647e4891901aa22840708b8b01460eda041c5c70b66170401981510c9e08545eb8637010618c42e48f2710a6087c40187ce810b00cc47e8033010a1adc4b740858b8a1adc042809d0fc21e4c2e0803301e21c8c07a8534810718e432785050216172407680f301061862042c0a100660232001c6750d3a021404480870066000c30f80bd8142023635b8a028007021c04480850cea096c0018e82810f05d40448121010a170434e869b0d1a290c5428a11010e03fc0468a11148227941f186070f760cbc39a89f702de20441b983110342268c4178294811b))) (q (q (ReplayFast.packedGroup 6 0x19d43518679001e19bc2338565003a0d5c1c6401d801a007c00e801116a9007e0088ac0803b19d400980050cf20034351866f08ce1594005854b004e00ac00e80390022000200ec01116dd003e358800b8016004c013867b001e010c32e801e801f00340058b57004e2d041748ac301de02bc34583e106361d1c6b4841d1d6a00f4596810f15ed002e33d800b074e004c013800d0d4a19d435185d50b9a171475f85d70cae0044330800f00460fe41fa88bd09860e341b880070aaa0072011c0130b9a3afc330800f0022152c0058027000a003433d8043228e0e247538b6b16aa2c540008b6716d2132c17581e901910076013868b04b60a5c417806b001215dc59b40138cea004c0d280130a16034c280850f09b6002c00686a50cee1a2c351867903fe2a345d888cd0bb2031c04185a5207a00d41c4865d148a01b2009c00d0d4619bc3588013003a00341fc865d004e2c846d6839100c62dac5aa8b6300022c74265828900dd004e3528679001600742d2800d0d4619bc2748027000a1a2c0f98cab0bd6195c358846f117a00bc26188a1178a004a00ec00d0d4619bc274800b004e00143458095001e195c35885d30b820384071801d117a048c2c48b85159a2d2c5b08b7f16e62ba458c828905d213340f48672803b0034351866f012a13a400785d30cae03842e080050d16043406c80ca802701843cd88f8801f11c400686a30cde13a4321800b004e19ec345808315361ac424b83a708823da403582dd137226ec417880c8017003433a86a3012207e400584e10b46003c06c801d028e142c009401d801e002c2d180910d460074287850b0a02053c17b8173170e037c011812f02690076005800f01b2168c27081f90122003433a86a300272a6c07690a320b240c2007c00b0b46138400686a50d46003c171809708823f8c247892311b5003e345808313a21a2c00584710322168c0c685930f521edc0418a43209a2902005c1f9004e001400686a300260074016804100d6003c022866f1d4e11bc00d807f0db21e3c05182bb001600fc086804b0a9609d40398b30809717ac3458588801700740098041005a003c002804508de1a8c006866f004e01ac753807f0db21e3c05184e9060e07e445e804b0a960aec88e800b001201cc040816c8097009c03582bb0d16024c2aa800900e6021c58d4045802619d40224041802600b40fc86750082011626d850f0cc207dc35940419b1e0034351866f0036043454d8fe3000a11bc6ca800d0d4619bc3528d8f098a08f433a80270cf61ac4870837100ba04a2016c01308ba1a9434586a30082009c035841b00260a64006868b0d4611743378643008a020c0164045801a06a201fc02700d600345ae8b4716662b94174803f058636aa00ec01303f2024400286a50cee1a2c3518ac715921344202801d0c2a18b40d180e30a1e2b2c57e8499093a126c5588ac500b2191c23084330be601140e4813e803b009c14c800d0d4a1a2c351801d083611743378643010600b403580418882363c2618836805b26ec44289b8803b00140138ac90d4a1a2c3518ac5003a01ac0168acf0cc212f456580830936269a00ec005158e003455f8d8f04b62ac41db82bb01d23b4424f805b0dbe2074559876915962a0c2338acc802707e40028027001a1a9433d86a30cf2004c35883a5003a2afc5638abd15922b0c03482e909a20104330825b1fc6012c56582df0fde06b4562807b038a126c0428ab8808300343518abb05ba01ca00ec67b00261ac41d2804100f20244287814f05ca140448a845b0a1607e4013800d0d161a8c00e8a4500d6023c52880711b56262c4c4898d0aea2d8203cc0410d46004c35881f9001a012c16e807900e62ca203cc1f90cf60e94047807d00f1023e01e803b007e2b5c44d8af280fb0ba4006802700d63a9c03f86d71a8a0c6c35b89a280f3009c0358b4116760bac592803f057a36aa025c67b074a0034352868b0cf2017c220825b1fc60edc41b80ad035a1fba020c0630cf6001401380130d620e940fc800d0082012c753846f00f201f45a28b4316922d045a384cd05d6126c0c781eb223a2c1203ec28905d2094420e82bb0dae096c6a2831b07c201cc5694079800a11bc01380130d6200345af8b5b16b22d5c5a68b5d167a1334177849b031e07ac88e8b06809719840094041807a010401d8af911362b82009c091000a009c006868b0d4619bc22e850f0a02053c187808309160f3455791470712004c020806d16aa000415d8250807313543eb402b800a2dfc0b28d9100222d9a013c68b004e140400686750d4600ac041830b1912008411d82dd1e0a01c44e8402b804e142c287800d0cea1a8c01c8f7900560b7402580d3029a07fc359404b801a1a8c7bc802b05ba009c233828b0a16001433a86790aca0d64096806c80731984013c005001a1a2c351866f1bd637a420f8f7905ba008401a8231051601cc55d8b3516522cc46288b271656018c26682e706b20d545818b2d03d61d840c78d591ad21264219800f165e2e44387840102890016006868b0d460014228866f007237ac7bc8abb05ba009a01cc00508aa2b342288acb001a1a9433d868b00722ae42f985df00960fe456f914700862492025c451001a1a8c4004039807200140088dad07de2b0201cc1f3001a1a8c228866f0cea) (ReplayFast.packedGroup 6 0x1acc2e680110cc6174c2cd80e1074e007c19d8167070e010a011c007005a0012010c007000a01140018228801318fc003800520c20634023802d001a002435940078042001c00ec003205900660278018802b2f74477400f886e01dc005807f017e01bc80890b88013190c0018077086e01fc061889113fa1ae40334005800600140248072800b002c03b85f70006001421b807d007201540088697065e18246b0902d0f660034028874d0f7a018c1a7854f16c9001630a80770bee000c03e8031007201540088697065e3f9c30480251ac240b407787b30f7600343a687510f7a1f043a1803500e200a41a784dd16ca283c1cd82c70472153c32284051ca600ec0a14003800600ac03040038b82126400280030b8e002431b864f002a143410a8631001a0f1c01140098b82063421b800500161b3409040058b82063400585af0b8a002432186570caa193c03b84370bee22042c386b10d56163c44880530a2601a40028a6d114204da004cea90c6e003c2c3800b0b820022007cea90c7e003c2e386b3130e03144ae88f4801f3fac754863f0d02003c35789f2802b12640178015003900be32785c50932170401e8a2900061acc017837f07ae0e74157827f008201dc32e825b00e60e24441401d8b8221741d789830b8e0072004c04d086e063402b802b00c211dc019812100c600e401580090cba058c1c7814b2146307a019c18d170e172401f806b0f5a00ca01fc06b036e00fc1ea8b87086e17e405c80631f1e1eac3e380711b7900fe34e84370096144c036803f1e2243ac7ea40578056063421b86cd00c101362e2902c805b00b4024c00d205900de48c80171fc61104089804d006e02ac02f84be800301f4000402d8c7e00b435885fc805b0f642e389190bc9005640c8002801b005421b8049001a0a940168f850ba628c2016cf85088900360248015086e009c7c283250c7e387c713805700b22c4c016800c80b3015c2578fe3073d012600a811b086d007e07c8104802b002c192863f003e1404337864300923cb400a819a80930c9400f863f0a0219bc32a83250c7e007c280866f1f0a241c6cf8049060e0452024c3250c7e3e1448380c10e020b7c02b8441101601241c6401f80b2020477e850f09f63e14192863f0182368403a8065003e0b7a040c0591fd60e3202cc325010225e404081f10c7e0c9430a8f8500b223ba00ac2990029016618680cd0446087407d805900ba170c04b80ba8103367c060805d0131002e0058a4080a7002c029404b8016012a03fc00b016901f600581a080f7002c04540798016047203bc00b148501ce005882e80e3002c531406f80162a12036c00b11e101ae005888a80d3002c473406780162a62031c00b145501860058a1080b7002c5044055801627da01cc00b13c900d600589d08067002c4bd40318016268a010c69d07aa0f4c19983a700363b0409c803f035d007631d82a50ca618c2005c0330016023200cc5bb0025002e00580190516026c01a88048033020c0058019184a04b200cc019013a1f843da801d0042090c12780ea8043002c31f84130105006604180190a3e1484341801d00162014050863b024e02a200cc00b00c202743f087b5010600740108243003200c401c8bc68063020c00e802104860154099852700623e7c81640558032020c00e8021048602743f087b50a8e00e620d8825086d0066041801d004200641214021806202743f087b501060074005824f1fc61104304860d0bea106c7cf80550072008412f805720be016c114839100ee06cc42d40399fc6151c34e803880ab02743f087b50c1a106c0418f9f1efe29ec018c01d0106067404e87e10f6a093c306841b1f3e04b2010c0210062194402a4061900a04b401ac0350141007640a8082803304c4005c0330032002c00e80a50259007600e812d0d6e01844fc400b80162014096834900c500763f0809d100a00740964063810617045e9819709c2234c7cf406180161f0c2e085c5031a27f4348851b13ce27045028f910bee10dc1de803d13ad0066096802b014202743f087b50486093c7bf84371452020a005c12d0b8a002c2d98027003101660f888bf0cb1014e2a18ef70a2619fc025818c80a31a6c2e285cd01ae3004017404b80a61aca022c3c700ba367a016c63f0059007631b801c8087019c0044005800a26ca020c005082100fe00286f4807b00142bc4039800a121a01ac0050c3d00be0028806805b0014431402b800a08ca013c0051d05008e0028cdc803f0014206401d800a182a00dc0051de1004e00286a8801f2f7c1a0400d8882047a005c083017a0f54468869d07a6195440a8243001600342ec9065008e338c670400d800a16a4778847c80172e1c27e8f67016d0016005800d0d4619bc235800480170014351800b00a2096c12f823d17c9002e002846d001e004c0c3854b02560224005868b05ea048c0028de318a60e42009c089000a00343518b37105e378c171400f800a1a9434581110d46003400782e30112039a007cde30009002e008800b000a19d4345867908b211b45b681230a9615940ae8117216d002e330800508da001435285f30fa60404274801b169e003c5b3800b02b20002007c4590009002e0028101001a2d545b580f70bb61334278878d1a8a36bc54b8b2a800b002c0098005001a)) (q (ReplayFast.packedGroup 3 0x2aa40ff84e1004e03842cc804d17c500060008009062e000c003881500f5001e0008009000e08545eb864f0c7e003c2e88a8d014d003e007800100120c5c5c3828b000e08540ff864f17ae18fc0018be30bb21bb411584e5030601dc03c83911882050461d400f801218fc00185cd00310026000800717ae18fc00180050036215c60080b1025d001e34e80b30009000600386810d3a00140168077001a0e94644801107120002003c007000a002401686b28013001c0028009102a005c48c863f0c86198433180371c0a24b40cd8299002a0cb40074009800e00143c88919003618fc00180090b76174402280210046) (q (ReplayFast.packedGroup 2 0x16c0008003001a03940028b8707963fac533806b0231000600e8007000a00040018c01078e256c004805d1022198c33480130d66166c34081f9182e2f32004c00702de0012003c0070002000c21b800b00e600243218a1d0532338403840099fd640b2003c001170e1a7400186370c9e2f5c27e8317042a) (ReplayFast.packedGroup 0 0x600041f0902c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31007 : (runProg 6 (evenMask 217) (s31007,get4 s31007 0) p31007).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  intro h26 h64 h76 h84 h90 h94 h100 h111 h116 h120 h127
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u100 Z2698 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2704 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2709 100) 116) 120)
  have u56 := (R u120 Z2878 120)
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
  have good : Claims4 f s31007 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4010 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z758,(R (R Z5345 u26 26) u90 90),Z758,Z758⟩,⟨(R u1 Z1663 1),Z7103,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2550 121)⟩,⟨⟨(R Z166 u36 36),(R (R Z4298 u26 26) u90 90),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z971,(R (R Z5641 u114 114) u124 124),Z971,Z971⟩,⟨Z1899,Z7754,Z1899,Z1899⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z365 71),Z4659,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),Z6174,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u120 (R u100 Z2068 100) 120),Z3425⟩,⟨⟨Z559,Z4984,Z559,Z559⟩,⟨Z1412,Z6658,Z1412,Z1412⟩,Z2269,Z3670⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4096,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z800,(R (R Z5382 u26 26) u90 90),Z800,Z800⟩,⟨Z1729,Z7253,Z1729,Z1729⟩,(R Z2745 u61 61)⟩,⟨⟨Z286,Z4386,Z286,Z286⟩,⟨Z1049,(R Z5821 u124 124),Z1049,Z1049⟩,Z1937,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨(R u65 Z427 65),(R (R Z4754 u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1217 120),Z6330,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u121 Z2117 121),Z3475⟩,⟨⟨Z631,(R (R (R Z5084 u26 26) u84 84) u90 90),Z631,Z631⟩,⟨Z1487,Z6807,Z1487,Z1487⟩,(R u111 Z2334 111),Z3727⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4167 u84 84) u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),(R (R (R (R Z5406 u26 26) u90 90) u114 114) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1791,Z7452,Z1791,Z1791⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z316 7),Z4524,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1082,Z5990,Z1082,Z1082⟩,Z1973,Z3321⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4821 u76 76) u115 115),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1347,Z6414,Z1347,Z1347⟩,Z2183,Z3531⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5195 u26 26) u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1580,Z6896,Z1580,Z1580⟩,(R u127 (R u111 Z2430 111) 127),Z3801⟩⟩,⟨⟨⟨Z87,(R Z4248 u124 124),Z87,Z87⟩,⟨(R (R Z915 u90 90) u114 114),Z5601,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z7588,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R u120 (R u116 Z2910 116) 120)⟩,⟨⟨(R u71 Z333 71),(R Z4602 u115 115),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1127 u94 94),Z6070,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u111 (R u71 Z2018 71) 111),Z3376⟩,⟨⟨(R Z541 u76 76),(R (R Z4883 u76 76) u114 114),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1384,Z6518,Z1384,Z1384⟩,(R u111 Z2233 111),Z3613⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5322 u26 26) u90 90) u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,Z6993,Z1606,Z1606⟩,(R u64 Z2474 64),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4030 u76 76) u115 115),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z774,(R (R (R Z5350 u26 26) u90 90) u124 124),Z774,Z774⟩,⟨(R u65 Z1692 65),Z7136,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4307 u26 26) u90 90) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z976,(R Z5736 u124 124),Z976,Z976⟩,Z1905,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z369 71),(R Z4679 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1172 71),Z6194,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u120 Z2072 120),Z3441⟩,⟨⟨Z563,(R Z5063 u84 84),Z563,Z563⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z6731,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,(R (R Z2291 u76 76) u124 124),Z3691⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4124 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z807 u76 76),(R (R Z5386 u26 26) u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u100 Z1740 100),Z7322,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2761⟩,⟨⟨Z290,Z4425,Z290,Z290⟩,⟨Z1056,(R (R Z5841 u114 114) u124 124),Z1056,Z1056⟩,Z1954,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z436,(R (R Z4779 u76 76) u115 115),Z436,Z436⟩,⟨(R u120 Z1228 120),Z6358,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u121 Z2125 121),Z3500⟩,⟨⟨Z641,(R Z5148 u84 84),Z641,Z641⟩,⟨(R (R Z1497 u94 94) u125 125),Z6884,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u126 Z2380 126),Z3737⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4184 u84 84) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),Z5434,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1846 100),Z7493,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R Z2849 u56 56) u63 63)⟩,⟨⟨(R u71 Z320 71),(R Z4546 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6006,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z1977,Z3328⟩,⟨⟨Z500,(R Z4852 u76 76),Z500,Z500⟩,⟨Z1359,Z6430,Z1359,Z1359⟩,Z2188,Z3548⟩,⟨⟨Z683,(R (R Z5200 u26 26) u90 90),Z683,Z683⟩,⟨Z1584,Z6913,Z1584,Z1584⟩,(R u127 (R u111 Z2437 111) 127),Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4263 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z924,Z5610,Z924,Z924⟩,⟨(R u100 Z1862 100),Z7592,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u120 (R u116 Z2917 116) 120)⟩,⟨⟨(R u7 Z337 7),Z4624,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),Z6086,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u111 (R u71 Z2023 71) 111),Z3384⟩,⟨⟨Z547,(R (R Z4921 u26 26) u90 90),Z547,Z547⟩,⟨Z1389,Z6546,Z1389,Z1389⟩,Z2243,Z3635⟩,⟨⟨(R u7 Z719 7),(R (R Z5329 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u64 Z1616 64),Z7017,(R u64 Z1616 64),(R u64 Z1616 64)⟩,(R u111 Z2485 111),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4058 u26 26) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z782,(R (R (R Z5371 u26 26) u90 90) u124 124),Z782,Z782⟩,⟨(R u65 Z1700 65),Z7176,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2635 u52 52)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4328,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z984,(R Z5766 u124 124),Z984,Z984⟩,Z1920,(R u57 Z3021 57)⟩,⟨⟨(R u1 Z389 1),(R Z4714 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,Z6218,Z1182,Z1182⟩,(R u120 Z2076 120),Z3447⟩,⟨⟨Z599,(R (R (R Z5074 u26 26) u84 84) u90 90),Z599,Z599⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),Z6749,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),Z3707⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4136 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,(R (R Z5393 u26 26) u90 90),Z811,Z811⟩,⟨Z1756,Z7358,Z1756,Z1756⟩,(R Z2769 u125 125)⟩,⟨⟨Z295,(R Z4448 u114 114),Z295,Z295⟩,⟨Z1070,Z5954,Z1070,Z1070⟩,Z1960,(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨Z462,(R (R (R Z4789 u26 26) u76 76) u90 90),Z462,Z462⟩,⟨(R u57 Z1250 57),Z6374,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2151,Z3506⟩,⟨⟨Z649,(R (R Z5163 u84 84) u124 124),Z649,Z649⟩,⟨Z1554,Z6888,Z1554,Z1554⟩,(R u126 Z2388 126),Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4204,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z868,(R Z5486 u124 124),Z868,Z868⟩,⟨(R u116 (R u100 Z1850 100) 116),Z7517,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R u120 Z2854 120)⟩,⟨⟨(R u71 Z325 71),Z4560,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1109,Z6030,Z1109,Z1109⟩,(R u7 Z1990 7),Z3352⟩,⟨⟨Z514,(R Z4861 u76 76),Z514,Z514⟩,⟨Z1369,Z6462,Z1369,Z1369⟩,(R Z2212 u47 47),Z3589⟩,⟨⟨Z693,(R (R (R Z5206 u26 26) u90 90) u124 124),Z693,Z693⟩,⟨Z1590,Z6936,Z1590,Z1590⟩,(R u127 (R u111 Z2441 111) 127),Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4280 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z940,(R Z5620 u115 115),Z940,Z940⟩,⟨Z1871,Z7646,Z1871,Z1871⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z341 7),(R Z4631 u115 115),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),Z6110,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2055 u36 36) u56 56),Z3390⟩,⟨⟨Z551,(R (R Z4942 u26 26) u90 90),Z551,Z551⟩,⟨Z1393,Z6578,Z1393,Z1393⟩,Z2249,Z3644⟩,⟨⟨(R u71 Z739 71),(R (R Z5333 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1640,Z7058,Z1640,Z1640⟩,Z2498,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4080,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z788,(R (R (R Z5376 u26 26) u90 90) u114 114),Z788,Z788⟩,⟨Z1706,Z7217,Z1706,Z1706⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨Z267,Z4356,Z267,Z267⟩,⟨Z1023,(R Z5800 u124 124),Z1023,Z1023⟩,Z1924,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z418 65),(R Z4742 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1206 u56 56),Z6278,(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u57 Z2093 57),Z3470⟩,⟨⟨Z621,(R (R (R Z5079 u26 26) u84 84) u90 90),Z621,Z621⟩,⟨(R (R Z1470 u30 30) u61 61),Z6789,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u111 Z2323 111),Z3713⟩⟩,⟨⟨⟨Z35,(R Z4154 u84 84),Z35,Z35⟩,⟨Z833,(R (R Z5399 u26 26) u90 90),Z833,Z833⟩,⟨(R Z1787 u36 36),Z7445,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u126 Z2806 126)⟩,⟨⟨(R u7 Z306 7),Z4514,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1075,Z5970,Z1075,Z1075⟩,Z1968,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4795 u26 26) u76 76) u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1279 121),Z6398,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2171,Z3519⟩,⟨⟨Z653,(R (R (R Z5181 u84 84) u114 114) u124 124),Z653,Z653⟩,⟨(R Z1576 u63 63),Z6892,(R Z1576 u63 63),(R Z1576 u63 63)⟩,(R u126 Z2394 126),Z3780⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4222,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5504 u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z7527,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R u127 Z2866 127)⟩,⟨⟨(R u71 Z329 71),(R Z4582 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1121,Z6050,Z1121,Z1121⟩,(R u71 Z2010 71),Z3359⟩,⟨⟨Z519,(R (R Z4870 u76 76) u114 114),Z519,Z519⟩,⟨Z1375,Z6502,Z1375,Z1375⟩,(R u111 Z2226 111),Z3606⟩,⟨⟨(R Z702 u94 94),(R (R Z5317 u26 26) u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u127 Z1595 127),Z6974,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u111 Z2449 111),Z3840⟩⟩,⟨⟨⟨Z158,(R (R Z4287 u26 26) u90 90),Z158,Z158⟩,⟨(R (R Z966 u84 84) u115 115),(R Z5633 u115 115),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1893,Z7742,Z1893,Z1893⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z361 71),(R Z4650 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),Z6138,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u100 Z2061 100),Z3417⟩,⟨⟨Z555,(R (R Z4948 u26 26) u90 90),Z555,Z555⟩,⟨Z1402,Z6610,Z1402,Z1402⟩,Z2258,Z3651⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z5341 u26 26) u90 90),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R (R Z1656 u94 94) u128 128),Z7088,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u57 Z2512 57),(R (R (R Z3988 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4014 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z761,(R (R (R Z5346 u26 26) u90 90) u114 114),Z761,Z761⟩,⟨(R u1 Z1666 1),Z7130,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2551 121)⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4300 u26 26) u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z972,(R Z5648 u124 124),Z972,Z972⟩,⟨Z1900,Z7755,Z1900,Z1900⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z366 71),Z4660,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),Z6178,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u100 Z2069 100),Z3427⟩,⟨⟨Z560,(R Z4989 u124 124),Z560,Z560⟩,⟨Z1413,Z6670,Z1413,Z1413⟩,(R u100 Z2270 100),Z3675⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4098 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z804,(R (R Z5383 u26 26) u90 90),Z804,Z804⟩,⟨Z1732,Z7279,Z1732,Z1732⟩,Z2748⟩,⟨⟨Z287,(R Z4404 u115 115),Z287,Z287⟩,⟨Z1051,(R Z5833 u124 124),Z1051,Z1051⟩,(R (R Z1949 u46 46) u54 54),(R u126 Z3204 126)⟩,⟨⟨(R u65 Z428 65),(R (R Z4759 u76 76) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1222,Z6334,Z1222,Z1222⟩,(R u121 Z2119 121),Z3477⟩,⟨⟨Z632,(R (R (R (R Z5086 u26 26) u84 84) u90 90) u124 124),Z632,Z632⟩,⟨Z1490,Z6808,Z1490,Z1490⟩,(R u111 Z2336 111),Z3729⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4170 u84 84) u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),(R (R (R (R Z5410 u26 26) u90 90) u115 115) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1793 100),Z7479,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2825⟩,⟨⟨(R u7 Z317 7),Z4528,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1088,Z5994,Z1088,Z1088⟩,Z1974,Z3322⟩,⟨⟨Z496,(R Z4827 u76 76),Z496,Z496⟩,⟨Z1349,Z6418,Z1349,Z1349⟩,Z2185,Z3534⟩,⟨⟨Z679,(R (R Z5197 u26 26) u90 90),Z679,Z679⟩,⟨Z1581,Z6897,Z1581,Z1581⟩,(R u111 Z2432 111),Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4254 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5606 u124 124),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u100 Z1859 100),Z7589,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u120 (R u116 Z2911 116) 120)⟩,⟨⟨Z334,(R Z4603 u115 115),Z334,Z334⟩,⟨(R Z1128 u94 94),Z6074,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u71 Z2019 71),Z3378⟩,⟨⟨(R Z543 u76 76),(R (R Z4887 u76 76) u124 124),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1386,Z6534,Z1386,Z1386⟩,(R u111 Z2234 111),Z3620⟩,⟨⟨(R u7 Z710 7),(R (R Z5323 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1611,Z6995,Z1611,Z1611⟩,(R u111 Z2481 111),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4034 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z777,(R (R Z5366 u26 26) u90 90),Z777,Z777⟩,⟨(R u65 Z1694 65),Z7154,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2585 u54 54) u58 58)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4308 u26 26) u90 90) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z978,Z5753,Z978,Z978⟩,Z1911,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z370 71),(R (R Z4688 u114 114) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),Z6202,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u120 (R u100 Z2073 100) 120),Z3443⟩,⟨⟨Z564,(R Z5066 u84 84),Z564,Z564⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z6733,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,Z2295,Z3692⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z808,(R (R (R Z5388 u26 26) u90 90) u124 124),Z808,Z808⟩,⟨Z1743,Z7333,Z1743,Z1743⟩,Z2764⟩,⟨⟨Z292,Z4428,Z292,Z292⟩,⟨Z1058,(R Z5848 u124 124),Z1058,Z1058⟩,Z1955,(R u127 (R u111 Z3254 111) 127)⟩,⟨⟨Z440,(R (R (R Z4784 u26 26) u76 76) u90 90),Z440,Z440⟩,⟨(R Z1229 u84 84),Z6362,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u121 Z2126 121),Z3501⟩,⟨⟨Z644,(R Z5150 u84 84),Z644,Z644⟩,⟨(R (R Z1498 u94 94) u125 125),Z6885,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u126 Z2382 126),Z3738⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4192 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z856 65),Z5436,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z7506,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R (R Z2850 u56 56) u63 63)⟩,⟨⟨(R u71 Z321 71),(R Z4548 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,Z6010,Z1103,Z1103⟩,(R u7 Z1981 7),Z3339⟩,⟨⟨Z503,(R (R Z4857 u76 76) u124 124),Z503,Z503⟩,⟨Z1363,Z6434,Z1363,Z1363⟩,Z2189,Z3550⟩,⟨⟨Z685,(R (R Z5201 u26 26) u90 90),Z685,Z685⟩,⟨(R u127 Z1586 127),Z6919,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u111 Z2438 111),Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4264 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z926,(R Z5615 u124 124),Z926,Z926⟩,⟨(R u116 (R u100 Z1863 100) 116),Z7593,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R u120 Z2920 120)⟩,⟨⟨(R u7 Z338 7),(R Z4626 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),Z6098,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2030,Z3385⟩,⟨⟨Z548,(R (R Z4937 u26 26) u90 90),Z548,Z548⟩,⟨Z1390,Z6550,Z1390,Z1390⟩,Z2245,Z3637⟩,⟨⟨(R u7 Z722 7),(R (R Z5330 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1623,Z7038,Z1623,Z1623⟩,(R u111 Z2487 111),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4060 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z783,(R (R Z5373 u26 26) u90 90),Z783,Z783⟩,⟨(R u65 Z1701 65),Z7192,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2637 u52 52)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4340,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z987,(R Z5772 u124 124),Z987,Z987⟩,Z1921,(R u57 Z3022 57)⟩,⟨⟨(R u1 Z392 1),(R Z4716 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1193,Z6238,Z1193,Z1193⟩,Z2083,Z3449⟩,⟨⟨Z609,(R (R (R Z5075 u26 26) u84 84) u90 90),Z609,Z609⟩,⟨Z1447,Z6754,Z1447,Z1447⟩,(R (R (R Z2319 u46 46) u47 47) u61 61),Z3708⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4148 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),(R (R (R Z5395 u26 26) u90 90) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u114 114),Z7401,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R Z2770 u125 125)⟩,⟨⟨Z296,(R Z4451 u115 115),Z296,Z296⟩,⟨Z1072,Z5958,Z1072,Z1072⟩,Z1963,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z473,(R (R (R Z4790 u26 26) u76 76) u90 90),Z473,Z473⟩,⟨(R u121 Z1274 121),Z6378,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2157 u46 46) u58 58),Z3509⟩,⟨⟨Z650,(R (R Z5170 u84 84) u124 124),Z650,Z650⟩,⟨Z1558,Z6889,Z1558,Z1558⟩,(R u126 Z2390 126),Z3775⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4212,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z877,(R Z5488 u114 114),Z877,Z877⟩,⟨(R u100 Z1851 100),Z7518,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u120 Z2855 120)⟩,⟨⟨(R u71 Z326 71),Z4564,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1112,Z6038,Z1112,Z1112⟩,(R u7 Z1993 7),Z3353⟩,⟨⟨Z515,(R (R Z4866 u76 76) u124 124),Z515,Z515⟩,⟨Z1370,Z6470,Z1370,Z1370⟩,(R u111 Z2220 111),Z3594⟩,⟨⟨Z696,(R Z5290 u124 124),Z696,Z696⟩,⟨Z1591,Z6955,Z1591,Z1591⟩,(R u127 (R u111 Z2443 111) 127),Z3833⟩⟩,⟨⟨⟨Z141,(R (R Z4283 u26 26) u90 90),Z141,Z141⟩,⟨Z942,Z5625,Z942,Z942⟩,⟨Z1873,Z7648,Z1873,Z1873⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z342 7),Z4636,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),Z6114,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2056 u36 36) u56 56),Z3412⟩,⟨⟨Z552,(R (R Z4943 u26 26) u90 90),Z552,Z552⟩,⟨Z1394,Z6586,Z1394,Z1394⟩,Z2252,Z3645⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R (R Z5334 u26 26) u90 90) u114 114),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1649,Z7072,Z1649,Z1649⟩,(R Z2506 u128 128),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4086,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z794,(R (R (R Z5377 u26 26) u90 90) u115 115),Z794,Z794⟩,⟨Z1712,Z7223,Z1712,Z1712⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨Z268,(R Z4364 u124 124),Z268,Z268⟩,⟨Z1032,(R (R Z5809 u115 115) u124 124),Z1032,Z1032⟩,Z1925,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u65 Z421 65),(R Z4744 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1207 u56 56),Z6294,(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R u57 Z2095 57),Z3471⟩,⟨⟨Z625,(R (R (R Z5080 u26 26) u84 84) u90 90),Z625,Z625⟩,⟨(R (R Z1472 u30 30) u61 61),Z6793,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u111 Z2325 111),Z3716⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4158 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5401 u26 26) u90 90) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1788 u36 36),Z7446,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u126 Z2807 126)⟩,⟨⟨(R u7 Z308 7),Z4516,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1076,Z5974,Z1076,Z1076⟩,Z1969,Z3317⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R (R Z4797 u26 26) u76 76) u90 90) u124 124),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u121 Z1280 121),Z6402,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2175,Z3521⟩,⟨⟨Z654,(R (R Z5188 u84 84) u124 124),Z654,Z654⟩,⟨(R Z1577 u63 63),Z6893,(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2396,Z3783⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4224,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z5514,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u100 Z1855 100),Z7530,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u120 (R u116 Z2905 116) 120)⟩,⟨⟨(R u71 Z330 71),(R Z4584 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1123 u94 94),Z6054,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u111 (R u71 Z2012 71) 111),Z3372⟩,⟨⟨Z531,(R Z4872 u76 76),Z531,Z531⟩,⟨Z1376,Z6506,Z1376,Z1376⟩,(R u111 Z2228 111),Z3609⟩,⟨⟨(R Z703 u94 94),(R (R Z5318 u26 26) u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u127 Z1597 127),Z6976,(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2454,Z3841⟩⟩,⟨⟨⟨Z162,(R (R Z4288 u26 26) u90 90),Z162,Z162⟩,⟨(R (R Z967 u84 84) u115 115),Z5634,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z1894,Z7743,Z1894,Z1894⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z362 71),(R Z4651 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),Z6142,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u120 (R u100 Z2062 100) 120),Z3420⟩,⟨⟨Z556,(R (R (R Z4950 u26 26) u90 90) u124 124),Z556,Z556⟩,⟨Z1403,Z6614,Z1403,Z1403⟩,Z2261,Z3661⟩,⟨⟨(R u71 Z748 71),(R (R Z5342 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1657 u128 128),Z7091,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u57 Z2518 57),(R Z3997 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4018 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z770,(R (R (R Z5347 u26 26) u90 90) u115 115),Z770,Z770⟩,⟨(R u1 Z1672 1),Z7132,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2556 u114 114) u115 115)⟩,⟨⟨Z194,(R (R (R Z4305 u26 26) u90 90) u124 124),Z194,Z194⟩,⟨Z973,(R Z5730 u124 124),Z973,Z973⟩,⟨Z1902,Z7765,Z1902,Z1902⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z367 71),(R (R Z4675 u114 114) u115 115),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),Z6182,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u120 Z2070 120),Z3428⟩,⟨⟨Z561,(R Z5040 u124 124),Z561,Z561⟩,⟨Z1414,Z6674,Z1414,Z1414⟩,(R u100 Z2273 100),Z3689⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4108,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z805 u76 76),(R (R (R Z5384 u26 26) u90 90) u114 114),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1734 u36 36),Z7283,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2757⟩,⟨⟨Z288,Z4408,Z288,Z288⟩,⟨Z1053,(R (R Z5838 u114 114) u115 115),Z1053,Z1053⟩,Z1951,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z430 65),(R (R Z4761 u76 76) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1223 120),Z6350,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u121 Z2121 121),Z3489⟩,⟨⟨Z635,(R Z5095 u84 84),Z635,Z635⟩,⟨(R (R Z1495 u94 94) u125 125),Z6829,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R Z2346 u125 125),Z3733⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4172 u84 84) u115 115),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5413 u26 26) u90 90) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1817 u115 115),Z7490,(R Z1817 u115 115),(R Z1817 u115 115)⟩,Z2837⟩,⟨⟨(R u71 Z318 71),(R Z4530 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5998,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z1975,Z3323⟩,⟨⟨Z497,(R (R Z4836 u76 76) u124 124),Z497,Z497⟩,⟨Z1352,Z6422,Z1352,Z1352⟩,Z2186,Z3545⟩,⟨⟨Z680,(R (R Z5198 u26 26) u90 90),Z680,Z680⟩,⟨Z1582,Z6900,Z1582,Z1582⟩,(R u127 (R u111 Z2433 111) 127),Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4261 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z921,Z5608,Z921,Z921⟩,⟨(R u116 (R u100 Z1860 100) 116),Z7590,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u120 Z2914 120)⟩,⟨⟨(R u7 Z335 7),Z4606,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,Z6078,Z1129,Z1129⟩,(R u111 (R u71 Z2021 71) 111),Z3380⟩,⟨⟨(R Z544 u76 76),(R (R Z4899 u76 76) u124 124),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1387,Z6538,Z1387,Z1387⟩,Z2239,Z3632⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5325 u26 26) u90 90) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1612,Z6996,Z1612,Z1612⟩,(R u111 Z2482 111),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4052 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z779,(R (R (R Z5367 u26 26) u90 90) u114 114),Z779,Z779⟩,⟨(R u65 Z1695 65),Z7158,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4316,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z981,Z5754,Z981,Z981⟩,Z1914,Z3018⟩,⟨⟨Z386,(R Z4695 u115 115),Z386,Z386⟩,⟨(R u71 Z1175 71),Z6210,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u100 Z2074 100),Z3445⟩,⟨⟨Z565,(R (R Z5071 u84 84) u124 124),Z565,Z565⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),Z6738,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,Z2313,Z3694⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z809 u76 76),(R (R Z5390 u26 26) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z1749 100),Z7356,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R Z2766 u125 125)⟩,⟨⟨Z293,Z4436,Z293,Z293⟩,⟨Z1064,(R (R Z5858 u114 114) u124 124),Z1064,Z1064⟩,Z1957,(R u127 Z3255 127)⟩,⟨⟨Z453,(R (R (R Z4786 u26 26) u76 76) u90 90),Z453,Z453⟩,⟨Z1235,Z6366,Z1235,Z1235⟩,(R u121 Z2128 121),Z3503⟩,⟨⟨Z646,(R (R Z5155 u84 84) u124 124),Z646,Z646⟩,⟨(R Z1499 u125 125),Z6886,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u126 Z2384 126),Z3739⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4196,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z859,(R Z5471 u124 124),Z859,Z859⟩,⟨(R u100 Z1848 100),Z7508,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R Z2851 u63 63)⟩,⟨⟨(R u71 Z322 71),Z4554,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,Z6014,Z1105,Z1105⟩,(R u7 Z1984 7),Z3341⟩,⟨⟨Z509,(R Z4859 u76 76),Z509,Z509⟩,⟨Z1364,Z6450,Z1364,Z1364⟩,Z2198,Z3572⟩,⟨⟨Z689,(R (R (R Z5202 u26 26) u90 90) u114 114),Z689,Z689⟩,⟨(R u127 Z1588 127),Z6920,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u127 (R u111 Z2439 111) 127),Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4274 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z5617,Z935,Z935⟩,⟨(R u116 (R u100 Z1864 100) 116),Z7596,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R u120 (R u116 Z2923 116) 120)⟩,⟨⟨(R u7 Z339 7),(R Z4627 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),Z6102,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2052 u36 36),Z3386⟩,⟨⟨Z549,(R (R Z4938 u26 26) u90 90),Z549,Z549⟩,⟨Z1391,Z6554,Z1391,Z1391⟩,Z2246,Z3641⟩,⟨⟨(R u71 Z733 71),(R (R Z5331 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1637,Z7043,Z1637,Z1637⟩,(R u111 Z2489 111),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4064,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z784,(R (R Z5374 u26 26) u90 90),Z784,Z784⟩,⟨(R u65 Z1703 65),Z7198,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2719⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4344,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z992 u52 52),(R Z5794 u124 124),(R Z992 u52 52),(R Z992 u52 52)⟩,Z1922,(R u57 Z3032 57)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1203,Z6254,Z1203,Z1203⟩,(R u57 Z2086 57),Z3454⟩,⟨⟨Z615,(R (R (R Z5077 u26 26) u84 84) u90 90),Z615,Z615⟩,⟨Z1461,Z6760,Z1461,Z1461⟩,(R (R Z2320 u46 46) u61 61),Z3710⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4150 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5397 u26 26) u90 90) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,Z7413,Z1765,Z1765⟩,(R Z2771 u125 125)⟩,⟨⟨Z297,Z4456,Z297,Z297⟩,⟨Z1073,Z5962,Z1073,Z1073⟩,Z1965,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z484,(R (R (R Z4792 u26 26) u76 76) u90 90),Z484,Z484⟩,⟨(R u121 Z1276 121),Z6382,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2159 u46 46) u58 58),Z3515⟩,⟨⟨Z651,(R (R Z5172 u84 84) u114 114),Z651,Z651⟩,⟨Z1564,Z6890,Z1564,Z1564⟩,(R u126 Z2391 126),Z3776⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4214,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z885 u26 26),(R (R Z5494 u114 114) u115 115),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z7523,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R u127 (R u120 Z2859 120) 127)⟩,⟨⟨(R u71 Z327 71),(R Z4566 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1114,Z6042,Z1114,Z1114⟩,(R u7 Z1996 7),Z3355⟩,⟨⟨Z517,(R Z4868 u76 76),Z517,Z517⟩,⟨Z1372,Z6494,Z1372,Z1372⟩,(R u111 Z2222 111),Z3595⟩,⟨⟨(R Z699 u94 94),(R Z5292 u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u127 Z1592 127),Z6961,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u127 (R u111 Z2444 111) 127),Z3835⟩⟩,⟨⟨⟨Z153,(R (R Z4285 u26 26) u90 90),Z153,Z153⟩,⟨Z943,(R Z5630 u124 124),Z943,Z943⟩,⟨Z1874,Z7693,Z1874,Z1874⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z343 7),(R Z4642 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),Z6130,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2058,Z3413⟩,⟨⟨Z553,(R (R Z4945 u26 26) u90 90),Z553,Z553⟩,⟨Z1399,Z6602,Z1399,Z1399⟩,Z2254,Z3647⟩,⟨⟨(R u71 Z742 71),(R (R Z5336 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1654 u94 94) u128 128),Z7078,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2507,(R Z3955 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4090,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z798,(R (R Z5378 u26 26) u90 90),Z798,Z798⟩,⟨Z1718,Z7232,Z1718,Z1718⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨Z269,Z4372,Z269,Z269⟩,⟨Z1044,(R Z5812 u124 124),Z1044,Z1044⟩,Z1928,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u65 Z422 65),(R (R Z4749 u76 76) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1210,Z6310,Z1210,Z1210⟩,(R u121 Z2112 121),Z3472⟩,⟨⟨Z628,(R (R (R Z5081 u26 26) u84 84) u90 90),Z628,Z628⟩,⟨Z1484,Z6795,Z1484,Z1484⟩,Z2330,Z3719⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4160 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),(R (R (R (R Z5403 u26 26) u90 90) u114 114) u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1789 u36 36),Z7447,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u126 (R u120 Z2812 120) 126)⟩,⟨⟨(R u7 Z314 7),Z4518,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1077,Z5978,Z1077,Z1077⟩,Z1971,Z3318⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4816 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1341,Z6406,Z1341,Z1341⟩,Z2177,Z3524⟩,⟨⟨Z657,(R (R Z5193 u26 26) u90 90),Z657,Z657⟩,⟨(R Z1578 u63 63),Z6894,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u111 Z2428 111),Z3784⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4228,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z913 u84 84) u114 114),Z5542,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z7568,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R u120 Z2907 120)⟩,⟨⟨(R u71 Z331 71),Z4590,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1124 u94 94),Z6058,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u71 Z2013 71),Z3373⟩,⟨⟨Z535,(R (R Z4874 u76 76) u124 124),Z535,Z535⟩,⟨Z1379,Z6510,Z1379,Z1379⟩,Z2230,Z3610⟩,⟨⟨(R Z704 u94 94),(R (R Z5320 u26 26) u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u127 Z1598 127),Z6978,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u64 Z2471 64),Z3854⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4291 u26 26) u90 90) u114 114),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z968 u84 84) u115 115),(R Z5636 u124 124),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z1897,Z7744,Z1897,Z1897⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z363 71),(R Z4652 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),Z6150,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u120 Z2064 120),Z3422⟩,⟨⟨Z557,Z4953,Z557,Z557⟩,⟨Z1404,Z6626,Z1404,Z1404⟩,(R Z2264 u36 36),Z3663⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z5343 u26 26) u90 90),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R (R Z1658 u94 94) u128 128),Z7094,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u57 Z2521 57),(R Z4000 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4026 u76 76) u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z771,(R (R Z5348 u26 26) u90 90),Z771,Z771⟩,⟨(R u65 Z1689 65),Z7133,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4306 u26 26) u90 90) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z975,(R Z5732 u114 114),Z975,Z975⟩,Z1903,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z368 71),(R Z4678 u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),Z6190,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2071,Z3430⟩,⟨⟨Z562,(R Z5059 u84 84),Z562,Z562⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6713,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u100 Z2279 100),Z3690⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4116 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z806 u76 76),(R (R (R Z5385 u26 26) u90 90) u115 115),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1735 u36 36),Z7297,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2758⟩,⟨⟨Z289,(R Z4416 u124 124),Z289,Z289⟩,⟨Z1054,(R Z5839 u114 114),Z1054,Z1054⟩,Z1952,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1224 120),Z6354,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u121 Z2123 121),Z3498⟩,⟨⟨Z637,(R (R Z5146 u84 84) u124 124),Z637,Z637⟩,⟨(R (R Z1496 u94 94) u125 125),Z6844,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u126 Z2377 126),Z3735⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4176 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z853 65),Z5433,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1845 100),Z7491,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R Z2848 u56 56)⟩,⟨⟨(R u71 Z319 71),Z4540,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6002,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z1976,Z3326⟩,⟨⟨Z499,(R Z4850 u76 76),Z499,Z499⟩,⟨Z1358,Z6426,Z1358,Z1358⟩,Z2187,Z3547⟩,⟨⟨Z682,(R (R Z5199 u26 26) u90 90),Z682,Z682⟩,⟨(R u127 Z1583 127),Z6901,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u127 (R u111 Z2435 111) 127),Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4262 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z922,Z5609,Z922,Z922⟩,⟨(R u116 (R u100 Z1861 100) 116),Z7591,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R u120 (R u116 Z2916 116) 120)⟩,⟨⟨(R u7 Z336 7),(R Z4616 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),Z6082,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u71 Z2022 71),Z3382⟩,⟨⟨Z545,(R (R (R Z4905 u26 26) u84 84) u90 90),Z545,Z545⟩,⟨Z1388,Z6542,Z1388,Z1388⟩,Z2242,Z3633⟩,⟨⟨(R u7 Z716 7),(R (R Z5327 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,Z6997,Z1614,Z1614⟩,(R u111 Z2484 111),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4056,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z780,(R (R Z5369 u26 26) u90 90),Z780,Z780⟩,⟨(R u65 Z1698 65),Z7163,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2632⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4320,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z982,(R Z5759 u124 124),Z982,Z982⟩,Z1919,(R u57 Z3020 57)⟩,⟨⟨Z387,(R (R Z4703 u115 115) u124 124),Z387,Z387⟩,⟨Z1177,Z6214,Z1177,Z1177⟩,(R u120 (R u100 Z2075 100) 120),Z3446⟩,⟨⟨Z566,(R (R (R Z5073 u26 26) u84 84) u90 90),Z566,Z566⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z6744,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,(R (R (R Z2316 u46 46) u47 47) u61 61),Z3696⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4131 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z810 u76 76),(R (R (R Z5391 u26 26) u90 90) u114 114),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u100 Z1753 100),Z7357,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R Z2767 u125 125)⟩,⟨⟨Z294,Z4440,Z294,Z294⟩,⟨Z1067,(R (R Z5864 u115 115) u124 124),Z1067,Z1067⟩,Z1959,(R u127 (R u111 Z3256 111) 127)⟩,⟨⟨(R Z461 u26 26),(R (R (R Z4788 u26 26) u76 76) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u57 Z1248 57),Z6370,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2136,Z3505⟩,⟨⟨Z647,(R Z5158 u84 84),Z647,Z647⟩,⟨Z1553,Z6887,Z1553,Z1553⟩,(R u126 Z2386 126),Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4200,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z864,(R Z5479 u124 124),Z864,Z864⟩,⟨(R u100 Z1849 100),Z7512,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u127 (R u120 Z2853 120) 127)⟩,⟨⟨(R u71 Z324 71),Z4558,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1108,Z6026,Z1108,Z1108⟩,(R u7 Z1987 7),Z3351⟩,⟨⟨Z512,(R Z4860 u76 76),Z512,Z512⟩,⟨Z1365,Z6454,Z1365,Z1365⟩,Z2204,Z3579⟩,⟨⟨Z691,(R (R (R Z5203 u26 26) u90 90) u115 115),Z691,Z691⟩,⟨(R u127 Z1589 127),Z6922,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u111 Z2440 111),Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4276 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z938,Z5618,Z938,Z938⟩,⟨(R u100 Z1866 100),Z7639,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R (R u120 Z2928 120) u128 128)⟩,⟨⟨(R u7 Z340 7),(R Z4630 u115 115),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),Z6106,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2053 u36 36) u56 56),Z3388⟩,⟨⟨Z550,(R (R Z4939 u26 26) u90 90),Z550,Z550⟩,⟨Z1392,Z6566,Z1392,Z1392⟩,Z2248,Z3642⟩,⟨⟨(R u71 Z736 71),(R (R Z5332 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1638,Z7049,Z1638,Z1638⟩,Z2493,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4078,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z787,(R (R Z5375 u26 26) u90 90),Z787,Z787⟩,⟨(R u65 Z1704 65),Z7207,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2735⟩,⟨⟨Z247,(R Z4347 u114 114),Z247,Z247⟩,⟨(R Z994 u52 52),(R Z5796 u114 114),(R Z994 u52 52),(R Z994 u52 52)⟩,Z1923,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z415 65),(R Z4741 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1205 u56 56),Z6270,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u57 Z2089 57),Z3469⟩,⟨⟨Z620,(R (R (R Z5078 u26 26) u84 84) u90 90),Z620,Z620⟩,⟨(R (R Z1469 u30 30) u61 61),Z6783,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2321 u47 47) u61 61),Z3712⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4151 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),(R (R (R Z5398 u26 26) u90 90) u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1779,Z7418,Z1779,Z1779⟩,(R u126 (R u120 Z2800 120) 126)⟩,⟨⟨(R u7 Z304 7),(R Z4464 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1074,Z5966,Z1074,Z1074⟩,Z1966,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R (R Z4793 u26 26) u76 76) u90 90) u114 114),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u121 Z1277 121),Z6386,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2160 u58 58),Z3517⟩,⟨⟨Z652,(R (R Z5176 u84 84) u124 124),Z652,Z652⟩,⟨Z1574,Z6891,Z1574,Z1574⟩,(R u126 Z2393 126),Z3778⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4218,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z887,(R (R Z5501 u115 115) u124 124),Z887,Z887⟩,⟨(R u100 Z1853 100),Z7524,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u127 (R u120 Z2860 120) 127)⟩,⟨⟨(R u71 Z328 71),(R Z4570 u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1118,Z6046,Z1118,Z1118⟩,(R u71 Z2007 71),Z3357⟩,⟨⟨Z518,(R Z4869 u76 76),Z518,Z518⟩,⟨Z1373,Z6498,Z1373,Z1373⟩,Z2224,Z3596⟩,⟨⟨(R Z701 u94 94),(R (R Z5314 u26 26) u90 90),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u127 Z1594 127),Z6972,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u127 (R u111 Z2446 111) 127),Z3837⟩⟩,⟨⟨⟨Z155,(R (R Z4286 u26 26) u90 90),Z155,Z155⟩,⟨(R Z964 u84 84),(R Z5632 u114 114),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1879,Z7737,Z1879,Z1879⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z344 7),(R Z4644 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),Z6134,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u120 Z2059 120),Z3415⟩,⟨⟨Z554,(R (R (R Z4946 u26 26) u90 90) u114 114),Z554,Z554⟩,⟨Z1401,Z6606,Z1401,Z1401⟩,Z2255,Z3649⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5338 u26 26) u90 90) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1655 u94 94) u128 128),Z7082,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u57 Z2509 57),(R (R (R Z3986 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4092,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z799,(R (R (R Z5380 u26 26) u90 90) u124 124),Z799,Z799⟩,⟨Z1720,Z7251,Z1720,Z1720⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z270,Z4380,Z270,Z270⟩,⟨Z1046,(R Z5817 u114 114),Z1046,Z1046⟩,Z1931,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 Z1212 120),Z6318,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u121 Z2115 121),Z3473⟩,⟨⟨Z629,(R (R (R (R Z5082 u26 26) u84 84) u90 90) u114 114),Z629,Z629⟩,⟨Z1485,Z6796,Z1485,Z1485⟩,(R u111 Z2332 111),Z3725⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4164 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5404 u26 26) u90 90) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1790 u36 36),Z7449,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u126 (R u120 Z2813 120) 126)⟩,⟨⟨(R u7 Z315 7),Z4522,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1079,Z5986,Z1079,Z1079⟩,Z1972,Z3319⟩,⟨⟨(R Z491 u90 90),(R Z4817 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1346,Z6410,Z1346,Z1346⟩,Z2180,Z3525⟩,⟨⟨Z663,(R (R Z5194 u26 26) u90 90),Z663,Z663⟩,⟨(R Z1579 u63 63),Z6895,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u111 Z2429 111),Z3786⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4234 u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5566 u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u100 Z1857 100),Z7578,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u120 Z2908 120)⟩,⟨⟨(R u71 Z332 71),(R Z4598 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1126 u94 94),Z6062,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u71 Z2016 71),Z3375⟩,⟨⟨(R Z540 u76 76),(R (R Z4881 u76 76) u124 124),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1381,Z6514,Z1381,Z1381⟩,(R u111 Z2232 111),Z3611⟩,⟨⟨Z705,(R (R (R Z5321 u26 26) u90 90) u114 114),Z705,Z705⟩,⟨Z1600,Z6988,Z1600,Z1600⟩,Z2472,Z3858⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4292 u26 26) u90 90) u114 114),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z969 u115 115),(R (R Z5638 u114 114) u115 115),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1898,Z7747,Z1898,Z1898⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z364 71),(R Z4655 u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),Z6154,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u100 Z2067 100),Z3424⟩,⟨⟨Z558,Z4982,Z558,Z558⟩,⟨Z1411,Z6638,Z1411,Z1411⟩,(R Z2266 u36 36),Z3665⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z5344 u26 26) u90 90),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1659,Z7097,Z1659,Z1659⟩,(R u57 Z2522 57),(R Z4006 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31007 ok31007)
