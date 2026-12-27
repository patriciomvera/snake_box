import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s43058 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391821) (lf 90117) (lf 90117)) (node (lf 3288670247) (lf 8855419034664868462636) (lf 3288670247) (lf 3288670247)) (node (lf 15772377291) (lf 720658411603361814) (lf 15772377291) (lf 15772377291)) (node (lf 9076870068535266394310) (lf 7969876233336327274528) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3288473613) (lf 3506545) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 8855491096656953032756) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 7969849198544423469064) (lf 1728595) (lf 1728595)) (node (lf 132507192090799) (lf 7674728336952530599984) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2214797333) (lf 123155503644696) (lf 2214797333) (lf 2214797333)) (node (lf 450585) (lf 14227767368) (lf 450585) (lf 450585)) (node (lf 53332287332377) (lf 8781532961585907662860) (lf 53332287332377) (lf 53332287332377)) (node (lf 1684411688424226870) (lf 8560262142076933308496) (lf 1684411688424226870) (lf 1684411688424226870))) (node (node (lf 6375858207) (lf 1144039660147474460) (lf 6375858207) (lf 6375858207)) (node (lf 1859787) (lf 8855491114249139077204) (lf 1859787) (lf 1859787)) (node (lf 9371950412022486253726) (lf 7305703369191469744150) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3375389))) (node (node (node (lf 40133852209157) (lf 3408215) (lf 40133852209157) (lf 40133852209157)) (node (lf 11879653513) (lf 837768491569725492) (lf 11879653513) (lf 11879653513)) (node (lf 936861435992506508) (lf 972874284790382640) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129453998121) (lf 8560262115688654241824) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14027071633) (lf 3506557) (lf 14027071633) (lf 14027071633)) (node (lf 132503030849709) (lf 117659958689846) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762974708232082422267924) (lf 5682263784414951669772) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1974385) (lf 7453367415764194721854) (lf 1974385) (lf 1974385))) (node (node (lf 119307817394313) (lf 8043555121041219354652) (lf 119307817394313) (lf 119307817394313)) (node (lf 104466155454634) (lf 1080990361923141704) (lf 104466155454634) (lf 104466155454634)) (node (lf 104576584825608357357961290) (lf 7010456383720266088468) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 761917)) (node (node (lf 53328528777233) (lf 112161460944936) (lf 53328528777233) (lf 53328528777233)) (node (lf 12027664488512367419398) (lf 8486511200076538052698) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 15101272225) (lf 7453376400973216923670) (lf 15101272225) (lf 15101272225)) (lf 3244331))) (node (node (node (lf 614411) (lf 3440993) (lf 614411) (lf 614411)) (node (lf 1053944579064430763) (lf 8043699249423435006004) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14027448523) (lf 1071978764957499486) (lf 14027448523) (lf 14027448523)) (node (lf 61030076801099) (lf 8560226090190170095654) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 117110136316053) (lf 8412417942723020161048) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282405043) (lf 8265096210403906191418) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 7231799293808627335180) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507191877809) (lf 7674737355146901635140) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 102265185861787) (lf 7527091322972686172188) (lf 102265185861787) (lf 102265185861787)) (node (lf 4228341815) (lf 8855419052257054507084) (lf 4228341815) (lf 4228341815)) (node (lf 6241869853) (lf 7674638249566820237332) (lf 6241869853) (lf 6241869853)) (lf 17047617760)) (node (node (lf 1008894837687255184) (lf 8043591158634331406380) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 44535120453641) (lf 126458870415456) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731139264581) (lf 8560009910810986151962) (lf 57731139264581) (lf 57731139264581)) (lf 3522869))) (node (node (node (lf 647185) (lf 3342697) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 8265123228703135580212) (lf 1433647) (lf 1433647)) (node (lf 62127843385361) (lf 7969714090555602108424) (lf 62127843385361) (lf 62127843385361)) (node (lf 7315742765) (lf 8560172049193664806954) (lf 7315742765) (lf 7315742765))) (node (node (lf 118209782210711) (lf 102264782405656) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642841255) (lf 1144042960695672890) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804653068439) (lf 6494019602851450667020) (lf 135804653068439) (lf 135804653068439)) (node (lf 679987) (lf 8191264204709729747014) (lf 679987) (lf 679987))) (node (node (lf 88521223348365) (lf 8043735265026314502172) (lf 88521223348365) (lf 88521223348365)) (node (lf 516145) (lf 1144042961903632460) (lf 516145) (lf 516145)) (node (lf 140202833862875) (lf 8781650059574266019860) (lf 140202833862875) (lf 140202833862875)) (lf 3326221)) (node (node (lf 56628540203047) (lf 8043699245025388494892) (lf 56628540203047) (lf 56628540203047)) (node (lf 99135754527527676485861384) (lf 1144046262451830890) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108203214782563847118798918) (lf 8560054950105794822176) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3547567)))) (node (node (node (node (lf 286731) (lf 3211601) (lf 286731) (lf 286731)) (node (lf 7046766631) (lf 123156845821996) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921869) (lf 936836691678330912) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870068535266164902) (lf 7674737335355692335136) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5435957257) (lf 3506547) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 17047126068) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 7969876220142187741192) (lf 14430150867) (lf 14430150867)) (node (lf 131407411994831) (lf 7969885249331675054128) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 48930482233353) (lf 8855491081263790243864) (lf 48930482233353) (lf 48930482233353)) (node (lf 1405152774043533336) (lf 139652338729032) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 123709622509781) (lf 8191264172823892541452) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577781975) (lf 8781695128555888640080) (lf 16577781975) (lf 16577781975))) (node (node (lf 14966595743) (lf 17046929436) (lf 14966595743) (lf 14966595743)) (node (lf 55530505183301) (lf 1144046260975435860) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332689952801) (lf 8781442895090918227990) (lf 53332689952801) (lf 53332689952801)) (lf 3490077))) (node (node (node (lf 79791760605864921497911300) (lf 3359067) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044931881915957384) (lf 8633913994989921583156) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 114362968211596) (lf 936856482887630916) (lf 114362968211596) (lf 114362968211596)) (node (lf 13282160193960348811304) (lf 7969786164642314584102) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1812127763) (lf 123151745351687) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 123157516910646) (lf 132503030833297) (lf 132503030833297)) (node (lf 118761551708356) (lf 6493920523659648335884) (lf 118761551708356) (lf 118761551708356)) (node (lf 62129856716849) (lf 8781532989073698357310) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 972861642219094152) (lf 1144008873821437980) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 855786745484361882) (lf 139653681070152) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066955) (lf 7231844334202947633172) (lf 122610245066955) (lf 122610245066955)) (lf 17114783935)) (node (node (lf 87046200935750735069642768) (lf 119858042454056) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12027736550504854511622) (lf 8486529214475047567450) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 6913040483) (lf 7674755344256643710998) (lf 6913040483) (lf 6913040483)) (lf 3440941))) (node (node (node (lf 81000833945388945089052676) (lf 3375461) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538393350187) (lf 112162266251316) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893198023) (lf 5903624711100845686792) (lf 13893198023) (lf 13893198023)) (node (lf 109412288176133265261412394) (lf 8781695105466144456742) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 116560313385109) (lf 1144000077459849240) (lf 116560313385109) (lf 116560313385109)) (node (lf 1482805) (lf 1144031965579231290) (lf 1482805) (lf 1482805)) (node (lf 122610110882003) (lf 8781325796003048243212) (lf 122610110882003) (lf 122610110882003)) (node (lf 16174948529) (lf 7969903274725300846660) (lf 16174948529) (lf 16174948529))) (node (node (lf 1286173) (lf 8264979100320919928860) (lf 1286173) (lf 1286173)) (node (lf 140200551866551) (lf 8486511192379956658252) (lf 140200551866551) (lf 140200551866551)) (node (lf 6241820749) (lf 8191210134026410508308) (lf 6241820749) (lf 6241820749)) (lf 3252619)) (node (node (lf 12148121769) (lf 98967589650476) (lf 12148121769) (lf 12148121769)) (node (lf 48933703852101) (lf 17047486560) (lf 48933703852101) (lf 48933703852101)) (node (lf 13134604255219359170628) (lf 7674638252865355120666) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3391803))) (node (node (node (lf 647215) (lf 3457387) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 8855419039062914973748) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573325) (lf 7305658325498614562824) (lf 123709085573325) (lf 123709085573325)) (node (lf 7315693645) (lf 8781541985277836836906) (lf 7315693645) (lf 7315693645))) (node (node (lf 963870386419859607) (lf 10201137176) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 135802505322663) (lf 954875276826345544) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571222) (lf 7231916387398939181068) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023603) (lf 8560226107782356140102) (lf 2023603) (lf 2023603))) (node (node (lf 86321998758028) (lf 8265123215508996046876) (lf 86321998758028) (lf 86321998758028)) (node (lf 499745) (lf 8265123246295321624660) (lf 499745) (lf 499745)) (node (lf 122610245099727) (lf 7305631311597431685142) (lf 122610245099727) (lf 122610245099727)) (lf 3260687)) (node (node (lf 88859811120685952419553286) (lf 8855355984270085161004) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979623499) (lf 1044909888595886088) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407277777095) (lf 7305703374689027883040) (lf 131407277777095) (lf 131407277777095)) (lf 3211591)))) (node (node (node (node (lf 4630585349) (lf 3342673) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128457) (lf 126455380754476) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928551661581) (lf 936839990213214246) (lf 59928551661581) (lf 59928551661581)) (node (lf 57731273498697) (lf 8781541979780278698016) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9731940489) (lf 3449251) (lf 9731940489) (lf 9731940489)) (node (lf 3288703017) (lf 1008906378532159542) (lf 3288703017) (lf 3288703017)) (node (lf 1761491) (lf 8560181037701221892104) (lf 1761491) (lf 1761491)) (node (lf 140203773452495) (lf 8560226095687728234544) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 84122774184073) (lf 17046896664) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576050203) (lf 1080983764853276744) (lf 34638576050203) (lf 34638576050203)) (node (lf 123159866687700) (lf 8781587004781436207116) (lf 123159866687700) (lf 123159866687700)) (lf 1007723)) (node (node (lf 12819095703) (lf 8264979106917989695528) (lf 12819095703) (lf 12819095703)) (node (lf 11953940561512800755716) (lf 123159664394326) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 12986944728738600452128) (lf 7969849206241004863510) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3277089))) (node (node (node (lf 92369178460297) (lf 3490139) (lf 92369178460297) (lf 92369178460297)) (node (lf 90068884478223274941366282) (lf 918833285130944564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 972886379418288198) (lf 6376005711) (lf 6376005711)) (node (lf 132506789388457) (lf 8560145025396877279270) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 29139004497941) (lf 1008923970718318603) (lf 29139004497941) (lf 29139004497941)) (node (lf 8855234388183685070992) (lf 131953610063926) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 118761551593620) (lf 7453151215494289850380) (lf 118761551593620) (lf 118761551593620)) (node (lf 13577312605488510992432) (lf 7969903271426765963326) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 50031738724379) (lf 8043591149838238384156) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124061) (lf 8265096220299510841420) (lf 4094124061) (lf 4094124061)) (node (lf 122060489244874) (lf 8560009907512451268628) (lf 122060489244874) (lf 122060489244874)) (lf 140204310388959)) (node (node (lf 88521223381137) (lf 125355600674856) (lf 88521223381137) (lf 88521223381137)) (node (lf 127008023109831) (lf 8855491117547673960538) (lf 127008023109831) (lf 127008023109831)) (node (lf 15504023779) (lf 8560226081394077073430) (lf 15504023779) (lf 15504023779)) (lf 3178801))) (node (node (node (lf 112711552868493) (lf 3506533) (lf 112711552868493) (lf 112711552868493)) (node (lf 90673421238059478307651596) (lf 8412670159695316156468) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040714439) (lf 8559955857719852957704) (lf 16040714439) (lf 16040714439)) (node (lf 130857656139978) (lf 7674638261661448142890) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 47832447000599) (lf 6862963498122637312024) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148162708) (lf 1144034164602519610) (lf 12148162708) (lf 12148162708)) (node (lf 122610110881943) (lf 7231844329804901122060) (lf 122610110881943) (lf 122610110881943)) (node (lf 958547) (lf 8560226106682844512324) (lf 958547) (lf 958547))) (node (node (lf 18143888187405) (lf 981870486714122268) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551833759) (lf 8634103159368411021388) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332690034775) (lf 7674737328758622568468) (lf 53332690034775) (lf 53332690034775)) (lf 3178761)) (node (node (lf 12081004712) (lf 8486340038001930223660) (lf 12081004712) (lf 12081004712)) (node (lf 48933166948361) (lf 128658162139236) (lf 48933166948361) (lf 48933166948361)) (node (lf 127558718603460) (lf 8191210137324945391642) (lf 127558718603460) (lf 127558718603460)) (lf 3522875))) (node (node (node (lf 1695889) (lf 3285391) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 123157382692916) (lf 4228243495) (lf 4228243495)) (node (lf 132505178579089) (lf 7969759126551875895304) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856929895) (lf 8781623050071129653290) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1677910037) (lf 116558433779736) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974220161190) (lf 1080976068271767624) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777753) (lf 8560081960708442816524) (lf 1777753) (lf 1777753)) (node (lf 135255098540210) (lf 8781623065464292442182) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 2214846487) (lf 8412724189696705167388) (lf 2214846487) (lf 2214846487)) (node (lf 1630405) (lf 8634085149367948017748) (lf 1630405) (lf 1630405)) (node (lf 140202699612319) (lf 8781370837496880168982) (lf 140202699612319) (lf 140202699612319)) (lf 3162391)) (node (node (lf 127005875314855) (lf 8265096202707324796972) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893214411) (lf 720652914447876108) (lf 13893214411) (lf 13893214411)) (node (lf 128108608413863) (lf 7231979448788838760480) (lf 128108608413863) (lf 128108608413863)) (lf 3342663)))) (node (node (node (node (lf 188423) (lf 3473749) (lf 188423) (lf 188423)) (node (lf 15637749927) (lf 131952938975276) (lf 15637749927) (lf 15637749927)) (node (lf 114912724082885) (lf 855780694075883568) (lf 114912724082885) (lf 114912724082885)) (node (lf 57731273269289) (lf 8191291205416773091360) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 10805715081) (lf 3391869) (lf 10805715081) (lf 10805715081)) (node (lf 7583703081) (lf 8265096208204882935862) (lf 7583703081) (lf 7583703081)) (node (lf 48933972254741) (lf 8191327221019652587528) (lf 48933972254741) (lf 48933972254741)) (node (lf 8855513644349823500462) (lf 8781623053369664536624) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 119307280507017) (lf 6715389547731715719196) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015911276715) (lf 1053965465221333064) (lf 105015911276715) (lf 105015911276715)) (node (lf 123159866687640) (lf 7674521155976508391444) (lf 123159866687640) (lf 123159866687640)) (lf 1007677)) (node (node (lf 1318945) (lf 1080956277062434856) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 128657222615126) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025179297) (lf 7674728322658879438870) (lf 123710025179297) (lf 123710025179297)) (lf 3260711))) (node (node (node (lf 92369178460297) (lf 3318163) (lf 92369178460297) (lf 92369178460297)) (node (lf 129205167038635) (lf 1053941275965325364) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731147) (lf 972891876976427088) (lf 7449731147) (lf 7449731147)) (node (lf 128108541542568) (lf 7674737338654227218470) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 46732801122309) (lf 16107044871) (lf 46732801122309) (lf 46732801122309)) (node (lf 1466419) (lf 12482838586) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 8559955859918876213260) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192074449) (lf 8191327250706466537534) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 102815008792731) (lf 8633886960198017777692) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094074925) (lf 8043744298613848326220) (lf 4094074925) (lf 4094074925)) (node (lf 999919527894007962) (lf 8781415872393642328084) (lf 999919527894007962) (lf 999919527894007962)) (lf 1148553160883421374)) (node (node (lf 725166411895472272) (lf 17047027752) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 57729259987013) (lf 17047437402) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892579) (lf 8781695096670051434518) (lf 1892579) (lf 1892579)) (lf 3391797))) (node (node (node (lf 112161729937549) (lf 3424615) (lf 112161729937549) (lf 112161729937549)) (node (lf 97318390292621) (lf 116560312827956) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395977) (lf 7305586267904576503816) (lf 53331750395977) (lf 53331750395977)) (node (lf 1071985919098699946) (lf 7969849217236121141290) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 84023517546408279781031942) (lf 1144008873553002520) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691307031) (lf 8855464078357723643962) (lf 3691307031) (lf 3691307031)) (node (lf 122609976631447) (lf 8191075021639542636556) (lf 122609976631447) (lf 122609976631447)) (node (lf 1007699) (lf 8781623064364780814404) (lf 1007699) (lf 1007699))) (node (node (lf 85837127663781805736230924) (lf 7822338307344378200092) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1144019321196232862) (lf 126457528238156) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 12913153249393488019486) (lf 7674755343157132083220) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3326217)) (node (node (lf 15302295724) (lf 981879282807144492) (lf 15302295724) (lf 15302295724)) (node (lf 57729796874249) (lf 128658296356966) (lf 57729796874249) (lf 57729796874249)) (node (lf 61029942616103) (lf 7674737332057157451802) (lf 61029942616103) (lf 61029942616103)) (lf 3375425))) (node (node (node (lf 113261375897744) (lf 3408241) (lf 113261375897744) (lf 113261375897744)) (node (lf 11879702695) (lf 8855464075059188760628) (lf 11879702695) (lf 11879702695)) (node (lf 1080978823360118928) (lf 8560081958509419560968) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 13503516619794991923246) (lf 7969849220534656024624) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 48930482233367) (lf 119856968712216) (lf 48930482233367) (lf 48930482233367)) (node (lf 9076653868811560468630) (lf 1008922871206674504) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348809) (lf 8560145011103226118156) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023543) (lf 8191291228506517274698) (lf 2023543) (lf 2023543))) (node (node (lf 4228112411) (lf 1144037461124186140) (lf 4228112411) (lf 4228112411)) (node (lf 1663175) (lf 8855464092651374805076) (lf 1663175) (lf 1663175)) (node (lf 8265145767599913156766) (lf 7969759134248457289750) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3293463)) (node (node (lf 126456052383911) (lf 117659287601196) (lf 126456052383911) (lf 126456052383911)) (node (lf 15772262603) (lf 936825696562053132) (lf 15772262603) (lf 15772262603)) (node (lf 135805726941383) (lf 8560145022098342395936) (lf 135805726941383) (lf 135805726941383)) (lf 3162443))))) (node (node (node (node (node (lf 155653) (lf 3457357) (lf 155653) (lf 155653)) (node (lf 26940786663433) (lf 119858310889516) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053962173398221003) (lf 720658412006014998) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 9076870068535266394278) (lf 8191237162221244547104) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5435957261) (lf 3359091) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 128654940913716) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 8560145008904202862600) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058063) (lf 7969876242132420296752) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1677893641) (lf 1144037460855750680) (lf 1677893641) (lf 1677893641)) (node (lf 434217) (lf 139652204494920) (lf 434217) (lf 434217)) (node (lf 48933972287513) (lf 7674737324360576057356) (lf 48933972287513) (lf 48933972287513)) (node (lf 17114783975) (lf 8781623070961850581072) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805829787) (lf 126454307012636) (lf 10805829787) (lf 10805829787)) (node (lf 1017928978064261316) (lf 128657088397396) (lf 1017928978064261316) (lf 1017928978064261316)) (node (lf 1843297) (lf 7674638250666331865110) (lf 1843297) (lf 1843297)) (lf 3391773))) (node (node (node (lf 40134926082057) (lf 3424599) (lf 40134926082057) (lf 40134926082057)) (node (lf 15637815465) (lf 7822257255745224917044) (lf 15637815465) (lf 15637815465)) (node (lf 936861435992506508) (lf 1044931878828441648) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13282160193960349040712) (lf 8781623044573571514400) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 14027202705) (lf 3539325) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849705) (lf 119858981978166) (lf 132503030849705) (lf 132503030849705)) (node (lf 102762974726246480931749908) (lf 5903624713299868942348) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856946257) (lf 7674728344649111994430) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 720660063086346376) (lf 8412490002516081475612) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 104466155454618) (lf 15435874376) (lf 104466155454618) (lf 104466155454618)) (node (lf 104576584825608357357961242) (lf 7305604288900155785236) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 14020074998952721350716)) (node (node (lf 6509830173) (lf 8265096200508301541416) (lf 6509830173) (lf 6509830173)) (node (lf 12027736546106405347334) (lf 8634085152666482901082) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15101206689) (lf 7674737329858134196246) (lf 15101206689) (lf 15101206689)) (lf 3309867))) (node (node (node (lf 1155085) (lf 3473761) (lf 1155085) (lf 1155085)) (node (lf 128655344107691) (lf 8265060178308352278580) (lf 128655344107691) (lf 128655344107691)) (node (lf 14027448519) (lf 1071984262515638376) (lf 14027448519) (lf 14027448519)) (node (lf 61030076604459) (lf 8191327237512327004198) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117110136348821) (lf 8486204919017992585240) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550840499) (lf 116560715481146) (lf 12550840499) (lf 12550840499)) (node (lf 103366625961301253300994070) (lf 7305586270103599759372) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16175145169) (lf 7969885260326791331908) (lf 16175145169) (lf 16175145169))) (node (node (lf 119857371906203) (lf 100066027552796) (lf 119857371906203) (lf 119857371906203)) (node (lf 11732412989545260630046) (lf 119860458373196) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510321749) (lf 8560081965106489327636) (lf 6510321749) (lf 6510321749)) (lf 3162371)) (node (node (lf 2886000675) (lf 8264952087519248678956) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745223) (lf 128657893703776) (lf 57730333745223) (lf 57730333745223)) (node (lf 59930430971973) (lf 6494019610548032061466) (lf 59930430971973) (lf 59930430971973)) (lf 3277113))) (node (node (node (lf 253963) (lf 3359083) (lf 253963) (lf 253963)) (node (lf 3288719403) (lf 8412697181293080428596) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 8560009900915381501960) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584194661) (lf 7674737340853250474026) (lf 7584194661) (lf 7584194661))) (node (node (lf 100066162573463) (lf 1144016570134511640) (lf 100066162573463) (lf 100066162573463)) (node (lf 105015642841239) (lf 131953878499386) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804116066455) (lf 7305676342096147333132) (lf 135804116066455) (lf 135804116066455)) (node (lf 111830139851395718072385586) (lf 8560199086184591867974) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 720662262378037388) (lf 8265096193911231774748) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 516129) (lf 131955086458956) (lf 516129) (lf 516129)) (node (lf 123710025195679) (lf 7674539171474529533974) (lf 123710025195679) (lf 123710025195679)) (lf 3162383)) (node (node (lf 88858040197222780681601030) (lf 8265060173910305767468) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 17047568490) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798886) (lf 8781415878990712094752) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178821)))) (node (node (node (node (lf 286739) (lf 3244369) (lf 286739) (lf 286739)) (node (lf 57727112241161) (lf 8634103141776224976940) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 972865488294707232) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870067985174806694) (lf 7969885240535582031904) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288604689) (lf 3539315) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 8264979114614571089974) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 8560172030501967134728) (lf 14698586323) (lf 14698586323)) (node (lf 131407411994799) (lf 8781541988576371720240) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5972959257) (lf 128653061865496) (lf 5972959257) (lf 5972959257)) (node (lf 1531963) (lf 1008926169741606984) (lf 1531963) (lf 1531963)) (node (lf 119311441764505) (lf 7969930265536739541004) (lf 119311441764505) (lf 119311441764505)) (node (lf 16577781943) (lf 8560289168072744091736) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671579287) (lf 94569274638376) (lf 10671579287) (lf 10671579287)) (node (lf 55531042054213) (lf 17047388244) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332287299617) (lf 7231979443291280621590) (lf 53332287299617) (lf 53332287299617)) (lf 3522845))) (node (node (node (lf 79791760605869319544422404) (lf 3391835) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1400875) (lf 8855274923874838855732) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 972885279906660420) (lf 1695823) (lf 1695823)) (node (lf 132506789404901) (lf 8560081975002093977638) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1220629) (lf 131948912115719) (lf 1220629) (lf 1220629)) (node (lf 132503030800529) (lf 125356540198966) (lf 132503030800529) (lf 132503030800529)) (node (lf 118761551708308) (lf 7010429357724455305228) (lf 118761551708308) (lf 118761551708308)) (node (lf 62129722695729) (lf 7674737351848366751806) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 972865490711134344) (lf 810733699665920028) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 499771) (lf 16107044936) (lf 499771) (lf 499771)) (node (lf 122610245066907) (lf 7305631310497920057364) (lf 122610245066907) (lf 122610245066907)) (lf 17114718431)) (node (node (lf 88521357631641) (lf 8855446054063609479208) (lf 88521357631641) (lf 88521357631641)) (node (lf 14430101703) (lf 8855464095949909688410) (lf 14430101703) (lf 14430101703)) (node (lf 7181475939) (lf 8781559988681230073878) (lf 7181475939) (lf 7181475939)) (lf 3457325))) (node (node (node (lf 81000834017446539126980612) (lf 3391845) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 1144026467618357300) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 7010429355525432049672) (lf 14966972619) (lf 14966972619)) (node (lf 109412288167125515646877738) (lf 7010555475006696325162) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 116560313417877) (lf 756688305114120216) (lf 116560313417877) (lf 116560313417877)) (node (lf 3557187605) (lf 8265123232001670463546) (lf 3557187605) (lf 3557187605)) (node (lf 119311441748167) (lf 7305604284502109274124) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085498367650955440) (lf 8560199085085080240196) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 18143888236565) (lf 102265050841116) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551866543) (lf 8634085144969901506636) (lf 140200551866543) (lf 140200551866543)) (node (lf 6241820701) (lf 7305793440084505690132) (lf 6241820701) (lf 6241820701)) (lf 3318163)) (node (node (lf 15369347241) (lf 1144013272941756460) (lf 15369347241) (lf 15369347241)) (node (lf 57729796874309) (lf 8855473108646722584676) (lf 57729796874309) (lf 57729796874309)) (node (lf 13134604257418382426180) (lf 7969786158045244817434) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3440955))) (node (node (node (lf 81605370723245044590002182) (lf 3506539) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 119858847760436) (lf 3154468903) (lf 3154468903)) (node (lf 132505178595533) (lf 7674593206973476683784) (lf 132505178595533) (lf 132505178595533)) (node (lf 7315693613) (lf 7674755355251759988778) (lf 7315693613) (lf 7315693613))) (node (node (lf 117659959279767) (lf 7822338305145354944536) (lf 117659959279767) (lf 117659959279767)) (node (lf 135802505322647) (lf 981896874993221704) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076770979996205891734) (lf 7305703363693911605260) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859795) (lf 8781587036667273412678) (lf 1859795) (lf 1859795))) (node (node (lf 87971467526284) (lf 8634058096983858167836) (lf 87971467526284) (lf 87971467526284)) (node (lf 4094042145) (lf 8634058127770183745620) (lf 4094042145) (lf 4094042145)) (node (lf 140202699612375) (lf 7674566193072293806102) (lf 140202699612375) (lf 140202699612375)) (lf 3293455)) (node (node (lf 88859811120685952352403462) (lf 112161729380396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175256455500821782538) (lf 666609718516678668) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 131407277777063) (lf 7674638256163890004000) (lf 131407277777063) (lf 131407277777063)) (lf 3227975)))) (node (node (node (node (lf 1409392645) (lf 3375445) (lf 1409392645) (lf 1409392645)) (node (lf 7046766601) (lf 8855491092258906521644) (lf 7046766601) (lf 7046766601)) (node (lf 100344827939109294114947140) (lf 972868787232243750) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 57731273498665) (lf 7969903254934091546656) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10805715085) (lf 3187075) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672361) (lf 12214403126) (lf 62125695672361) (lf 62125695672361)) (node (lf 1794259) (lf 8560199052099731406856) (lf 1794259) (lf 1794259)) (node (lf 140203773452463) (lf 8781587024572645507120) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 119307280507029) (lf 8264898035527627112476) (lf 119307280507029) (lf 119307280507029)) (node (lf 94905178124558541550665770) (lf 14630469704) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1008925627905638552) (lf 5903633724897170210836) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 1007707)) (node (node (lf 14966579351) (lf 8633913988392851816488) (lf 14966579351) (lf 14966579351)) (node (lf 14295867589) (lf 125358687682646) (lf 14295867589) (lf 14295867589)) (node (lf 12986944727638820388896) (lf 8781505945485701529622) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3162407))) (node (node (node (lf 10201727113) (lf 3162463) (lf 10201727113) (lf 10201727113)) (node (lf 90068884532267569981440010) (lf 954862082686779444) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 999907976779907142) (lf 7449747535) (lf 7449747535)) (node (lf 131957033582820) (lf 7305793449980110340134) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 46731190542357) (lf 15301640199) (lf 46731190542357) (lf 46731190542357)) (node (lf 1080961229026328720) (lf 17047142454) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1761367) (lf 7674512144379207122956) (lf 1761367) (lf 1761367)) (node (lf 13577312605488510795824) (lf 8560199081786545356862) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 50031738740763) (lf 8264952078723155656732) (lf 50031738740763) (lf 50031738740763)) (node (lf 499765) (lf 8855392030659290234956) (lf 499765) (lf 499765)) (node (lf 122060489244826) (lf 8781370836397368541204) (lf 122060489244826) (lf 122060489244826)) (lf 140204310388927)) (node (node (lf 123705863938201) (lf 126455112319016) (lf 123705863938201) (lf 123705863938201)) (node (lf 126458200178887) (lf 128657491050586) (lf 126458200178887) (lf 126458200178887)) (node (lf 15772459235) (lf 8781587010278994346006) (lf 15772459235) (lf 15772459235)) (lf 3244337))) (node (node (node (lf 112711552966797) (lf 3539301) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068532865973856059404) (lf 8486457135990288580660) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16040845519) (lf 5903633718300100444168) (lf 16040845519) (lf 16040845519)) (node (lf 130857656139946) (lf 7969786166841337839658) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 84022336846697872777953286) (lf 8633850929201975492632) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499191) (lf 123157785346106) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 7305631306099873546252) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007735) (lf 8781587035567761784900) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736280084) (lf 1008892084880998428) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 860289795624386718) (lf 8855464088253328293964) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690001999) (lf 7969885233938512265236) (lf 53332690001999) (lf 53332690001999)) (lf 3227913)) (node (node (lf 125356406571176) (lf 8633913990591875072044) (lf 125356406571176) (lf 125356406571176)) (node (lf 57729259970569) (lf 1144042963514245220) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 7969876230037792391194) (lf 1892455) (lf 1892455)) (lf 3244351))) (node (node (node (lf 1433759) (lf 3309935) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 1144037462734798900) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353681) (lf 8560054936911655288840) (lf 132506252353681) (lf 132506252353681)) (node (lf 13503521126143666995246) (lf 7231979457584931782704) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 48929945346069) (lf 1144030863785885720) (lf 48929945346069) (lf 48929945346069)) (node (lf 1107989974220161174) (lf 13690830920) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287348821) (lf 8781442889593360089100) (lf 53332287348821) (lf 53332287348821)) (node (lf 958565) (lf 8781650087062056714310) (lf 958565) (lf 958565))) (node (node (lf 4228128799) (lf 8486511165991677591580) (lf 4228128799) (lf 4228128799)) (node (lf 1663173) (lf 123159530176596) (lf 1663173) (lf 1663173)) (node (lf 140202699579599) (lf 7969741119849947774998) (lf 140202699579599) (lf 140202699579599)) (lf 3211543)) (node (node (lf 127005875364007) (lf 8634031084182186917932) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416455883) (lf 792710508083281932) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407143526599) (lf 7305766425083811184672) (lf 131407143526599) (lf 131407143526599)) (lf 3408201)))) (node (node (node (node (lf 319495) (lf 3490133) (lf 319495) (lf 319495)) (node (lf 97318121824393) (lf 1144046258291081260) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912724082829) (lf 936845487368699952) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454227529) (lf 8560226086891635212320) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11879456905) (lf 3416479) (lf 11879456905) (lf 11879456905)) (node (lf 7583703057) (lf 8412670160794827784246) (lf 7583703057) (lf 7583703057)) (node (lf 51132995510293) (lf 8560262102494514708488) (lf 51132995510293) (lf 51132995510293)) (node (lf 9372026984762365821102) (lf 8560289146082511536176) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 88520954912905) (lf 6862963500321660567580) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911276699) (lf 15033172040) (lf 105015911276699) (lf 105015911276699)) (node (lf 123159866671256) (lf 7969669061156398088212) (lf 123159866671256) (lf 123159866671256)) (lf 958573)) (node (node (lf 53328528793629) (lf 11274879016) (lf 53328528793629) (lf 53328528793629)) (node (lf 125358554316997) (lf 1144042962574721110) (lf 125358554316997) (lf 125358554316997)) (node (lf 123710025113761) (lf 7969876227838769135638) (lf 123710025113761) (lf 123710025113761)) (lf 3309863))) (node (node (node (lf 106507) (lf 3342687) (lf 106507) (lf 106507)) (node (lf 129205167055019) (lf 12080185396) (lf 129205167055019) (lf 129205167055019)) (node (lf 6375989319) (lf 1044949471014486096) (lf 6375989319) (lf 6375989319)) (node (lf 131957033582760) (lf 7969885243834116915238) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 83418980840614172431630340) (lf 16107044875) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3691421747) (lf 139650459566138) (lf 3691421747) (lf 3691421747)) (node (lf 52232641470535) (lf 8781316788803793485836) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507192074417) (lf 8560262132181328658494) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 120407194837147) (lf 8855247889082935050268) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094074909) (lf 117661435084876) (lf 4094074909) (lf 4094074909)) (node (lf 6510321755) (lf 7010555462912068419604) (lf 6510321755) (lf 6510321755)) (lf 2089201)) (node (node (lf 1008894837821505688) (lf 6862999537914772619308) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 40136939708425) (lf 8634103170363527299168) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925347) (lf 7231844337501482516506) (lf 1925347) (lf 1925347)) (lf 3424565))) (node (node (node (lf 918828892453732493) (lf 3457383) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11611234445) (lf 1144030865664933940) (lf 11611234445) (lf 11611234445)) (node (lf 62127843418185) (lf 7674521149379438624776) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584194667) (lf 8560145027595900534826) (lf 7584194667) (lf 7584194667))) (node (node (lf 100615985504407) (lf 98966247473176) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307680279) (lf 125356808634426) (lf 34638307680279) (lf 34638307680279)) (node (lf 118211661586583) (lf 8560009903114404757516) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007667) (lf 8560289157077627813956) (lf 1007667) (lf 1007667))) (node (node (lf 88521223397525) (lf 8265060165114212745244) (lf 88521223397525) (lf 88521223397525)) (node (lf 1144019320927797406) (lf 1144040762880344140) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 12913148743045081579550) (lf 8560226080294565445652) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3178765)) (node (node (lf 1368103) (lf 1026915279751938092) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 131956831289446) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273252903) (lf 8560181047596826542106) (lf 57731273252903) (lf 57731273252903)) (lf 3408193))) (node (node (node (lf 1187857) (lf 3441009) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 125356405981236) (lf 12819243183) (lf 12819243183)) (node (lf 8855446076609906966672) (lf 7231979435594699227144) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192090855) (lf 8560145030894435418160) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1677910025) (lf 8412724187497681911832) (lf 1677910025) (lf 1677910025)) (node (lf 450613) (lf 1026937269984591944) (lf 450613) (lf 450613)) (node (lf 53332287348761) (lf 7305793435686459179020) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986798679) (lf 8560226109981379395658) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375596059) (lf 8486529180390187106332) (lf 6375596059) (lf 6375596059)) (node (lf 1728711) (lf 125358553464916) (lf 1728711) (lf 1728711)) (node (lf 9371954918371161194654) (lf 8781415873493153955862) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3326231)) (node (node (lf 1035927981531660455) (lf 1144031964639707180) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 129207314784459) (lf 720657312494387220) (lf 129207314784459) (lf 129207314784459)) (node (lf 135805726941351) (lf 8781505950983259668512) (lf 135805726941351) (lf 135805726941351)) (lf 3195211))))) (node (node (node (node (node (lf 286725) (lf 3490125) (lf 286725) (lf 286725)) (node (lf 57727649128487) (lf 8634085127377715462188) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 972862190162477082) (lf 1679437) (lf 1679437)) (node (lf 8781695141208057757862) (lf 8560172043696106668064) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 2214731785) (lf 3424627) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 1144042960293019700) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 7305793433487435923464) (lf 6107603027) (lf 6107603027)) (node (lf 132507192058031) (lf 8560172052492199690288) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5972893717) (lf 125354526933016) (lf 5972893717) (lf 5972893717)) (node (lf 434201) (lf 1008923970718318664) (lf 434201) (lf 434201)) (node (lf 53332287234073) (lf 8560181039900245147660) (lf 53332287234073) (lf 53332287234073)) (node (lf 17114783959) (lf 8560289163674697580624) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805829783) (lf 128653330300956) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 1144042962440503380) (lf 1613893) (lf 1613893)) (node (lf 53332690018385) (lf 7969786155846221561878) (lf 53332690018385) (lf 53332690018385)) (lf 3440925))) (node (node (node (lf 79790579942186610048679940) (lf 3490135) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15637749897) (lf 8264979113515059462196) (lf 15637749897) (lf 15637749897)) (node (lf 114362968260748) (lf 1071953476190060592) (lf 114362968260748) (lf 114362968260748)) (node (lf 108807456308923179341512744) (lf 8560289137286418513952) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7674638256168252833928) (lf 3383707) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390276241) (lf 8486511180285328752694) (lf 97318390276241) (lf 97318390276241)) (node (lf 102762974726248130400518164) (lf 6124985642184786214924) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856913489) (lf 7969876249829001691198) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7969714099905612644488) (lf 8855211860285916020764) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 104466155389082) (lf 139653412601928) (lf 104466155389082) (lf 104466155389082)) (node (lf 104576584825608357357895706) (lf 6493974571253223391252) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17114783983)) (node (node (lf 6509830169) (lf 116559507521576) (lf 6509830169) (lf 6509830169)) (node (lf 12027736550504451858438) (lf 123159932829786) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1013431976446263456) (lf 7969885235038023893014) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3375405))) (node (node (node (lf 42334217805837) (lf 3490145) (lf 42334217805837) (lf 42334217805837)) (node (lf 128655344124075) (lf 8633995059783214399540) (lf 128655344124075) (lf 128655344124075)) (node (lf 14966989007) (lf 5460866824533992112136) (lf 14966989007) (lf 14966989007)) (node (lf 109412288176133265261609034) (lf 8560262118987189125158) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 98966516727957) (lf 8633778871607937433624) (lf 98966516727957) (lf 98966516727957)) (node (lf 12550856883) (lf 1144030866067587130) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151126) (lf 7453160222693544607756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175145137) (lf 8560181070686570725444) (lf 16175145137) (lf 16175145137))) (node (node (lf 119859250954395) (lf 837755297430192156) (lf 119859250954395) (lf 119859250954395)) (node (lf 105015911309487) (lf 1144034165810479180) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510321741) (lf 8781442893991406600212) (lf 6510321741) (lf 6510321741)) (lf 3187075)) (node (node (lf 3422871587) (lf 8633886968994110799916) (lf 3422871587) (lf 3422871587)) (node (lf 48933166964745) (lf 1144042963245809760) (lf 48933166964745) (lf 48933166964745)) (node (lf 107598678076773038304280644) (lf 7305676349792728727578) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309881))) (node (node (node (lf 385055) (lf 3391851) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 8486484157588052852788) (lf 3288719399) (lf 3288719399)) (node (lf 101553901283135817486237712) (lf 6494001586253917896712) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584194637) (lf 7969885246033140170794) (lf 7584194637) (lf 7584194637))) (node (node (lf 117658348617879) (lf 963853888912949272) (lf 117658348617879) (lf 117658348617879)) (node (lf 100617327796375) (lf 1144046259230605370) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 8781415867995595816972) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023651) (lf 7969930297422576746566) (lf 2023651) (lf 2023651))) (node (node (lf 87971467575444) (lf 116558702215196) (lf 87971467575444) (lf 87971467575444)) (node (lf 4228259873) (lf 17047322700) (lf 4228259873) (lf 4228259873)) (node (lf 140202833862871) (lf 6493974572352735019030) (lf 140202833862871) (lf 140202833862871)) (lf 3211535)) (node (node (lf 88859811084653856798556166) (lf 8412634126500250615852) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033081294923) (lf 17047617648) (lf 50033081294923) (lf 50033081294923)) (node (lf 108203214755541699262988326) (lf 7010555469509138186272) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3227973)))) (node (node (node (node (lf 9518673074317735018500) (lf 3260753) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 3288670217) (lf 8855464070661142249516) (lf 3288670217) (lf 3288670217)) (node (lf 51132458688525) (lf 972865488697360416) (lf 51132458688525) (lf 51132458688525)) (node (lf 1908841) (lf 8191246169420499304480) (lf 1908841) (lf 1908841))) (node (node (lf 5436088337) (lf 3228023) (lf 5436088337) (lf 5436088337)) (node (lf 3288719405) (lf 102266795671606) (lf 3288719405) (lf 3288719405)) (node (lf 1745107) (lf 7674737322161552801800) (lf 1745107) (lf 1745107)) (node (lf 140203773485263) (lf 7969903263730184568880) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5972893705) (lf 1144042958413971480) (lf 5972893705) (lf 5972893705)) (node (lf 34638710399003) (lf 1026940568519524424) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709622509721) (lf 8191291194421656813580) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577650871) (lf 8781695132953935151192) (lf 16577650871) (lf 16577650871))) (node (node (lf 12819095707) (lf 98967321215016) (lf 12819095707) (lf 12819095707)) (node (lf 55531042086981) (lf 119861129461846) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738600517712) (lf 7305766419586253045782) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178785))) (node (node (node (lf 79791760605869320014209030) (lf 3440987) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 58827831877675) (lf 102266661453876) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 1044942873944719428) (lf 5436465227) (lf 5436465227)) (node (lf 128108608659625) (lf 7231979452087373643814) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 46731190509587) (lf 589831) (lf 46731190509587) (lf 46731190509587)) (node (lf 797232803100295312) (lf 126456051843126) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 972894631594852500) (lf 7231790286609372577804) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 62129454063665) (lf 7969885257028256448574) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 972865490711117960) (lf 7822230220953321111580) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4094124085) (lf 2080840) (lf 4094124085) (lf 4094124085)) (node (lf 122610245001371) (lf 7674566191972782178324) (lf 122610245001371) (lf 122610245001371)) (lf 17114718399)) (node (node (lf 123705863954589) (lf 123156577386536) (lf 123705863954589) (lf 123705863954589)) (node (lf 15503843527) (lf 125358956118106) (lf 15503843527) (lf 15503843527)) (node (lf 7181492323) (lf 7969930271034297679894) (lf 7181492323) (lf 7181492323)) (lf 3506477))) (node (node (node (lf 95118293082253) (lf 3424613) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926672416811) (lf 8043735278220454035508) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040714443) (lf 7674512142180183867400) (lf 16040714443) (lf 16040714443)) (node (lf 131407411962027) (lf 7231916403891613597738) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1237015) (lf 8264898033328603856920) (lf 1237015) (lf 1237015)) (node (lf 11363716799950764785684) (lf 8634058113476532584506) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 122610110881991) (lf 6272613637970259607564) (lf 122610110881991) (lf 122610110881991)) (node (lf 974965) (lf 7969930296323065118788) (lf 974965) (lf 974965))) (node (node (lf 18143888236557) (lf 918820090991411228) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551866527) (lf 123158993305676) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241755165) (lf 7969876226739257507860) (lf 6241755165) (lf 6241755165)) (lf 3482023)) (node (node (lf 15369412777) (lf 100067101294636) (lf 15369412777) (lf 15369412777)) (node (lf 44535120437257) (lf 126459138850916) (lf 44535120437257) (lf 44535120437257)) (node (lf 13134604257418583777348) (lf 7231979445490303877146) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3473723))) (node (node (node (lf 1302673) (lf 3162479) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 8412724202890844700724) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353741) (lf 7969741112153366380552) (lf 132506252353741) (lf 132506252353741)) (node (lf 7315497005) (lf 8560226092389193351210) (lf 7315497005) (lf 7315497005))) (node (node (lf 1253401) (lf 112160387203096) (lf 1253401) (lf 1253401)) (node (lf 135801968320663) (lf 1008918473160097864) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 7674638245168773726220) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1859763) (lf 8191327255104513048646) (lf 1859763) (lf 1859763))) (node (node (lf 1302559) (lf 8855419025868775440412) (lf 1302559) (lf 1302559)) (node (lf 401441) (lf 119860995244116) (lf 401441) (lf 401441)) (node (lf 122610245099679) (lf 7969714098252183502870) (lf 122610245099679) (lf 122610245099679)) (lf 3326223)) (node (node (lf 100617059377319) (lf 1144026467081486380) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175328513094859710474) (lf 666609718919331852) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 135805324288199) (lf 7969786161343779700768) (lf 135805324288199) (lf 135805324288199)) (lf 3260743)))) (node (node (node (node (lf 4630618117) (lf 3391829) (lf 4630618117) (lf 4630618117)) (node (lf 11879653543) (lf 128654404042796) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939109294114947084) (lf 999890384593862694) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454243913) (lf 8560199065293870940192) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11879456909) (lf 3219847) (lf 11879456909) (lf 11879456909)) (node (lf 3288702993) (lf 8412634131997808754742) (lf 3288702993) (lf 3288702993)) (node (lf 1744981) (lf 7969930263337716285448) (lf 1744981) (lf 1744981)) (node (lf 9372026984762366017742) (lf 8191327243009885143088) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 88520954929289) (lf 92369446043676) (lf 88520954929289) (lf 88520954929289)) (node (lf 94905178124558541550665754) (lf 139652607197256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008925627905638552) (lf 6493929535256949604372) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 1007675)) (node (node (lf 14966841503) (lf 102265856147496) (lf 14966841503) (lf 14966841503)) (node (lf 15369609413) (lf 1144039664039788630) (lf 15369609413) (lf 15369609413)) (node (lf 123710025179345) (lf 7305793441184017317910) (lf 123710025179345) (lf 123710025179345)) (lf 3211559))) (node (node (node (lf 11275468937) (lf 3211615) (lf 11275468937) (lf 11275468937)) (node (lf 102816082665643) (lf 963869282075738164) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 1044943973456347206) (lf 5302214727) (lf 5302214727)) (node (lf 1080992019110461608) (lf 7674728331454972461094) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 46732801155093) (lf 15301640203) (lf 46732801155093) (lf 46732801155093)) (node (lf 1080961229026295952) (lf 954865381221662778) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52232775721031) (lf 7969660049559096819724) (lf 52232775721031) (lf 52232775721031)) (node (lf 13577312604388730732592) (lf 7969930293024530235454) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 85231410240267290920763402) (lf 8412526031313100505116) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 499757) (lf 116561923440716) (lf 499757) (lf 499757)) (node (lf 122060489179290) (lf 6494019607249497178132) (lf 122060489179290) (lf 122060489179290)) (lf 140204310257855)) (node (node (lf 123705863938193) (lf 128654135607336) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535120453701) (lf 1144042962843156570) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876195) (lf 8560262110191096102934) (lf 1876195) (lf 1876195)) (lf 3309873))) (node (node (node (lf 94568470151309) (lf 3359079) (lf 94568470151309) (lf 94568470151309)) (node (lf 11068532865974057410572) (lf 8634031088580233429044) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1712209) (lf 7010438362724686807048) (lf 1712209) (lf 1712209)) (node (lf 130857655943338) (lf 7231979454286396899370) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 84023517438318590189256710) (lf 8855211858086892765208) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228309031) (lf 8486529196882861523002) (lf 4228309031) (lf 4228309031)) (node (lf 119311441649815) (lf 7674566187574735667212) (lf 119311441649815) (lf 119311441649815)) (node (lf 974947) (lf 8191327254005001420868) (lf 974947) (lf 974947))) (node (node (lf 85837127663781805736280076) (lf 1026906483658915868) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1144019321196298414) (lf 125358016593996) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332690001951) (lf 8560181044298291658772) (lf 53332690001951) (lf 53332690001951)) (lf 3260681)) (node (node (lf 15302230184) (lf 102266124582956) (lf 15302230184) (lf 15302230184)) (node (lf 57730333810761) (lf 131956697071716) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029942616163) (lf 8560172040397571784730) (lf 61029942616163) (lf 61029942616163)) (lf 3277119))) (node (node (node (lf 1695903) (lf 3342703) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 8486529193584326639668) (lf 7449600047) (lf 7449600047)) (node (lf 1080987069898670284) (lf 7969786148149640167432) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 110620845065368920025317422) (lf 7305766433879904206896) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 18143619768329) (lf 117657945423896) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107986125593821334) (lf 139651667558472) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 48934106603593) (lf 7231979437793722482700) (lf 48934106603593) (lf 48934106603593)) (node (lf 958549) (lf 8781695123058330501190) (lf 958549) (lf 958549))) (node (node (lf 6375612447) (lf 8634085118581622439964) (lf 6375612447) (lf 6375612447)) (node (lf 1728709) (lf 1144037464882282580) (lf 1728709) (lf 1728709)) (node (lf 140202699579551) (lf 8560036930209727168534) (lf 140202699579551) (lf 140202699579551)) (lf 3227927)) (node (node (lf 100067236446375) (lf 8855392013067104190508) (lf 100067236446375) (lf 100067236446375)) (node (lf 129206509478091) (lf 792710508485935116) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407143526567) (lf 7674701306558673305632) (lf 131407143526567) (lf 131407143526567)) (lf 3424585)))) (node (node (node (node (lf 581639) (lf 3539285) (lf 581639) (lf 581639)) (node (lf 128104984289447) (lf 17047060524) (lf 128104984289447) (lf 128104984289447)) (node (lf 112713566560397) (lf 936845487771353136) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454227497) (lf 8781587015776552484896) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14026940553) (lf 3441021) (lf 14026940553) (lf 14026940553)) (node (lf 91882494582086001678942224) (lf 116560447045686) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 102762974726248130400632900) (lf 8781695088973470040072) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9372026984762097385646) (lf 8781695110963702595632) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 119307817394325) (lf 774704902646890524) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015911211163) (lf 1080989262411497544) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 5903651739295679725588) (lf 1794139) (lf 1794139)) (lf 893021)) (node (node (lf 2214830105) (lf 8265060171711282511912) (lf 2214830105) (lf 2214830105)) (node (lf 1630279) (lf 131955757547606) (lf 1630279) (lf 1630279)) (node (lf 15101272273) (lf 8560172038198548529174) (lf 15101272273) (lf 15101272273)) (lf 3326247))) (node (node (node (lf 221195) (lf 3375457) (lf 221195) (lf 221195)) (node (lf 102266259734699) (lf 139650056912948) (lf 102266259734699) (lf 102266259734699)) (node (lf 7449731143) (lf 1044953869060997208) (lf 7449731143) (lf 7449731143)) (node (lf 131957033566376) (lf 8560181054193896308774) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 99516339658901) (lf 6198808653873847435288) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959857203) (lf 112162668904506) (lf 3959857203) (lf 3959857203)) (node (lf 65427317907527) (lf 5903633720499123699724) (lf 65427317907527) (lf 65427317907527)) (node (lf 16175194321) (lf 8781623061066245931070) (lf 16175194321) (lf 16175194321))) (node (node (lf 120409073885339) (lf 98966515908636) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094009373) (lf 8265123241897275113548) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 7231916391796985692180) (lf 6241869909) (lf 6241869909)) (lf 2089185)) (node (node (lf 1008894837821505680) (lf 810742495758942252) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 48933703852103) (lf 125359358771296) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876069) (lf 7305631313796454940698) (lf 1876069) (lf 1876069)) (lf 3473717))) (node (node (node (lf 112161730035853) (lf 3178857) (lf 112161730035853) (lf 112161730035853)) (node (lf 11879686285) (lf 117659824472116) (lf 11879686285) (lf 11879686285)) (node (lf 62128917192781) (lf 7969669054559328321544) (lf 62128917192781) (lf 62128917192781)) (node (lf 7315742821) (lf 8781505956480817807402) (lf 7315742821) (lf 7315742821))) (node (node (lf 118208171548823) (lf 100065759117336) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638307581975) (lf 126456320278586) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068487) (lf 8781370831999322030092) (lf 135804653068487) (lf 135804653068487)) (node (lf 811091) (lf 8781695121958818873412) (lf 811091) (lf 811091))) (node (node (lf 88521223397517) (lf 8855355975473992138780) (lf 88521223397517) (lf 88521223397517)) (node (lf 9371806279240076607646) (lf 8855491109851092566092) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123710025195735) (lf 8781587009179482718228) (lf 123710025195735) (lf 123710025195735)) (lf 3195149)) (node (node (lf 56628003282983) (lf 11543314476) (lf 56628003282983) (lf 56628003282983)) (node (lf 99135754527527676485877828) (lf 17047535718) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 61029808365607) (lf 8560036935707285307424) (lf 61029808365607) (lf 61029808365607)) (lf 3440961))) (node (node (node (lf 1140957193) (lf 3457393) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 1144039661758087220) (lf 16040468655) (lf 16040468655)) (node (lf 1080987069898670224) (lf 7305766411889671651336) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140203907735787) (lf 8781505959779352690736) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 48929945346057) (lf 8486511163792654336024) (lf 48929945346057) (lf 48929945346057)) (node (lf 3691421721) (lf 1035944469373550664) (lf 3691421721) (lf 3691421721)) (node (lf 48934106505241) (lf 7969876222341210996748) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986798647) (lf 8191327257303536304202) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228112407) (lf 8855464061865049227292) (lf 4228112407) (lf 4228112407)) (node (lf 1859783) (lf 1144039663905570900) (lf 1859783) (lf 1859783)) (node (lf 9371954918371161129118) (lf 7010555464011580047382) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3162395)) (node (node (lf 126456052433063) (lf 8265123224305089069100) (lf 126456052433063) (lf 126456052433063)) (node (lf 14698537163) (lf 936830094608564244) (lf 14698537163) (lf 14698537163)) (node (lf 131407143297191) (lf 7305793446681575456800) (lf 131407143297191) (lf 131407143297191)) (lf 3244363))))) (node (node (node (node (node (lf 155659) (lf 3178833) (lf 155659) (lf 155659)) (node (lf 2751782921) (lf 8855446056262632734764) (lf 2751782921) (lf 2751782921)) (node (lf 44535388921925) (lf 792721503199559712) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076843046387410583718) (lf 8781532972581023940640) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3288473609) (lf 3473779) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 131953475846196) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 7674728314962298044424) (lf 6107619411) (lf 6107619411)) (node (lf 140203773485287) (lf 7674737344151785357360) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 2214797321) (lf 126454038577176) (lf 2214797321) (lf 2214797321)) (node (lf 335897) (lf 14362001480) (lf 335897) (lf 335897)) (node (lf 12691792317210438467608) (lf 8781541968785162420236) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114783927) (lf 8781650092559614853200) (lf 17114783927) (lf 17114783927))) (node (node (lf 12819112095) (lf 131951865233436) (lf 12819112095) (lf 12819112095)) (node (lf 46734412161093) (lf 131955623329876) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690018337) (lf 8560081966206000955414) (lf 53332690018337) (lf 53332690018337)) (lf 3473693))) (node (node (node (lf 79791760533807327459983364) (lf 3277145) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104984289417) (lf 8412553066105004310580) (lf 128104984289417) (lf 128104984289417)) (node (lf 112713499443340) (lf 972881981371777086) (lf 112713499443340) (lf 112713499443340)) (node (lf 13282128667113555558440) (lf 8781695102167609573408) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1543675923) (lf 10200743943) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833321) (lf 8634085132875273601078) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311307415701) (lf 6272559594774731063308) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856913457) (lf 8560172060188781084734) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 972865490711134356) (lf 94568469331996) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 102816283967642) (lf 15704342600) (lf 102816283967642) (lf 102816283967642)) (node (lf 104576584816600607743361050) (lf 7010483405318030360596) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 17114783967)) (node (node (lf 6509830161) (lf 117659019165736) (lf 6509830161) (lf 6509830161)) (node (lf 98531217821735768226848774) (lf 1144037465284935770) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859683) (lf 8781541974282720559126) (lf 1859683) (lf 1859683)) (lf 3391789))) (node (node (node (lf 80999653353768227677749252) (lf 3514795) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 8855355988668131672116) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 5534689829625983565832) (lf 16040730831) (lf 16040730831)) (node (lf 109412288176133265261609002) (lf 8560289140584953397286) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 116558702772373) (lf 85772107743256) (lf 116558702772373) (lf 116558702772373)) (node (lf 102266796671155) (lf 117660227125306) (lf 102266796671155) (lf 102266796671155)) (node (lf 103367511405016791359471638) (lf 7674521151578461880332) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132506789224625) (lf 8781541999571487998020) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 119859250970779) (lf 8043618171436002656284) (lf 119859250970779) (lf 119859250970779)) (node (lf 105015911309471) (lf 8412724216084984234060) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321693) (lf 7231979442191768993812) (lf 6510321693) (lf 6510321693)) (lf 3195139)) (node (node (lf 6644097059) (lf 8855247897879028072492) (lf 6644097059) (lf 6644097059)) (node (lf 57729259986953) (lf 131956428636256) (lf 57729259986953) (lf 57729259986953)) (node (lf 13134604257418583777378) (lf 7305703371390492999706) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3359035))) (node (node (node (lf 647199) (lf 3441003) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 8634058110177997701172) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461298454544) (lf 7231871349203642138632) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584194605) (lf 8560181056392919564330) (lf 7584194605) (lf 7584194605))) (node (node (lf 117659959230615) (lf 1008889885857742872) (lf 117659959230615) (lf 117659959230615)) (node (lf 105015642742935) (lf 17047175226) (lf 105015642742935) (lf 105015642742935)) (node (lf 8191327264458147414166) (lf 7010555458514021908492) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023635) (lf 8191291226307494019142) (lf 2023635) (lf 2023635))) (node (node (lf 87971467575436) (lf 117658213859356) (lf 87971467575436) (lf 87971467575436)) (node (lf 499761) (lf 117661971955796) (lf 499761) (lf 499761)) (node (lf 123710025162911) (lf 7231844335302459260950) (lf 123710025162911) (lf 123710025162911)) (lf 3244303)) (node (node (lf 88859811120682653817520134) (lf 8633995055385167888428) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829174317131) (lf 936823497136144392) (lf 58829174317131) (lf 58829174317131)) (node (lf 128108608643239) (lf 7231916398394055458848) (lf 128108608643239) (lf 128108608643239)) (lf 3162439)))) (node (node (node (node (lf 872488965) (lf 3293521) (lf 872488965) (lf 872488965)) (node (lf 7046832169) (lf 125355869110316) (lf 7046832169) (lf 7046832169)) (node (lf 44535388872717) (lf 1044923082332766240) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454243941) (lf 8560181050895361425440) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5436219409) (lf 3252619) (lf 5436219409) (lf 5436219409)) (node (lf 62125695688745) (lf 963870381587365942) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698602707) (lf 7969885227341442498568) (lf 14698602707) (lf 14698602707)) (node (lf 140203773485231) (lf 7969930285327948841008) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 88520954929301) (lf 131951596797976) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638576115755) (lf 1035947767908483144) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709622493337) (lf 8560226075896518934540) (lf 123709622493337) (lf 123709622493337)) (lf 1144050110474928310)) (node (node (lf 14966579355) (lf 100066832859176) (lf 14966579355) (lf 14966579355)) (node (lf 46734412128261) (lf 8634085150467459645526) (lf 46734412128261) (lf 46734412128261)) (node (lf 12986944728738600517664) (lf 7674701301061115166742) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3211553))) (node (node (node (lf 92919001391241) (lf 3473755) (lf 92919001391241) (lf 92919001391241)) (node (lf 90067113590792198824411146) (lf 1144016572013559860) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 936857581996605510) (lf 5436465223) (lf 5436465223)) (node (lf 132506789404841) (lf 7969849215037097885734) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 46732801122323) (lf 589835) (lf 46732801122323) (lf 46732801122323)) (node (lf 1080961229026328744) (lf 128655075131446) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 117112082825364) (lf 7305577262904345001996) (lf 117112082825364) (lf 117112082825364)) (node (lf 13577312605488510992464) (lf 8560181067388035842110) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1269787) (lf 7896017197248293535772) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 8043735291414593568844) (lf 4094124077) (lf 4094124077)) (node (lf 120410684874907) (lf 7969714097152671875092) (lf 120410684874907) (lf 120410684874907)) (lf 17114587327)) (node (node (lf 123705863954585) (lf 8486529186987256873000) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503909063) (lf 126458467762266) (lf 15503909063) (lf 15503909063)) (node (lf 6913024035) (lf 8191291199919214952470) (lf 6913024035) (lf 6913024035)) (lf 3522861))) (node (node (node (lf 112710479126669) (lf 3457381) (lf 112710479126669) (lf 112710479126669)) (node (lf 11068532865974057410602) (lf 8265096207105371308084) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 14966972615) (lf 7969660047360073564168) (lf 14966972615) (lf 14966972615)) (node (lf 131407411765419) (lf 7305703380186586021930) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 30238650343447) (lf 92369177608216) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170901) (lf 119859250413626) (lf 12148170901) (lf 12148170901)) (node (lf 135804653084887) (lf 6493974566855176880140) (lf 135804653084887) (lf 135804653084887)) (node (lf 958563) (lf 8191291225207982391364) (lf 958563) (lf 958563))) (node (node (lf 15944730714125) (lf 954848888547246108) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551833775) (lf 1144037464345411660) (lf 140200551833775) (lf 140200551833775)) (node (lf 1826911) (lf 8781532965983954173972) (lf 1826911) (lf 1826911)) (lf 3383707)) (node (node (lf 15369412781) (lf 837764093523214380) (lf 15369412781) (lf 15369412781)) (node (lf 57730333745221) (lf 8855491123045232099428) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241477) (lf 7674701303260138422298) (lf 15638241477) (lf 15638241477)) (lf 3506491))) (node (node (node (lf 1433745) (lf 3244399) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 8634085131775761973300) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556881) (lf 8560036922513145774088) (lf 123709085556881) (lf 123709085556881)) (node (lf 1957999) (lf 8191327239711350259754) (lf 1957999) (lf 1957999))) (node (node (lf 18143619768341) (lf 1144026465739309080) (lf 18143619768341) (lf 18143619768341)) (node (lf 855784546461073558) (lf 1026932871938015304) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798001593970114710) (lf 7969786150348663422988) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1728691) (lf 8560262136579375169606) (lf 1728691) (lf 1728691))) (node (node (lf 2214846491) (lf 119857237147676) (lf 2214846491) (lf 2214846491)) (node (lf 1441185969645944864) (lf 1144034166347350100) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 140202699612367) (lf 8560009908611962896406) (lf 140202699612367) (lf 140202699612367)) (lf 3195157)) (node (node (lf 127005338443943) (lf 8043735273822407524396) (lf 127005338443943) (lf 127005338443943)) (node (lf 99740291233317385855918090) (lf 720652914045222924) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 135805324288167) (lf 8781442900588476366880) (lf 135805324288167) (lf 135805324288167)) (lf 3293511)))) (node (node (node (node (lf 73735) (lf 3424597) (lf 73735) (lf 73735)) (node (lf 11342766217) (lf 1144042959756148780) (lf 11342766217) (lf 11342766217)) (node (lf 100344827939109294114897932) (lf 1044926381270302758) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129454243881) (lf 7969930276531855818784) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14026940557) (lf 3375485) (lf 14026940557) (lf 14026940557)) (node (lf 7583703085) (lf 112162400469046) (lf 7583703085) (lf 7583703085)) (node (lf 46734814781461) (lf 8560226073697495678984) (lf 46734814781461) (lf 46734814781461)) (node (lf 9372026984762366017710) (lf 8560262124484747264048) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 119307817394327) (lf 6641602571436743295004) (lf 119307817394327) (lf 119307817394327)) (node (lf 94905178115550791936065562) (lf 1035951066443415624) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311374647448) (lf 7305586274501646270484) (lf 119311374647448) (lf 119311374647448)) (lf 1007725)) (node (node (lf 8191210140627843104918) (lf 963862685005971496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15369674949) (lf 126458199326806) (lf 15369674949) (lf 15369674949)) (node (lf 15101321433) (lf 7453367393773962166294) (lf 15101321433) (lf 15101321433)) (lf 3227943))) (node (node (node (lf 11275534473) (lf 3277151) (lf 11275534473) (lf 11275534473)) (node (lf 129204361732267) (lf 1008905279020531764) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989323) (lf 972891876573773904) (lf 6375989323) (lf 6375989323)) (node (lf 1080992019110461608) (lf 7969876236634862157862) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 46732801187861) (lf 15435874315) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080961228892078224) (lf 981886979388538938) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232775720983) (lf 8191020978444014092300) (lf 52232775720983) (lf 52232775720983)) (node (lf 16175194345) (lf 8560226103384309628990) (lf 16175194345) (lf 16175194345))) (node (node (lf 85232590957989897410068490) (lf 8486313007608072929308) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 499741) (lf 1144030867275546700) (lf 499741) (lf 499741)) (node (lf 120410617757850) (lf 7305676346494193844244) (lf 120410617757850) (lf 120410617757850)) (lf 140203773386943)) (node (node (lf 123705863905425) (lf 131952670539816) (lf 123705863905425) (lf 123705863905425)) (node (lf 48933166964805) (lf 131956025983066) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772475619) (lf 8781623039076013375510) (lf 15772475619) (lf 15772475619)) (lf 3375413))) (node (node (node (lf 112160656195725) (lf 3408231) (lf 112160656195725) (lf 112160656195725)) (node (lf 11879686315) (lf 8855392017465150701620) (lf 11879686315) (lf 11879686315)) (node (lf 62127843434569) (lf 7231799291609604079624) (lf 62127843434569) (lf 62127843434569)) (node (lf 129207784521898) (lf 7674701312056231444522) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 84023517546408279848181766) (lf 94568200896536) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4228309015) (lf 8634103149472806371386) (lf 4228309015) (lf 4228309015)) (node (lf 122609976631495) (lf 7969714092754625363980) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007715) (lf 8560262135479863541828) (lf 1007715) (lf 1007715))) (node (node (lf 85837127663780156267462668) (lf 10469572636) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1144019321196298398) (lf 8855473095452583051340) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 12913153249393756454942) (lf 8781541973183208931348) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3293449)) (node (node (lf 15302295720) (lf 918828887084433452) (lf 15302295720) (lf 15302295720)) (node (lf 48933703852041) (lf 17047519332) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029942616135) (lf 7453376403172240179226) (lf 61029942616135) (lf 61029942616135)) (lf 3350935))) (node (node (node (lf 1695919) (lf 3375473) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 8634103146174271488052) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322190992) (lf 8191147077034557440008) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13503521126143398363182) (lf 7674701315354766327856) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 2214797335) (lf 1144031963297529880) (lf 2214797335) (lf 2214797335)) (node (lf 1107989974220062870) (lf 981901273039798344) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 48934106603545) (lf 8191210129628363997196) (lf 48934106603545) (lf 48934106603545)) (node (lf 958517) (lf 7969930299621600002122) (lf 958517) (lf 958517))) (node (node (lf 2080595991) (lf 123155772080156) (lf 2080595991) (lf 2080595991)) (node (lf 1859781) (lf 8486529211176512684116) (lf 1859781) (lf 1859781)) (node (lf 9371954918371161194702) (lf 6494019608349008805910) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3277079)) (node (node (lf 126455515512999) (lf 116559775957036) (lf 126455515512999) (lf 126455515512999)) (node (lf 14698520779) (lf 891789700288266252) (lf 14698520779) (lf 14698520779)) (node (lf 127008828350631) (lf 7969849211738563002400) (lf 127008828350631) (lf 127008828350631)) (lf 3490121)))) (node (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 100067638165556) (lf 128104447402121) (lf 128104447402121)) (node (lf 114362968260804) (lf 972874284387729456) (lf 114362968260804) (lf 114362968260804)) (node (lf 57731139051561) (lf 8191327234213792120864) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 11879587985) (lf 3473789) (lf 11879587985) (lf 11879587985)) (node (lf 97318524526761) (lf 8265105215404137693238) (lf 97318524526761) (lf 97318524526761)) (node (lf 102762974726248130400632852) (lf 5534689831825006821388) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372022478413690945710) (lf 7305793463174249873470) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 119307280490633) (lf 7527046286976412385308) (lf 119307280490633) (lf 119307280490633)) (node (lf 102816351084699) (lf 15301640264) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909840411) (lf 6493947549655459119124) (lf 52232909840411) (lf 52232909840411)) (lf 892989)) (node (node (lf 53328528777241) (lf 8855355982071061905448) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630687899719) (lf 17047404630) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709622460577) (lf 8781532967083465801750) (lf 123709622460577) (lf 123709622460577)) (lf 3195179))) (node (node (node (lf 352267) (lf 3408225) (lf 352267) (lf 352267)) (node (lf 128654538801323) (lf 7822338320538517733428) (lf 128654538801323) (lf 128654538801323)) (node (lf 7449862223) (lf 1071975466825269336) (lf 7449862223) (lf 7449862223)) (node (lf 1925227) (lf 7674755353052736733222) (lf 1925227) (lf 1925227))) (node (node (lf 117108525703317) (lf 6862891440528599253016) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959873587) (lf 8043735281518988918842) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 6493929530858903093260) (lf 52232641372183) (lf 52232641372183)) (node (lf 16175194289) (lf 8781695118660283990078) (lf 16175194289) (lf 16175194289))) (node (node (lf 120409073901723) (lf 1144013271868014620) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564735) (lf 8486484170782192386124) (lf 1564735) (lf 1564735)) (node (lf 6241869901) (lf 7305703368091958116372) (lf 6241869901) (lf 6241869901)) (lf 1974497)) (node (node (lf 1008894837821472912) (lf 7527082324569524437036) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57729796874311) (lf 1144039664710877280) (lf 57729796874311) (lf 57729796874311)) (node (lf 59930430972003) (lf 7674566195271317061658) (lf 59930430972003) (lf 59930430972003)) (lf 3506485))) (node (node (node (lf 385041) (lf 3309929) (lf 385041) (lf 385041)) (node (lf 96768634470540) (lf 1144031965176578100) (lf 96768634470540) (lf 96768634470540)) (node (lf 62128917192777) (lf 8559964864919107715080) (lf 62128917192777) (lf 62128917192777)) (node (lf 7315742797) (lf 7969876238833885413418) (lf 7315742797) (lf 7315742797))) (node (node (lf 118209782161559) (lf 1144014371111223320) (lf 118209782161559) (lf 118209782161559)) (node (lf 65425170161687) (lf 128655343566906) (lf 65425170161687) (lf 65425170161687)) (node (lf 122609976533143) (lf 6494001588452941152268) (lf 122609976533143) (lf 122609976533143)) (node (lf 811059) (lf 7674755370644922777670) (lf 811059) (lf 811059))) (node (node (lf 86322065875085) (lf 112160655638556) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228358193) (lf 128656551526476) (lf 4228358193) (lf 4228358193)) (node (lf 123710025195727) (lf 8560262109091584475156) (lf 123710025195727) (lf 123710025195727)) (lf 3244301)) (node (node (lf 56628540153895) (lf 139649520042028) (lf 56628540153895) (lf 56628540153895)) (node (lf 99135754527527676485877768) (lf 131957099724906) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 61029808136231) (lf 6494019613846566944800) (lf 61029808136231) (lf 61029808136231)) (lf 3522881))) (node (node (node (lf 2214731789) (lf 3482023) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 126455917625396) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898653840) (lf 7674701293364533772296) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507192090831) (lf 7305793455477668479024) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5972893719) (lf 8634085116382599184408) (lf 5972893719) (lf 5972893719)) (node (lf 450601) (lf 1080980466318344264) (lf 450601) (lf 450601)) (node (lf 53332287332425) (lf 8560172032700990390284) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986667575) (lf 8191327260602071187536) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375596055) (lf 125354795368476) (lf 6375596055) (lf 6375596055)) (node (lf 1728715) (lf 126458065109076) (lf 1728715) (lf 1728715)) (node (lf 9371954918370892693662) (lf 7231916392896497319958) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3244315)) (node (node (lf 1384489) (lf 8634058105779951190060) (lf 1384489) (lf 1384489)) (node (lf 15772278987) (lf 999880489391865876) (lf 15772278987) (lf 15772278987)) (node (lf 135805189808295) (lf 7674728328156437577760) (lf 135805189808295) (lf 135805189808295)) (lf 3293515))))))
set_option maxRecDepth 524288 in
private def p43058 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20463eb8810907320e4439485f9072217a3e2c8390f8920de4388836904f21c441347c390e21f0a3c8c8710f211c8e451872291332284391489791321c8a446c8970e45222e44f8722911322743914701911a1c02371c88b0dc5221e44486e29107221c371474391061b8a006c743001940ee00d903a9f8b02a400c8fc4a0bf024401850078e26401a79ec09d1e793d360508f4ca0bb02747a1505b8e7615fa82cc0910065415e1448ff4a0ab16d41c147ab90fe1eaa829c5b30cad41460c2811501c540260bc801b05ba40227dac2031f69413e2be857f209b123c29b501b814211e27dac08720351f4e16c879a8f2f09c40bc83111f6a0d0c3cb888f0fa51df6449877c81df029c07780d2a0970af41968f32a093061403c5047889e182a3b4c099006501ae3b4806aa08b028c821c44300f140fe2418f329fc3028c59cc44500f11dd625f8b388ecf3f840254763802e01ac00b87630ece224c44787510eea009481f80d2a0831aa4232503f83fe0b4c0fa503d8fce1d427e4cfc900d540ee1358fb4912b028c81c47fb912a1fea81cc27700f140de1039035802e01ac3b188930ea200a40028fb685530aa403c4fcb80d63f2c06a47eb80d61d9c44787eb074140ce13c80789fd705e401e8feaa0630b743cd4feb81520b747f5502f80e20ad2816c00f0095407e0438435203d40ae2169029802e0f041d15025a04a01aa813c80708c940963b3875300511db63b6806aa047005c07a80d49e7f162479f50218ea6202a80fc3c705bf005c7ee42db85be0b6c799501d8ec601aa7dbcfb703c9406e07d879aa0331b1c15a501781ea021410182650f35405600b801107a6009a809c58908cd3f0603680730cee1a8415a479b802e3f4c41c879b03c6002c0028fc09fa7005c3ab87791fa53f267e481e88fab21c43ea50118d8e0ac23bfc24705591d967e6877e8e8f003403587650e8d1e8e41c87a2a01f064c26880e48fcb223c3f247f18fae1fc2806c6bb05693f867f0806a9e7f01ac2338f3f0ec5402e3a9875ea01302a4069422f862208ba803c53b090e1544291500584f60d623e4c89b0f91400e1428358a003025412e80549fff01b40184ffd8cde182a7fdc27903e920ae44d882a8f433f343d0476b8ed601aa40ac89b10291f1e0f682f08e9f1d3c3e34ff983220bd27dec0931f793fde2428f329feb111c03c4ff388a615f27f8c09100a93fbe03680549fdb223c3cb4753911e1d4a7f5c01900d63f2c06c4fe9914a1f1a7f3c0a10b3e06fa7f2c37308511d7644a875c8f631ec414e4f338dc61c8c79988829f771b8c7dd88489fc71e543cfc8950f3d3f267e487969faf006c7eb4fe18ec6224c3ad474b8f361d2c3f783a29fbf1d9c0354fdd80d60e8c3b38fdb911e1faa7ecc79b10721fba7ebc1c303c93f5625f83a88e9302a47e347458032021c10680fb00d61d8c3b387450e921d443ba8fd3804a000c0694fd1888201e27e7cfcb00d53f1e7e3806a9f9b223c3ba4fcb8eea3f2644787669f8f1da47ae80d28f6b1d2c3da4fbd82c201523b8c8930ee13ece012806b1f661d423c9cfbd0f253f160bb80d29f87224c3c947e791261f9a3b2c8950ec91dde3bb88710f313f0606980251f7f1dc47dec8930ea11dbe44a876e9f7722944414fb98e961e6a432c89b10c93ede3cd806b0e961daa120c28104813ed60e181e28f6301ac3d88fb391261d8a7d8c28503e93ebe14281f690fb1ac43a6c74d10f90d5e22a841e86ab0d5c03983549f5b037c17a4fab809e10a27d4c13102a51ee644d87b89f4f02f47cb4fa5814206f27d1c6fb073e13027cbc2c105a11f6639185911f2e22623a7c74f0fb13e8605e8f9c9f3f030c2554f9d85860b427cdc58d1f3320547cbc89b107d3e560d880bf02c93e4e244850b1f2302fc2554f8f85863e3606082d09f1713e41cf8ef0910b221437147858f0a205e4488816905320a445287809f1320c442387ce9f0f204c7c2c8a510513e0e04f82ac9f03148c7bfc6e3105a22444424f7d8982204c40fc8a5103d3dee11f83248f7722443dd4f79809e06d40b34f77850608fa7bac28104793dce13f823e9ee30e6420f447f87f6107a23ac47500e211fa7b7c6f509ea120c24e4f6d86460c9c140823e9ed7026c11080309ed3043c0624f679ece382c1df8e169ecf0f541e18e089ecb3d9464a83bf191d3d967b18c97078632327b1c3d5077a32427b0c099023600ca7afc7ed1ebb21c43bb4f5b8cc63d6637985cd1eaf1c8c426889111393d5622980789ea72f243828b909ea30dd41bb80cb059e1bc27a7c0991067048401941c1912620ca0ddc1c100da06ea7a6c59b1e97111423e4f49856a3d1e03981bc9e8b026c11080349e87089401a4f41813e0aca79fc893100d15ee381863289db09f434e44e789da1b9c27341b9831206e22bbc57b00ea15da79ec44308f93cee04e80349e7314fc38983e90cbe3cde2908f358e4620a4799c8a5112d3cc614182409097226c4254f2f8e2614fc3368f2d849e3cae39187ab10fe227a794c6ef0dce062c0c682f29e4f1c4c29f83e90a4d3c962fe8f1a9e4714ec2914925866a2492790c6671e3f0a5c35a4f1d8e2a0afc1a0832b06253c6e13f81fc9e3314ec3898551090e148278bc4f908b23c3a78ac6650a8a104a789c2970cce093a788c45b08be2d32787c39f07b9) (q (ReplayFast.packedGroup 6 0x3e7a8b9c5ab0b9545c620484071959430686083a081fb32d407e8c9ea2df02840498cb2a2db17f40fe413582ee02a409a516b908a22628b4c28100f1459e05380a919413f2e00c8fcaa2cb16e48b1c70b0de1458621e85d70745457e0c580eaa2bb13348adc44f07653f3e0b88fcf01ad45660c6831d05020d4a8abc31d1ee945562a6833d008a105c3c3c78702ad454e1158320856f025402c42af856e01bc157515180a605aa517c333145d35ce16b8d72a29f16a42e3514d890613cc24f514b817a0b428a4c48f0a651e0e3c1883ea28f0a041ad5145891612a28a1c84d10cd450605081bea27f0a5c22f861b227b222c3a686b4a277025c02c51399036226289bc53b0b1d44d624584aa905320a486c513387f642ca898c8151096171436e849ca25f122c257512d80a644ae09e8168a2530e642574649911a218c324512781be449638684eea2470b0488851218e1a0bca256c4890959447e445911d90d2192a88dc6eb22330dd42e85117891212aa88ac13d22270fec29b51118e1a037c179510f8586443611c8326a217153c29951098b661942883c3fb0a6144163c48898a2070fdc2985101907e163287fc385095143f638680df0a1613a287dc13d0a6543e640b849ea1ef218c44650f5891614c2154c2a10551436629e90d8836b06d40d68078a1e70a5c12850f1816e055a877c3fb07e61a62876cfe90f0143ae11c8652a1cf439c44650e9911a0af4873cfe9062d439611c8320a1c7200c41750e185860c8286fc2bd062d437639a832282ab068c0aa4473888a11cc03c50db8b56192a86cc4850a4d1e1e4018786a1af1c1439c50d580361fbc7ed8fb91fbe00240f24883812601e242dc85b11053f967f28402a12b028484a50d38eba1fa2868c3a3207a00a2673c26904ea339a85dc44f0306135c85d852b036a15e2867c18901422ce2866c019097e22847af80d8a193004c00c807f219203bc865c7710eb543260a88046a18f0044043821107a600a2862c5b70ca10206040840b002a012a861c01107760e8c860d03d004d15a62b490bf891e14c285ec18b028142ee2958142a023088c80850b985ae034a3c7c0470f1e06a2852c09b214942de2da81d8a16b05f416e80d2a167123c2ae8530a163038c07584d102593be60418015081e012a770c3d50c5117e62fc843108763b7a2fccef9085e3b822f9c5f30bf21bc2857c27b056542b61be837b0de140263c981e48eef0b74804877703c542ae103903aa153122425450a790e220b429050a5844e00d2851c4850a4140660519018a143064403c509f8eb22044233509d8326038a84dc5b30ba142662d485caa12f1cfc15a50958b3606f2849c35921230d6c847c2c5064d3d560ca8f54a11b1d3444150578322415a845c1a900921e3e3ae878ea107114c841508985a607a2843c2eb05c61bc27aac2891ea9421616c8fc50eee07a2810d02108c5420e39b906ea1030b647e2507f857a0c4a31bc6a10c6d41f62078048a0f7162c0d45079888611da83bc7f1074141d61eb802ca0e712fc06c5027908e409a838c7d10dc541be144869ca0db0b4c1a9506b8ea600a2834c73706b1419e0c880e2a0cb1f7c391506388a201e2830c2890e5a0d62816c73705120d6a814cf570b95408e16c903b0eee3f1280fc825110d40760488034a02f02a40b7875f0eb63f343be80d3026a0b4c1858352a0270ddc1ba86f09fd700947df8fc49fab0a24396835a8063026408d80309f932264422858c9f83028423b4fb7900a22627b2c0f51f890bde072870d05e10bbe17786e905ed3d8e3a581e89e9310fc7e0476780761d9a791c01b1f6d3c5600d8fc89e27010480f474b803a1d2a3cbc01b0f2d08be01f822e924b10c480948a5887e156a451c2711fd5228621b8fd4913f18347b2489d813e3d22077c17101dd226e0b89022912f05c480b4893885e40a2448c03b2059223e1eb8f628053005c0144025802e0092015c0170055009e00b8026805b005c01646498e221922325c7110c95191e38886468c8b1c4432245258e261492290c7130a41172637985c88b971bcc2e54135807a04d20f1c01b03c5012e01d804a846300fc1184137807a04da1d2c01d07490e8e00e83a2808f00ec02343ed80820fb21d0c01d07410ea600e83a8874f00741d341e78036079a0f5c01b03d5079600d81e483d3006c0f440d98032036206ac01901a9035e00c80d681a7006406943eb80820faa1f7c04107dd012601d8048910b117478a42cd8dee0b32250c6f50941129637a84a489471bd4251449f8dea127a119c03f04650c4e38a83128a4f1c4c29345238e26148a43fc7131e450c5e38a8316862b1c5418a449d8dea127243ac337124921ce19a8f128b9b1bcc2e645c58de617122e3c6f30b8d21c6448888490b3224442c48239122208a3fac8910fe92136448884c90db226c44b4801913620023d3c89b0f4d1e0e44d87828e03223c380484791264072006c89300191fe6449886c8fc3224c3fc47df8fc21f7a3e8c7e10fa11f063f087c08f5f1f843d7478b8fc21e2a422c847108920c64238830904b211c412481b908e206a402c84710091fde42387f68f13211c3c4486990fe21a242dc87f10b5200e43f8802909f21fc4274743914a1d0a431c8a510c5215645288548faf1f5c43a48618fae218241dc7d71075) (ReplayFast.packedGroup 6 0x461613d9184a32f06248cb50118146404285cc17d217108be136822e924b023449248a583022292450c01d11414bc610b81d087d710b41f552ef824245ea84bc18f212d49e60c79278a4db004c9365217830a485a8b9c65d22e547b632d91eca2f3183c8bc516d850e45b2816c195205945362a1914ca12b062484a40ef803203ba448c07d112114ae0c7852aa5db19347bb52eb84fe08f296dd2db00b14ba6201848b25cf0dcc25752e58bbe48ba971c6dd0a4d4b8609e8534a5bf04f496ec5330dde0c9a96dc06f047d4b6622992d7850601e296ac45d0b194b4e37b8715065a222a968c13d25194b3e7c2852684a33cac12852cd858a0bc2965c8790d614b263f5800121814b1e33185c4a1a343440f352c58dda181a961c0f50c114b060f4879300494afe7df8026a57b1bbc17a52bb85860c8a95cc2151ff54ade04b805aa56b1134141864f0d3148be868922ea567114c0ca87370af907ae0e181eaa5631c14247856b09c94abe2b59148a55b0e348b952aba5564ab4332866316a14ab69558bcf0cd22d72955c65b0cbe19745a94b8193e6199c5c052a986760cf44e44c4f9a2631740788c4ea54f1bec5ee4c479a2603fc082c105188d2d6e30d8b5aa54b186c30a8bcca54742b4386870b22b54a861e0926ea53f1c2c2d88600913f266c30b8b22838f071c44f529d81360ad292dc32704ae3db2447c1c7192e223c64d41c7a4b6071a94dcb1f16b718844d84b25964a0e245ad529996fe0e345ac52978c1e186c59152958cc617348f186b0a527024402b52918222031a947c22304ae173c0ea528d891614ca945c18f02813ea62a08fa887d7101c1f55289820e02140125097889614b42be47658b760fe43284697813e425c0df46958d2a01dc34b41378eca04da68dcc4f01f6346a943c4f709f62dca942c6690b894a0e19982bb1e65489e2ef9226a503057402b527f8a7a121424e527d902a20fc2c9508b8026422a8b5d16b0b2549ee28e8578a4f314b40a1527785a6456293ac1990b2549ce0bf9271897e0352937d26f079a0f4c774526f9d820f64762526d82a201fc024526b8e1a0be2845c151211549a624484aea4cf0ed462d5253877e494a44bc2dd112d49961168f1ca4c71ba42774fcb810e080c13288471f961d440018024a4c30f0c1e78c84a4bf497c76183db1d89497e1e883d31ddd49761dd83c7078a3b5a92dc3c507820f1c780525983863c8a7ebc26b1fad468638691a0a4af32441db8c8aa45704f491546d58daa17828e2c53d2389071e0e383d707b23bba0e3cee507b63ba20e2c1c7038a1d0a92ac7ed1fb63d747ef800701a9494e1dc8c86a4a316ac32e85c6a49f1bac37284eaa49b16a42e2460984e240c2302c6090dca1812925cca302e2327a665cccb1b7a053c6694ccb82a2052c66552498ee2034a894c4892251491e1fd8650a48b0b741388fcea487014c214519382ee464a920c66b0b99434600290d0a47f120c7d1523d89061272629c0ff18a548ee07b8c469893314c0788c489a27041c08180fb1a2548e609e8164a46f16c4303501f8df6407c7d1523589063e8c2c6881f107948ce3f683c1074148c61328f228fa703ec3e9522f8e960792916c24524570b141915229876e0e82913c27303c941ae835880a8fcb1f943fe52258be24662295c52b028d488e28f8136a443060413a8342a43f05dc05480d8a43b05f405380f12171486e248921987021bc290bc10f01c907ae13581eaa42b0c1c182898ca427051c0b35211911621a4322520f90d220ba7c0c5410e260afc0988f80a3d3011419e91e8a41b19b4209520b8912482638686f0a40f0e2c902c5ab0b89480e06f870d2403123c298837909dd47fe0c39168a3fb198c2a184ff0c360e2c89844978dba125c2e551fb87f6109a8fcc3730ba147de4458803082d47d638684e4a3e70fd421251f18852167425451ef8a8a3edc44251ed8ce216b432251eb80a6097a8f4c1590f0a128a8f3c29104a947962879134a3c7213443d5009a01200a28f0c54f0b21477e37e85ad1e65470632f91c0a3bb116c35751db8b521bcc7994cc1a3b6331c2038cc0a3b710242058d98a3b311747e451d7a2d6163a443c88723ab206c24e51d3817e05a28e8c0ab02d1473e284911682af1c8c3c58156a39b16ac2e351cb87d219128e4c3e90a41471e28091c5890a127a8e1c715227147062d5822d237f0fa432551bd891614da007c00f004946ee445874d0d5d46e643487cc90fb21f444551b7911646d642785c4a36721a432350f7a1ee191a8cec715065e46728d8c88b0e9a1aca8d7c715233946b63328898a1f343e444451aba27212728d4c84b10da1b5c2e351a784fe07da8d2cfbf01a5468e13c821503ed1b5636a86dd0981468606f84890952467e1b884eaa33b1984116888d1fd20c4a8cdc82b107e163a8ccc21903ed465e2cc857e88f7028c23d51958bbe0e9a8c9c0a91f9546466f8814d1b99463e0208437108d463613881811fbd462e2c28558a31346242c2858b1c05462676a85891c01461e0c6831d0281461604f818700f1460e04f9181831201e28bfc451076545f6363844308f138ae13b8257047931e68b2848d018d31be6378c79040e38aa8bdc099007131be1078201041a31ba8bcc663229d137624884dd06fa1bc28bbc48f21f545d62848f9f8912))) (q (ReplayFast.packedGroup 6 0x2a1c098865b1e6a4362514c22b07c629a432d8649223e4d1433885a714ca289e381860a8f7324e41b987b892730e048fc46a384560f8c97f86f50d4629dc39d932490531c2c17846a38dea4bdc4468f850d4643a497d8a2714c604c449a46a39452299c49c813121b111b61fb846d10521a8c9c69395866624fa498c33712614e3623683f710521a8c9c68b8aa7271434272538da71a11b41fb88290d461bdc11583e317ca2f8c388865b1112447c4c487bb0dbe4e4605b82cca71f1bac37284e4a71b11b41fb88290d462a229c5c60d070a17429bec2f31a4b062c0a146a3a6fa0ccc9be86f70d4608d41bc822b07c634945c3865b0c92447c33786710b4e35845bf4d25a6fa1bdc351823506f208ac1f18d25130e196c324911f0cde19c42d38d61130534961f1822b0d464df437b8711016e34949c4c65b270f222488f93838f761b7c1664d25816e1cf41f18bc7176e4e0c6928705173a4e1678c8f87229934966928738a7070d249c0c2fb1561349639e844d0e5a0dcc065825704b63494214937f814211f29bec6a3046a0de411583e314de4dee5438d4d0cb6447c32485a70b5a19bc9bcca7f1ac31c0c300860b0e7218b41a481f48d472e0c4c2873d150602dc19986f717be2f0c5d981a30e264c8c9bb87050e4a2e6406584f30aa24cd48eb86a31ac14dde39c92b50b620dfc378935b858a4caa991c349265520a623683f704560f8c4148be3266229bc991534387162c9a916c44d0d3529b627884e490531cf411a837904560f8c9ad882914da48b49879342a45b48b419986f721d225fa916c6f7067643a405b871117aa196c444911f102e1b7424f914d09e214045c984e7120a037c996482997060ccc4c28bc3016e2ecc9958349245a04bc4149306a6b70f8c9ad5375825e0c8a9b9c1a302b14dc68828158a6df206c251536d8b52183c33191b6a6d7117c8b5536990ca21e435753678b5a447a9b2c0a305694d8e1a382f2a64724fc991536184ae08a2447c2710fa511b61f8846c838f071c4475359890a43647c3849ca633096c2144a9b85f62a6a981c8311e3111b61b9838108da2c662e887b984b64d5a236c3f726060dcc1bf837904b64d6493183e3045611b40cc935b0dee032c1b982350852115423891ff064648b415c8b19066643a45de86f7066643a45bd833326321ee258cc51106662e0c58c93010f73164c41f87b9059a0bec05b8942a4c74d8411a807923fe06149318322a6b3096c236837304560f8c214873b26b21bdc9a9833321d22ef41f1822b0dee0ccc87480cb16fa0f8c11586f7066643a41b983790d8625fc0d180b71a6234ac69483b9163d4d665418a6f07c608ac9ac536188e210a29afc6f717c62eee1998bbaa6bb0bec550535b94de2a0c9accfe512794d460479026a6370c0c4da530387ee04bc1b9838104b64d4498193590dee11b41b9822b07c60ccc874842908aa2dec5de8333263a4c6a981d351025e4c0a9acc5d126af1b0c214530388da0dcc21484550e764c0c5c253559f0a20f2981cbc306664c5c9815351825e0dcc1c0822b07c64d54214873b26a21b0c2e8535194de4d427f2c337267111b62368fe4a6ab1cec54250f1a6aa43c44bf53558f023e1486c8baca6a71cec5f15351a64a1c7c9878337126224d486c85ab223b44744174ad5a1d24d4456c867115a94d4687486490cb62b629a7c6f7262a2b6a9a6c0eb02554d2e19690dea6930ccc832d06506dd4d1e03981bea68b08ac1f1866f14de19229a1c6f7264d41c62d69070a6830e7c2f0533f84564cc299ec87110ce192a99dc6710c914c1632d9304a67343a453d533787163dba99ac4f3016e068c93e914ca66702dc1cf8d52a6630ccc37b8bbaa65f13d4593532d85f62aaa995c2fb155d353619b893c977743a45eb493f866e24fa5c7c987016e2e1a537c6f514b129b61998b8e926729b44998a6f14ee1bcc2d58337223d2e3e5de86f721d12c664ba8bbb16322e3c05b838b09ea35327e7c0191f9d447e388911ea653068c8b55327a1d22dea981d30313094c965419323a1d229f297dc72311161f4443492faa643450c2e3531f8cb62f5298ec4ff163d4c6e981897ea6331bd427f9315163d4c5e27f8b26a62b0ccc874436b86d6164a989c38b22e524ae19b892aa623173c365530f86660cdc496530d94a22954985c6f321d14c2630d920695030cdc49c4a3992722a0451c81a308be30248b553078346054a982c45f22794c0e05b87838346164c3c181529a4f09fc1224d25816e068c69283611a4d4c0627f84f3160d4bfe528892d1446295497b86f30cba16ac198911ea1d31c4432e90e897ff0cb45ff50e98b56447a5ffc71521d12fee05b815717fe2ff42c48bfa82af1bd419d80b702ad4bf65ef866317a14bee32586df0b560c5c51352f994f6197454152f78e2a1c4451452f589e62972324c7110c9129e649e8331145929de97a8a770cb629e297ac6630cba2a02979c183037947a62a591e88f1f01fc3c750b1832642c2845c07f21151f4e10387d2a31b006c8c651558cda45528c5c4312315468628591a0a19b05fc866477784e21dda7dac2651f694ab604e8032a5431974956525f88aa4a827d4c3311f51494e1e39252a4bb497492f51c78a7a471a911c17b2445481e32e9206a32b10f48ca507d810641f28bec0a322f9) (q (ReplayFast.packedGroup 6 0x2a06540873d17c52a069a983f714ee2a045418bc30dee13c499c4a77891a4cea51cc48d12fa4cea154c2a90dee4bec32d8333223d0aa653b8bab1a9a447a0cbca690d464d4c99d897d07c608ac9858935046a14641b983f1095e0474089811f0552065c1a3932c92570ccc495493597563f9449a42a980f20aa40288471014925f628580c525cd23160d188c48d4712341fb932526761a8c1cc84af0286031403680750a1e25f2351c3f7264e08ac1f18a390d464c6639e939526311a8e1fb932714724c9418e831f025e08d41bc822b07c61d049a286a314d30ccc6a646a38d461bdc53453458e4a4862534d30b0e22298c39c870303fa29a498f893aa6770dcc25446a38e2229dc5d5893b0d4528e699283f714721cf4542933b0a1e2f4a99dc4a90832169251cc31f046a08ac1f18741267603140a1806d00ea0e041b9847d0de212a438387030af613c408f81fd14724d8498d533b95020f8c25584af09e2106451c8bc30dee4ce64c28bb3164e4bf45ef81a30e264daa51cca8114ee2eac51c8932a64b08ac39d8b19272a4c92540c33315014c9e0c18142a64b1cec9a983e326334c2c5eb52758346466a58cc39907022c6287fc61b164d2886199832b1441219e433884d2409358627890fe97571bcc53d497d88fa4c6249ccf89062d11b606e84e6821f0fdc2368053021e24e4988814702d2059c06481b312fa2e0c52c8b8b125a349c1bc822b07c61bdc5618b6d170e49d41968a65175525f60299311028e05a40b380c9036625f46b08740a62b1c4437a9386a62301cc122530d850244060c68358a1bf20ac8804d61925a1cf437a8d2706f208ac1f18d6121be49d4532930d06662eae32d87110c9222343388f851fd22b745e08f1920fe2eac5cb530d83964bfe18189b6a4eb4bec9a7865b065a192488f90e90ce2169c5138bcca1bf2edc5678f870cb60cb453286490ce22eba6b0c92d0e7a08ac1f18bb315be2f0c5ef90df107a2c9c98b845f24ea358286fc32d1f0a3fa478c907f17322eae19f90d694531cf4544497d8dea25f4544892d1a4e0de411583e314ca28b45418a8714fe196c195933a92fb29dc11583e31506437c5354939821e11b45148a59125a24e437b822b07c62e0c5bd897d158528a6236810f125a28a449ccbab12712eee18189b89757295c36186c5262128a61f1822b26a61bd456c873b177525f619690e8821f11b41fb92ff021d1f3e199888a821f1f3c5c5810f0f9e25f437b822b07c61cf41998a29264d1f3e4be8235175628a439e87cf25ef0c144884bab821e25f411583e3266208d411583e31756298c7c392f725f6196c32585ab26594bee37b931517a93e1e37b92fa9ac31214029915102ce02ac097849f1f0e43625e2c6e10a4d043e087897d046a28a45e987cf80a606cc3e7859d170b0dcc92147cf82ce1f3c2d24a29846a0de41ca874114523582087c97d261a2ed45c287130dee014c1bc83e3021e2f1497e8333111a3e1486c812f02ce06cc5e9c3051215043e02984850e261bdc5f08bd30cc60ccc444888d102e3e1486c8f19025e2e6c0b481670156471c24f890d09e2043c2734497894a125c24e530d9756298c99552ff87ee11b44be822b14f21cec9a983e32661436e32e90daa5f74c545d6497d92fa2a223e7c44108de1f3a4bec97d14f208d41bc8a29072a35861c08d610ba2072c31d52f7890a014c1f1886710d6205c41890d9025e05a405584a3070a490c2208b78a5c71154921497d92fa1c7c11583e3150629ac52c90df890a014c53d85ab0c96219c43588171062436409781690156128c1c58a3a975708d4029844d256a1c0c1bf838106e6490c5bc831f0de12de60b4816701920284572c1ab00f12b6639d8a8892fb25f45444ad5825e05a253cc39514af014c9ab83810ba125f64be823506f208ac1f18a6f14522a0c39d8a5694c70d249714a57950e196c324911f0ce2169c9bc4a298e761cf4029844d0e4a4ad42d8837f06e61bc4921831f08fa02840b3497d84560f8c98683e304561bd499c8a828f9f04e403c46a394ce43a4531446d88da1a8c3dcc33314f11a8e1fb846d04560f8c35187b914ae2eac4be89890e221f3c32d893b02622b9a3e7cae50262437c3e7883121b22e224becbab0dee24b4693837904560f8c4be8a2914ca261c32d86490ce2260a514c7110dee28a432d893b0c92447c09886710b4e289c56e4a2995c604c486f87cf106243645c3497d8dee43a4388897d0cb624ec324911f0ce2169c5138ad5026225ea4becb7912fa28a456c4bab959e2db44b782bd0e221bdc05b8bb70cb62ea644487bb059929a68748bab0cb6192488f86710b4e289c5d44a5788da1a8c52b8a6913094b8e383873894d308ac1f18adf0262437c3e7883121b22e0a532c7030b62182a52bc3f717651ee637b822b07c61ee439d8a5721d22df43dc873b14ae0f8c11586f721d22eb44c083e304561bdc8748a2915b5295e39d8b85176608ac4c283e315be28a609890d91f12437a511c4a3126f206c428492d85060912351c46d07ee08ac1f192f70d461ee449b8a23149a24b452a8a570262196c49dc93b0d9e1b44325920f0a4d24ee446911f1f0a4b8a49bc3f708da2a2435186f50f724bdc693837904560f8c5418a2914ca24ec32d8649223e4d1433885a7144e24da532c6f5145a) (ReplayFast.packedGroup 6 0x4f0e1c280ab095d4f06538854712792dbe5b7895f0a8a25da5b7c54d0a8e2d324f8c4f1095527be5b7853f166d258e4f7853b13e1043e39d810e92c3258429d854112c525865b4854712c14efe2d8862b277b0e542e8410f97161cec08753bb8cd621b29dcd1d52409481e1c5920723ab475442853b7890a4ed62418b8c922f0cdc19a8916a767198450749698a9625a29d8c53d0a922902767c4591d9d17062e08f32a75f14f42a18ba2821f043c5f153ad8cd24eae1c691aaa73f13fc1c5849c92d314f42a18968821f1cfc087508f8a7a15245a2410fa11e043c4ad4157825e08ac193410fa11e1c44087939f1512055c5b28b2d17722f2432f838709fe0ccc53cc4852355055e53c8156a61f07c498753a9867222244269173274f0e2c596533186723e1a847c10f211d0b2e1658f32a11f0f8c5448bb9273e1c4437a833317ae4cc432e822b111a3e1417d90d9156604bc84753a5866a22629d1c30313514e8629e854314c12cf629e85490a862cf29cfc53d0a862e9a9cec09300a92946162832714a2050a9cdc65f16c90a860a182a10649436e11590da9a9b3534428410f8e76043a9ccc2bb0dfa1d0a9cbc45522d5043e0878b8aa6bf06948b5410f821e4e549af8988a72b04f429986ef1ed94e363768f6ca6bf1cfc9af5389858a4e1e38582f4a6bf2a24087935e954f1bd454f8aa70906198487c535fa5522f2450e935f09fe2cb29afc1a3016e2f8c2a586f50e22198439188990f16206c0a9935f093d14be29786f0a3571bd48d5537b808609529bcc48f26ef1c3406f84e8a6cf3dcc96653618cbe1bd499c521986fe48629afc481025e14ca96fc65d25bd4d4e330865f137d0ab605182aca61f1c2c9664b5196a219ac33489e696a3282c3368b50a5bf198432f89e49e573cac129495b87020dcc2e8863103a1043e1fb810e92b3256c96f89590a8a258a96fc5470a9a2cc24adc5490a86152c4ad410fa5be043c93ed27d12ca153459a527d8a92152c4af4649a4ea2962087d27d17064b7c93e89650e22043c96f927d0c924c3c52c86f7166a197c39193530e7e2dca9a9c7df058a49d293ec73b24f94be617d8aa8a4fb1cfc97c927d0396498e9318a70a5f32f8c96f858324fa4be40e5934fa42224f297cc649021e1c4437a8337151202dc5b2865f0e461f043ef82b905991f7e3c587df03460cdc1938321025e0cfc0aa836f00860a2c12f527d821e4b7c93e8bc30dea1c4497c8bbd12ee2d3419b9338a5f3197c32e8b46a4fb2f8c37a8649021e4b7c388934524fa24f44bf895f06664ce293ed3450e221bd419b81a325f21c8c05b87df0f164c1c0ac812f00860c9412f833f24f94d1632f865d16a94be638886f514f64be4524933991160e34993c84f22e54a7e04b8056a4fb0a2c1b74d4d90361292529c4ff1645192639d8648927f0bec54b4649821e3534324822b25be24fc5c1930f07c6294c37b8b3526462dfa529ca6f147e4c8c5294649821e4b7c3248a8316be261405b927ca3eb44948fa80df0a3549f639f8bc303464c5c593838708b249f425246499a9a043c94f8648a62b0c0c4d0529f8dea08ac96f83e3127e2d9432f929f13060ccc991529f867602dc98a493f8b6218ac8fc46499a9a043c1bc92df046a08ac1f18a4b127e197c37a93230c924a7c53f866f0c5618140e581f4a53f197c37a93230c9219bc53f862b253d353639d8d4ca647197c9b35139a27212926a6cd4d07c64c8a992cbbd09e62e4a991c22b26bd4c6622c916aa6070b148b24d4d87c608ac96f8a7b1a9a4c2c54152df827a0dfc299410f821e4b7c0ab52fb8e762e2a0abc15715b21cec0e58bbaa4eb0bec54e5263860626b2878c2fb1285424617d8aa297f7263417f8a1e8543050c84841578e7e1cec5c5810f05422a6c1fb837321d2032c1bf873b06f20f8c56c935302ae2f2254dc183030e0c920abc73b066610a40218157031a064419386e909de2f5c38886f50cba22644188bb91e322e7a0abc333064a04bc0ab87110dea43c432e8bfb113220c486c896e94a30b141a383208543043c9318325064e0b148748fd50e760d6c15086cb0c1a49d49878a510dee2e0c7c38a9a94a329bc5288f8714a949d693a8be306661bd47c38bd6a4eb2a1437a8a7d127e3e1a931c3f70285055e3888bbd12ee19740ab52118606245288ec2a703ad43a620d86c904bd3e1e38885ab0cba2c667ab85c695031c442d5865d242128e6199893a92fb106449ac48d095124be56f898502622eca47dc7050de11c6e220847c8d47068c0ce88fa832f065c0298a7706e6123425780bf23e214640cb805306e6490c220848d23e20aa423e80a102ce0c7c90d87050e810aa6029848d046a0de41b99243088211c403c813924c6059a0cbc48d032e0e64154825b23e10aa61f1822b07ee0de40cb8399091a12a427884af01560aa458c87410d461c6c19986f70e224e2449749338f820b32497cb9d178e261c5db855124ea3c6238dc741046a08ac1f1937b14ba29ac53886cf0e36447478c46a3832e1a8c58c8a8326460c8c3749376855312341cc897d0951065e11583e315024c645408a3907ee123411583e3032e29dc278892f0dee1c4415492fb1f0e16ac32d8bbd12fe2e4c19981a3126315448eb492f975624cc49a90e921b60cdc498886b260624ba7f2c84d22e5)))) (q (q (ReplayFast.packedGroup 6 0xfc45bc541f96ce13e4580541d884e107c0ae847d00ee3deaa0dc5770e820bf4087841f0d8650662da85d0a82f0fa477b42fd872e0bf2518c45d08be28c27cac0bf1f2a01640b45415825e3db2522d0070aa2437a292c3e908b2149217ed40b148a0bf424592d10ad62e9a1b5c36b0d69503e27884b1017e29c452e84fb11b5299e2d686710c8d286e389871114cd0bf6a078a4505fa286c7c9941391b60c0450f49bd866a26f2292c53b0b1a4d542925411a6f610a2a07c48d174f12a45d384aea81b185453f540b8586501606182d0948b0bf45228489280a12baa04c3f108f9272e19a89caa80f0cd44e249c7866a271a522c2fd148a1464258940581862a22522c2fd1f1e2a224e0c66d148926fe415886d066a27144df8f27138129062a2853b1481500e1b98536a803235c27d89f885fb0e5c17e53ff891223ea9fed31927f74f145a2813901c94d7e038857891df23bc5d242fd85fa4d7c245813d095e02fc9e29318a7c302fc98c535f85fa123425780bf14364c6617d830511b94b9e589920d88be3c828ecc16502d2024c0df4fb7852e28527b8c7130e222eca79cc303131d2f8604b847c94370b141a493c5064204e411f8349058a0c845a280770506298c50d857909a212a25cdc277047d286e2448a1a968b0b141a4870727c20be250dc6ef1eda0c840c7823f00ee15e24fdc2c514c60d24383832125da1bc24f6c88d1f0a3c9a46cc6ef0dce0d2417942fd91b2122c968813d0a6e112c9b3857f1f263db416282fd122124362a291d891df1bdc51c8bc7169a282458d83e90672116c7db920c91b34b9c46c88ef11ee0e647b848f791ee197c33089ec91ef285c3368b6091df2f84330865b143523665e488d907322d145dc86f727f21c4c1cc83851116200c5f18b65143a2cb41f48459241923669af8b4517721bdc98c84f1095212c424480bf121a23bc19c89fb09f62362477c4f10952122424088ef11ee141458448ef8aa213ec79c88ee921b2e6c27d890ca7f30ce450e42fd85fa2aca98cc7130dee0ccc5b28be3111a0fa47c28f19173e3e4c48881a526322cb29afd2e71ee21d025d8c55121be3c624f3c9e70cbe198432d89e88e9300643a44a018a0a4d7a4ffc9ff1762198450049ff8cb6199c4ff52cfa59e198432d8a18a7ef4fdc32f866113d54fde50a866d16bd4f7638581f10b6218b43014f719ee2109c36185d10dd61bb49ee8f6ca7eb4e342e853f3888e11f29f8c12f045624ea503c65b0cc2281a9f7c48109514b9e973844b212e15f49b3c073032a3dea973c2c925cd1f7616293668f530a5c3d487dd10e609541158043064205ac9f6c33f03320dba9f3c7131769474637b888911161eec3d582cd04a6010c8e853d5833205929e2c2c506920c8a9dfc22b27370b141a4832094f31c4c53c533f858a0d243839366a60f11740228414a5cf055c3a052cf97be199c50a4be1a59e2f825aec5430a762daa509d24123c63c824f3c9e716ba19b450952cf8cce285a4f3c6650cce279a5e7c4c1104620b2505cbcf0cce198c5054bcf979e19ac509511d82b6050a849c0e309dd25ae2a3853b12d525f605f84b08f9f151c98341578e76055c5f147838a8e1e0a150c33927a9065e01a812a82af1cfc39d8a8925ce065c51c837307020dfc201810f07c6055c1508a77095e25f499f911d0f9d2f1618288f892fb02fc4be865f060a23b251cca3914af14fc29d8b4c94732e942a28b4292fb01d403880bf037e1c441f185d10d8a14645a287cf0456096c0b3812f063e482c51c90908f9f01d403b825f0f9e057c84947cf84be057c19242a1a5ce065c201833300ea01dc9f5837306fe043c1f184af01564e6c37b871111124e0c15042a98672249a0cbc73b15121cec087848d032e055c97386f70e22295c32e82a924860e148749173109e1f3a154c10f06e60aa44be4a57821e295c5eb4157821e1bdc9738333178a4f9c32e86ef09020f8c87492cf02ae4c2a9b3d36706414dce3308a1ca59f1c4444692cf17712f1619986f70e222f144ad8bd70cba16ac9b9888927860aec5595373a12214ec97c4bc586661bdc38883e3058a256c5eb865d0b5643a4444888d26163e141158327025e4f0c5e28bb8a1d32ee429d8bc88f7f2eb429d8bbc832f043c9738197091a4fac19986f70e2219744468f85111221343df93c507c612a4257909125f23c64062850b173d1efe1f193eb06664c2c1158a50832f4b9c9f5810f27ce065c2468a51265a0dcc2578a51015612a4874842900864fac9df8381018a142c38786f1057242449f6871f059a1efc3c4898926e62f229f6c6f70e220ccc5cf8bdd1566121c8ef53eba7d22e942a08976a7d314ec2a3896ea7cf256c5eb53e5948614fc53053e38e1214629f0cf7306410aa625790e9017e0aa428c49c3866a270a9efc33526bd4f760af84ae974f02fc28c4b45974e14ec2a28b44974f2d3c29f8ba694af0e6452b53db858a482a150c2a10456447a9ecc3d5079e0f0c76053d78dda0c829eac88927871eec42682cd2786172a9e7c48b26754b9e087848b0a6604bc96883f70e7e4f3c56c873b13121cec37b833b17921cec38892e70f164e6c39153d3808a05529e8c5b10c561742973c337260e02ac97353cf8e7e2dba9e6c3790c094f2e17d89cca7931cec5eb53c78e121bc29e2c38522e5) (q (ReplayFast.packedGroup 6 0x8ac8704af595ea0b0c17e88ef176a452c4764bb58586279c5268b29a29623a257acb2905860bf44778501176a27ac0d283e908ba16d42c98bb1107e27e44328af523da28425dac9e70a021bd438991b1176a2bca8d8c5010dea1c4c86fc45d27bd2ed622f93de96530bf44778b29170d2d8624888fa9653279c5b18a4d16550d5e1f1835695eb1c244ef4a4b852e0cd48d84a058a76437c29049df89221bc24dfcbc9137e0bf45c549bf937e1d045028bb926e6277a50bc5b52779277e2a186f5165a287427f83350b6a29e439183850f5e17449ab86310086479c4dc49bf97920bf45c582fd11de28144df8bb5090a23dc5b08b29142e292c28f8f9a937f2ee417e88ef0a4a23dc4df8a4d16c926fe47b82c3140a505437a89df137e2bd243ec29710f9458e1618f6ca28f3e1429150a3834a475a4efc33513bd26fe4df888d1f0a2d2a50bc4850dea10141c384ff093a3ef440d88f707d2226419a8a169f370e1c22c84ff1f3649fa4dfc9bf16512cf64228880965f0e1c8d54a8588ba1aca530c327228e0c8a0cbc187032d295614b86b0947f04f451f4a438bc621de42a8876947f0b147b649c184ee0c82087c2fd021e149409e8a3f13ce27045378a4914b229c44e48a83150e152422e871114864abc97a833514c127060878525027a0bf451f93f70666270437b8a43255e4f1493a93810a8624fc22e8a550e222984279935c94c321b441f813d22d616340cc854f02ce4b6c96e4a558a4a04f452193c52655290e2928a3f0e8129063888be29383149409e89c1179128fe09e8f6d0dde256c29b4a378156059250dc71110d9271e05a91c6938b037c5a249c1a78a4be2006c00d0fc60e42477cb3d165d1496087852513820bf4a1288ef1482292451d8a5914d62a0c24283e9147d23be4e0942514864f9451b8a4f27ce2982292c525021e27144e38b3d11de286c38f8339140628544f589dd149b12141f48a4b89fe28fe1c38459093a104c519c8031031286e4e38b3d21224fdc49f8a1b05f650aa50dca79070e278e17d8a9291df2cc44f18b4d16362f0c1c3873b11dd271e17e9274938b0bf45c58b3d17924fe450286f727ee226440d89c516262d0c27f838708b212948b591f701560664021816a938b2d9459689bf89fe0e1c53c4525821e428c17e942514de27149e2939b025e1cec9d0854f0a4a4fc453593b11382286c242887f137e20c441f88990b1a28c44e34525947e28cc5268a550a4a293a4e2c2fd2146043c8b18a6f13964ec44e08a1b058a22644188a6b282a292a4e0d35313822712525d0d914960fa454253f1a762290c51b8a6113c64f9e1c389c314f1458e17e8a5aa147043c17e90a31ee228e49fb86f722c64f149cd812f066622644188845271a4e842a7887f16862c4c22c84ff0b1921fe242887ea7433ddc531538d969a509c5d28f271785458e17e90a314724fdc37b82c506662f249c68f7322c63db2935c16502d2024c02c51639ee22264418881b058a04bc18e916316862c4c22c838714023dbc47c8b8d01be49aa9c6d3f70dee3dc444c8831058a0c9c0978bb922c743645b283e917c5428e7b88a3927ee2db45c189f7166a0ce41f48b6997164f149f8939a969712147934b318e261c445d144d989b21bc2597cb310a8a14ec5974b31966214fc5b44ae98b62458a54dcae90a8a2be2502c71127cd278e502865f0cc2278a502cb4b0cda28124fac56b22ed043e087873b153650cc95789f50dea428c50d93a1259e2a1c51d8a71139250d414b845f066a183489e50a393ea043c54d9433072a1cec96783330dea4abc7b894290e461ebc44487bb113220c49e2938d1eda0ae41669431263202ac1f183f102ca05a40d5804311060d2c192822b0506094c86b8a030a9e428a4fac10f0e760bf44fa8a9b28664abc5b5942f286b4e349de5433872a50caa17c60d285d50b6199833513912e06a16939493eb2e0432d866113e92dae389871116d550ce09e812f021e1cec54d82fd03a216d424888fb05720b14a1883e30ba2183431692cf1ee250bc37a9429286629fc4e48a6b1506287c19a848523bd50ce37a8333111a3e1486c9090a8631244213841f0706013c1d5847ca85f2db45808a59170e2dcc4fb8333052e14ec22f86f7227950b62808503163550ae55484ff1525043e3a08395021d50a62a1853d1749509e5d2848516e5509651d8a7109fe2962a0fca3b060a23a29facbfb1e730bec79c5395920223a427f88f0a16f0c0c467410f821e4fd4361895b083d043e17e813d0272043c2be9097088a107a087c10f083e1b0c85b85d095372a6c09e9395283e1cbc19194238dde50861fb8536a6e74dcc5f1541f95364e5409e93670afe0e54a0ec44507e6107aa0dc44b0afd502614b913ca603120c8d54c4f989e4c04a0f535996022e1c5b68b6708be4ff27dec53d26b13dee627930111e24a1c5b34c4f9ef62dca623c53b16d92de60b2915f024d2a6e1ca8fbd05fa1444a0d8b790b6a4fec06485d101ce07441128a9b189e311c46d4c4f8a22313c46d4a9b9f5606fc039823f15353eae0508faaa7fb14ec5224fbda8360bf42888b7927f93dee58d84f517212de639d82fd267e16d42e881d1044a2de47bd812902563ef40d8941d281210a27bdd15f01d601cc7bd4b7986960d3407581290256056c7de84270852) (ReplayFast.packedGroup 6 0x2ca438287dd1e6946c624d89c316520d248d893cb139146c624d89c316520d244fa833f23624a1e39d9283a7022a1a8d8cf711e6a46c49958a82a363121433585430de60cd414b852510da222c40d87db0f560dbc0cc91b10332150c2928831090a161c2c5887f0a42292c09786432866059a8d8c66b093e02ac7bbd37b02d524fe49f8a489e6b42445354b2993ea2ca495d90e11e6a3ddc39d8a189eef04bc5018a150cba46c47bb90d70a9e21fc416884d239946c630d89dc9e6b2ca4870822b257604bc4fa8f711e6a46c439d8bdea36319ac2a189f50de60cd4292888d1062218ca1c866f21ae153c39d887f176d3cd64fa8f710cd6438411585430de60cd45b5c88b16d31eac4394b2996520b0c8d88b2906920c044e64b298cd60d244fa8f710586150c3798b29066a21b444587db0f561cec5588bb5034a452c46e4b298586150c3798b6916520cd47c342498cd61bcc1248f8696d30c0496e4b2996520b0c180914b0e76243a594c2c30c360c04594424984922d2c43c486790ce50e2553c54f0cde1ce24f9c08f0d5209a43d849c3893627d45b589f313ee2e0c5b689c314b20ce429d86f31112222c42687ab05f645cc54e838527362da411583e307d2094c59a8043084d270e38289c3146f0d243ee49c3953a0b0c8a5945289372a9c51b89c316e62f0c5c88a7109364cfc554449b890616ac32e87110de60aec37f849b250528de08792871e6a2a9c99c8a37270a13cc17d933f15414e1651b933f0de6150c7b883331132206c8488485093e02ac17d8f7115424ef42a8812f27aa475a51bcf710a861bcc4e48a5d14d64bd454183350a4a154440d883123ae21fc8a68199025e28da99ccf35154e04f49e2933926562a9c79a93390666150c37987111112213409e93c51e6a4a8417d8a9728464f9a99cc13d278a150c37989c9143e297454183350dfe120c38885ab1e660ae49f352878e76282a8b1c6f30e224ce24f9c66b0cba27ca79acaa70de62d9c4fb8b8314b219ac19a871122c604bc09e8f3516d9458e9e29274a1bf08ac1274aa78e762a9a5a5c84b23992a9e0878a0b21be26fc5a58b3105861bcc5048bc728520cd4436888b0fb61eac5da914b14124fec5538900a1bf2dcc5a5c73b0586452c4df9385021e282c9fd88ef0de63dc486f9163025e4ef418088ed121623e45a588d6a1bf2d9c4fb8b8711e22cd494390dea70b0b0c8a59457021e282c4df82c327f6458c09785430de64e149decaaf139a2a849de8aa2a70b150c7b8830105a2243c48588f511f2235c05584212709515e161914b27f6515654e9453860223c2a28c38d07162bc2a27c93722e5438e8718412a84304f42459420a89b1bcc993d32711154d863889360a897115421247b78cba1c4437984211501126e2d587110de6120c3a188490f6e45cc24d82cc93870ccc4e14aa7866a0c040858101154e2a62503c1bf140d474615d91d0a8930aec37f8870a88f04bc0b254458fee2142a21c84d108151061c58b3693970ccc4e5519b8a7613ec8cd8f18a87f11748b553218c363d62124c5ab0d620924990943888430f8c14b83350de61c8c3d78255008621cc445884f22e6190c1c28421149550ce02194329417282c32d86610cba2832a1ec61b25292ed614b836f176a21ca79ac53b1e6a401aa1dc54312c550e62d58646a6cf04f487d853726ce506aa1bc7111eae4812a1ac7af10a550ce19a829704a150c622f8a00a85f478c35a53f9871629e2210c455084146ce44585ab23654fc642687a8a7cf04f47b653e58b5a1bf433893df83be178a9ded007106214929d8c44b0af14e96251893724094e86308914ea71b04bc80351bd827a46f286dc3e9082526f619989bc9f7b0fa41c6927f1f7a2064097886921b60c9a9b9c38d26014d6624393578dfe3cca96fc6f326612d4696f8b50a6a71bcc7c352db871a49fc764c9370b992bd61c38ecd1d92102467e4a4588b6104a503c0c902c927fe14381f4898b1bfc26242fd80e215fa087c10f05fa26fe09e91628a4b1c4433093a485fb0bf42928b830a4a2ecc3898525137e2bd439d8a15259e4b6a292c52513fe0bf45b9452593fe26fc29282fd148a281a973c5051601291617e82c30b6a07344d28b6116ce13ec4788fa705fe2a72503c2c30b6a1cec7b6812f16c24d624ffc9bf15ea281c5d28a030a861cec4ff86f50e22285c306833510da21e49738bb6940f1c444df873b148a281c504853d0dea26fc57a852505861cec50b860d066a21b444688791f0a3db42e7812f21b20f8c20f84551e422f1a522c9bf0e764b3c9a98a4509fe2772522d353137e149416185b51eda14f4161873b025e28645b089f9148a117c4ee53538e222bd496dca170a7a1bd457a8525066a22347c282c31eda173c09790d907c6109c0af82d0a3cf01d423b4af5937e1cec57a810e88f711ec051807705652d2e1618335111a3e14a0a8b4a95eb2bd417e8b310586279c4778a0916e61bd419a888d1f0a50549c64af595ea0b0c17e81cd229623e45a18b6d176e140422e88f9135211d428d803723ce2c4a57ac2fd11de2bd496d4b3d967a163296dc7130586279c17e8bdf170628545af845d25b64b768a5890aa5b71bd428093dea3cf008c64a4af595ea0b0c17e91e7229623c28f3caf505fa073418389a4a363452c46b4bb5867e))) (q (ReplayFast.packedGroup 6 0x13ac84e84e4a7db457c0b25385827a14da9abc41d2709471e4269240884310849ab91c727c302fc9eac48d0955471e8e382a125ed06b60d6815b14c14f0e1999406a77b23e429f88eca757485446d537580de01b41ad53578842043c15091c70a1e4bda98dd31b15054bde97b8a88a27f44fc54353438b561912993c0330451471ea058420a2ef18445ed516384f60d6a81fc73f021d3ef61c691c68843108408782c505861cf459849bf8b564d5a24dc67126811086087849b08422d448bb9327137e28545d9848522ee3dc49ad903e937f4c9c210849b021e45dc9ad810f22ee2d444df8fbd13d64dd457949bf937e458c5a15327893610840878b5113ee2cd45c1917726b61c44379833516020e2499351778aba45da210c2a1138a4f9c5c58421142a2ecc19a853d268629e2210c10f0e7e1082950d44f24fd10861508b8b08424a829d4c38b28794e1690d84248843121421049fb860a296224dc2a109362d445208b8b27ce4d6c4fd846914822d947de903f142927ee4df89fa89370a8424d5147a28e223224dc49b17c51496a1a82548937043c5cf8b8b09061cfc210ca1d066a29044e286f317ca0a5c9f38bb90a7a1494436881b10621f6c24f80ab093604bc2108526a39b4fc48e65375866a4fe29b9c38b0c364ee29b3c0710b014d6e9ad853d0a7e2cd29adcb6d0a922d0a98ccfbb22f1483e1a681390645471e1c58af290ff0e3443f5091909e45e281fcb8316be0cd49d549fb971a4dcc5a1487f87162baa3dbc6ff207d126e19193ed02c911a6242848716cd0926307867104911076237846900f10a8639e810e84a7483c793410f84a6043c5de810f04a62f44087825317ae043c12982a114f61074162932c883b094c0878a0f054210743df8bad14f6126c3db8b931f2627ec98c47b78e220ce437b8661111a3e14803887f26e9107608782530f6e29ea150c2c3238d094e8488bc32122094c37782b90e2219742d5849b058629c450482a11792424412982c314e2282419c849b0cba0ae4377841d14721cec5e38393095e02ac16687bd109e4e148e6441da122094c1618a71083a126a848d36721224d6c1295367a122094c1618a8285431bcc150513f8c3628ea848c49b21223e4c12982c52632094c24d90911f260b141619412a14701640b3441d84a61bbc16292d1027a1072848d0a30666126c2d5865d0e22094c16282b90dde1bcc9e188890a76424412986ef09360b14968813d26ce107629b856f27c212bc0b4841d25d1428e24d865d0e22094c16186ef0de6272489f833514d64b4409e93670a6e153c2b7942125d229241b980bf0a8a503c85188daa71b2f1c9c2c61b163527b6388853f13d94d861828900a6571c248e8c5b90de1094e12991d125f24cfc5e452dd827a0c8a943c38527dd474e1c984aea3a3094c8e38a70a3631c248094b45a88e401a51bc3690b1d27ee244870d168a27ec26890130951094e24d82531f26471c8d8870d146e1f741a492f6946f28dc54451b18936094c7c991c71f0f4c64a094253a5ba3e1c8e391b10a761c4c24d89c504a604bc8d883330a761c4c4e286f3111a3e14803933f173d094e19986f3278a0c9c50e822b0e461ebc18282531222010c8e951b18a761bcc54189c914ba14944189007025e4f145444f87a5ba471c89f91b1025e3e1a8d8c53b0a3a1bcc17d93bc9f0f471c96e913f0a761c4c193822b1f0e0ccc4e28a1523a22aba7c3d13f0a761c4c2d58333138a1bcc4468f8710c6191c9e586f30e461ebc8d8824f0d4e4a1a89fc53b0e26271437989c9066a2a2439d8a87227e28ea96ed2dd1eda04f499f8bb8a5bb471c96e93e721214b769f38a6aa5434f9c5dc4bc5978a29aa8e3d405093526fe19a8a028c833db40ad82d08937126c0878bd709362f2424d8a1d0c8226fc4e2849b0a861bcc5208a8927522f8a8d8ca8915660ce48e84b3195120bec55949c38e1a3eb24dfc9c31786282424d89c50c821bcc5208335137e50a4445884f22e60e2c58d4aa7871a353495049c38c82126c50e82c30de626fc4e149c7892245924e1c54317c62ee4292881b13860b424e2c66b0cba28524e1c0ab017a471c48846419716126e24d810f16f6043c507864114f60ce45e886610e222ef42a186f51132206c41887b7175a271c482932d138a4f149c68b9290ff0d2499647b7827a4f149964641821e283c5e886610e222ef42a186f5066a1494436888b10621f6c3d589bf175a12143db8b930e0a270c95d90e1025e08ac86c887f154e190439d8bd5176a162452549c385860d245558301229624123dbc2c3282a401a24dc49b13ea1edc598870516e62e94a13942913862f0c2d5865d14121bcc96e8a71141216ac32e86f325f24f148d8939aa5bb4aec87091b1825e08ac553c3350a4a223441888630a462a9c32349c38f6e0d244e18b29a5f229c24e1c7b706922aa41618301229624023dbc49b13862ca42a189f50de63dc43db89c9142a280c32e83331112205c4e388d7138a4f2a3dbd1b1093627d47b889c31652150c379866b25ba0cd4444884d102e4cac3db9339138e0bec8b9838b1526271447453398e762a1a995ca83138e0bec48589c5155d1ede37989f51ee219ac19a854311161eac242936110e608ac9cd893f0cd61bcc19a889910621edc210866f0a42153c86b52dd93ea) (q (ReplayFast.packedGroup 6 0x446c06493d10b6253ec8fc94830e7e0dc408782c72362281c29b85310276519c2bf82150d0618124adcb9f165a13d45c548f7a59239e41b68df681931cfca138631268e514c47b95010192272c51e895b22365324a33870d01be13ac59bc5b515770dc42e84a3da8a6281e47794b093df01b40d892129397514ca1386312236256c087944f13de14dc097949691ef4bdca13863122364d1ca29810f05560a8ca368ff906e60dc45038c4f070a088453789cb166e23dc570872311121f0440b8abb147a0af45e482cd015604b40cc91d70a9e14c4a584a07a9ee1c348fa84eb296e037c0708a06a8db509c31882a30556514c087911b289e27bca0c8373058e404ca7b870ea8a74d1ca1386310b6653f42e891f92212195c33f8681297e51b4162901325ee2b94a29812b05da08a2a36cf1b04523e1ca29c02f00b211dca795347a68e509c31894532a02146c08e812f021e525aa29d4270c625064a1382a3268e043c28884f10c62446c1b98371042a514c1639013099e14c44f753478a22146ca1386310b6653f48fc91090cae19fc34094bf268e53b478d534795ca08a4a2d802f00b252ec03c4a798a7a29e27fcc5d1042a3fe2064d347019201bca36550180b244ec5ba54ff8bf61bc2a2dc11f045127be4f7945aa68f03249a3946ca9fb16cc8fc9490a9f718c42d881f106e253d2a29c51b0a22514ca2b94f9832a0d62a7bc5310a6e15a4576c18f00f12a6e54d85430a922bb2a7ac70b0c0d53ce5728167027201e401780a4a9e353c412f4ff98dda1b947fc54f18cf61a1412254ef8306051a064c0c902d551b6a118fc128d953b616289dea9d712441c154e9858a270a4efc70d13bd509e5dd942713723e9ca73c307122153968ce8b98a62b4c5452454e3a74629aa8b2c2c122c95386116824e93770cac4dd54df817e4792a6ec39f173d536e1cc8428a9b31fd47874ae18e2a1c445704bb18a762ec2568c7130e2a2b42a6bc397294d535633d8652a9a704f40b353cda5d64f32a68c2ff1399533ea678b730a8a2cd2a67c5430a922d32a66c66d08b215148b54b75a8e21b2a5a7c4930a612cde59b8b750a922d3a2bec57d212e532e0ca8322a993446c4ad8530a98f11142bf54c58a86164aa61c0bd037d48262479208a98309dc13e8652a97f16cc36286bf23f24422a40c2770479516ea2d9480a3cf01b48f354bd83160392a5dc13902c5520650e8b65171652045dc507d802a41f268dcd1b020603c462e54b98316038aa58cb8b29622f22a5bc18f028d52d603b823c81ab029c06a545ba8b62d92a59c387163517e621b85f8a9632f8c5968b65149a2ee283fc32d20fd52be1408244a8f351e44e454ad8c8608c2a55c0c3095e52a637782d0a94f123425754a585ea0bc4a51c19101c93cbe37a8f2ea9431244a44549f8dde1bb41c1536780da4d9aa4ec9b3060629fa537c6f714dd526e06f89c31f5e4482a4cd41b0a6d525e47b8bc915122b9ca3b8b3717fd51dea3b8a1ca92b12fc8c9549395ce0d0455954918b6651d4884548f8a864672a46c3f7083d522e2009108a9130b0490442f785ee0bbaa43c3b9191d4ed623493b516d915b62b69485827614caa41c67b2211520619a866d14f151fe3368254a8fb0c0c4cd547b90c6191a539ca5d14bf0c0c4d34a5b80de01b41ac4a3d94b629cc51e8a5f0a863dbaa3cca2d045a2a0aa3bcbe3045a2b9aa3ac6570d0208f2801c195200551ce4ee8a0909fe27daa38c06f00e21a7aa37c44508ed51b634f86caa8d7057c8275469850e07daa33c5770a6e04ec2bf8453088a1b2a7e5c01b1f955016245853702be44d2973c54525cd4e56a0291d8a5cf11642c94b8197024e549738b72a8cb15dca30857ea8c72ee41f48b64966f150c2a28b36949b197c5265461827606ac0b24bbb97762a22a2fc16b02d206ac0a3545d89224ddaa2dcb2d070e2e2aa2cc0530849515e06f82eea8a7146c893851097ff1bdc5ff544fa84a0beca23d42b153950f65968b8b09fe2f22a1ac1b30b494eae5678f1d15454b261b083631bd9238e1a088e2a42b007496450b7a756485485b5433a8660bfc18088cea8672374183898ea84f26e417f8ab298df26941818a58959304ec29b4ac581c2449255dcabb15923dbc5624c6598de084c107820918c9508e0388075037d2b960d88ae4a81f061c1ac54058312059208ec167023a05a27fcc2f11ff20d629fcc89f16554f0e22c838709fe3b328e6ca87053226328e3c5b30472423e1fc865693df423c4f74a3f86723d623d4c10f0e7e1084278940f239a28fc9ab8a0b058a50149e18b9917be43fc59384fd121602fc2588385142a471c3d451cd8542473450e53578912473e1c984a8a39b043c51f940f058a47348e7870d26ad47361508be5084228fc505940f05420b1419a8b2d173e186c27e91cd017e2442998c38b165528fe1508be305422874a07842105424fe43798b8b147e2ee4544853d26624fee5f2861b16594fe60878fa7058a140c38682d126af1f747b68347068a057c9ab4503a7f64fe428184f7160d50865c3890f09ee2e72a07d40f05422cc2a0ac38b286d504e242853d228d503e15082c30842502c5c5914b1222140c59654078e12180a9fdcb6711e213f458053f991d213d447a53f1847e43829f7c9f713f213dc46b4c579b32315c1e08d94a13b) (ReplayFast.packedGroup 6 0x7fc1e092e504323292852ccb9214a573e1b68ca8ab9b0db465155cb8e7a4bda84fc43301120834354909f0059487e026816a9ab302fc0a04c6198c232241e08ecc98c30ed41dd8c94959b1c445664c53818e3e5a517c32b145d238e47683051491132e26984cb0de1237e47188de8f431e8463080fb1ad91e860868c52845f08bc3d0921e959b1c4c38a8acc8817572c6ac840b1965572e2078407196141ae044906b2a61572694c8bccab8f05c425c80d6ab8b029c7e355c381be1442ae0c4072a62190c40487fb07d954c62039530aa4704fc95d5329866e4ca2689c67b2a452336193818d064106be0d785a4917b233445e49138de20c6432b48cd834a067448948bd919a068c45e4c49890e13024a2c337065625124ebc66913ad247619a8337123904066898101189156fe1e083b5191556f61e58ee4ab7747e41cd49ed8cbe27b29e3c489278d56e63768326ab6f0af479955b591161eac12a51af86560afc1a091aea87f1514a1f55b38e2245aaad8c45d0b2556be19c8045016e0562ad6c8990f12054a832c32b20c92a063798a80a8f71ba437686008f4b5384116947b0f4956ae0f88228ab533fa478e526f8c1a0f1c9374d23890e148a665cccb1a454ca62a39328a58b1ba496255a7829a06a2ad2c1f10c0e1bb4178556f8e0616dcab755a3891e14e2ad0c5b10c02182c316827eab3f124caba494992ca150c4bb494792922b2c2a389469293150429d894897470e4c1fb842687e70fcc2af853092d725ac4ba85411745567619e854710d9566e30583790ca1402e1c692049123402c4485597ab2e2962accc60b0c65565e1c68a48ab2b19bc87555938a9e1f627ddcfbb0b8956463a88024ab1f40f401547e38fce1f8a8dbc5a9236d563605b8956a86f1974a1b558b96f64c745de55898c362c0205ac965016a24f2ac3c66923ed4bce9798322a80f18f4a0355858b6e194aac1c23903a94f7e37e93deab0316dc3438652aaff116c89e557d8c163ec417086f0aaf70d44072557986924c3aabbc48b2aeb14dcab9d28b0a6155c619f8312a9c30cbca70556f8d0e1802ab6c3990951460e2299182aad7198c106942f0b9955a61fd92e0a997063ca6555678e061a1c301449b8c2a126aab2c4892ac71c3406f84eaaac3143c25847e587da1f941c850fd891243f27bed23d09063df28e4c4872391557e06f81288a5f14bc193527984720c9419086ed24f2195aa6ac5b729a9557635d92b4aab719ec862555585aa5552aacc28328cd555e5cb890709ee2dfaaaac27103d13f660f48fd907493d8e2ed82711ec5554e384952caaa3085c1738fb0a5cb10f4972554f88860ecaaa6c3892509552e37a854b10d9348e6578d2b029a348a44fc89f133626c430d89b6913f227c59595498c3e2f5244fc621113d356e108802c98bb03dc083810b18b935566ad83c11aa9357e1e283c71abd551e28e8142aa8b1cdc5135543814611e2aa0c6670cc6276aa9fc06d00ea11e268bc3c11a2d48ee15f831481d3064c074410182020664689923aaa7b10cc21e8d02aa772cec0688a96aa730b1c8095537813a00e24b9c5d103ad230e4b981a5118541ee046907a84ff09fc0fa553584f20ad24bcd1d9030a0592481d0d5074523264648979033a240a464c1a5034623220fdc28703f554ce06f812aa26f154489b5531885a1192a97c54723ad54b62dc83af0c0d54ae160949aaa53030c7cb55278dd60e0429b5525818644d242dc85b0bc1548e2db8602aa431004298551f866221b2a8ec5ab0f03213c2e34155857e151c198815506821e04a8dcfe906294da69b48644a8cb02fc7c99464a17f15ac85f4f899f12148a8d9c6f32365546638a819f066245aa519c54909e62214519923caa2f2f44a8ac66916bd544e55682fb14fd544611d8235021d543e0c180a11fa141060479040a04b005c812522983a23e747ba50ab842e07d23b9c2d9215503560bf84b701a91dbe21784b9245102ee90e80a70ee61dbc05d550d813a065459c526d886a0e82839c17f20e5432e93690cb01dd542e2d98652aa1311743ec55078cfa194a499c9331039541640a87f2aa07021c01455018b6e43aaa7ec12f29e547be33291eea1bb1ba4373813d21ba43eaa7dc3e30ca1192e116864aa5ab151496a54f78262401aa79c2bd065a0c52a76c63f0d3153261dd8ed0a97f3d5c94254bb8a961292a5bc6ed0dca0bd2a58c715057a1d0aa4bc67d2211521e2fe9468a8733e5c0eb47cf866e1f3a7dac2d91f6917e62a785f8947b18bc51e534380a6109a92ac65d268525a632e943892c325a44b049178666245a902c65d24092eae37b8baaa3bf1c448ef4f4984ea3d22922c01b24893f1e00c8fc6a44f006492a474b8bbe1d2c9135233879a004401350c181ea48cc1e08f5d1136000c8605193807a464a9ddc6f3277546a637991a8a90706743c2546d90961732a33c0a11fe9514e19a829706dd509e1f985308f0b150424280b3093e1e147d4518384fa460a9a3c1a30a8e163a964d2c917be19945af52c98cb6197c5b1521380de01c434d51b180e601d434d4ff98ca64bac30540c9a84e07340644df7a4ba3224a438c9a8193509c3189419072a032251ec2a30d0a1b2a503c3990ba10326a1381cb284e18c44e580c88123024402c49cb8b6a0e5c2e8413b9e9e05aa064d4270c62))))) (q (q (q (ReplayFast.packedGroup 6 0x32ec10286239e8a32a2102c8b71972176413982050d4e4bbc65a917b022a327c16c81e90f3a21847708f3b196508be652822f1952188c65784511fb30264b0d8f83abc201e2311c8b7197208149778cb504ca176c1e1917b022a327c25c82d91fb108be04c822f024200e2117cca520a20b4c65a88b71972460c65b827d01320ad47c186c1048e32cc3118caf08a258648c284bb2092329c6558183193e070c65084b7045d414665a88b71972460c65b827d0132414464f84b7056a3e0c36082471966188c65784512c32461425d8ca71956060c0e182dd045e3282806c27d2019588e04c8034ac43026410b8034ac3f0f4cb0ec3711959586e0c395deac33114404c91ff050632ac82b822104ae3e0a82bc361195122de04c8f42811f022c6518201011e32cc02f807b1fae07a465382d505b232ac64f91ff20ae110c65d88b7195d57ae35495eb0ed94d463549350ac2f10f421c9606ac2b1c24b09c3af09d5584664f82e71955583e17380eaac1b028cb07560b81da03d4b02c0e3193d57e625984bf2bf157f63f387712bfa0b4c1738c9f01f6035aafecf251e3632bc2e985eb074e4a261e38cb8a463137c65b4f3f88623cfa8c7c7d3194940f61e090d1097b174c2ed869d0d7632e225dc09b00f1079e1b18caa838b0f041e28cb30b2a32d20e0d03d196e070425a8cb5022e328c0ba84bb097a3f0c0f582d301da005c03d836319560b9c6528207005a1d543ac879110220714423800903c507160ba807b00e201b45f58bed04ca22541398cb30b1224940d4846306d219942a6886d111a21e40e286b10bb6079a81eccb7038212d465a811719460f04b0241c1996e07ac00b807b038248c41e08cb322de028c6519289195205d46588041231e40f413295fd1955070665b81c10b0606dc65181750ab14a2691883bb2a1948c606f81eb0fce48c465192892c0b32cc05195cea51316245825231a2de045c1e08cb5096a0e821f5c0a31966027c651807b00e201b4656917124660f343a887590fc220441f584630a3a160c2c48579196d40f60b98267108d27ce654820d0332007c052812d00f601bc94480052b22173c9188ca5043250e40fa4793878e084c1d1903d005909b601f826d1fbd07ae06d80ed05a610ac4f98c452c2632d4b0681eb195e10f4b028cbb194a0a1c03c41eb81be10ac1d989f32c2604b4b058cb3196a311403080db01da0b4c0f58cbb087210fc6588cb72c22433c0f98ca483d7174caac85fd0bd2329c6528cb903d6081c1ed8792ac27583c4f98c4500c201a421580df01b603b49608caf087610f465b8cbb0b2a1cac2bf52c185a60dc4aa78cad0ba61c2c856801105ca329410392c0ac23584c65b95e908aa036c07682d32c2232acb01900f22de581465a5613887657a244ac26504d632a444a8ca6ac23037c06d842b087610f465b8cbb0e6e3d542bf85952c1927ce08a960319560b8c17590ad195e10f44f9828919755836b06812d013a583eb058cb2ac1b45bcb05c42f2c1310b4b03d5e5195d5816030806908560f1421e8cbb00f20a0c13e8ca71952070c10181e30f271e4c016560386c6328a807c117201d58060128011202632b2affc0ed021a403c65a55fd85ce3292afdc19301c94296aec8ca3077e4292afcc0eb193d57d6ae78ca2a0e7085c0fb49f3887627cc65b4f6b811200a2311c507196a04847b54507abb2141c65d95db0bae45843528ca90fde217c77081ff0412188c65285bd104f50e495c4507abb210bc28383a1096612e464f8185022a0392283c0992bb210bc3f687ef1fb63d747dc880b0a0e209c65495f52bed209e04c827d2306461403c9049196e32ac0c18c9f22ce0b5c83945079fb6202c3f688272bb210bc2298cb7096a1614afb8ca90a0e03b47b555f7811e1ab423355f58b0a32dc0c4807904c20a0c1438ca7194a070c2ed820503c957661e083bd188a3d3c65a55d38782574a911c213005506e606d82f2826b349c185831d1942459c9118fc5026a32dc07680f7029206e46515259807e4962ac8c16d02ea05cc0b8816f196e32ac64f8ca1088a1654268857f22be1cd41719012a0bb07a478a8fc30002564245bd5f304e6177c21e866f03b60e7482e809d1972181445b95d9078600cc65a8f4f0232328c64f808b02e20b6478a55d9a0ba32e43538273087a177caec55f3840a080c65c8c452be2417465955d9abb257762ef843d2bb957c6aed8cb92bde31147a180992b9957be0478273040657b61e092e4aa1b0dcc65649f3885e543465947b3883232b23d8c6a70bb20814132801b001200140e18ca7050208fc1228247063a0a7465087b31fb61d4c8b08029195e31144f98cb7087e05ec3d849f38502113c0ca950d22d232cc04c843313e605bc65146738d4e176413286728f63099400d8f230ed61ec40e18839048e329c33a91571eea18fc18c8f6c901f20e440755eb8fae19daaf4c379195d402600080092011579e2e98189089e17f42f48ca51972099410295e1219e01e46598099188a0f64af195e586f232c2af1c041085a40d27dacfb5193d578614495df86c232aa818cc9f01fa40c2aeecfdb0745576e2eb83bf2ba709a4354842f0746574c3f755d990de19daaeac21703a9574665482690d5210bc1e095d119725754aebc7ef22c157562eb95d3907219daae8c269011e) (q (ReplayFast.packedGroup 6 0xb7401e8fc701da03d462288a380da00ca1e1c08719661ddc651808d085e0f0c655818d1942228c07b9192914700e465282651952021c6598777194610bc04690c11f890f0e0438cb30eee328c217808d21820f0a3bbc087196610bc01c8ca5011e060c0c48187188a328465b8cab011212fc45140878eee32a40438fc59e8a31121e1c3c318891dde04382058a0e3112043c039194a021c6558191031a405464f8ca1040a3d748404205840a32e40438cab032a32dc0c68187194602147e28caf2022328401e8039194a006c0b6877700d5404621b95e48eef00e4652807304d609943bb4fc5810e32ac0c68ca1007a061c6518085032a32dc0c88c9f202a081465c8039194a05b4039843b097e3f2ca4a8ca904d61b046534087810e327c0c296028ef30d946514087ac4200e465282dd04e205b40438fc5194602143e94087807232943bc8fb9040e00e465282dd040a32e40b680730c1240ec0438777994e32a4360c2572021081601c8ca5041608140428ca3030a060c0c38c9f194232ac16e96211f8a1ddc7ae80050eaa578225dc6c108f9081625d8039194a082c0b68205195e176c1e3890304e232ac80a90ab1f7f3efc0164205ac42081280ac1870322328c07a8c9e840b0de46588039194a082c1028cb70976460c80a961ca307010401c8ca50ea21d4c3b8918d195606440c68c9f2102328225dc039194a082c0308205045f32dc21d84372c0d081601c8ca502da064c0ca8189193e32ac9618ca28073081401c8ca3022a0614b0d8c44807300e48c18107040b12ec3b88205195608bcb01516d80ea01b423e422f830a08bc7e2408b8116021c7a4cca3022a3112102c4bb0ee23d2401c81912156327c657820522da32ea855c16d032206340ca8c9f22ce49c465b44bb80721d4485584bb188942ae01c90ab043232e2855c0392156431e10a8ca8a157021c8634f4980723d246228215043232a465c808721561d44863d0c723fe356a855cf490072311410a8ca905a642aaaf0c02b07a647fe1e3917b8ce632b27e2c1850306327c7e28ca0a1571dc4aef8f65830e06440c68ca31eca327a7b1c3b3195d3d2601c84bb822a12ec65140398072061465188cb8322079a01cd625007117be2f881f68073327c62296210bde328c0c38cab031232dc0c18ca1007201cc0fb81f51196174c1698cbb1f8a10fc13a877923fe20e40438f488bdf311401c80f50bde232c65d45ef988a03d4042816d2c2e57842f7800100063f1c134826f03ce32a48bd8ca68bdf03d401c95e1010a05b42f78025000e46922f7d621002e00e40b680852bc23fac7d98ca104ea0634655403980e607fc01c85ef215607fc01c85ef2c5e3d8c64f403983fe01b4076961900723112b0cd6192c5f07fcae78c4501f617bab16c77b0fe20e9aae7c1ff00da00d2a43c07303ed17be039948719724664a438cb9188a01cc2e985eb0be217bc65d8caf087a573c64f8185194602148618cad0f6207d2ae7d487197217ac65d85f1195e10f4ae79629195e12fc2e9816d05a6589e06b877b0fe20ea2a43c2131889232e03981f70bd632e4a438caf00da589c01c8c45078e232ab15cf5f01ad589e03981f501b6327cb1384bf2c5332dc0ca818903ce328ab13c07303ea036c64f8cb905a607dc2e9816d01ae1dec3f89625188a0f1c1d25625822a026cafa410b830a042c6515621820e328c0c2961b81f6327ab0ccc9f030a041c6514f499e9232a23b1c4bf074d0816102818719461d8c07a918389763112102ccab040a460a977d2ef1945460e62280fb188a32ac13a81e71946060c0c48ca1196e10fc10a91ff010e32a23b1c4bb032a32dc21f818d194200f48b3816d00e631140429183292a1d8c65755e185a6573e03981f49ecb3d94650558f86ca32aa158c25705614bbe1b28ca8a3ff02a401e816d05ae3f1a8c1c26f04ea09a46538cab195245ee95c83471c551d8e01e876320af0044b0e505184e610ac33b50238bae0f1cac783a69fb3174c0fe42619fb232ac034805f04c2028c8199045088e32bc65d85d70136311495c879385ce327c07d87929fb3099c13a8ca91976028c223903284370f1c10585db21a1026e04d821b00693d8e08a8f4f994622de17381e690bb327c419c2e72bbd1ec617290128a0f0454ae644bb8436573a1e1c1152c0508be16b8c9e840b086c82b4115ac42023e04c808f106632d2047c08f040a07fc65288b7197202641178cad079e0f0c6598447022a32bc25d8ca723fe0a0c65590cf209232dc64f843b05ba3d8a25dc08f078632cc223820503fe026425d827d1fb232a225dcca5088e12eca3343c3811e08140ff8ca5116e32e404c8507195e1144b0c8ca7078601e425dd049030e060c64f8cab19420b743cb43c3811e0a2413e90571955045604c83c3193e045401943c3813200cc652808f2c32329c228820503fe03b47ec8ca9204609f46508183097508be45b8cb90ed2329408a8c9f05b20dc465785db078612e45918a93160e4b144e1408f916e32e41178f4f196a023c1e1867386e232ba047c8b71972329465d85d904e608140ff822119521a9c047422f916e32e46528cbb0bb209cc10281ff195a08bc7a78cb5079e0884654808f8c5221747e187f92aaa07940478cab0f6218fc339422f916e32e410286a7044232a2102cca5045e) (ReplayFast.packedGroup 6 0xe47c141e19f6a3112030c557194d017e01c8136803f0214651801f011632a40448cb300c2017c03d803902da07848228fe1112e32ec6578cb70fde175c1e38fb910be1e4c10990230c4e00142de81e5194a08544134793807212cc25a80e5022e32d23bec08b195202246598039003e05b43be8fe1196d1df6b0d8c9f011632a40448cb30072007c0b69045195e225c1e387ed0fe23d743ac92730006488a0b6cc45011632a413e827904ee32ec6528ca70bb2082c7eb879d0fe21e4c622808b195209e4652820b04fa32ec2ec8277194e3f5c3ce88610f3220dc3ea87c304f632ac0428ca30efa1e5c0768117196a0b540b683db0612189c16485bd03ad1e5e01c80e501c612cc26f82d3196e4884452879706161474239477d993e022c6548279194a082c13e8cbb0bb209dc6538fd71f861d443cc8f5d04f632ac07d90b90006587c015416d988a0214651877d194a0b540458ca9011232cc03d81ff0072078465d85d92aaa1e643ce87c30fe2218444b829f02da32d408683db0612189c164889b8b7a076244bc03900f60224659808b1952078465d90450f270d74657477d8116431a360c27903ea0b9c64f80fb0efa32bc0fb85d300720eec008879319761b0486183a301121fc46598759005640641098cb88f27174c01c85eb19721e4c09b8cb28f27022421787928efb09e40fa82e103ee1c2c8564135826a225c65341358efa1dc421c866f07c62394654821d04fe469c16982e7218a226c64f807b02692396142808b2332226e14287e7008200e42e985f1195e00741d48847074612ccb078c9f114205c465b8ca32bb2433c65948978872190c3fc88970ba619e244bc285233111ce0a38ca086bb0f1c8b0413781460782092c039024a09f47f04125994632a4ac78ca3188a4304652842b0072225c066873708e615fc9598137212e32c421a8caf099a32d40929135170104de01c842b0e6e15fc259889701ea01848b38ca1026e0c2c44d835d1eba0b841748755041a5802239cca3188a03d406680390b2a11cc65a8125210617f42fd85eb195e357c21a84b911ca32c41bf84eaa183018403380690fa504de39b8067085615fc95984b30a3a04dc44d4897850e0a246528897195542d607d802ca157114c39b9196a14b177caf99051a1aa0ea281bc73726cd40d61038ca4a04332ac8b48ca6a02b1a8435490831975403e0089009a0d657927fac31d194d3f1616c8ca49f7f3efc01443c384060f0c7dfc00503c53d9610590091e293d7e82b90248d2f081c62245ff8d2e328a2fbc5f70bfe1bc27a4c31d1941036606c8f5f24d93cfe1e090a51889239e8668c9e919717d4a7f48a384e632ec01c84471129224e2ec8273041607943ce87d720a11b06219843d19664114657409b82fa006404487510fce001c423827104ce3294654809b188a1b048d1488f86c6027c65146c18ba617f44498cae8b1305f400c80890002000c069877b1f9a468c3f885d3112632bc2fe8cbb04db10cc13a8fde8037006c01f8089040e0b5481d8fed231a09b465b817302fa328c64f900f2bfe41d465a455784ee1b021e1c2032a05079e04484551962102c216846283c309f47fa416d822e3f9a085c52b2af9023e13794ac810f489c1d04039811e311408a8ca3007232dc0ca81e68073023c622806d007203b40194039811e311408a8ca30072232c64f4039810e32cc218808f188a04546518089021632bc01c8ca500ea05b40c68cab04e20b740f085d307660de42598cb100823f3a0b6c039194a023c622816d04ca188a0b6cca1007a459c0438cb30862022401c8ca502da0b647e3408f811e021c659810b195e07761e6961c811f021c659808f086258a2047c08f19460774622836d0c45078601c8ca5010e32cc04481e102da09c416e95cf1e2907860858caf008257920eec08f1946021c6598089007232940ee803d0002001c650818b031a327c65580f5257e42d20eec087196602240ee8039194a05b40f08cb9041640d41388cab0322063480a8c9f194200b43a88771210107860478ca3010e32cc044810b195e00e465281e1197617a41b88cad078609c413582651956329c6548195202a557465b92330816162481043c3810e32cc04481dd007232940b6903683c3021c6598089021632bc01c8ca5003605b4b1082731fbe1d4c919961c811f021c6598089007232940b6808f030a061c6228c9f111e32aa044c089011a3d220eec5d303ba311408a8ca3021632bc0438cb30072329403a806d07660de41b8837b096632c42118033008245c407680dd193e4914655818d032a328429c8cb70a3e2baa0eec10b195e00e4652816d03ba0de41b88cb1195a010400882072049077601c8ca504e207840ee8cab202a3efc7b2410b807232941e18c9f032232ac138808719660614651808d021631141e0842f0aae1dde103922e8aaf021c65983c3193e0614651808d085e062c650803d02da00e4652801b032232ac1388193196e16240858c4507823cfc350806b106e174c2ed8cb90aae18ec28f81ff196240941b980111959042e1e18c9f02160464451410b810e32cc1e18c9f030a328c0c98cb70b1232d42d2810b077a12d447380dd1609042e65a83c30216327a1e1c087196610bc01c8ca502da1ddc651808d078612fc65b8195031e32ac650916704e2))) (q (ReplayFast.packedGroup 6 0xe40148b39196d00a600f8cb30036141c622803900520f1c1e28cb900be32d465d8061201205d40bf8ca3193e045c071406184d210d4020808b0a0e311400b80391fbe3f6c04288a10752327c41995f8805310d4020801f1966006c0458507188a00a465c805f197609a403082df010b174c8cc40618a0e311401c9009030205fc6558c9f026a038c3a880ed005900a600d803900f2111c65d85d70d4e575c42f8628803f006c1458507188a00e400f8cb904220f6403c8029040a32bcaed8cbb08a611340fe8cb719620b4c804885d097e036493680030fe21d6420540298a0e311465c83d900361ab41088455051600e40308caf0bfa113c22483b119761b2c65b8cb1133207c407580291fc101862e9842b0a0e31141ec801b0d5a022c01c95db1976114c2268cb7196240ac7ed87f110161d64afb89251ab6160c65180ed037d007e00d9225195e46642e985eb1976141cae98c44803732a400f8cb900c2006c0428ca4805305fc64f401b8a0e31141038089196632a40148507188a00e413b8ca71fae1e547e1879f0ea2087403c827d04f632ec6558433003508760e1821d1952018403b844908a232c465d877f011d09de10e8089196632a4030801f1972141c622803920720ac494784490d4232b46588011079a41aa10ecca9003e1762044cca9003e32e411180888437168c65140898072007c65c8061088602146529039194e070c363805f197600a4157824701121e543cf808f2bc9022628386371889021610e82790bdd018600f8cb901121b1c0308ca5043a54d2030c01f19720224363821b195e141c6228085196209dc65683bb195e007c65c808900be32ec2ff806084ef106423c4085995e007c044805f197610f465c86c7043600a42838c450d2e0214651877707461fa4030879f03fe0ad41578277048e329c0e1808e80c310f43a581c300c11dde2838c45078a11f42cf8cb48d2f010400f808900be32ec1398caf087a32e4363821b0052141c62280390bfe48bc1e2847d196a07142cf8cb7194605d478a905105a657e231bc2071fad02266578cb3085e141c62283c10112086c01480392066329431b87770d2e329a3bbc27704ae0aca34bc26b0eed0ac613b82b08c6f086c01c9033194a32cc657801f1972141c62286bb197609cc1038507188a0224af645ff8a0e1a5a10dc01f0bb201dc10d8cb88bb3088c65c440b87823daa014c01f1972088c014402b88aa0f34205906b1ed619c43a887e107d900a60148ca5003e32e48068cbb0bbe32bc1bc802b196645f4130c371084d00ae00f8cb9005609dc10dc6c5056905b6b058ca28057022400f8cb9201a32ec0148ca50bbe32bc2e983791962141c6228ca72c3a190c22a843900220f3420587e52b8216f431b40298ba6468a00fc01f0ba63d0c00f80390bb2176c65d8caf04fa418a00fc507188a084c10d8cbb0c1a141c6228039005200ac652860504e6007c81c8079194e05b413d8fd719561e647e187d5106e1d44130802d01da1e5c64f817d05ba585c7b242618a0e587c622402b8052086c65d860d007240cc21583ad195e51ec4498cb3088211141308cb1196e00ac95c435d81da038a015c507188a0d743f8875900820f1c13c80390e1607c480488e705be00ac04280ed0bfd224e2838c45078e4ae43859013195a1e4c00887f10eb23daa014cf43043632ec2838c45007209cc00f903900f2329c0b68fd71f861d440148caf087a1df2014c507188a587c2838c4520ae00a200fc2730a0e311401c80770856007c3be8caf208a113c2248cb3196e32c435283d92bc6224c0bd8181038632846558ca7063a38aa3bec3c7245d007e2838c4500721df444b801f0fde03b47dc908901c5086e2838c45007204dc13e8cb300f202242158451089a114c6578cb1196e40ac02087ef1fb63ee479f8fbf234632948c68fd7043632ac653868d1c560c7418c925a9f7f141c622820b1e87468c6524f3f807204dc6598507188a11346588451195e40ac3f887590fde3ee47ed804108a632dc21583d9011209f4348821b194a17ec4738fb50051239e2838c450006004465692b920260b4c17288e68437141c6228039231a086c65582d306b5240eb078caa8c4748c464f4087885e03e41de80868a0f141c31148e582823282043c1710972021a3c9c42f076a0e8a08accaf194a099400e8089085601c401c95f1197611342298cb1196e010479f811512061dac4238fdf0bb63ee43a88fdb19720e84afc82d31f7e3d0c6224115807205d40bf8ca3193e04543c98c4524da1fbc3f88fb90eb200b47df80ed11c940660ba8ca2840b32a42248cb1089e32dc2288cbb03fa40241028fe187b23f82804c17f030258427f0c017008209a421593510f870dc48b8442da34632a48ae8cb507ae02241b88379195a32c421687c303fe469ca348ca719761aa4ae047c386e232b400883791962457465a83d7089e0224014906b0d5232ec14387c29f6b084c65c85eb23453e0e8588cb69abf00e425984b92c1e327a07ec20304ca022c01c87531fda00b41e180ed01fa239616980e2914b32e42f48cba90c332b400883d7040640548044827993e05f481847c38eb220443a887e1085a0dc46569171002241ac82083ed0d4253b465d4557878a0f448bd405f80be11542ab8627a2de57d22abcca9088e) (q (ReplayFast.packedGroup 6 0x41743be8cad07823f0c0318cb922de1d444f98ca280bf007c657803901d603940f580ed05a6006c03d8507188a028c65983c1005632ac1738ca5040e00b43a88fc30382434400d807100de177c65d8737097900ae447801a803f00e407580e503d603b400d8507188a007c0e28371005602941f595e4805700e407280ed01d6006c03d80710a0e311405192c11952225413389031949007e01c80e50036141c00f916f0259007e01c80e50036141c00f802b1951007e00f8cbb0a0e311465a83d708aa00e407280ed003601ec038828b014a06dc106802d0eb2204402f8585196e15fc39b95de80bf0dc4656837903cd007e65a805f003e32a202fc5070072039400d802b813e04b200fc507188a0f5c22a803901d60394076801b00e20a2c05281b7213e161465b857f0e0e0d8465582e32159006e2838c450072006c0308caf00be32cc099801f089e114465b8cbb02ea05fc6518c9f005602140e28cb507ae161484f408582660184657801f089e32dc0bf81e1193d00ae0998061195e007c2278cb702fe327c2838c45007203b408680e509aa32d200fc507188a007c65281330056327c0be8cab007245a465380d90ea23f0c3b9402b8116017c659808500c232bc00d801f194a09942838c45040600e407582d301b21d447e1903b03c607a4653800506f20dc403c8cb1195a0a0c0158cba81b3017c6598061195e141c622801b003e329410180d88117017c6598061195e141c622801b003e3294101808b007206046559169194e08142e98fd71f861d4410d84d5196a043483a421b80c232bc1028133193e05fc65b84d7099a5852102c181195604cc02f8cb300c232bc2838c450036007c65281e1193e05fc65b84cd196a0dc443041e180be32cc0428061195e007c652801b0116141c62284d509be32d465b83d70b0a0de407e8cb110161f0c231418182660184657817d0302188a099c05f196602140308caf0036007c65282650a0e3114101808b007204cc65381e1195a00441e680cf204a1d4402080091f8632c40f1844922d20b5465541e180c219ca099c05f196602140308caf0036007c65282650a0e3114101808b002e00fc7ef875301b35874067c011079a3daa02fc05f00c232bc2218507188a006c00f8ca50406022c01c820503c245a46538371195a004406c87fd0ea63fb401280cf207503660308caf088604cc2e9954f01b232c465d8039040a07848b48ca70c8602141f6840520f2087465b81750435087626f859b249508460b88ca2826703646588cbb00c232bc2218039040a07848b48ca70c86007c65281c3010a006c1328507188a080c7eb87950f3a1e7c3fd87d7046619d418586a108f210141f7851d026611ca102c0d9196201040308caf0886021400d801f194a09942838c450406022c01c821124b2081481042118036007c65282650116036465880410a0e311400b808500c232bc1018f5f0072174c1b8954f0aae32b465a801109aa3ecc64f80ed01ea3f9c6514205810a006c00f8ca504ca141c62282030116005c01c8f231e2a001416982dd1f660d7464f41e19956110c01c817d030205cc64f8cb71946137c7a6859b20b504d6283810d1889036603095e8810b01846578085197610e4af24085826a32dc00d801f194a09940458507188a080c04280d9104e3d5465541358036007c65282650116141c6228203010a03644138cab007210c421f8437196632ec65882891fa103660308caf01b2404465b40d9ac2e32ec0428c9f00ce0184657801b0116141c26680d919660494af3917e81b30184b04408580c232bc01c80d9010a039206cc061195e00e40f580eb010b137c117406180720184033808501b212cc07281eb01d5018600f8ca500c232cc08a801b04ca141c6228203011600e491783c5196a04d40f082d3040a327c07580e309a2045c80c8cb6840b078400f8fc4819f0b4c01c80ed019e58120f0c01f194a018465981150a0e311400d820304ca07a43ce87d70fe204d4045805f197648bc1dd8cad078a32d401c95910752328c25981c5193e05fc65b8f4d0d4219da0e2c11701c904d600f8ca500c232cc08a801b04ca141c6228203011600e404280d9096603ac07282d301da417208ac5df0111036608a8435087632c406c8cb6822b0184659801b003e3294132808b214a022206cc061196611142838c4501b20eec0e287b308ed03660308cb30036007c65282650a0e3114101808b25ca022602f8cba810b006c00f8ca50a0e0782030c39d0036007c6528507188a080c01c95ef022a32ec03092d7194d018600f8ca50a0e311400d820304ca10bc04583c1245e176c65c85d32bde32ec1ce811500c232ac14480850112428464f408982fe32dc35b9082810b007c65281c3007e10bc2838c450782006c13282030116005c01c88471fbe1fac3a88fed096600b40f180ed01a20212030c01f194a070c01f842f0a0e31141e0801b04ca080c0458017007201844238fdf0fd61d447f684b3005a078c07682dd010b039464f4061885e141c62283c10036007c65282650406022c01c817d193e01840f1879d1f861d4401680ed01ca12cc83b4061803e0b5465240299fb61e4a00fc01f050a32ac1b0801a803f006c2838c450072007c6598fd119620184657820d0051018600f8cb30072410a014c01f1966) (ReplayFast.packedGroup 6 0x32940008021002e0b841748027195e006c8b78009193e01bc2838c45202632b41e687930ede174c1d08cb503ee12ccae890ab1975009e00d916f0012327c0bf8cb702ee32842838c45085a42ec2fb4017803645bc0cc800300821d64408875710be1ed40048c9f02fe007c0028ca500020084654807b00de141c6228beb17da3ec40fe82190ba632e435683d90c4a57dc770829d08ca19ac1b3854523ad000e00f8005194a00040108ca90012327c00d807b0a0e311400b8fb3000600447e38cad05a6022a000c009193e006c03d806f0a0e311401c803f007a018c0008007194e3284012831d0ea21dc483680d2800b141c6228009193e03ec0138ca90bfe007c0048c9f003601bc2838c45007200ac002817702fe05c46508cb7194645bc02087511f86017c65795ef197640b439b82d306b240ec7fa405f8036002464f8171194645bc0bf8cb70bfe007c2838c4500be0dc4656900f0d5a1aa4452901480bf006c0048c9f02e2328c8b7850703ba3112020c01b0012327c0b88ca322de01ec2838c45246600b465695d90ce500160138ca90bfe002464f801b00f601c42838c45002e211c7ef8fb31f961d447f68005096600b40f2839f0ba63d8a015c009193e006c03d8507188a00fc01e8063194e328493b879a804f002464f801b00f6141c622809f194605c43e940218012327c00d809f194605c40518cb300f6141c6228017108e3ecc3a8801100be00b200fc009193e006c03d8507188a005c655817d004232a4051809f1966328c07a8027194a0b74304820b003e32e2013c0211952009c95c4021804e021400d807b0a0e311400b8009193e32ac0be80411fbe3fb44238751004e00ac65680cf194a0b7430483c300c200842058672819f009c0048c9f195605f42838c45002e006c03d8041108e1d440158cad0117006c0378507188a07f40fa85d306e60dc46588219195e3c4c65c402b8a0e3114008802a8083009c6558009193e141c62280410002001c6588373195a021401587510ee203ec85c4085803601bc2838c4503fe080c0fa8ca48057006c03d8507188a00e4067802522de05b2013ccab00560104658950d0056001c00082d30012327c0be801b00f6141c62280851952028c04f8cb319460f3407a91a5004d021601580070012327c0be801b010a45bc3bc408585a6002464f8507188a02143b880fb01a502162838c450ea208340674061803632cc8b780a325dd00ae0048c9f02fa141c62282d300561d14654401f803e211c7e38751000648cc013805f995a0f04339401f8036028c6598009193e01ec2838c45007e001c65380d3251e3d7465687552465002600d8507188a017c04f8ca3020e04240308fc30036017c0518cb3003e01ec038806f0a0e311404282d30e1a022c65280fd03fe0a9481d80d9194e0b14004827304e232ec65592ed06921bc481e84db195d00260458ca500c23f0c04282d301fa07fc81d8ca70036017c06c801f0e1a042404f8ca300f6141c622801703c6002442392cd02de3d2207ec08b194a141c622820701f9042600d960d00bd03f604280d9003e037c7ce90b681b3022c65280611f860214169903b194e38ac02f408b810a006c02f809f1e9d0216042808b1949021601c80e30036017c04f801f0a0e021403087e70036017c04f8ca3014632cc00f84b300f6141c62283c1085e465493683a7197632c42e985db19725574653826b242a05d47c1408ba572017a042c12d09aa32ba030c01b00be027c65180a31966007c03d8507188a00e43a88061194a021465a84d5195e0f040458ffb2c1607fc016408b8036017c04f8ca300c222dc6524085803e006c2838c4500be018465291a30e121d4404f8ca3014632cc03d8109246632b43d892b880c31d442838c45040e006c02f809f1946028c659801f00f6141c6228061196a135465783c1020e00b2030c3d7021200b202fc01f00c232bc26a8cb50a0e311402f83d7010a32ca02fc01f00c232bc26f8cb709aa32d42838c451952017c652801b00f603f44058085196610c42c2846306e245c4af240859952006c05095cc80c3017c652801f096602143a887e700c2022c08a83a48117007c25980850ea21f9c0308cb3085e0e82030c0850ea2017c652801f0966141c62283c1078a32cc65a811509a2018465b40858a0e3114654805f194a080c00d807b0072021407180ed005a0f0431340858a0e3114654805f194a080c00f84b3003601ec1698085196e134465a83c5026a00b2042c2650a0e3114101801b087602140ba8ca322de57641e190770f39021600d807b0a0e311400b9051022a32cc1e087eb0002102a02fcca900be00e441980e280bf007c00d806f01be017c65783af03f9017e00f80df01da006c03d806f0a0e311402f875103ea07fc10c92890059017e3f3801f01be12cc02f8cb7003601bc7ec806188761f9c1d4405f803e12cc00d806f0a0e42c48b795d903fa10bc2e983a6803f00e4075805f1952007c4198ca4803f017c654801f195e00e407580e503d603b4169801b00f601c42838c45002e076c101826500c2177c08a8cbb196602941e081b7038a06c401680fd0ea23f0c0e081e30afe002439b87071fbe32ac966817911c9018602f8ca904ca141c6228203003e32bc01c80eb01ca07ac07682d3003601ec861922f03d2)))) (q (q (ReplayFast.packedGroup 6 0x1ea62de87a8884316f421044bb814612ea108c709042122de12d81d4914b044406248a38b6e559a079c50b2ac9035607980d49143062c0a34897866a2ed2443c6f5110d225637b934891271c4c49d457d889615f2447c65d26e5219e32e93a490c3151c983485f8cce292a42ec65d27711e0e19b878290ab0cd49e948378a964cd2320c2c30c8120ce33492da904f152455347fd8dee51223fdc5431f351fae2c1943a8fcf197443347e58a7a29323f0c37106f612ba3e1c0932501078e29681e28f6b01fcad347b38dce4af20e2c1c518c20f141de83b7190d07160e287b307a20f2464647b39d820f5c64241c5838a3b0a3d2c1a511891e8638a90648a43030408243578b1a0d5c290479f8ad64ac41bc90f48f3b0cfc33790d68f371514ad84799a88a3c5a3cbc5a90116183c49b821c801b16a42d7800c8f2b22347f4923a8eff1fc43c942718cca09c23bec6f521f11de605f812c8eef143c7c847759a4a0c8a3b9c707278a0b141a4937c8ee3150409891468d37114c34d42058dea08123b7c33711111d6637986110b5219a47ab954c8eaf1c2cad2475587324f423a9c61903be38f23a8c38d090602cc8f441c5838a3b923a7c5fd1e360c823a5c0b729751d1605b854b02a51b8e5ee8be50ce22f8a36ac3f7072a109a25dc44709751b1e1fd86c18cae1954375872b0a611a5e2b885350a62063437387388ceb14d429881410dce1bac531873922b21962339c33d008a1534ada46378d0e4312314c70705e255ec17a46278de61bd457d46258cae1944141869c8b3f167c7e046238c2e4f92304c2bd065a0b322ffc2f31f5e0bd22fec28503f917ee0c6835a8bdf04c4198819d06823ea4876923a8bb3034460045d787d2094c322459b826248ea2c7c56b26f116262b592028aaf19bc35491e10e7114962b58507891e441a26fc87b10b24f7a26dc54309fe0e2c24b44d780c61bac88944d5845a4d2a045c4f3011512f62dd865688e7514457f8389166503a626880e8889f16a437d86e2889314ec27c85511f9110de32e941488631c4498240618b66018c8fd825b00c107ee2f581fa885b1bec40f88550da910ae19a832b1235106e37a9138883333046cb440b8126016a1f7c7152a3d0d4e0c381bd00de0d4a1f5c22d01e90f0e1c693a4876303049ea43a18c8e46e4189435daae64132174c331220a3ea2173c70903e23eb406f86ef2c250b8e2c793550a410b761a08f1d0e9e0dba002c005254a0b745ea42df95260bec51d42dd8b7a4a948bb42b1847a090c1418764853b0c7429542778a4a171a138c45d0d5d08ce32e91b2845f036c1629362843b0e34942421b81be14342489612842316e41d7860084170b044e142058a9602cc87c42038aea2b120f5ca19141211744f541e9889646020f3c551233507960f28d190206316a0f2c0f101f631320f1c18f27610786162814683bb1b9c37782f2838b31841e68c8e8383068c606932883072fbc5f893708303198c30785a90d5e478c2e2416d8a7e197c1f490e3239104d61bb86508267028c7a5412598ba1e8208ac73b01910426244956c820b142c88b40fd867a19b4022854d1e5503d632d8a66810b0b1404240d98cde542a067c3850b99026e28c84aa8117120c1c68549093902269f68122810b43ec9c294cb2835019e11c865680c70fec32b406180aa01bc04b847f047d017e4a4854b0a8e2dca020c48d23a500e67d580a106e61092016d429188e2dca015c41f084e009e04b8054804b060c11e911d1f39008638986f52825007e37686e505e1006e33386710b5a1e9200bcd1b01fe043408240118a3e1dd2004c41b2275001658f92971655000e34a869d089a195a000c00305a6004465292b90a0e001400080090035000e28380050002006c00180099952029413480888007004465280010a0e31148d1800319560024653826f19764ae410a85fb05c2005a004c00319560044652821504ae48a2001c01b014632cc0088ca50006002464f8507188a001465180f5000201a4032807b04ea162465d80250ea2026c9244011800a0004138826b1956329c0088ca102d6461a008c009193e0b64000826b194e006c4518cb304ca32a40018507188a001465180f500f642047f58f5d00221d54656802d251e0f6465c40038a0e311481a80010a0e31140018cab04ce09d46548fb519750016000801b013e32a41328267194a32ac00f8003800a000a00fc0010036027c65482671956098c653826919760994652806900ca002464f8507188a007c65780210ea257f42598d5f097e32d48558cb68043006c8b78507188a027c654801f195e0f040048c9f00f642d200fc00104ce32ac1318ca704d232ec1328ca51e4a0b8417490ac8003002464f801b00f6141c622800100ce007c013916e803f0004283802b0036029400f8cb1004257a200fc009193e141c21c8437003d00ae00080670012327c00d807b0a0e31140518cb3004f463c0108caf0a0e31142188433196e32ec2fe842c8043002464f801b0a0e10bc21e843b196645bc00fccbb024a32da002c01b00de07fc0fb870b0a0e311417080208003141c622801f000a329400081ff00060b841748021841a32a400bd0130d8232b2001c1ff1f6100060048c9f0a0e311407d8009193e000c108800300821d443f38009193e05fc65b801f000a) (q (ReplayFast.packedGroup 6 0x1940768f288ec33a4c6f78cf3077a3e2206bc081042e00d40379073006e07d47e18ce500ca1c2c2e980ed05a602747a282690ec212e406b83bd076e3a042e78f128ec309a40408217006a01bc839803703ea3f0c67282470bce1c2c169809d00e201b47a29623203a1d84170957d1fb2277c3c78e8d06ea0e8c2118349063a1604008478f842e00d40379073006e07d47e185e70e1655f41708f45203a047c168837f07460d245dd476184d209d46738de51cf2432408f8d3a8103085c01b824700ca3d14040827504d21d843c79551023239e23c7c217006a01bc839803703ea3f0c2f3870b01da3d14b11901d1b0a35f46b28cbf023e0b84abe8d1513be123400981510a22160c3c74761810209a413a8217006a01bc839803703ea3f0c672824700d2179c38585d301da02747a29623203a13c43b08d7d1b062034170957d077a3a341ba83a308320c74041476184d209d40328217006e03b401a809d1e8a588c80e95510222339c73b8de51a76162c00981510f1d020610b8f452c4602046c48def2aa20d8c73e4081842e00dc12380692c46099c69c80812aa20db46fd40819a6a085c01a806f20e607d47e185e70e16174c04e807b2c4640746d98cc91b260ef4170957d1d1a0dd46d584190ec202046cf4d3982320db46b84d359b6e554475e4ce5848e085c01b81f505a63d14b11901d1f3633946bb8d7b0232388c1b68e9899cb339413782691bbe338472990c9023e34d2672ccf304c639c46728de3023e432469c4cf39d3233cc6f7811f219235126bdcf451aee35ea7cdc217006a01bc83981f50ba600dc0768f451f3635dc7fa8d7b9af6098c6c44ff589e2085c01a806f20e6179c0fa870b013a01c40369623006e0b9406f8fd90de2392e653848d0b4a313a6bbcf4504ea09bc1348d772aa2392a7cdc06900ca3ca616984b92c4d393e7948e8b04de393a794c26304d239a23b1c0a92af9035e7cd80d6897f05fc25f962b0ec53b1e0b8817d1be91d2601e87489d1b0dfc3784dcb9d8e103c68344079c0e103c66e43a38ca20e8a054cf291fb2050a046c433003200f40bb80a91e463f1c0468de880233a247418e951d1a3a3c6e584070021203e233880f0ced34263c987e91fb61d744058ef92a62342233bc43304d21aa433b43a5874a3baa7f6c70d09d6493c37789de8b0b12dc2c28b909fd70a4414c8a189fcf1bcc37a8b7a9fc315241c695869f6b3ed46f74fdf95420bfc4d34fdd803a10f47ee4fcb8e16368616082f2994f3f2c2bc480d9b0635942c58d848f230cc465343a39a4e097a041c3a30106023465e43a38ec2118c405880d1fb61e441d187b51b2a330c0408da09fb3124c3784da99556369617f89b0998b2ac41a08ae29983245417f894292e7075c2d8897290230dfc8b2441999821064662840f1b511d863af87611fb620441d184631b4a162c6b440f982e203e40694fd7a19234fa7e5c73d0b013f163568dc7841e26da3dace891bd2371c675858b0f693f0e38585b90c013efe5588fb985fe26da7dac0871d153ece7d984b906ca3a1a7d9cd8f09723aaa7d6c9b7052e262a7d4cd83219233b2233c4330d52119a7cdc43d2c593e2649284b92c593e0e0888fff01c93dae2d98c47988e18927b2c067089a43aa7b1c665071229127afc02f036e02927a7c90f060a2a1a7a4c71515cd09ae5e38b9d09e62e1a118c519279d070e0e1826b0461312e07d80f118952a9611c825e84834bac12082f0953f087c2f8803500de07da548ca91154a0e7c54f4b098aa22c220abc15721e9398676e8e610c863b2a0fac03500de07d27a1c48f09d13cfe59684f5173d3cae2dd84010cb13c9654e88dd09ee2a82791c43326a11a9e78186a71d1d3c565ee8be50c1e2f5a789c1d704fe3b861609012807f00fc1318fde9d832c6c27d88e89c7b08e4a854d978f9e151c8824d4d8a920e346a6821c9abf0cdcad64d5b91ea2c1c2828b909a431ba437686029a3f01542124d1d9a3a2d543368a0e9a3b19ac33489ea9a372714507866117a120f635d950a87bb13d47b7950507b910b6216883d0b193466332888c997718442d4954c997342b43054cb789f2121c2a8901e996b0f8c5024cb38b520e2c4434cb18cc6476a3c2c19f0a021e12657c13117d932b6379866307dd32ae37994369953117c51d4ca7890a04c438a802121f2161c1744ca58cc61dba651c45d0d6932861b884a8993f0f8c31b4c8f8b661bc2630c45f265131765c580b7131101f603e894a98b7348468f83651a39313648a8299130d311e34590c4988b152c09884851f1248ea3d9c1dd050a1eca03ec0b71585003e03e800e981b186c4c340b5981a02d405980b114b1303647888c7016e236a600ca2d060a23825f7d36114e12fb61a0923a97d7552c41f86f5070e116427f841b0b2605448fb4bb5834654ba59cd2ff150d2cce49e8305118d2b164d8830314f525d6a9b842891ff123c2b592af0e0a42f427447a58f4a25d40ce88fe954f2f1c0d1898694cf4c5c5e144d1a402134485e914894ab04bc8854a4d920a0c1453d4a4b8e762ac24f9c6ff156526661f48bb0918b121c5e788c49293154422e816c8f6b05bc3da493b8cce29523a2c33b0e891d8e21d8762810f0234043492581f2571a48dc543273d240e1df95be91cf0fdcacf48e58cc25382462c53f2391) (ReplayFast.packedGroup 6 0x39d2040c001042e00d4037907303ea3f0c2f3870b013a01c403696231ad20b94040408d8016000410b901d03ea00d403790730e163f0c131809d02e602346ca95511d3d02361e4840f08522bc2034c001042e07d401b8f45006a01bc839870b1f86098c2e9807b2c4604446ca8d691b020f2400ac58b101d002e01d8001042e07d401b8f45006a01bc839870b1f86179c131806501da0b4c03d96230032002c7088de91bfa10cc35483c9081e00542329027011a20240be8dbd0eba37cc02482e12afa0524054400b8002085c7a280652c46002c1b68fb48017085c80e803500f607d4169803701da01947a2806f20e61c2c7e182630b0a00042c58171019a006401d84331f8e1d24423876b00161d6c3c688070f4641ec0a480691a9634fc1e4846680d3085c0fa8f45006a01bc839870b1f86179c131808f00d2091c77c836d1cfd023e00084f1042e07d401a806f20e61c2c7e18263011e24d4065408f842e00dc00084f1006a01bc83981f51f86179c38580ed1e8a588c80e82c11f961d8c06b8dc50f6a375c125808e8003085c01b8f452c4603bc000811f1d1205361b68e0a80031324077814d042e40740fa80371e8a00d403790730e163f0c131806501da0b4c04e807b2c4650e49e8817719a6341c675800102e254f435480a711763f1a0bbc4c901de05340328217006a01bc839803703ea3f0c2f3870b01da0b4c03d9623007619dc6958e11014e10cc7e3817702fa05fc6de8df3053a383233bc4c901de053400c8217203a07d401b8f45006a01bc839870b1f86179c131806501da0b4c03d81710b0a355c6a58d3f0866103c00a8767048e092c0348d368b0b05c401d80a721963f1c2198dca899303bc0a68217006a01bc839803703ea3f0c2f382d3013a3d14b11901d1d0e340c7728e09023e35448648247049601a473140ef842e00d4037907303ea3f0c80e96231e8a0274385826301de1324676836d19a9132610b803500de41cc01b81f51f86588c7a2807b013a0b4c38585e700ca098c0a680ef072203b401d84c91a5a3874053843d1f8e05dc0bf8ec71b7e386414ec2e12afa0a747ec89df0ec1132601d8217006e03b40fa82d3006a027403d8f4502e20db47498d41087a57121c8c11f04d33a3c1b68e1684c7173c77081d681df05340328217006a01bc839803703ea174c03d8f452c464074131839104d21e4c3f687ef1eba20e4077811f06da335a077c5d305a60004077867719b909a61c88217203a07d401b96231e8a00d403d806f20e6174c032814d04c610bc07682d319fa34046688269023e1aa49e888bb0b090e4610b901d03ea00dcb118f45006a01ec03790730ba601940a68263085e3f0c2f3870b01da0b4c01d82670722047c2c28d29014e3f1c0bb817d02fe36ec6f88e0305c255f414e84c91fb21d86295939b26cd1616217801902e21db47e387d7014e19dc6a74391885e006476c8e0102e257aa134c14d019a019410b803500de41cc01b81f51f86179c38580ed05a601ecb1181d728720b047d38fcb023e1d8c7008dd302e21d22133c79307221fa42de875d03aa091c77c426384c6047c74c8ded19de3a0c0b8803b076a3f72131c0ed05a650e42de82630002333c674877f01dd098e217803b0722379c69e81712b89053610b803500de41cc01b81f51f86174c04e8f452c464074131814d04ce359465f8d831b0a047ca1c8d150b9e05446bf907d21a61e4a133c217006a01bc839803703ea3f0c131814d0ba6027480e8267023e50e42de85cf04d236cc6648d9f0723103c00a83b50f261f8c1c84269842e00d40a6809d2c4609a41b68d6a84d3098c10b803500de41cc01b81f51f86099c08f94390b9e4f440a696230d5209a459583b51ace0d8c6c54269842e00d40379073006e07d47e1811f2872173c9e8814d0bce1c2c04e901d2afa10a41bf841916c5099e0a682172c460db46b642639e8a085c01b82631b0204647444263842e588c0a6836d1ad1053610b80371e8a588caa8811911ed019610b803500de41cc01b81f51f86179c1698f452c4640740328e4f00d2091c0a6826904c6554408c8ead04ce3a22134c3a304d2341c7788e112192047c6ab43a39d1237a4675811f1fad05367a280651c9e085c01a806f20e607d47e185e700d21c2c04e807100da588c80e84f1029a03347f680d31a4e0e8c06b8401194e16942c2827504d239d22c2ceeb0b0a3bca131cda704d236020a6cf4500ca393c10b803500de41cc0fa8fc30bce01a4385809d00e201b4b11901d01a60e8c06b808105ca369c13a8d8c810313c404040d7842e07d401a806f20e61c2c1708e8c81a713c4038806d058a02067ec86f113be392a032c217006a01bc83981f51f86179c03280d300d23e6c7a28217006e35dc6bd81190101034e10b803500de41cc01b81f51f86179c385806525e20b047ec8fa72baa173c076809d00da3d14b11901d019a3f2c0a180691f36034c13782691b8633847288ddf1c9a053480b907c81a7020408f8f9681033a641318e7080d3085c01a81f525e20b04aea806f20e61c2c7b98e8d221101960348065042e00d40379073006e07d47e185d301da0b4c04e8f452c464074123808101ae1d843c7880d06da388c08f94391a66173c0538e0701a61dfe3bf877a901b3c0c70e8d11023e43246ae478f80d2))) (q (q (ReplayFast.packedGroup 6 0x5f611d817c8e4f15ac87a870513ea0314161921a8d831ab424587670ed614dc35687670b76162c245876b0e4e1bc418f86c08e4f1ab43b5872721e91dae20086ac8ecf1c445934763ab1a2c023b0c50b22691d7e34395008993162c1a683491faa132239ad3471f32453233ac5bb1fb113262c5834d06921ab438889e314760b0c16884c9164e124c2dd84010de21cd433a4749a35221e2356c71316251aae0268aa48cef3b046ad461f845603622fcc0d11805162e38a8ab88b0f014c1ba837f084d1616a77816a8a571c4c79b44c993c628ec05e84b991d20c0454944b5814640ca24dc3bb1c6911c62d6849a88cf317c0838d6e88cb03ec07b8c6288c7120c3be40f981f20b4221dc65f239510e61988770885f0cc46224205890a081220cc38b0b524cdc207c937258d101e2d48483110d0ea6338893a874f196c79943a58ce22a0a14ec8190cc6183c14e43a38b8246aa1c8c6690b5252fa172c32b17d90a762d491b484cf19745a542638cb619c43574217a48e1bac88341f58b52183c2e241af8472443419286ed058a06547ea90ea83531bcc9b6417d8de20c7c11e41778ade4a320b9c17302ee2f3430f8b2282ef18643098b1e82e7266c4d88611136505be11e865281a7034c64b94c91dd105363718ebe82171bb4374860713fe51ea07cc6ef095503be10c959881af194432b82830479034e92f89031921029e235847100f1023e8d392cc811b19948ee40879d7e3acc3218e5a810748148a19254810314340d740658e762eea025c6a50d5a3a6200acae30c362ae2008cbd121fe2f7a005c7af11c9001e0038b2b2a9226da003cb5b253618744cd4001842e00d40fa806f20e6000454f83710e1625cc16090ac8003085c0fa803500de41cc38585d3006e03b4169809d00f601b47a29623203a00042f585f5001600541608fa71fb2277c3788143000e3f2c81b804b1f3a236419390131022047c211801100ca484c7b686a1048e02040a680870bf22c5425f8b091b5a106404140879dfe342476a408180760db47b34069877256f2032d09b2b05012e01a8fcb00da418201dced71dde0ed4780401180223612003c21703ea00540038036802b085c00a8019a8fa28ea00ac21703ea00d403790730002075c2f58973072e1c2c00a82c52025005610b901d1e8a00d404e806f20e600040e885eb12e653c40fa870b0bea1ec41c2824700160b4cb118015003200ec6878db12192386a01dc24705a600ec1b68fa8807737ac6e3820f0d560d9c1b089a514f237d404089a880330744123803701da0b4c01a807b00da01bc7a29623203a006401d8d6f1c1e336c053801300ca012c3af8fcd24e6487471290691bf1019620284092b76385200cc1d1048e00dc1698f452c46407400c803b877e3f141d18d8080330b4c00c90c906da33c200cc36d1b0d005610b901d1e8a00d40379073000207442f594f1006e002cb118015025e019400c811f007634c41b68d428033085c0fa803500de41cc38580011e8a17ac4b9800b2c460064710901306c60b8475d4065806a02747a29623006e0e44696836d1a8100ee0b183bf1996313469f4015842e00d40379073000217ac005901d1e8a074400a956f125a097a00ac03514b600dc0368f452c46407400a4019877e3f14744401591ee047c62d816b0281002e10b8035000201bc83985f50bd607d43859623006e13c400581d712e61ec47f689cb189e1cf45dd400b89e21c2c04e82c11fb2277c378848d189e169481b8fcb000f04447cb4001842e07d401a806f20e61c2c2e9803701da027403d807100da3d14b11901d1f86179c0328263000213c47fa8fed000e00641de800b007601a46bf80151acd02061708fd880d30ef43c982671fb632fc65e880b0b16119a01dccc904ce367a005c42f077a0b4c04384b9097e0e9c7ed880b0016118c01d8406801713c42c1800b19b2099c8c4403b88ce118c6f3840f199d006638585d301da0b4c03d80191ad637fc66a8e1d09720edc01d843d097e3f748c98e191d8e36fcabe80d30a5500662788fed0e16174c07682d300f601c403680690032034c04084b9124a1dec3f8808d087a0ea2046ced3076e0e92040c5d31b66331c6cc803b076e3f740b9816f1b1e042c6b1401989e2169400c84b508762c1445883b71f9e3662034c2d30b06161c00580199b5e3c1c68684b9087a00ec7e7400b89e20062003c21703ea00d400084f100de41cc7e18ff51fda1c2c131809d00e201b4b1180071c12002c2c185871dce00662bc9145189d002e10b8035013a001c77596231c123d14743806f20e607d47e185e7001610e476f80d706ca3aaa005c217006a01bc839803703ea3f0c0008ff5013a001c6d196231c1205c480e8d030076006403285e70e1603b4169807b1e8a3f3c42387490f1a37640d481491f660b843b14007842e00d4037907303ea3f0c0008ff5203a3d14385826300ca0b4c04e807b2c46002c6618cd31a0e33ac67d801902e2162ca9e83c908ce202c4038fcd108e001c07c400b842e00d40379073006e07d47e180011fea3d14385826300ca588c0058d950792103c6b48da700d200ec2c580810d523c8c455873f115102060768d811cfe0444207908b1a7d01a6005821703ea3d1401a806f20e61c2c7e1826300d250e49e8808102e602343548d812aa2) (ReplayFast.packedGroup 6 0x8e43634267960e1cf458f836b04ea099a1b5c5431635099e241873d0f46033458f8c4f0c4e00745958b1b049e28ec3ea87a9164e1e4c42e8267070a43e4055878e84cf099c42e883f10f20e14921845506d5093e00e83330e4646ac87c87af070a02ac3c789dd052e0bec12793bf15251f5600e87d513ba0cd49dd82970e4643e43ed87af0156225c0cc8f768fab08e487085bb0e5a43aa3d1c511189e1e8a3dac6690cc62bc23d1c475073615665958af30866156458d47938392001a3c6c33314751ab61c6894c819b1cec06646458cd6275a268c70509a223fa2e1c12f255d163e2a5854312a50e862d486fb26310c562d5830f845a0e82066cab9019a189c58f86ad1656198c580801d06561cf458d854310da2224391883f102e1ebc187854f0ad6313c58391d70b1a4d1c8a6923d033211544ab80ab070a05ac23f915100862c9c4ee822d21e50c3e1958663003a2c0458d85430e461ebc4468fe91112205c43687db0b7e2a4c2c78707062a27743228b07229a0c3c05586fb16461e3439c833f0b851e3614b86870dc323945934645891e14942988b2707c608b4985430f8e0e0cac00e86630a8622347f48889102e21b43ed914d01560c3c2e1d4530b86068c4ab430f8656198c24187230f5e0cfc39c866f10fa0e8c18788728b87514c0cc8f9702ca53f451d43159602150c2df8a930e0e0cac00e888d10c63fa444488170f1a2c1c2478525255e14c4593812f07c616ac322866f0e720cfc18a86e1093a127c1c285c28f1b007458085431112205c8a6923d01560e143c6878fa2a2490c0cc93968b8702ac1a785c30f1b1d8c7cb8a3a8b87014c8a892432686543c0b445bf865600744468fe9057e2fb478e812f04564abc29984d7160e12044df8b2687470e8c2df85c3110d1dee31e80071da11ab63568b008dbf0db489e46ad963e1cf43568b2a8d8346ac44486dd109a172a356cab906562a6c0668627003a198c444881715e610cc58d91ef01160f8c85f8b068b1f13c46278b810b1e511a2c5c0bd22a1156622e8ecc819b1cec06644c3809e27ba25bc5b71ff109b6446889914f23e14422838506ad03560059250819b2c045898ab904da0354313801d0a7a2c7c25b8011000e001432e832b11161eac5958559152603341f289dc819b07c429e832b003a1c8c3e08899104a1c0c3068485039244fc2c58d210c0a1cf41ce8b1b060a23a44e182f5160e313c06685510985162e34886930c12507c055876315ca45422acc2bf068246744ee82fb039228ea25bc26d15722c7c29e832b26a62c9a21ec6632a390f96116887284db2c4c58f826d04eb198c595426d84da1834296800484db14f42428627163e2ae400e826d0e0e0cac4458723109e1f4413a8b230b6e18dc343865307c608ac295854f0e720cfc18986df0b8d09d600e853d15720cac445884f229d09b629e801d04da0cac39187d115263c741159581164509b629e8485003a16a454982bf0dfa0cac799425980a605a2005c00b10a5035639d80d481070fa404140d595e62c045958b1301aa2ae458f92ab071a1524313801d065634644458863109e200c12c801107d24954352841284b30e349028b2681ab2bcc580826d04b203543138ab916261524097801d065605fe34385b7111a3e14a7d90d881ab2bcc313826d157210f412c8ab904da18cc00288a1025e0e6c58f838d1b3a05fc1c68b1116420354926417f871a152413a40d590a2206c4248f850a92121486c927f0a46128c1f284b702fe03543bd883b0ab2462c2c184751da114b6ab783790c6d10f657b8aff15f62bf4195853f003a0d7a13ac01d06862c8a12ccaf304b20de413a85b70d0e55bc31e870301dd09d6589853f04da189c00e8275156a2bfc57d8afd06560d7a13acb2b0c6600141cd8b1f071a14fc00e8ab90e7a11d4768845d06862c5a12cc2590c6e1954579801d04ea2adc5868af716222c3c43f854906870cac0d442758c6600141cd8b1f16020e34395834284b309d412c830c86bf4244445430d8b76035a12ccaf30c6e18cc002839b003a096455b8b0d15ee2c44587887f0a923a9c6ea830d0351096631b826d0c6600141cd8627163e14fc00e8259156a2bfc00e873d08ea2be4195845d1d6e0d8489e42598a7e0e347538ecb06861cf439584750ca23b442d38409043a33fc427825911160d7c74243439db63b2c28f8dd484eb1cb42dd865084db19943348b1c82fb444c1fd831d097905e611c93d700cd01aea608095056500f6229904e803b007459640298e9224ea00ec711164e007427880290b661b04356858b0e7a313c24787050ad64ac41bc90532b46019c0be401d8e7600a42d986ad0b16007438186872212542c3c9852906f21bc416295a0803b1e3c395878d0b161ab4014878f0e5e309c2b5915b186200742b8856f0e7a16cc38a91092a1630fc923852d047609d421e8475180a01e461c803d02f201ec136806b2bba1f54609834305a607f23c6c73d0d821ab428884c98ad61dfa014c6c10e7a1ab43c7856b189e00a2219cb011f7a2c7a014c73b0d821cf428886ad0e221e342e985b70d0e491c61f839b08ea30ac61c84330992309c13a90c50cf20de4437802918611e4e381868709921ce23c7c77f0d591e36002863318791dfe24995208edb16ec378476b858603123b3c5192675)) (q (ReplayFast.packedGroup 6 0x20961fc802a8beb20942fa895092731004033492b8a1e0ec2284c509215124962ae8f429207100432848b1818622c246cc05302cd22c63da84aa915706cc0b288a1024d22a6344868b00f1225e0058b2c8e4f08b4393487f834621be0228182907315442438f80901b08b499e41af8262121c0d7472787d2121c09889390a4d0b7e2a2919c84a70e1405584ac849f146489a41e787d2079a005c73b001506be12991c0819b2124431896880172cac406800b0a8e1cf458d400b963e002c0d78839049e033416f892b003a28ec181899b2af22c8c0d48385228a1dca0d7c727035e20e2393c83900161c9c066484789124caa41cc00b128a093c066801d163e1bcc41c8ab91656255c331873d1636068c2a38899111a20c47f4884705be28ec42e8b1302620ba4a7b94f301562c1c19f955f0002515a42ec48b228a0dccaba4847818244d4589813117da3e5c549483b870a3d6241ccb1f0de6002c59584b9283e198c38382c1157223a44ab819d060e266c0e489dd052e1cf40dd8b1b0a8e1e8419f82f305e242f497581f1000a18cc6f083111b8120962a0854d15d51f7633a87dc849f2c7c379824f09e2002c066801d12ae0cdc393850b0a1e3e3c16f8b2b0e0e0d2433192cd16362c1c51d81a3287e0c0c579899b261e07b42a3801d113221148eb91370a9e2c4c53190ef21e91c9ea0f84b905863e7438383490ee64f141798727297917d629f894c8b7f1c0c8e8424f819a17d4285873d00162514278801d163e1bcc4ab8ab916562c6c58386630346151ca1f952f265221b4579854f0aa21f6c589848b0b7e441c87a8a93164e0f8c383824f1501203e0608f968beb1cf4005894509e21464406941f019a1224382801d09722caca4482c1163e1bcc3318ab911d22c6c0ce83070a8e4ca4a97899b195a153c0e487db10f22774a29824f067e24ec86b82f10bea0012406c00b12ad202e343876489a315ac26847ed853e0a9403c46df80de3d1a2c2c7030d0e1ce22b9c57300f109d689a81778b0a05a208ecc9b01f636d2005cb2b02ee550400580cd023a1cf413a810f03c63e4c00e8b1f0de62c6c4ee8b0716260cd429d84870aa22224295884d07c618dc8bc8b2284eb2cac066811d017e09d436f47a38aa21f6236fc1772a820334005811d0e7a3e4c05f801d163e1bcc36f89bd15e62c6c583943f121a06642a8923916251b7e005811d035f3e3c06641779656033408e80bf00820334005811d017e05dc0d7827589e23e4425886e70dde404a0d7c0cd0e7a3e4c00e8b1f0de6198c5798b1b16262c1c22e855117624ff448683e9025e0ccc593910f147505de09e92d1237a05dc0d792e883c70fec8de411d80160334a05941e80171cf4066801d0f46153c13a8a211756078c58f941f16564e34331800b15e6243427893e080171cf43d1827503c62ae458f80cd283e123459580cd1f2602fc002860d1f2212bc1b8811d070a55bc4ee8011052e002c8b941e384ea1b7a08ed15100a63d3408e81e328b109d606680c30f46153c39e801d05a21bbc255804109e22c7c379827515722cac58d8af3065624323d1c73d019a1e8c5108bab0fda507c05f8b1f1656202c3068007000a4e3424681f1095e228c1c28011101a474c579480d803a47bc1f183e921ea2c4a405c7a30dbf2c7c5958663019a507c7c980bf1756288439e801d1016120424586df09e212c41c28b1b162614ec7ad46df94422cac3318a3b283e007436f87ef15722c6c5838b1313ba0af429d8551074221f496f852b164619bc59383e32189202ea0f80bf1f2213c48e986df803a2cac5798b1b0a8a117436f943e90131f849624807a79e43d20d5c12d025206ac07547f18d0e3cc23f7c05328bd1fb63d182de8fd30acc13d827d0e711e8e39e80cd018652ac7cb82d10dde1ba41b884ab06e643d43f4945f0f46033406182d11f2e0724026825d0c7a00d408581f918ca266a3f4c7d509de14623f1c32b066a273a3ebc06d00b11e8e061837300821e8c87a806d00b2517a044c22501111f56a5c89788f6b030ca5447a3818601041b98f9521ea051a3c9c6eb0dde32e23bdc87f16191d8e24183a08e8b0154211405b812a016a2c7c04519ad0dbe4328856819b1cec0668b0084cf16ec5b0417fa97a0bca066cb1f02fe1cf42c78267019a189c00e8b2b12ae2c6c33183372a961f6c1b78b810ef60cdc00e8b2b0cc61c8c3d781a30586225c4ee87df04720724593800726a50dbe00e8957066e198c44c87892a961f6c3b788170e46068c38293292a5e153c127836f14761d8c3a291c5025e4abc589436f8f5e068c19b8663003a0b0c44b89dd0fbe08e411591b3164d093e33786a90e720cfc1b7417f84ce03344fa873d02fe14f42a18b0a82ff2c7c39e80cd02fe099c5958b1b049e2e047d0877ba84a0bec5498433858a0d24888424f819a27d458984850cc61c14313824f14761f543d482c32026486c9a1417f8e7a099c06689f50c4e00741cd8475163e1ed45958af308662c6c589845d090a1dec3c987a3113206a48f78fe110362c8c1f4804309462c9c0558ad502fd1e8e199833514760724a394793873611d42198b1b16562bcc22e877b14f20ccc19a8a3b039227723c7c5bb21d5099e58f8b0704ea1cf4133858f189e0334313801d0906255c19b90f901561d8c7ce8a3a86d7) (ReplayFast.packedGroup 6 0x499c62c467789fa19da6c4d17f0cb11ffe3e287fe841308247214d879e222d8c5c393c3178d361637a86728007000c3294d8386f217a48844d738b76194a636c0d3112d0f6676b8ecd07b23222399c7330e1d319e37885b503a9081e6338201040e31d2633cc6d041a38a216acc6705b20b546c84c679ae638ba54ac2d91529119e8bf838288cb1194233490997324cbc5c1449b8936319a469c9090cce234a6c0ced7193637dc1e6954f1e0135fe33886b098e70b0c7ec46a998e639841dd86a89afb1bd4a1f4d7b84ae2e6a68bc5ad0ce2216a565c2c10e162b2a642c125122131ae2f690ac98d3081c7244c6798d6319c1da8c688937126c1e683c11c65126e24d8e3881a732140694c93879a0eec6d14103820603ec68b4c73992631cc3218c9c967b117c59e4d77a4ba495a6b8c9a7073e26ca354cef51dc6190c73344fd89fa141427c88f489fb240427e8b908097012c7868e970d523c02656ccad259535be4d083e91351302e31086151365067e02f896511e22dcc561819f0662302c9b54d6b91ea2e440cf89669ad308b44fb4d678a9614f44b7442f92fe2b6c555842f1759359622c8b62967b2cf435a44378de610da6b1c54b0e2a0cc43be4d5d839e4b3a6adc38b1d924cda6a6c6f51116213c1c585c50dba46aa684c45f1a112d2622d83dd870e0f7226fc4df04e12cfe30785a91a992496386850d01be24924f0d3670b4925b64b68b3f0a762d22490c4932709247e48f854d0a7e248248fc91f0a8227826abc48b2805354616288e69a9f0fdc85f4d4b8e2a44f25bccf9316f106c60d8921e8b1706cc2c54d4582620b926a1c0eb162d33762d88cdc9a8303040204a55a68e29543e74d3f890e03c269ec48d2ad91d0e38885ab0b8a4a1c3a14d3b864e23340a14d398b2e14c269bc48d0eed2de60d980bf0a1e2de2041c38d010534d669681d49a67437c8704d318b9e490a523c459148d34b61cb94aa9a573ec413f90e0968f117c1314b0388be2d1a2b9c5750ae524660058b0291830cdc19a89188d471a8c4604d298dee52c23bcc50f0ef107d633181f48103159c0404d158e222a0a1abc53b06ad1dc638a87709a231c4487b421b8e12086a174c71505d1112638984489a1b1c34a964039809e00e2684c5472a311f7e2a387de878719a41e142778cd609da171c53b05c5341e109956a9a07196c9b445d78cbe175a119c71104650b7619582dc889f1bcc227435d891e0d72680c54d2b5d03c637b9398817703c405d48618cda218242ac54710a911c637d847092e318b464648c1918206944b848d1866a0cac46848bf866e0cac45f49d3866a0cac4e94cff866a0cdc48f4cfd87061b9c3034cfb8e121bb46764cf3a45a182a475c73d17011ed61c5838911d5033e06794aa8137030c3da809a99e316e45b04ced875e182a675c2c1138d33a637791d296e30e4ca554b5da75e2d72560c2c320252afe1d78cc6953f115489e47eb8fd62afc9d7822d153d2afe5ae822d157e14ec5604b5d96ba2dc2673c6af1df6190c73646a78e0612348e8404b80961a9a672c45528b128ae1958333145533868d8869b212533763818fd899a71c0c6694cdb890a477a15bc55d0ad9097612e82b699b34d340c8812a99a71a4c30148c58aa223120c6c18d1fa92c1695d90e10272544403c418b8316057c091413f827e2c12668c13f199e14d437794ca999f04fc29b4ccb83fa08a24e8c335065627424c9c7150e22264a2b6c56d091e424a664c38d110d331e377909c832b06540c884e699871b2c95c860493770ccc19a89ba92530cdc19a89288bf70b0c9f885fb1ed9270613d89c09743031c1684b4183461e824a0c54b0a922502406c2bf101925b629f85451741024e049825e92bb2d044ae853f12d92d062a68541168132362d88a06990b49bc9298c850796323265fc50b26ad32f60c7857e961b152c5864727857e1c9a499c33b1265318e161894c8af316e43014193832615e24fec09102d5258e03882b28fd71fac4b1853d13f9317e13e822883730d440dc4c5b95ca05aa626c371246d31160f89552987f1bb42ff4c2b8ad64802613c777174d2aee2d881f1157648da46ac9090cc22352609c70d0c1a16cc84d81cb06e6404c16280d6980b17445dac6e50dda17fc072807303222ed2601d21327e52fb68d394690ca52ed60fb801e96eb036c1a382ee91fb01548008b749187230c0ce81a311f92e160d192e696b7479c7d24b4b80ae097a590c6ed0dca17fa58ec5b529412c5e0949623024d2c5630689ca9623142c084407580e201d40de4923866a0cdc4914b0f89064eb2586c33b016e1df257fc55115fd2c2e2ea874296130bf468f4b05892614e257fc3372a5d2bf6a5e82ee92d31c544b44afb891213ba2b6c48f0ad92be611e865495ef3cec0954af1891a1bc217ec06d05f92bae24586f095af036c1774ad5868a0d1c03c4acb81ca0bd255bc2c502fe0c8a55ad013083d10ae19b842a953f14f42a18aca95370cdc5da4a81817e01023bcc1b30ef10e8e2a58483074519ce336867293ff16e4a7a49ef869248aa348c6930d2201e24ebc665287d1f7638383490fba1dca4e7c5b91fb126fe36f8f40937b124c8b249798926440a4b9d0ad29e925a63888ad692a702ac3044933890602dc499849e92a32e14a2c494d89224caa4a2c48d239d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x72411282d906fa0de4856870f09a6138c09586df0bf61adc32842d9965a0e6c16c86c303890b66306874f0736256405584f102261b0c5ad82d91659126e3228aef0cda276a16cc49b18ae2a5416c84a51032213c68e85cd15552d6e1cd8b010936315c16c8a9c947b3e3c0e48c630c5e14447278b5b06f20eb4aad85fb00de11dc51e4b5b8c0a330c0008b5b23ce4d32727c67b0d0a17ea726c45b1da101a60348ecd077e3b0a1e4c3c9076e3ba262ccc5909352a5624d8c5707160e1c54a4cd988020e0a641c6d70b962f5a635cb73170e117459a4187844a31ac0e24025804a061c66c414f8392053a113c22711ed055609881548783320c75b83c11d5d392e30d8b9c9c8b198c5f24e358cc619a45b14e2f8c66001437186951db905363198005029933de2888c4f0aee36f475c43b19ba238cc5bd414f829e1cfc1d84b0fa92633da505c8891fca2c3a1d8c1cd1c2e053c1d88a0b1c2b0fe41864a0b92563f9ca498d67141633da6b3c8e71713359c5b6854112c9282e4958fe715c2282c2158889109a225c5f193532626186c5c44dcd87f216dc06b43b1839a2f5c70b814f125610ac1d8927d13ca1bcc5208889109a225c6e88f591a8f45cc00843b19c2e39141d8927d1c2e39141d889e5112e0e6c364805d08560d5456894931c2a05145c58fbd1eb233d46a38dcd0c3638ba70acad11c2a1b743798889102e02ac71a8fbd094538d65688e351ba23d62722c14f1c2e143c93e8e17029e225c28784f113ca10ac7a48e399c2a374436e8f59235638d630d8b86964b1bcc444884d1eb2453c5924b0f97062d7c5878b9899ef2b6c5558bd1057e33da364c4012b3d053e0e6814f0856225c3648f4900be3f9c5f18e3511122f5c4269313171538d64e293b29c1b37449d0917317b11b263a086c907f233e62dd8e068d93524c0a7874106aa385c36485bb19f11b262dd8f490856053c0e68fe700be3474444884d00ba0e6c3a08e0d2926225c1aa8e171c0e0de420083ff028a2f5c3648dd1274231ec67a89830242464267cc05d039a0e6c70688971c0e0de41ff86c918f63d1411286cb0c9e38d4a3993d919f138d67528eb5079600ea364c4770d921b0c037802f199538ce1c3838b16a937461c4838b1669352656394e513f133de56d919d141d312e62589f698ff3c4463f414f86aa385c06082d10dde524c02083fd00ba05140828dbd0aee37446a48cf7029e26221fec0411bbe55d41fe92e89c5f053c4c34e2980024b12712c3011561388e2d489069c3b19943318b5499f3396c73d824b19f1386e2d48b189c330efc1dc8ea281a32ac40688b9c9c230c0454b4d9188b64552640c7b5120931567588e590c863af2625cb83233a2b0a0f2d49318f506160c280e2821b38444af40fb821a364407d8c80821b03fc0868c548207312c0f2810318a92afe3748abe9c2f24441808ab29c2b1bcc58c861b111611cc42785ca9c232af454b85ef1685383e16182b11bd52c663798b189c1b18bca6a955b0cf64f32704c2ab11ed20961c988249c0f51d4328413586e651d409a4e0380e601b41594a61828629826fed4b920ce0c8a6fdc301128536261d994b51b1137de928917917b106be48588c711ea23e4470890511da06bc46b4df5a76e1df26f9c5cd229e0e345ab4df1880255da3a8ca190ea2243a6d9cdef0de636cc445884f229e2e5c5e08551175d10be2178b7a9bdf1c4c38a8ace9b67222c8eb8db3109e37b68bc8bbc9bd71bb48474de9973e2f245c584f31b952e6e5cd8f730451379e43a8de597be4d4c5ea402585860c84191823b22be00940954de3847a000a6efc4012ae91d465b18b87130e2f543a88b9c9bb3555c5064dd795a2106c5c54dd5802e23726e5cbe316ca2e2c4138bd69b8f2ee45b28bd710662e2a6e2cf2b21061dfa171c48705c519662dd86589b6f36dc5af4dc3a2f224126e0d4990a652d4e4378a1c867b241c5bf8501178108164c1890716fe2ebc19e820491932d6407e898290df26244648b65067a21ba506cbaf238a2dfa4f4c45d227927964f486670cca198c4f249e993d228343368b5293d319a433589e88f0b261c5c38bb715c6243c3c28bc69b7f199c3358bd487e30fc41c14dbd97922ee46ddc551173d36de5c18bd9167e2f426d9cbc115ba284419791d69b5f39141008e9689d742b42754dad88ea31b26d5c94d0c65142680985089b4f283c30d8a18802b005456d4da38912319a6cfc39301a536765f58bc69b2b36542774c8b81a6322c0e34c6d873631b26cac11309c9364e1d7810a9aef1c242dc860a9adf41e4a3784e6993718ec84d4c978c4218645ed4c8b894e031a643c33d008a51fa1edcd6f13690f4e26580d287a3071c1b883cf87a20f4c1ed83cf07aa321a63ecdf724ba49846bb4c7b98f60f3663e83bb079a3aaa63dcea318f60f0474f49ab9eca41ba1ebc5b7278d0f461e983d707a20f2464b43d799160f5c768499f883e0de4069499d933a116422f899e933b26ac22d899c820f326c083811d242e38826c7c8b10735325663a8e8f07823a222acc04f08f90f6623a855887a70f641e983cb079a326a1e9cc9507a63c0263fcb2b15e6117458d4c7d98fa0ed463f4d8d9c4203dc6da4d8986f23622649c37922fe44220fdc27f03f6542a62cc2d918af315c6498c589b17243c30d890498b3) (q (ReplayFast.packedGroup 6 0x2b4c5048bc30b520c3a18acb8315860c544fb44d39fce11e4a498ae106aa2c3c62586c113a21844267cdf906da39ea23cc71d138a2c3a1dcd4931fce2b840168b0f189627141dc927f1771062e34186850c0e2b9403c800103160592236d0590a36071a1dcc6f31032206c427931313a62d7444c43b786ee072406b43b5a6863852004c02500d21d040e483f906e652ac1fb8355292600b41da914b039a02f415c8fe702ee225c6258b0f00121adc1c58ea71c323a7a1dac02506e652aca49874106aa146c5c080c9112e3a9475683b507721adc35e8eb683fb14c429b84531979046e03780710d3901a603480250236452c0e686ef0dda07f46c7838283fb009408d80690e82452c37681c90dde02f40e686b707060e6c7c98f950d7e457c09a822902460a1c0fe868315c90a8e23a81879b1e061a0dfcf491eb22f5a09ac091024205aa08dc025026a0d540df811b05450b662dc8cfc854722c406484b9073631f4956803a823722c435c863117020e6c44b81c5006601c408d41bf8546009409a88b108ea12e40df803a8547009409a88b108ea12e411281c5037f07341cd413583920a8c3a080250a36146406194ab091a0b441558377026a49ac37484ef28e2063c02c81bf02d50a8e3a085b90d060a8a155c18501c61f5c0b542a3804a524c31783550a364f8c06480c30c0e225c3ea80010546040c4884227844e0a1c62f42278d3a258c6654069804a01a405e81cd06e61134113818708ee3f04017812c844f00941b994ab0a220094034914b0dd202f40e481cd06e60dfc2268355112e524c1138c7b054744ec7e0816a844f0244090811902c6425c277412b9c5231b2034c1c9004a0dcca55806905a2073405592190256144c7bd870f030e372c33d8474825700940349219039a0dcca5587090a3604ac35e8187912e053e0e28225007504ae226869d0d2a01cc20080e31fe6139a034c0250dd201a46638373295611341aa8f7b0972046e08d847508ee1ae404e8c7c8237071401d8769044d01a60348025212e0b3c9ca4069804a0dcca5585130dd200941bf84ef29720614071806d214500960e48069054600941b8802a804b0a8c034814f1c2e0b0c012873f0236061c53080eb092614c41f982d907aa01e42368765039a0b0c095870f0c662cb400286e320263bd478683b71db904ae0e68f8f039207bc302860d044a088c095909512b62e2c1558b2d143a0a5c64a446da05a4b6419043d5805e06dc09542d9804a0a8c0a782c3030e29842498d388557379c2a58986830f385c0a7802500d21cfc0e68f8f039201cc2fd87650cde2f945eb8a1d165a2e2c09fc2972751046e28690b305b22982012c2a300d2053c70b8f9d1f1e0724161818707aa01cca65813f055617ec0128f450236313c6de8e1f06da3a521eac2c314c2124c298857f00ee114c3b285fa8557061c0a78e171f1e14420c3c14f1c2e3e74151806901563e3c0e481870dca53ac1c282ab1fe2047c08884e70a9e50f402f8b8b094a205441f8bc928961632155ce17029e0724034818709220a8c16182ab05b2298429884e102564e7484a842485b3532c23642ab8546053c0e48069030e1b94a75838509220b0c27884cf055614c453042ab829e385c15181cd1f1e072409f8b8b12522ee45eb8a1d0cd629e2151c069029e072416183f907ee17ec0398a60830f0b0c90c8081a02600aa034c0690e7e385c0a781cd1f1e01a40c384d305463f9c16190ad06f60de41be839b1f3a072416c80810e1e17cc2fb83ad07923d14017811b08f2194452083b109c60aac1ea8e8106da37fa271d27d13ca0e6c271804b1c722f521e4c3d12a8608a2040d0b314c254fc04042a380d2061c269814f0586385c856837b06f23e740e4811f079217dc11485ed2ab60a8c2fd45ed9c0634e453044e390ea248c67f861b1ba23932269c14f0586385c8568379039a17b4319870f0d8602048598a6087931434387418780d21cfc0c343bd866e249a155c39b076238141b68e84830f385c0a781cd1f1e0e6c0348f9d0392061c155862705b10aae16182ab18fa00bc01d953f08f229842208445169d00ee01d93d907923b441de8ec48557047c2ce80d2830f053c10c82251c2e07347c7839b00d207247ce82c31fce18cc63182ab05b2061ca9f8a61269a124c0db8f4d203614c403b8fd085b300744ee895715e62cac14b8672855702ac27881130b3a27941cd8b5b165a316454a88c11282106c36c849f1032213c62c8a951182320c8d541959c4e0db474e40699c2e053c0e68f8f0e82072402e82c3147a1d3c16c819506f242b438784d309c60eac1558069165a2e2ca1e839b15ea2d9224dc3b11dad0aae114812b05564614979419585b2053c70b81cd1f1e0e6c7ce8195023e01a4596943d007501a60a78f9d1c2e0444017811f0e8228f40e482c323ce35bc23b8a610e1e01dc33a85fa807701a401d419585b2053c70b82c30e8228f43a781cd1f1e0e6c7f389591f3a02ac0e4822905160a8c15585fb0c8a31f400e891d09361c8c44c8b010f5e206c3bd8c4f28e634cc0ca835a8ef700742dd877d08364714240838308021dea322c5bb05160e6c7f38959015613c4089851129d610041ff84770d7e034c5ad8d73003a247424d822b0efa3cb424289d885b3053c70b82c30e8228f40e68f8f1f3a) (ReplayFast.packedGroup 6 0x222c40d884f17ae03bcaab94210c1e453a077c0ef22f22832095c02500b20b4406181cd229607241aa80111b56001400a94930eca0e6c75380898762225a02cc0110012009409f812b039202f40d980891c2a05ac12e805901220c3a095c02500221bb409584010392383c16781cd027e3624319949f002a363c795813b1c564bac114413f804a1ba43778009077e04ae16781c9020705dc707926b01ef01640368146802b087c008c009004a04ac00882c328163e740e4914b039a039c0d680150bf601bc2818517006610840928904802b0094004801105863e740d6940b039a452c09580e703920edc00a81030eca140c28b839b09720ec46cd8e011dae03dc6c5410382560024012801128160b0c0e4914b039a3e740d683b70cde039c28b8017024a00cc95689e0802f243c48288f111ae04fc4744015844a140c28b8125121e241447888d711f223a4331838b044d0046012801105a2030c095914b01ce0d5400a837b0a06145c2fb815a802b0094a498011002a0b44061812b039a452c073801682032ee407dc53d171503be0fe81e5170e118c5ce401786aa225c2818517062a061495680fa802b009400882d1018604ac8a580e706aa089410c85030a2e0b541aa949301f62372008c355001204ac01286ef01de005c0e681c9017a06cc0b5816522be048c09380010442024444b8d21258a3734158837906e246c4a4981470a6216542678011002a369c1168e550796395a00bc12b01ce03bc16781cd02021f8444b85030a2e061400b82210ed2061a080c2cf039a03bc377800902560094a3d92c5050e000408091b10d3648b4298810282034b14000810128f506d619588e0830f0d5447b418586aa237c6c58eba81df04ac012800901de022605e81b3011103be1aa812b004a039c07783710be252ac281851702b70b5455940ef8256039c31686ed0dd20d540048025059e0724112821901de0404909815b0082140c28b82d51ba9056e02c816b0b42168c0c34103804a524c0e480e7112e0d54004814702ca49ac2d18041079a040c281890b11e2241495088f88203039c344868b036a0404488412b98c625343848009004a1bbc1df8185004a002438486ef02b608441d78abf2aa60a1c67083cf039a04aa1e7ce0f07f21674a2c412b957e0ebc8ba859d02550efe859855d06f24e4c2b6415b82b618b43768709075e03ba15bc301155d07965c3853d176d056e31686ef0e12002401285e902b60adc2ae939282b7056c0c2c0bd0a1a22aa0adc6ef0e1245d484e815b030a165c2774185a9720614071816700e646c4029823d1bd5056e1cd88970dde0d54384949f089a100c34581b50b3a165c27794b902ce41640f24009804a0024161940b0392452c08785bb02b61d943a08d730ca254441ff9219077e1c3c00482c3004a502c8a58dfd0392043c2dd815b0ca20edc2be83790a36139a1dfc3790c5e084466186050a2a3dec8f38fc1042a0d6c47b43b7827a124c200853685bf03dc6dc4227866a29e210fc11b0066089a0adc009058600948a581c9021e087c3a08e4f0e9e056c1fc86bd0d7e1094027932682b7002401282c30392043ca0581cd2296146c10f87410cfe0e6c0ad9375006611dc1e784b882b7002416180252296502c5c0851b1f3a0c8c582815b1c11087e35b8740819f0cac4ea4087952e27ac9328b5e8013072401287410192225c004821f077e524c57083550486134c1c2837306e20ddc27180cf1fce2f5c23c8b8b17ba16a430884e10b8a021c42783b71785033e061839305a249ac15c812f17ae2b9c37980cf0c2228445ec8bc105be2d6209dc0910275138e108860528f618048a593e3000213f407380fb18aa242a269c24306aa52ac0e6889729262f5c269821117160e2c5ee86111d4d134e62785111d4a138c72c43bf83920efa10fc74100120094306862f0c6207241df8ae109a6087c1c283931fce2f5c23c8b8b17ba4934270884f111611b62a18bc8843f1d042698025039200241df8243292618c444b862f0c1a0d54a558bd70bda2e2c1c586c3083e52341bc802d1d3e31ec23685df043e38b22f6cea91cba138e1c583b889a700943a081c900120efc12194930c62225c30684d30736030c168926b057204bc5eb80cf95ce4fdc06788492a36138619a8a1c89a70d54a558bd71ba251dc72a446d93a211466558bd8877f1d9467c8d73080208f4037807300b2092a1dccb831ad22b0a1dbc54311150c3e0378cca85471b9c372838284fb183c21e424b828e05dca61816680d301a43058d771b1e1ba48a5851883fb0cac571418b9c3a38d45ea4069a956062c30081cd00d1062ea55862d01de01a6384851105450026012800906f201a41b883b503161af420f418b86e2300c20f4069804a00241bc837106fa52ac03481fd0392524c496837b06e211441aa80c9112e0ec47508e5503160ebca38869f20f2016413e8ea319ea39cc204824b13d507f60e48e0680d30094004837129560dec1bc835500d21a54a4983af031707f467b4069839200241bc837d01ad00261aa802500d200243a086bf0d6e1af42129459083e013c1c2839306ea0ddc1db8a17112e524c236914b017a0ae4374818b061e50f418acead1d6a0efc75d430f8cde524c7f3847917ae0c3c44b84f1077214dc0ae84d2861f1c8418a85431782))) (q (ReplayFast.packedGroup 6 0x1145b18b59157a0fac5af48bf9f2e067639e80f9039206ec26781cd035e37ec2698e11008a01741218ccd06022abc1168a8c81f322fc0ce86ef1bbe03e2511c94b2b52223207cc0f9059e067207ccdef033a0b0407381c908561cec0e68d1d01f213c439e8a390bb2056c494888b12da213c0d28db2833b067445fc1cd0e76126e319849a833b37c40ce46459ad60e7c461419d85a202ac322873b039a07244f2842b1bde4d6c7f38a23033a2264444881b109a37640fa8dd10015191632281cd05a2072439d80ab123a248c6f7842b000a002c0ad88bf052e1bcc08683890ce63d6c29f896e94472e4c482825d09ee2dea0cec19d121d24c64988385294d14064828bad15b62dec22884850a01069650a81a5178237b45e34a15921e370c4834a0d8c222f024b5c00b000a25aa4a0d35b0e2625045d7860f175923d647a88dc93c32a3455589cd1546470455748f591c20afc47a44699bde2a745b68b6716fe2dec56182df08d2113e15f87d1089d276e7ab89c18b9645cc2d48bd89263056c4e08f5891eb2374476890711ea23c437e85a909063322068c0050a3219dc49880d11b69276648788ed120e23c459f8904917f23b44838905117e4ef43ac4931801611d428c86771e223c0224dc517000a002c1cd8503093513ee269896712ee25bc27d893093a727e45018a09280224c2267c4cf139902ce7088dfb09a6335c697804501651d464938985130609244bf419d930e06743a849d19306183c4bf487f96de235c47688c710fe24022f7c97f15562eb42f78ada938b2f7c5b18ab1173a28644c3895d176e1c9c57149c1925225b60ad860f155a0c0448346a383761bcc3518c0e8a030cac3be445196f614045de4233a4fa36dc11983371306257c59f89648467114411986712b91079e5aa8bad17262f440f38bbc88a306a4228496b8de64fdc391888b0fa2213c012954d197616ac5ec49638e2a1c4456f41eba7ee28540f595b31411255611682dc929f1b94392865092970cdc195894a928f27ac50889f7167e283a4a0c7130dae1b645a18bad076a2db22ecc1bb0de62e4c35189050bb22aaa494ce25121d24764c38ae3123a243a491c9d511ae273449385ef1405247655885ef176d240e336866716c523f639e800891bf15c4a4243ff87fe1a34328412b825614c2460d21b084d015639d95290e1a0b041c9842900aa23f410c8a5b05e122ae90d8ab490fb48241c090b290eb082c0f6887486fb0df46ca48758e1a0b0489180df29f2277c248837d09dd0d76904838106b91f7663e800a8faf2bf419147d58e1e1dfc2008ccf0cfe15fa3e3cad506451ed62498cd8868f0d1ca91477b85821da62dd89de8b034d9c2c08f5515ad1d3e88094f90a651c6e20084bc8e1f16ec481469b85821a6a1e2cc35003a0f145f446bf863a371235ccacd1092213c431888b128e25b44b5895d07d6247a356c707069e1f1a34fc5bb24321a7632886570d1e08f234dc5bb241519ee2458aeb070255d2322c7070b762bc20bfc707267e4f141a4826702fd189e16086748bf748241c090be8bef1d942f9c6250236111c68f45ed88a618922f4c3f70055165e16087dc8b2b138c004457da5d65602265c2e509963c7226bc22b09ad157622e932889fb122c061957489cf14643828c2a89c71c0c34390c5096f0de425b44e18e76002226ec5bb0e061a1c8568a2704321802269c1a5033a25da267c30111ad132e115812f09ad089e4c282271b2e2f0a25cd3452a2911e66aa8c5088ef36f476a44658e262ee2210cb6f16a5100e37991b687a70de487a84dd22b50f3e7b6823f02850ef619a83bc879b151c55443c9918e151c480423f80e608fc46643bf964e2bcc1f48b12876b0e34511821c840b0cf41028a1086b70cd443e435586562b0a18ac32b15bd0c3eaa582df970627dc5619265153902ce05989f685ab1534128c04504a10596051816485670c84466835a850f2cec2a48b668443088448788d7052e362c742425d920a2dec5d68adb290625fa068c0d1121d089e19b8984844324141c588f0843f36fc50c8663141d08466c383b11d99033e19a80ce835b0de467c419f929e1ab44aa418788360ee20c2c0a120910596a6082b281d352e4074928c82b72aac1808904829b351c2e6413f95b608b4507412ba98e2c2207bca671a99021e38d842680b33fc495684288077186c02f81bb170235340cf4011a2da3f42004c0090e7e0042012c0871579005e2498532802b03dc0bb4011802201641618f9d004a452c6fe8009035a07340e4940b002a17ec03780330c6600143718465002d005609f803b004a01647ce85bb0586452c00481ad039a0724a0580110c662cb400280150eca04ac019822126ea133a095c1cd07360b0c3a78229138204aa01dc03b027f01647ce82c3004a452c6fe8009035a07340e4940b002218cc59680050e1e145c281801520263b5c6c68765190100ee02c82c3004a3e742dd83b70022452c6fe8009035a07340e4940b0c662cb400280150eca0e6c01d89050f6a0d8c702412b8392332c159807101460f4c1e4403b88ca4ab401d84dd0996169201dc39b007613c46e340ef85be389a02cc01100b21a541aa9493039a053202cc02500b20b44008812b22961c3c06181cd1fce02ac0e49013243219d41da8ad113ca4d6c50e83351132) (q (ReplayFast.packedGroup 6 0x13c404483bd1fce290420d819e833b02cc073800900660b0c0e6811d0392034443e8b511f3a02ac02e8f8f0841047605982c301ce0024019870d0cea0342019c033023a02cc0df8f9d01ce02ac0e68de8823b1cfc07381bf0066073407fc39b011238ba019c0b301a207240df81cd16a2039c00483471f3a02ac02e8f8f01ca03fc0dd83bd033a08c428c812521ea0bf401940ff837e02cc06880e700123e3c1a38f9d01ca073439f869512221b8c31980051b7203bc07f8f610b4204720dfc1bf016603440e682c30383100433a877f0736456c15141bf81ce02cc0688493037e1cfc3ea41bf81a202cc24984010a6e3e3c3bf95fb0586039c00486bf0fae000410c80b301a23e7424984010a6e039c09782c3039207341de85bb1f1e02ac1e980050f6a0e14253811d078a2f940df891f1eb506fe5aa897f141e364458f411d823a2442073c0b301a2124c7ce82c301ce06fc47d87050ad60df406341bf81ce073439d88be81cf034405982c301ce1c1490d90be81cf02cc7ce8f8f058607242cb8dfd01a202ac02e81cd077a347439e819d09a617640dd86770a320f4c1188d6d1c26335c7058dfb060254ec20481c11521034605980e700120b0c06881c90ed20f3a073c0b301a20b0c0e48267079d034605982c31f3a34ec11581c901560734068839b0112039c23281bf0e7e15dc2888c4f08ed06fe7f3808924fa34741de875111162f945b48a0e833f1d445bd40e7839a03440e48d1d077a002c39d873d12d5034605981c9039a34741de8f9d015601747c780d113c203440e481cd123e0ef468e84650e7e00145928bd681a302cc161848d03920f3c2dd86f11f1e07342cb873b0af6039c39e80d08167067c0598009037e0d76160835c837f02cc0cf81c90a12017452d927d039a02247f381bf04862574acf41bf8a1202cc0e4819f14b6073468e927d1e9210ac0df870f0d0208f438d495d9a3a3d24215837913b6257252dc0b3018223d2284c509018e296a364cb6716fe0e7c5804509833e02cc0e481cd0d9255dc1f1850892bb2d544bf8a0f17262f3409f8b1f008a0e7c67145098a12247e5b2854d1311142628486f317ad14267a4842b14ce2d545e88bcd027e4c8a0cfc19f0166002443a80b30012142462945f598a60022284c5f5016600240cf880f0e1a072421582c127ee3e5c055805d039a142439f842183761082174cadd13060ba45d74509a7ee1a5437180050c6614240dd819d09a6389a2fac0b300121a6c0cfc0b3033e07340e493f7085617d4530873f27ee2f5c4e0884b10f210ac371800513a6257449d891e8beb2f5c5688a670bea0e245b24a6796ca2cb43ac8bdc94c32dbc4e9cad117ae1bcc4ed43b19fce222c4278bd70ea257248bc8472833f296c05589d3016607240e68ad10856347493e81bf24fa3f9c568873f10da36f46278a61107e37d41d8819f268e2dca530cc4f1bad296e05988f4837f3f9c002888b037e213cae4914f17ad28f6379902893a702cc0e481cd085623d4055805d0182274c68e873f13c336f42bb81bb033a146433b84d31c3d274e05988f5001203042dd81c9039a18cc4e942f78452380c80282f693a7274c6f1806f29824c9a4e9c1ed1bc523d67cb80088167072439d80b28d733f9c00584fb9eae3832059c9d313c202cc26889630e7a2dbc4f3842b11ea0b0490585a7039a13ec00580050de61ae4436954d10f22d8c5a68b59168e2d7a4f0c8f501660b0413348f591ea274e0e689e50e7a10ac005896b873611d44ac80050c660ec46168ed11e2231ac4c38d9d16c523d639e80b30a4213440e6800b13ca10ac00286330d46056c5b78def111a3fa43b3875916c62d34a1888ec917f1cf40d740b38e7602ca449cadd13062e5c5d78aad16b21c9c508487f95ba2b1c55e8adb15c62b4c3cb8ac281172e5c5bf8b5901162f0207ccb9316f645345de40b3816603e4060873d039a06ba3b3cadd13062ebc6578aac8ea32264445881b109e172c36e85a909462dfa33dcadb06822aaa07ccf9701f1163e5e88bd5179a04fc07a44fb96a210ac5aa8bd115b625fc5d6813f02620fa4449415597a22b6c55591af141d03e60aa80f9039a0ff47f3927d12c607245a8842b00160e6c1d8873d189e14441218e5f07721b0409fc13f17a10e0e1c18aaa87fb122c1fe40f98e7603e224dcb5517a22b6c4bf8aab175a283c3938b9281f305540e480f9039a279c566842b24fa3f9c4e284690ea222347f48863004a27841c1838d26da2b746a28bae87072f4456d9265141d03e60aa8acd039210ac059892b16de07344b580f882ab3e5c39e81cd02aa13840d741e7972e2dfc2798bc0835f0e6c0058c4f0a2211d410841839306259c4b2897f0832261a0aacdf10e7602cc4958def0392073468e8b6f0856001400580f91eb22c641c485a916b103e65aa8adb12fe2aac5de8bad141e01140aa40b38e76060c05982c10e0e19ec0e6849a816702cc07c873d035e3dec28a81c927ee06ec055842b00ba06742678dfb1c22134c2c741af83061cf424587672aed06760dd887e816707240c180f912c61cf40dd8b6f049e3dec28a81cd02b623d402e80b2830722fc06380f9033a072445f805d01561c1c160873d215a123490c9013070616d439d81af27ee28e421581bb159a134c0f386f3111a13ec4e988630306) (ReplayFast.packedGroup 6 0x3d24009837d06ba02ac0e68fe71a361cfc02f8c4f1112223440b8f8511ce060c10883b79bea06fa02ac05900660edc1e080090e1a004c16081c900aa0e4c01388c087830edc019869b00110ede1ae805900261cfc060851912890bdea6e8b2c832b00141d1405980660df40e4842b002601640e68fe71ace0ec202cc01311ce0d7400981cd00660df43718695039210ac002863318860ec49f583930182002416081c9126a01642d082f7042a06521d8d2cf1e9222244268bd71e2a0e8e6fb8de486fb004c0e48e1486bb23d4019c73b006506e638381b885d3486421342ab9a363f9c4b1805f15862a741dc8a22854737bc7f38adb179a2dec555838317a24edc37e82bf20e10a1e2f78904840b37bc56e8a8d15862b3c2d486fd1fed00ce0e48032833b252c6f7805f11121c8c1028898823b1c7c331811c830f2eb45c9819d0aa22ef20a2cdef2756288c098894281a32a3418088e08067004c215803301a214840a282c10b1237bc5c481cd043e3f9c445886913be38542d3858f000a2c620a2c03300260344290873d00be10ac0e6821f1fce239c081cdef11161c8c42787d1030d034600988e701a20b043838033085637bc143814501822e240e6821f1fce222c444884f102e040a143cf9701a1040e12e8b8902060a1c9d0800a850f2e5c5bf93370015040e4bf8bcd175a2e4c098800b000a18cc856810281a3004c47380d081ab27dc5bd8b8717060a5c30780d484833f9c10f842b1116213c12e87230fa2090414382a3130e2f6c5ce8ab104d6453c37d82bf07450a8e8bc8983155a28445e08341052e2d02143caab0996055212ecadd15b645e4571424195862a7426582de840b205c41887d103060814108c96512ce45344bb4205837e08143c8813105ca2aa2102cb8d229a2e920dfcb6716da53dc5b9418395862b1c8a68ad2823b37bc5ed8b9d15c62e1c5ea8ab10382120c22740d181a22e240e68fe71bde087c21587230fa207043b38b891bde002c0028183023a06a41c58ac3153a35145b6418783821d9c0df81868383261c5718cc51562166c5db41bfa2f204744e841878ece061c8a7897e833b19ec21741878ece453c08ecadb155635145d640d180660304020801280774edc2514033807604741ae8033039a1cf40684033839a087c08e803b058210ac39e84d12416002c002863327d637bc2d386a316322b6c4bf890517aa00cc5de411d8026073401d870705821cf407392190055039e1b8800501cd040e1cf8dda81a33f9c10f842b1bde2e243c2811d06be081201dc10301a2073410f842b0e7a00ea08ec90508a2097201dc00b000a18cc28d8b81187a23fc12e803b0f0903460e6821f08561cf4494815b12da040c28a8f7b01a1040e39e81cd043e10ac00988e702b61bcc494896d1bde4fac58c89310b5202ac46182e881cf06ec00586330a3219dc07386451ddd03fe4b186670dea22344318463172e2b1c1f58b9881cf18cc28c86771c4103460058633187a00ea019c5051a11004e0198013039a0b0c0e4940b01a2002407389df0b7640fc07f40e781a2004c16181c9039a00cc7ce80ab2296502c081810f27ce1cfc073410381a200cc009940b039a0b0c0e48f9d0156452c1db80e70e7e14547bd85771b7a02241cd8ed481cf11949ad8fe71a3a039c9f794212aae0cd4445884f22f22f5a073d35b1a3a038c19a89471431038e7f38df511162dfc5bd9091170d034601980130586452c0e4920f02fe038c06887050922099c856810f0aca13ba068c013039200cc150803300260b0c8a581c902fe3e740e680ab28160edc27080d126b63f9c68e8f9d01564fbc7929421066a2504445884f06022852068c9d9060251545558a97155a2cfc55840bba202503c0b3401381a2004c00481c90066090c7cb80ab039a54a47d382c1019e2d445708089073602ec073887d299e146c5c081871cbd039e0678b5126b6274a05dc39b01122d4428185171cbe0ee409f89c110a2206c25084a509060a1a009c1c90066004c39e9529299e03441608707048207348098fa712c6033c9fb80891702146c72f86b9027d004e39e80d1039a004c00594cf1fce05544b180cf27ee13ea009c0130e7a00cc0618f9f020a49ac15584e70029004e0e6873d01a2258c06793f70026533c7f38c4f0112282c0aa4013839a00cc39e80e722961bbc05e82c9295612ac935837306e204ec8af801521ea048c2b7815d0b3e1cec24a800b0c66001423c872f078233147888d0f1b62004c05d40e781a2258c06793f702b61bcc01986770a3222c4a6780891415034e069800a81a30344073877b0011039e39d81c90206047401981cd01ce02f40a740e78066034426480e6829f0e6c00584751702146c108411d82060344019952901863e7c08280e70556139a081c0d1006645d439f873d001207240e68f970e1a347406780ab0c4e040a068c03301a204740ce8009039207347d38f97015616ec0a78cf91e92533c68e80cf1ef610040cfcdf51715053e1cd84751ef6144c6c4814f07b1067639d81cd023a03440d7411d81a21cfc39e800903920b040e68f9713ca02ac06781c102072b449ad83b081cf040c16840d1806652ac0e48373061902ce22d8b02806702cc1618f9d0392073405580d10926039c00480330e1a04745a8887d215a067406389592ac6)))) (q (q (ReplayFast.packedGroup 6 0x26e009809b028a0024160870b03e24e1c41480db029f0d648b282890f25051604d8def02e2004c0a281c9058207c49c38fa71052033c0e693eb029e054c7f38d1b02fe222444680ab102e3e141088183189e0eda0bfcf970289053e04d880f028b37bc0b880130e76051401681c90b2a073406792cf1fce22243918155109a1f4416f8897071605320a2c09b018207240a28b71002a3e520a2c09b02e203040bf81cd112e072468d93eb019e1cec6f78145057233a44e2849b1e22186c379913d06c20a5c1b68d49141213e40f541459f1a026a095c4e30025026e009809b0256002204dc013028a05c439d89290136053c0409455276e00b47bd81cd02b6223c005414f802607343438765029d026e009809b028b0b040f88628813705c439d809b02e205fc0e681c91bde4fac04089290cb6252c0ad86f3111a3e1439187d1099e034411693eb04ba49940a28aa9200e2a820bfc0130392138a0b8c01311fa1c2c16081f105e24e1c0c8873d06b216e41448cb882c3044c16841538b6e1a1c843837b144d04ae38582c103e20bc49c3819115950436353801281f304344764081856e242a03dc57d114500ce333835a8053068c16e4013802600cc16180290392073403d89df0102452c2dd817f0f522f5a040c03300520b0c03d89df0e1a07240098381010103be20e842480f700cc0148f9703920b0c009807b0e7e03bc087876507f219fc35e842502be013c3e340ef8066072403d873b00261cfc16180ef079e08fc24983f7025503be014803300f61cec009873f0eca19fc0778347092615fc88340ef80f6004c07787650cfe00a41fc80ed0e7e07244128c4f0c7e1cec169840503fe0b242bb8dbd0a220ecc77e8eed086a0fb43ff830881df00a400981c91f2e2094063407b806600a47cb80ab039a07241618013043e01ec8a5952902fe03bc52087a927ce283c5c9890516f62eb419a84f70a7a118a077c5bb0eca0fe43a0862508a6111c28b91f302c2169203dc033005207340e4821f1f2e02ac16183bd02a606945208f6d025e03bc7c780f9006603bc7c780291f2e072416181a5079e004c1fb8493047e054c3718695039a0b4c16483f303ca0d1456a841d00f60bac7a8841e80f706dc017807b01da07fc00286331c4e36e464e830902e21f147e941e5806603bc7c780291f2e07240d281cd27e243840f682ef252218cc5cd40ef802600cc0148f9703920b0c0d283cf09263db41fb8531047e054c3718695039a031ca5e8393128a244407782fd298e1d12077c599000a18cc07741a5806600a40a981c900260fe42dd85f682a707242cb402980121cec0e481530052002401982a10586099a0a9c1c902a5065611c8d3a82a70024014870500660b0c133921b217e0f3a06ac48f11f500a60e48033058603548a581cd0052004c3d4815a81ab072406a4107a5fa197498f40d58052073401982c3259e0ef406a810705a202ac7b6812f01f21c445e88b8317b22f7c5cc8bc322f224dc8a640f980be3f9c44c88891036213407c82111b2e2f1c8bc8bc0820f00a400480330586004c1e7856112f103fe5c1854b130903561de8029259e073401982c300263e3c47e8041015637f42ec80d51eda04bc07f83c906020f346fd40ff913222243c4884d034a28540a98dfa81c7261c2a38bc681c3249c2a38a0881ab06ec388890b17322abc3d285f8805300cc014801300121cf42dd876507f20ffc392872d160a2b0402cc04f084d00a60e48013001200cc16183f90052253c33a4029802600cc3b2866f05860b4405581cd043e0ef4004873d00b2017c0148713189e038a014c21f175e2edc5018bad0c1e00a202cc01300660b0c412823906d634ea02ac65b0ce23442019c0130066015402c80ff00120b047d38f970e1a035439f84910a36277c809921b215a22ac275938f084e11ac070946a81ab0df407f8055039a3f9c0e480d5020e11b406783b0820f01541be80ff001207240e680d51fce033c1608f4900b221f4083819503ca14f41d141959a3622246f2884d1bee0812083c1cd000903fe0e4837d12c60164019873b00aa033c96780ff05823e9c7cb81cd01563f9c2fd873d005a277c44485a70a02213400285c681ff004c39d837d259e033c4b1805900aa1cf40e68fe70546353c0168889109a065202cc055002600cc07f800903923e9c7cb81cd0156385468d81070e7e3dec02c821589260fdc29b85311592057ca63842480b3033c02c8b8a820f2f94102947717ba45e442987af10e6287207fc1c9006603fc7cb870705823e9c0e686290002086410a873b00aa23ac002873d0a2a404c083822111d1081656d8bcd141e08145e843a3975e2b3c5018bb3040b0a5c00d40ff86fa00cc39d8055040a02f4a2a80ab019e1cf44948f7b099e03fc2a1835d95520c04480425d95460c0447c420580261cec1be92cf019e258c02a81cd1fce0b4437782b90e7a08141fb8537025e0354151838306ba150c444888d109a3fa412e917905ca2ab21c1cae3143233145e3948f17bd0d765e0876317210a8e1c191b90b1d035656180d516fd08167f392cf019e258c234802d276e0a8c444820506ba0d044268d490746270437f85c086bb2ab455883a1154101666f7802d1be901560098b71006700cc004805500b221d42fa405980aa016401981c90856) (q (ReplayFast.packedGroup 6 0x2ef4459897f179a2e4c45a8bd516aa0cc4241845d235650fc48684631e6644f41c7819b0342154c05685af051e1d1a16dc18b0e2a017c5bf896516f60b462d48331163103ae00d811d0e7a097402f8009039e227c31a8fe715ba26545468ac715b62b0c571887f0b52077c241866307f61b1c0c380eb129609fc8ac8d75182e0b6c718418787f6444c29a86eb0e56491a08ec25d00361cf439d81cf023a061a0adc15b12ed08161028aa0823b3f9c4b0894b023a040a15bc61305570e341c8425d9be20972151c373294d097612e82b90036073c39e80091bde07ac15082191b521bcc1518aa115462ab44a1848729ee16a47bf42a385fe07ac4c789a90de626cc4d389150b5220e2150c1b71359093e0e7823f801236a20f5c1eb15421bec55641eb8dfa1bfc5cb401b8036067600481d48037067400481eb059e1cf470794d70e76006a0f5c73d047e1cec00481eb0037006c0bf423f8012067439d86ed021a1a720f5c00903d60e5c127912e83d72dbc0cf81eb032108c62418b3a83df2e645e184f3170507ae21589c501a208c430b823e833b1cec0ce825d08561cf40f7419d84ba067439e82d10e7607aa014cb7315862a741dc802883d700240f582a10036060a110c61704410a862d982a083d7002405580d100be10ac7ef81eb05fe2a745468aa90dea470c8a641eb839a26540f589a485430fec06b41eb8e2a118a0cec73b0e7a0b44055825d03d63f9c10f819c83d7097439e82d1015600241508e151aba07aa150c25d0e7a0b44055800901a207ae0f5819c850f0304a19425d85a2093e0608012848326944d08fad1316361448a423f96de10ac4e282310b5a19c411089cd1412137c4f542318856224a110c2930ce21ac443c887b10ca21641f586231519067e215819e83df3f9c00481ef043e017c08182410e2a08664ca82ff151907be44f8fe703f2279402e895910fe1c54445884f042207bc5c38df317a908464d289b7134226b44d989b10f2e269a00dc01b15c62ac45c382bf0dea0e0a00dc29905fe27345568a8d00362aba102c4f3155107be14c81ef028b330415781451fbe0bfc2798a9c83df0344157829919820bfc0a28a8d153a2a5c0d187151af9067e0cf898a83d71bd409d417f82fe26da0f2c9b5135a26c448a8547195507364d689a709e626920e4c9b1134e26544d089a509061c549d640eba17a14d42b880ea836f0bfc5544183932626d44c5805f0cc2060a0d7c4f3167505165048aa9178205145a641ab95ba2a34563839f0ea506960d18afe833f26a448a8541135226d448a89a7131e265439389a083230bfc5574183936a26944c78995045a1bd4511417188ea31fc0b8417f936a26cc4c589951f5a006a0b8c2991d22057631093f882b713cc4b3414f85fe2ac20a2c1df008a337a09dca9d05fe2692095c6f51e59043631d91f881f319c42d684de81a3240c4f58665143101a6004863a802750cc004c01300d20b0c00481c90e1607c49c38f972af207340558ceb202652948b285b9242e3e3c7d38811022642b424983cf05b2556c30584650c1a087c5c48fe7077a19bc344858111161d340688c4f033d034610f85a508aa1abc5f2400980120344009870300d20b0c0e4914b0b72137463983ce81a3002406881c901f20a8403440f980d20b0c26e801281d30d34a9140d181a203a406340f7866e2592074c01300d20b0c353800881a33e740344081a15a486416c40698026020416089c700d1020600980690e12002404080e9091e15ac06883af1b290346004801300d203a42b5873b0e7a123c04081c9039a1d840678fe7043e14c42ca83f712c6533c444815501120342074c081001201a46f780e922963e4c0e481cd05721cf407c80cf1fce1cec01692cf02aa2224391884d0fa20b7c07b838281d3252c6f780090392073447e873b27d6087c0748fe711121c8c42687d1038203e40a982ab01ef225c984861b01ed03e60e4812b001103a6040852100d10346426814c8103002403480810e7a034447f851b001215ac0098709075e03a457d40d1801215ac0098709075e15b2040c1c9001201a400988fd010205146784081802601a400488fd0e76033c09d80ab1bde030c08693eb1246247437681cd0cce0ebc55f8897050e129c37994eb01a2223444c83e310c620147b180f91c2a02042d5864a827701a4009813b11fa0b440a2c51b157d04ee0e681c9001201a439e88970e7604ec0a28b71002b00549354145843e033c6f793eb02a61bcc39187d10382186c0408cab070a49a209dc0690392002400986870afa33ec1eb410d821a002204dc61b1a9901a6009806900120b0438581f1270e0bc40c8814e80d301a4160809b00261c0c4e74069839205140b8809b00261cec034813b039a02f424988df01d616e40d7851107ee06ac09385310a6e0004112815d0ade334c62d413b802605c439d8595259e258c067806928aa07340ad835d0a8604ea0a2c1c90e7601a409592cf12c605c402f894b039a3f9c0aa82ab02773f9c4448817189e225c1c58f6f1c963532034c09b02e2004c24581cd028a03040e49135225e05fc5b888df0b7204ec1b8837301d61cec29881230ade2b940f7869300d105fe04d814501820ff20a9c97f17aa283c09f8bbd15b62aac0d1829705b9051604d8171049e026c0b8823109f9) (ReplayFast.packedGroup 6 0x3440a982ff05322a5c55480eb1539054e06889a1134a26b47d680eb8dea27a2012c01b00260094075873d017a00246a08fe7005a3efc6d4914b0cc608843f78171043103ae01281cf00123efc0a98d5d02e205fa012c009004a227c6f7801300361cf451c824f1fce056c6d482ff151a0cac075415b9fce056c4d8424f9472002444f818b1bde02f4a5383850526093c17f8da9155a0d0c546429383fa2f6c2018bd4849f26cc4ca8343136108fe0048d34804b006c00981cf229634b437680d100123efc012810d01ad00960b88024844302f43f78e0e83071c0c0c1421da68a545a10cc9b3131e26544d289a9136a0afc1958cda82b726cc4ca89a1134a0cac1554153839e385200dc73b0035040e5ab86691795022e1f4808a804b258c4d9898f132a26d44d289a907b6262c37e85ad0dea1214406401b803600247df401b804a002400d81030052041c4b1894b0e7a08640a98fe700be0adc39187d102b60bfc55581c18c3a4d4a0adc98f05b6170c17240298b6e1a1c09d9406804b0704081801b0012056c012873d043a073c14c8963259e330401482ff0dea2aa4549942b18c108762d89129059e4f1a012c15b03821cf40e7829900120abc5b792c912c6252c121847518fe394460d886d0e46226489e88790fa2201431086b3004a2c9c4ab89dd1636190c430415b80121cf40e7815a8383040c2d8801b0e0a00243438ced02771a1c13f9584820700247df801b02761cf410e8009039e227c4a5810312c6041c6d486f303820ada10ec4d127d5070621e888a8207006c09d81c10e7a252c0048525039e4fac6d486f30cc6040a0e0c13b001207040e782991296227c70e82ff151a250c54b8aab0e2a1534379913d08ba1cf455441c18276006c004898f1342073c48a854d132a1c544a589b10de634647f484d1043904ee004813b0e7a070450c8ab115c626dc5538bdf052225520e0c00902761cf40ad92cf02e353440c882ff04422ab209dc00902763efa0a9c0090a4250ca09dc0090e7a056c00d81530a4a53441498def05424fac0e0943319820bfc290813b03462ab45468aa30dea185c24284390f420d6c2a7879c82a71cf45b7800902b60704215829902a60bfc54e8aad151a2aa454b86f50c2e1c544f4415380121cf40ad82af02a618d40b841c18cce53420adc2af131626b44c78995122a3eb433383410a8e068c3d08c0706a630620a9c009072e326a00dc73b12961cf411f805f0382006c0048153049e041c0ad814f12c6002415b805f05fe07ac555424f9fce017c2db86870ca6491c115827f0392062c451860d04321c545118ab10e2a0a64511913d1552117454b4153839e054a11fc94b02a600240e780070e7a070411f88e716dd08fe00d81530e7a07040cf8009049e0adc6558385228a44bc06085188383252c00d8153033e073c083873d00120b44147823f0de637bc9f587230fa2070430e82db931e087448a42d18036054c0cf873d039e08fc9f5800926a60ade0c889b4851f2654571861d15b508c6118896f0a7e257a118c54d0a822d0a10ecd45135107ee343821d03f629920cfc7030012060e2db86870ca609fcacd415b9fce258c4da898f132a269c4d289b10b560afc3db41538e76067c00d870300121cf40ad8183029e4b3c004818312c6017c157842b04625344149819103d6054c2d882b70c1a1884301827f051d0ade004818329a20a4c7ef92cf2866258c02f82af0856313c2888c1f0e46226489e87d11036115463f82df247a118c1c2842901563fc49ce812c8463060c157866f1e6208c431094d1041e0a3e6278511164e2ae412ec22d1ca508c6967818312c610ac66094d105261ac443c87c9061d07260e681c8843b360c31e419f8e76067a0f5c5ab0c3a2c620cfc009033e50cc060912f072e07520cfc73d03d64b3c0049433033e0abc4b1842b1a82271414c93eb08ea31fc60d913d111a18847c28ab916262c6c4ab94f7160d067e0048d41033d081631e807a83d71cec0adc01b0d0e1c0c03d815b03cb002431e415b896e4422041c9a1135226c44da8083134904762d585ad135d022e8f6836f0c45006e39d808b12c6252c08e801b00121cf402f815b039e3f9c083889f10da21e417f8aad155e2ac414c8d7e835f18ec50b415b83d6258c4da89b3131e26544d389a5136e16b415f84830dea0e9a08ec73b0116006c0ad811c81f32f445ea8bbd179a2aac07c8b54823b073c004889f020e06bc6d482ff155a2a345548943155e2ac43388547023906be4a581cf001207944c783850602529c06088ce82b724ac009411d853232b2045c73b011503ae54e8aad056e2a5a056c1af1699022e00d811d0e7a097400481cf1fce227c0f580eb015a068404582051539022e39e826b0cc61c5402f82bf01161b1c0c3894b045604bc873408b857e09ac331871500be0874045833102b5087613586630e2a017c5bf82d112c906869928b7a815b03ac38a81eb0036047439e825d00be00240e7889f015a2aac5568943156216a4198819b8cc62c62056c7150e7a017c7f38009057e02b43638187129608ac09783170fa21c8c6d286631f7102b615f871500be227c7f3821103160b6c056819b01160cc44bb896713061e5c4af419b97b62e7423984068117222c444884f102e022c2d48cb1043a08c2056c18b0e2a))) (q (q (ReplayFast.packedGroup 6 0xb0400482f5002e044c08880690c6a42b480987dc80d3004c38382c100360bd400b81110012073c034869f01d5042e2da8fd880371cec00d801302160b040a7884718a5053e9cd93c506921c1c1608009234e0be469292090ad6298c141864d256a15a434c401b8216006c009808b858233c200dc01305822e84004808b234e042c00987070582122439e801b03ee3ebc86b806f0e7609e4000814f039e2d2c31a800b1e96404c4cf414f80120754009810b058216d4905408b8e76005c08580130e0e0b041698009029e091c0e782f10c6a227c1a78ba124161cf42dd94af070242b480980370016054c6cf93650e5a3194354808a82a700dc00584751915053e08580130e0e0b040048da31741051601b87dc8217005c08580c682771874928411d83ee01cc072410b8026005c1608c7900261c1c1608af1002600245da40f98a961272074c6872a1503361608009294a1ecc0fb4081806e18e40b980808037002400d40ad80da4d7a045c1bb117a37746f0903b1fc6070a00dc8cb28d1005e7cb801380360b0c00b914b0025005e00d80170e0a022c2b5848f058602b47ce90ad1b2902b61618dfd215a13ba045c0170e0a006c161810b002612448568d952996050c39783228053142c256401780360b0c014808b25ba04f43978016811700a400d82c3092616fc014873b0e7a033408e805f0012006c695808b01d2227ca1980f90a2202b444e8f45269903e64da871101f1047600d80091f1e50ca066c02901160332073c5b72b35033600d82c30012560c2dd83210cae35cc29786870e65022e01481cf01160fdc1ca802a81171cec39e80e7039e017400d82c3005233740048d2b055e051408e813b1fd6022c066414580120a1ca6b413b936a1c44120413587f6253a08ec1cd1fd60512073c13b005102f65aa8bad07d22f42014c0290216002405e9432819b144431d8e9680531cec01440ad8c72313c2888dae81070024ac140298012006c1618d3b04fe020c0148703202642b490c863d05b100a6041800900360b0c0858d3b04fe08ac014889f0c6a02b411c873d1ee24fac45b825701f231940739433023e36bc0f3826b03de19c406640e7801203040738974815b020c00d82c31a7602b400495830035020e08e81cf010504760148009035d03360f780cd034103e64da811d122a26c419b865d163102060058c4f0a223602014c73b00360b0c01487032026002469d827f010203e4086c1cf03c90336066925081f300a400481d501071cec04140ad85860f3a041c009003634ac161815b079d00a639d801302160304086801b058634ec11c93b504623dc4004822b0156073c44f808300521cf407c813510ce0f0c23980ad046504d60f78db717bd020e44f89b5010626dc33889b2821b1cec009801b058600240858d3b018208ac08683bd1fd6534417f8a97153a3cbc551402996da00a459a410d877a0344118898b134a24544d489a11f5a1bd4389825082173e7400d408b992e4fe2010c5510041009611d80788037009400d8d4f011503ae1578c6502fd006e00d8025002602f4a30808b00121cf402085111a85022e00d80250012004c04590bf0e7603ac08683792296042c0e7863c821b03ac04580250036004c39d856b217e123c7c987050e7a00240e7863506f24ac427781191b5903ae012801b011615ac85f80130e763e4c39e8009021a04d41bc8963019e533c8a5810b0c1a03aa09ad5811eea1612086c08b004a006c009873b217e3e4c39e80bd00120de4958813508ea18ec636914b0dda0432045c73b029e22fc0e7808a829f006c012801301161cec05e80092a4a537c24581cf294e13c431e83730fc214c42a7813b2556258c0a787030216404a0a7c0070c7a225c23a81f91b521bcc0a981ab0656053c0db8c7f121a390454b81df16b1054e4ce8d711dd1022e39e808b02a6002439d82af0486060c0c88c4f1f7e11d463f82991d1d064615789b5039a262c4ca8fad04b9022e39e80090e76054c0458183040a313c0048635113e0abc10881f91b5d060e0a981718e7a1442045c08b00490556347868d00f104ee3bf812b8e561c3a045c5b30802035a014ca9d170e2dfc0458b82804b1cec00d8013017a00943f780250036004c095873d1bde002410f80cf00523f9c09d802d02aa22347f482df02e2060c5718ab1057e0e0a0c1c0cf03d606420b8c98f132a262c93289b4805302f40204025804a04ac39e800902e200a40c180091f7e062c0048299033e0cac18a828f157a2b4c5618adb08ba50bc805419f947200246d481c1032100a67f38a391bde26dc4ca89a1134a26b44d8832b071a07248f7802907b505c600d8013004a04ac39e8a39031602f40048f93033e529c1c2817103f637bc5718ab1176e07f45ea8bdf173a0afc37985ab26b107ee51c8def043207ec3798bbd175a2d545c9894917a108661958315157a2b4c5678949158d07ee14c8da90c3a32ac89e8b5f08ba2f0a0b8c9b7134226b44d489a7129226d209dc12b004a002409d863d1145054e11f801a8257006c00981cf02e24b3c06780251a5a1cf40168def0012054c7df94d105fe064414c8a8d153a08b40954171804a002409d815b83f6228a0a9c0cf005a37bc00489b7134a26b44d4898b1f5a266c37a866708be112489e8fdf229618346c940eb9f7e) (ReplayFast.packedGroup 6 0x28dc5e443b3870a2f245ee8b9f16ca3c5c5964331866218bc3a043b18cd628721d3cbaf16b22e5c22c84488747283458d43a18c222cb208cc11905dd0df6379837d236e29fa1c8c00911350e3e1c78bc718fe3c7a1c7c54515e648345b14383979215145b2425384a60a1a1c0c14b200d0a1e379828686fb19ac51f437b8e1607c43178578812b025403590af003d0dbe073847f23f609e42ac436b89164c0c473435d8a1e25121adc2410e810d663178d1286a706cc05f89fd0ef103be10183f904b608dc21280ef0b3a168c06d8af6832f065c1ac435188a61b2a1a3c4930efe100438782fd1eaa49e4aba409da03a00d404e84288687206c48d43318e1607c424680bf04222024809431783da0a7c114428188de01441528f5e848b47ac05381ed0502515a053c70d048a08bc0538950848b0a9c8f582450eca1af44a84011898615cc18b924300224d0a18bc37106ea449a13fd4a706e605dc12d84bc837309fc6a886ad037201e2187c8112ab5065e03680db032d0c3628682e686131d040f880df296e1c34a2b80eb075e5512180c3010e821b0c4a843018e761c1c31995790482088c4a891eb125a52bc122873900de3d2a17cc2db0d2106c605f81b0854716ec35b82a30ca10bd6073868b0d12107403c87ed00a23d7a175c3930eca0fe423342e9891a1db41c9876507f245fca4f42df84060e4c1fc82dd84b6109a16dc35115ad0b661ac81dc85a3490c22a82cf86ce1ad215bc3f300f10ace1a492cc820716f42e485cd0b52198c08142b187260aae1fc841e854308dc8f5429987f6157c2b18425009e01e42dd8c46852717b4328428f80261d02095c3fb21ea04ac3a0403d830e4454375803c83c7078c1fd830c830f04f40c3428791124e0c58c427f891609fa142c07707ea09e457c427f8ade509a13cc3f5088e107a01ec3fb248e55a409e8cd1007909ae38a832d10d900963a6802484bb08e410142178de619ac796402587f611fc8fd8455012e1abc33782170d2e19542b7802484af16a469440f18b5203c2128c2390565093e2d481c8849719bc862417d87f6019c0bc86eb02f9090e1b48592824f032c06f89c32222049c142940e84831c1c34381f101cd08ce1628aea8443121c0e141918b7a064210cc5bd097108467c98c26840b16ec1ff42038b76423a054c6ef015107ee1cc8c0483f3199448641f78e26429a0f7c6f31f7507ae2a48bea83cb0cdc6cb41df8b622c820cec19d03b1073637983a083931c4c65b41c386621dc20e0c54b126506de38a83428357186c20c41a180ee3daa042c9ef0109067e11c90eb119a22a40014191871a0e2448c4183872e45120bfc373169d05ce1a781ed28ad05c60468a450cde53ea0b0c707058a0d241798775058a16d4575415b8e0e0d2455b41458a160512047c7070692023c9cd412981be1434094414f8e7e18ea0a2c489072e12a2018c48b006104b609695c3024503ae4a686ef075e13ba072c3712ac5034e38684d9224103362a2913c806305046e0400f9122003a00dc3fb0be6491a00bd4811079005659a804513ed004e00982c1003600c400a894d0e0e0d247d38ab6802b006c00a803100261c1c00b808b8582404c4089342802f004c01882c119e200c400989bd0e7a006c00a873b002600c42e98fa70e0e0b0416980170156030c28a8f7b0b7e404c2408e15102242b41588acd0c52000420f842722da013c07280cd1e96020404587eb11a21df41dc408b98e2397c7328d791cde0eec25f408191aa196c46940178036004c39e80150e7600c43838fa70582056c809916d1022107a00ac0130062022c39d80150e7a004c00d8fa70e0e0b0400481cf002e1454809863d0101033607291410249020685680090289005e00995290035005600980150062002407581d4802b004c01882c119e21cec00982c10e0e006c00a873d1f4e3dec28a8031002e02ac2df90130902204485686290d3e00044f38acd11de11d40e287e30efa053a00ac0c3002900c600987070582002401883492736469c17840318e76004c00d8fa700121c1c1608031092617ec2ff88df01c900c600d801701861cf406680130e0e0b0480980090c6a3e9c04090ad0dd617fc4508161040600c482f851b0fb900c6004824b02ce028401880d282c314547c187dc82b7051c8ec40cd8026006c7d381cf0e0e0b040048b1d18ce18a4a4380e50199054e80982e88103004c00d8fa70e0e0b0400489df202602020a7cc6b16da2cd4a0b8b8282233fac7d6401b80261c1c004801b06921dcc9cd92cd137a469a086c0092a55006e39d801a80d30e1c7be401b80260b040348cf100d2004c4de801a81d70b042498ae8803701a40098707058203ac0e7810d0222000485690130fba004c00d8f97018205c2088c0130e0e0b042dc8972821b0434075c013058201a43838009022203ac0ea411182220004009806903e64bac00d82c10e0e48942f385eb0de212044078f9701560dd440886590e7a00ac2888c4f12c22b3421589e708ea1df40e28b00822301a400982c100361c1c1788009037242b40ea906114c903ae2d890130ba101a6009801b001254ac009801b0e0e0b04004806901d618d47d780011b42404c85681610fb903ae03480130582006c0dc870700123ebc0fb946900ee1ce42da8fd9194d01a6009801b0e0e)) (q (ReplayFast.packedGroup 6 0x4c405b881d0f161f3a167cbdb178e2cac5c384ff0a222e74159ced7073e0dc4777427f89fe150c121924d04c71b641a18850849f2f1c5958031170e13fc2a185bd0462090c083824117c9090e37986c084631c545f2957915c508a6199836714e2328c5244227866629fa110c33314b108661998a8683fb21dc23841b98e42117c8fe84ff107e090a091c4750b7a00c41cd80090112533c71a817f03fa07c40dc812329d228ac1aa8a2104320ccca1242198c3644c443c82ce837314446278ecc824716f40188089073611d40bf8c29299e38d43798889102e222c42781fd024613c47ac86c12b1206e20fec633000a3b420f6ca7125ea29620c8c6f3111622244278817037207d40c841b9892e2e1a0c8c49716fd055e6168f58824711d41cd82e702070224627817f1d9903ce38382b280830644a20403180621cfc018835d00621cf40188391008238d428780090de616f469b80050c6629a4079848d020612a41c2837706e6048c0ab823108ca226443691b71956201443c8b2316b22f6c0b88bd882af07b428784a910ba201c66782c50abe404c03c82ed07a9048e2878009045200bc45282ef024608c42328f5882472174403855f15a9040e14585bd000a38d4379848d09520e141b98103046211948db8b2316b255fc5ed410390ba201c667855f0fd903ce28791e5096208c4232883a808338d4287800903e216e469b8a69024601047a4848d046212a4650838529ea18347ac40d786e6035a020c48b26062172018c0410e76010401880f30432468408181571b7a29043798be30cba0e820abc0091aa2239c0ab83932996531ca4640418722010401880f3043202ac08180090b7a1d045348005020e06e49f581fc837306e40288ba2843346840bbc5bb05d503ce01880410722040c07982210e7646840048a6904322dbc3798a41054e02ac11382c5049e055c5288177045616a41a89463223d093e5b782fd29962d2ca3792d9074e1b2a113cb6f0de600245348219148222243dd80ab06f908860048a690e7646842468221058a1f540ca42219be20ee418b40f3a34216f40818391006203cc955847500121bcc110800b14d22dbc002863302fe0f1461d8cab11160e243a68b5904c62d8a110c103072200c407985bd0d2a11d400286330dc63c240bfcc7f178e359459540f38b76468400486f30b7a03cc00583c114d22dbc71a8df102ee05fc6f7875881e703cc16290e513561e3a079c0090f7237c471a8316806301041c881f1006203cc153862f28b62512079c103008200c41b593eb072216e4091800914d207c405586f30b7a0d6c0838741128a03cc110945b0c1a4d4a110c1f105b60a943f683ad054503ce6f7892f044d00c61c880410b7207c43858031054e18bc246860728b63282018c10316de01042dc8123001229a407981f10de616f471a835b12c6222c42783b30062002c11083c302fd088616d81410e16122c42e9575251a044c1bc82ef0e6e182a091c70b058a2bc2018cb6f1c6a1bcc0048a691482222c427847503e212340188be30aee36f40bf85ab165a55341c48ecf271900c642e8031022601cc3a782ee8083010439d812282ff2cec5a6895f157a2d0c2a88220808301040918103001229a42de800b0de611d45b78e35049e09fc0bf80050c660f146558385071244bc17c43c596be2f0c4c28b9917be116427c8c3b18c109fe12781231c6a040c5b7800914d216f400586f303e255e416d89630282222c13f884f076600a417c83c387120532127c1231c6a040c5b7800914d216f400583910de609040bf80050782093c89781771bde1d6417c43c1858a0d24872424f870a040c0048df11bde093a091c04102450ede4c485471791093e53493eb1eb1048e3a083b702fe040c0048a690de6048c5208219049e44bc6de83a1979226245cf8b2d09f22a6a1a8cb5f0eb22c9a127cb6f14821bcc10c888b109e0d42091c3910e820edc0bf8103001229a415386f3074244bc091824f062f1bcc18b817682470b1411c8327154a34943e1929302450c5e5b784650de622347c283170eb22cb2127c66916762d345248af3157a2d645a182bd049d0e865b7800914d20e142dd837300ce37c41d083b98cd22d921d0cf490de605dc1d091b6876f1c2c0f8862f0b721f8430343b39c6a16f41c2814c83fb3dc40fe42e98e0e0ba21d3c60d03f90df6544860915cd0bae24682ea86a30e144e04331a20e491c031911305fa063c96c42f785ee2f7218bcb3b169a2af44af94f7168503ce1d780f2862b2cec1cf8b5885f32cec5b18b4d168631fc224427f9aae44ba0fec6f31116213c8a7828714fd05fe244850b01ca00a20bbcb23074e2f0208cc6f306fa46dc5084103817e01041c881b1017e1bcc2de94a7091a0e147c8837306ee1f8413f87070e76404c71a8475058a0a8c31980050206213c4258879023205fc51c8def02ee222c12d81fd0cae31fc673831482ff51840bf856f00f104661a781ed02320c5a151c70703e20be4305427f872212347c884f1017e529c2de837706e60e140d88f930de60cc43a082a705460d4487a8a391b7a119413f8067043a2704428884f108a0edc445427f88ca28e42de94a7070a0024379827f043a27044278a2f11150d46a37835128c90a8ea5383850b7a1834151821d138221443fb83b2876f) (ReplayFast.packedGroup 6 0x150c4784049801200c4a0f8f4f0c36146433b86630e1607c4379848d095212ac0628049128a16e423a817f06e230e47fe91ba8093251453b88e3147211d40bf8ef7280a10346854031809200c4004803b8e7a0d0a018c0490e7a012439f8049007616f400280bb072200c45c5811701ce09740dc4117971604042a5854913122d940d9805329a5039e2de808901cd00ee024873f01760b1408b930f068a1c2c0f8822f00920c3401880090de616f45c58127036e0a0417a841d020e29044a88889102e00ec51d933714b900ee2de81070de6290444488170372048c05b93a7094600ec24082b6837316f40838a41274e3d620dbc0491c6a16f40188089058a1c2c0f8822f261e0d145c581270de606e430681b71116213c0a685b700ce0de4a7a41b99eb200746ad8b9e824f152c093841d12a22622093d35b24fa04f4490910d2a4e0de4679411780921cfc024830d006216f410f8b8b022e049a0dbc01d0c3608c2093d3a70de63cfc0db41178062012438581f101764c3c5c59389068a08bc08b4123981a255a08bc119083a040408c854b022e048c2a5898882471ea414c9434822f045c0899239131104662a48b6482072a1c3078a7e8177012439f80bb0e7a0122073c5bd000a18cc1cd8e3502ad02ee596839101ce040c0248f490b7a001401880090716046406f850d124a04047ac8e35020e06e437787b303ba049c02980ba82330e2c7a48b9f09064a9c27a81191ede026c4098a8715c6095c5ed4119973e1c741c58f4909064a9c5448ae7057a07bc2d48bdc820700c45c540e780921cfc024873d27f62cb4018804907222e2c1c58f49061a16f407381071eb22e7c2a4854b09ea120c1c58be513122d945f181b322a24c2405582e710a1039e018839117160e2c7a480e71c8a3d62073c5490a961c7438581f101ce19bc1c5803128da21e438e8be5020226245b286af07f6339206dc48309ea481a04dc6630135029e23a839b0a22040a024c0090092029c159803114d250b406d8263048a089c1999425147629241b48cbb28864b9a06dc0090062029c0248221285a0a9c38f8511189e0b3c06d8819044e213c84c40a780921cec5968bc90092048c0188243023209941508611086e16a41c584ff04fe1c5c0534245854e0912053c2630012299c5448be3014e2624176874a84ff18441c5827e85430124121826317b90466024824304c6048c23693a7054216a43798119003a2774335902882330a845e486110b5200241d8811885431bcc5e08b2314220e2c27f866b036d09be2c4802c814f0a9c15080a684cb0a9ca67824500bd098e0f8862f1a19090e2de8243062e048a121c0490e762cb4018804904864bec2888c4f054e036c5ee826305f22e7a131c5bd299e017c2a18301074609ba06dc0ed03fe174c38581f10e7618bcad5802f06f616e434186850c0e01e41b880db16ea38dc7418d9b05de099484291011ba5093e029830104c23bba121c0310092048c39d82428233150c08c82630b89090e1a883551792313c2a1824f06b200744ee866b04850d661d8861104fd093e508866b049d0d5638581f106b10d4662785bd1a3629042368242824700c497d8049806201240918009044308841c5878c86870ccc544433188aa5042184c1fd168d0a168fd82850ab211fa091c123009200c4184419b8c1e16a40cd42cb89060b2c23143098b7a0bf418483170cc616f40028b7f0b522e2c2c48433005a37bc58c430985fa16f40028633070a0c5c627851116e62c045b38b7f073e117c6c08eef1e7a3c02091c309024506462418b0d1311048e0248385024600c42de82fd03220c5e1c588968323198c62781f10e161bcc5b98b0116ce117c2248b6d062e27dc19889650322318438a8ac286630fdc9a143178de62c045b98b670cc6117c2248b6d0c363c8443c884b2352494402f836f17050bf69988b8685f316a4308923d05db206442785c885cf206c250426186f209820dcc5bb26ee558c1bc8292809300c40048049043208840dc82b2859f0884390833303da48f452e42b3866629c20dcc009066606e451d424f8de6079c0dbc6c10dae1b648ea85ca832355e45c541818b521bcc2e291b710a21b649b74049824600c400485bd049e01243198005030206445e0826f056606dc569843317910ace0168589179109be5e08b1b0a22313c1598b908323198c2a182ed032206a452941818cc629645b98b0116fe117c0fa8181142621244258b8b0ce227dc7f4887917061ad41e08361158653cc0db907f025e135c0164049849e048c01882cf05ce4e341848b1b009210dc5e18241179101266278b910a222c6c0048a7103e2174c20285bd0a96017c0248a0906023b5c1b889fe8093198c53c8ba509060a5c9208a13252a2144429845708c2206c3d784a104aa21cc05580b900860124137912b0eb62b4c3fc88e50cf10b9e33180310de6150c176888b1112213c40b849709e20b9c62742ed8dae1b6400e891b0c36103a167c66316e62c0422f861b142627dc1848b0116e61bcc2de8b6708922db41678cab170616dc120849306610b3e627851103e2017c1808ed71e02124c1b8916d010a18148308756849f048c01880090b7a2a1c5e38b871656150c27f824f0c6600145ed8cab17be09fc10f82cf17ca10cc0b9852515c600445db898724fe))))) (q (q (q (ReplayFast.packedGroup 6 0x19a45f185bb17da02144738b64810b15dc6de8b65040638ac31c8e4704023a6a041c02103aa3e5c05582530582004c01885bd007e1b9c37282630a2a3dec4dc827f042a0a1c05d80850246020c07a8833104e2eca041d0eb221a020c35d81b582be097a05dc66901763d240e98307036908560098951042a1b0c091427f98a60082131c03100420754009952904fe098c1408307066e231a140c3371229098e009826284ff11941a38a4084c726e41319353050219a414382df04fd0a1e18388ec85030c1c7118b1884bb09744c541d58b7a00c40ea427f860e242a0e9cb190dba16a40e940bb860e02ea132c021002600c4a7389b884c70c1c1e4425d860e235a129c28f004109164db8307121d090e1608c78832b24e40ca42218d2a0882113c70b294908863718e9c837f25940df8ac283cf1bcc58c88890dba16a440b8b7f03ce127a0e9c33d0efa2dfa010c0210e7a094a08ec54d2afd0086010811d04a5067e11687151e5a0d848ce411d806216f439d8006811f26e43098bdc810f0a2c3d0402180620194010404996fe02dc4c14021833e00c40248021150e2634047811d14b2021c538411d83a629c45438f93017e32a452e811d0a8a14ec524912d14d50476543866314e200c48e686b51102211443c811d06d2164c2c884f10aa244d4535411d950e198c379886d023a1d020e9c031239a2a1c5388a2d0e2a0cac0e98a590a86089a0e9c32b0e2a47345438a710cc61bcc654913d0d6a151429d8879149229ac425812b24a24c6a047c0210092023c5168a69278200c48e68a8714e21bcc3a083c1263610c451d408f804229c453493c10062473454386630de61c541104087a84a021a010c049033e023c0e983330606090c01892ff0cc6498c4d2825313de4f1421989a9025e008452f42438062498c05f83330486151429d9315225a4e8a121c03104861d020e9c03124c6023c024825d048a4bfc18183330cc646a441f89a5132a1c541438f5b03a612641c2838d03324c5497194c484bb00c4931808f033e09742a28a812629097601883330e824bfc331935326360c0c2de89950e2a2c642d489b30c7a14b20e9c6f3134a265419687231eb21f041c689a112a64542047c0490062498c53492110a8e023c0e98bbb04870f049a9931a83a700c497f866304ba00c45348242811f00c493192110a8e4bfc53480490b7a074c3a0808f07821dcc98d800b19560dac1c4931483a700c49088a6903a6097638a8257860626520e9c19f0606198c37985470e461e2c436883f006226540e989a904ae02ac41d912e84af122c33186f303ca295409784f1279e14da0e9c5470de6198c44c88310262401c52f850b03a5094e0188bba848b150c637424380be0a1c6378303016e2452117c9ad0a862692114d2a90551070636d8bc9173e2e2c4c484f30381021e0438a3a844f198c3798f5b227a0e149719596844332a489e41d38cc6094c7ad419f806242da08ec3c11a2903d618388f2810f0e2c8fe845f0fe6341c1f040498b7a00c40e9403f807e3ebca52403f85e60474178403b810e11d2018c009007e00c439d8342806300fc004803b001200c401f8a69285a0cac600819f03de0124004803106563004a168f4f14d21c7c113822f0ce24bdc9cd822b01ea1f9c432838510f20b44114419f858a43941e083450b76067c15286aa83bb11b45c5417b978615145af415b978215145ac4127978e14ec5db41238aee36f47854117978e15145b140e786da4daa01fc03f0e7a088205ac3f9268500fe0048031007e08c4093811702b6048c07381dd016a05ec0f740b5801200c409182310b5216f41e0873b043e08bc70d87130db22f144f78525016a0ed4471415b8062056c110417ba83e184421b41178442002401881270e76045a093c17b024d06e61c487991975049e0048031007e049c0dc8243048908c61188906848b1c340048031045e3d3c3318bef0de616f4a0f863308be4bdc1a482451e9e2fbca0f845f0e261c4461d8bc503de149423a424590da46ec89e883f06da155a121cbef0a8e14ec5998bc513de1d020dcc127001200c401f822f1e9e2fbc0dc941f08be198c3798c010e2a2224500884d229e241a118c30514fd08be7a781030c1e0c144834127801200c47a7803f17de16f4a0f86770c66001428c845f1e02251423a403f82f600c40048127007e00c400481179e9e039ca0f8b811802045c38a809b14b100fe01f817b8e76088201fc03f009355e43a0403f801200c4024941f1e9e2fbc0dc8663096600c400486f305a6117c110803f18021c54500403f88be186c33185d30de6238446d88a70e2a0af4969888d237644f44278fe905360db41b094f326d61f6483f84f1087e05ec1159581007e07bc3808742844300c40eec00925ed06e601880090e8206e453885450a76238c6a78a6a83730c1448085450a7623b46a788f8809300c40048127009206e41aa8963001200c40f7865d283e1cec0ee41ef97a62a0a0eec0e70de62224426881715120c1448084db11e106e601880490a3218bc246870b03e212a4a528371258906de46b83051391012600480310092049eabc92f6824727ec4784049801200c4a0f8f4f0c3619dc331804901ce300408b87151a9a296208bc305180223c438a809a81cf02ec18280c594e2150c52c40bb9202) (q (ReplayFast.packedGroup 6 0x311209fca0914e20ce433386f710da21e45f780e9000e2ef430a83a900662f245e1866f086605cc2d9816e81d3282433383390dee001c5de8bc9027e14446278b73029a55e49ee87f101d22b4c5e182bd033d053614b8b91029a120c3338339178218541cf815b165e055c5a6415b8e2230c46498bc282af0a5c33383390dee46ac89e8033070a1154338847f17850536241866706721bdc5d2871314f21c8c59783850f5e2d3412a8043283210a43068a9e827f2f243838b91000e2ef409f87130e2a1c445d28ad31786122c1628c8e827f1bdc0038bbd0d4204fc5e0862d27ba3234337817f10bd04fe33383390dee1c8c3d7886d10f2215c30a847112762f0c33780bb8b6603dc329401f83a202ec00f4133817e535a073c62d142d02ee2a285430a8e001c05d80d90266039c6a7814c8267533c5b78f9311c5036653d897f16f60c147c98904817702ec38381d902ae150c2a280bb03b20364099813f02b605ec0798b3a827f03bc073413396ce2e0c5bf80f38c2a0c22077c39909162e9c0b088e681b3150c0ec80d90c1a185484d815b07322dfa06cc54503b2324c22f86a101b2533c23a8a3916de0c542458ee90b9e2e9a06cc53b0b66150c22f80d91e4221e43d380e701ee018a073c53b005a4fa45e2839901c302fca5340d981c2280c0f189f68177151c06992f703ba0e0c87480bb1311034e0038bd6803f117c0a68707003e055c22f801f0d42034c33380d1259e06dc50880ef0c2a03644fc84331c2903661cf80d90cde10b42a785511406124c88340d98b66442492383e31762280a069c45f003e50b4069940d14fe272414b8f2110f221ec432885901b2035443686cd0d9e29bc07380f308664f6c0ed85b30bc619c40f740e794de27243508a2d07d62a0c1cb909b1c2a088c23a8c1a81ab1c4c38a8d1514d628b42d982c501a9036606989c908be50347908881108a21ec42c88230fea29fc0738a5d0d9a1b3c36884f9073e3e8c2c983df0bca17842638555034e09cc3e940d388be007ca1686f701a618541188a11052e0364609843317b2258c56e822d1e59036637b845f172e11245d780d913de260c41b816116fd036622f86f708922ebc27c8a1115ba1c5415e885f26d619bc1b1919d29162f62069c6f708be007c383942d01a608c45088297227a10c4389871517b22ebc56e85b313de0b14219898315d62e5c41b8b7e81a71bdc22f801f285a039c06c82c5069203cc21981db037e19bc3388a6303de16cc06940d98dee50b422f80d912c644f48dd86711f6d036637b942d08be036409991bb0e2a37bc2c48c00826719bca4586f71bde502206cd42d036e27540b98715047a03648dd40e7a85a039c99f845f0266258c3388fb72279039e22f801f0e0e50b42d98c9301ce04fc162834901e60bcc37881db037e19bc53191090a52064a0dfd1bb0d5e1b5c3698a428327298c884844b032504fe22f81330cde04fc27c82971a962b1a09fd48b014504ce22f91bb0d5e1b5c38a86d310f62b1c42c9340814737bc05140e7a85a117c4fc84f908920e7c50180a30e2a30c44ea82330a21028e22f80e72279007e383942d0d42001c5d58a7b043e283c14b80a32af207c456d8715057a1c8c42f913d0fa219bc30686031146007c09f957081471a840028633227a30ec61180a302661fa20cac70b02af18b455d414d8d421d0207bc22b10e503be278894528e502ee24583990421026e7a4846514820b142d99208811f0af437d8483051a0a541b0824d06261f2c3dd882310e2182491f85af015e02e42aa85530e8d022e2d99246810b0e14a6c4031870a20ac4208356804708b473440218aa20b8a003c02100460994003821b0219001e011873f006200840118265010a07547d38f97018226f45c4870b0582023c04d80bb1a763d446bd8e350b7a18f4003808901160d9c742409b811e3e9c4de894b1c6a3e9c7cb80c117121c2c7a8808a811f3e9c7cb80c1137a2e2400984650e160b04077808f1a763d4440882dc811f252c37985bd020e222c4278007029a4d4c17e8b831212026c593408b8b7a18f4044800702ad0216011873f0042004c018802304ca07540458f9701823e9c34a86e30b7a18d444f8b8b1312152c042808f0002468c64e820d0441023e34a86e31c9231a41008c9d1e8a0882045cf9701823e9c160801301de02ec7a4894b0e7e16f444f8e3524fa3d6458c85a9253102165208281136a26944cd865d0b560e2c51e4083860e23c2011c0210026008c248826501be448c105810d075e4c0c8019124804700847cb80ab04a6004c160803101061c2c0118fa701820c3c2dc89bd137229045f185771b7a022c3068213041e021469d90ad1af653d40008c76810b19749da805f0de6252c44688891f0a205c04281be81174ed402f80ab26a6494407b885110360216627849e8047020c385802103aa3e5c1608013006216f41138001010a14547bd89b90046084c063808b202602246444023804207547cb8083010a1454160822700023dec0188013015626e41298c53042a26f418782870aee36f45f18827193223c40118b00810b54a412140838042004c018808f004207547cb80ab00260b0401880831f4e030402f808501762f8c9a98337131103d6249948d298e14c205dc5bb032902164dc805f0b7a3d244a581e726a6) (ReplayFast.packedGroup 6 0x55e4120896901fb25fc083932881cb001c5eb82e901c903be0778b7681eb2efc4c08b9514fa2df422f883681df25ec41b8a7481cb2ef45c98b1f179a03cc5e840e3801a072c0038a4c815f0e7c034401b86a602fc1cc9560801b003439e801b1775024650c89870ce62d8a00dc00d0e7a0034071801b25ee143449280df0b6a02bc07281b32a660244a2e8fed0ace4a8c0f0816681cb468406f850d019604a47f68371044a1742057d1a10a1a02bcaaf95330366032a057c225142d006e07280e3032a006a031c9650ce62cd200dc00d0e7a2a2400d873d0019006e077800d01c62f945ee8b9f00362cb403181191715018e1cf861517162d245b2401b965a2874a168a6f003600b414b839f0c2a2e2c27a80f500c61a5437180af1d1648ac09e8f79215d03d65c5866708ca2ee40808a790e4644f41c287af0661006e59686670c2a03d400d8a410dc600cc49d81fd01fd03d69da846513122e2c27a8b0c80c716cc1fd806305260684970823c805b0de4aa7802c81df003439f800d14520034a1680e301de1c2c0f8862d189a1234574909b294e12a498182b90156143c60082cd1e9e06dc0f787bd045a2da2077c00d0e7a0034a1692f70a1e25141a9805d01a21bdc5f2898917ba2cb450e82f716ca185414b845b008a04745fc954f17ed039639f800c81c7001c00680d78e7a2f5a00dc5b3003502be3718a6f1e922f945968a89173e2f745c58ae717c60bdc953861509060af42d6885a80472cac50c8b9d17b62b8c5ef839f0045026e389855103f102562d983fb0d39023e279855101cd00c638981a4803f27243338a86803b26dc333898a801b003400f8018801b007c58d800d003e1cec596400d803e28ec00f800d00621bdc4ee8b2b0cce0ce40a68b230136507c2198ab9052e007459386710b5a08b4688814504dd007659589dd0cce00746098e1502fe0334579400d803e28ec37b808f0136007c4ee8b2b003a199c19c941f052e0254391800d0f5e2c8cabc82410dc22ae204ac53b0a86151404a400d9656277414b83390cce007445688af160e1bdc0578b01001a2ae49df8f2c815f007459589dd0dee1c1c0578ab9058a0d24179933f01d2035c0bf81930cde217a057c9dd06721bdc00e8b2b0cce222c434888d160e1bec14b82bd07d62c9c07480d702fe2c4c89e885f090e2c2a006c48309e6150c37d829706721c5413582cb08c646ac43c80b9015e003422e8ca30baa217a04dc01f165902565798b1302ae2c02047c01f0063001c58f402d86e2107a00fc01f005a2f1c39d8bc9005b007c0169339003e00c4016873b03fe4bfa016c02d0063023c003801f0062150c39d8095024d023e0188007003e023c2a18547012a026c00380d901922dbc02f8cbf1665026e06980c916de055c02f409597aa038c08b8b870732055c89783f70daa057c826408f824e4fa406487be8063007c0728031003e026c07a873b003e023c2c48f4e811f007c37b8a19067203f45c384ff173a023c9678bdf0e2203bc2318ae313de2e3a047cb9d0a222e1c27f8a19117622e40038bd504822f6c649839f021627bc571808f02fe11d4772408f992613fc1cf8c3109060ce437b8285012a0e1404791aa82172e3c0658d5281fb007c07e856b21fa3d3a07ec48b003e001c5ea8157173a3d3c0bf80d109f2035c5ef871122d62a9c1cb821081af1c1c2d9824115d6324c16280d70f69026e4dc803101a6056c07e8161019208a404d82c50b6a277a04dc16f0192026c37b88e727ee22243dd80c90e1a042c15c898927222e2a0b7c6310b66426c9048373058a33e207ec0d3003e2f9431880fd0e164f440f88c4c81fb034c00f8be50192287462782290dee03f4520816f27ee22640bd878916ce259c59d81a31a0105ee0c88b8a82df18c450b40fd8c622cdc0648511189e1bdc2d98a1723f2032c0e09053045623240b7896701fa2cea0b7c39f18ba354a0b0c01f17c9056e069801f027e2f920abc48b128a0e6428c82110bd100c600f803101cb2b6454340318062039400f80f58e7626da077c2bd06721bdc330819e8063039439d801f01de1bdc50c8bb706721c4c7a7803109e213fc27c8b87173a34f47c990fd02fe0344553959280631c4c50c83390dee03d45c38485006210cc0b9823d02ae03445978b6282af2b8c50c815704064b3a0abc2bd06721bdc0cf820317bd039e242871304d900c65ce85510ff62d8c01880e717b500c62a884850df63e8c1cf8821104600c47be40f582661c4c50c8aa7130e53345b18b1101d22e7496781a481df001c39d8bd481cb26e400f942d25ee034c07784f109fe13e407a8631027e313c2da85d10922039209fc631139503d65c38145173903be23286f70e8203243188a1d1312068ca668a1716c903a62d980e90c5a281a074cb11027d00b60ff8bba803f007c0169262810b0fdc07a402d81d2007c3508bef005a46841378740805b282414b8007177a1a845c8815717822f2430a839f010a1444627805f299e00b44f78095178611c443b83a8812b16cc649806307f6022c74492eb0976025421240858e3a03bc0bf8a3916de0e3c0c1848b10f613c40428ba681df03bc09993ea82af18b450b94cf02662dba074c01f01d2498a09fc5b305d503a600f8007177a29c45f780e9029a2f0409f8bc90e2a10cc569414d8c5a))) (q (ReplayFast.packedGroup 6 0xb042888c4f137201f403a85d1002e045c011808527ee29045968b8b0836118c1c38b3a810b16d464987b4804715dc6de8e4304021b1474a40178a22313c03a89b9143a49f41de8f4917160a44596801727ee118c5cf4017802e06b46778e891d06008c208831480eb044403a407d8012004c05589b9039e28746278511018e49f41de82c1070a173c1b895bb06ea0a4403a807d022e2dd4596808527ee290420d8b7f0d9218647774085965a14446278a1d13720a4403a9053221208ec33f857f010a14e48ab82ef242e3e0c47b82ad07a102160918dbd041101f693e83bd1e922e2ca4893f7083501d623a817f055e3a3a01ac001001a012400883970012030400981cf006a1cfc032c63b055e0444122909b0442302c9fc40358012030402e80ab002600d2024c001001a004402480ab0026073c160800918a6285c1ca863b00ca1cfc08b8b75143a26e42888c4f052201d404283ce80eb0e5403087650aee36f435d8e9480cb385447393b517121cfc7a483bd143a313c5f18b8b0cc21df2024c009018234f40fd814f0a3100d65b7825d137206ec143866d10dd008e7a4842b173e2cb406b8b6480331a5431d82af022226e4371822102ba008a008cf9700010036000801301a5001e004800713620c1c482400180021cf406c400181aa00d408a804900020354006801101fa037c0ef85d1006a3e4c386926318de00643a080eb072a153c2b593150ff6538a024c0d5001a004400080fd01be077c2e880351f26526c1ca86ef06e247d42a78019262a04547c98c6f24c61d043fd858929c5003600080fd01be00d47c9870d01aa004403a85b10c5601249318c6f00322ce427f845f0e8203ac2a7856b075e538ca7584851969000606a807d0b6200342e880110e1603f401a8019189a00041ca809907a2019423a409982661442006c01124c601f407e80d5006a18ac00c8049001a4c5423a80e118de14449e1400d81aa003403e80110c56012493180191672117c04c8a73006a014c9a183e317621b54a71407d81aa00d4008807528320e54a4e8a73166e00641cf811524c6006498a8459167211d430a8ee880eb035401a8011022a18ea024c5cf01a900d601a873b01b100d607e80110092037c01a91a101962c5a01ac04901aa03f4008850b24c6006459c845f006a4c5423a866501b210cc3dc80cb18de4d3c03e81ea80bf153c0fc40358022012407e92631672006422f850b09e2037c06a80350e160364075894d0a9e13342b58395293e538c1f18a05090a31ba024c0d5006a03f4008805f0146498c00c80d900924c5423a8075278631ba03ac0cb01dd01262d883950ba2012416d80cb013a04b436f807511064dfc2118379038901260f985f1000207140658b17009204b206cc0111775028e288805f81aa00d4008848d24c6006459c845f00be060c69e93eb262a11d43328099186e2c5498187b90145026600c926309f229ca02fc01101aa03f42468b390032498c01a85b109e20e5c2e8860d0e822ba498187b901b24c5423a85450cca026416d814114e6017c2a78551251a538a02fcb3908be2cf402f8715182208044ca40998c1a2ce42f8800105c2026463d854f06c22cf206cc00d01aa123401a85b1002203f400c874126061ee457483970ba2183427892631672117c25782df01b2239c089931b27d62b3432d805f0a9e026416d82ef069e01e4028842704c20f8c532866f23761b3c68140998e1617ac170873880bf117c59e8fc90dee4732024c075030900d607e80d5002203fc01a870d01be526c61f86ef058a032c3dc9263003218ec537805f1672174458b845f072a13c498a847506e21994893854f1f9230ec5fe86150092503201ac01101aa03fc93180190c76313c2888b37023a2ce422f811b253a00d479d809904d1046e0e38c7d072a11d2025c0351e76046c025411d80de01dc23e8035038d046622f9234822f469c7d7832081ff18ec4e540fd802242da077c70b06e22c5c2e787b1246d03661d683f08127024c5a540d58022001c56240b38cb62c32008c00d0396001c9e4800d039603bc00681cb002101f638a80d500fa2ff2008c0b30022001c53d8333149a037c5ea8bbd16aa11742a2818b1756003412382d3163e11d407e80d9092a4c74719839b1852366420d91f7219245aa07ec007163e29ec1998b55149a46845bd8089073630a40f540f58f660b62008c0b3001a001c52680f50e8210cc0b98589002103d600380b3149a32fc5bd8a7b17562f544bf80b7177a25fc0d18543163e562c22f94c50f0620fc0978815093e471424086d9175a444c07e40b38166072c00640b3800e4f2405940e586560ccc51640d7870e4c02059c00d0396001c06b80b301ca029a071c551246902ce0038bd501ca003407180ff08ea02fc0d88007163e2ef405980f517ae16e43f082a282171c4c3d140ff800e03945d58475163e2f545c98bbd016613e45eb80ff01eb2e4c58f8633000a2f341cf8ee906f2456c87a8f050aa22eb2072c0e501df001c06b40e5801a038c072805304c20c04540851101de1c2c0f885b90c0d03be0038b93177a2c7c27c8005049e0e7c5e640e5800e2eac58f8bbd172613e45ea845f01ca144407780ff01e903be27c8633000a03bc780839f2a9e3bba072c007177a2c7c5c984f91756117c5eb80e501ff) (q (ReplayFast.packedGroup 6 0x12a20c5c013030f072c03b414382860c920c2c9f3173d060e3898d3e83030e0489b417b873e3b920b9c001128505be30881b882570cd409541618c2a2d1a0aec0011981056e0008b3082af000497c414f80024cb20a6c0011e71051e0008f348283185c26f41338002513a096c665194504ae33390f2825315148d640cd8cca0332093c3e323dd0496333866513ba004457940cd88ba0332091c223154904762d6843a81b7186c06d411b8cbe46fa08bc27d1115044e439861f127504460008b28821b1bdc19c86671131032e16186ef01960e5c254850b0ed5040e163826681ab031c164800901aa26da080cbc72652261a07fc001020203fc4c841018012289417d8a8a81ff0bfc54540fd836600f207ac60900022a32077c3a5150d03b60aa878e81d72c9c1cf8b9881c3025c50f40df8df62e7a06cc2fb00022aba06bc001127d035617f804a81a7148401e404b8002012c50f40cf81da00f2011c023154501864549500807b018401e40c98b6624e2063c0012505031639e80248187000454c82fb05fe293c00489a2816b0e149a1408583d2433ca2c40258002009417d80c500120bfc11740558b5a015200acb8f150d004608a808523d6072c00a801712a212d400885b5072a4d0c09b83790c1606ba042c0110186236405a8053072a1b549a19219063e031a008c1150022030c46c80b500a61b5404280c7a622051a042c0c311b2285c0e5811500221ba43738139010a1d042df863a80231ba406188d900a647ac0e5801712a21b549b28011028d02d61ca80b48187030c1ca92428187031c0d98a17072a4d0c22086c30185031e0e795cb022a0a3c01e40c3a6fe34c2058c6650ab902a600080a92a2502b624387fc8153004c5ee40a38aa214ec44c91d7106206645a2409d8dee09aa030c00900c102660008648812f250c05b8a9c812b00049ae8a5c8123040c53d408d8796022e0458a3b0002278a045c0011526002417f899a810b08d420e89508107020c51a800105f62a3a041c0010012265c17f8a8e80e714fc039408180021cec598407d839e01de00093f480c30004a194049818602fc01ec0011f0d00d6331835e804b2a742a18aa88047012403b8ab30d4200d40128943007a2a3438a8aa900460e1455586630de60fec0098637143e2ab4196860f236e150c0958a9c80471a8401a80251286008c1fd9343007a0a12011c03515560fec3508025128611fc22a86632266008c5508a9d152613d41c5861b0b9a214442587f710f23c3c357824b155900d655986a1006a250c1ca818707f64d0c04a40358a4a2a841fd8637155a004c50f814900ee00d4030848b06e22a740658a93288e1444999402580ee2aa455883fb00fa2aac3318ab3002618dc2928035143e2ab4550848109160cec3078a9d016e13cc0c0914d1ac60e1440c8025151900d6883872b0026287c19d83fb0c6e2ab40a4807d156202041c29113025e022c32a8aab0456198c0fa81a917fe214c36d8a8d0f8208e44e68035059902068899107031e04bc1fd941d00c211fc8fd8aab012e198c03c8ab300261a3c50f8655045608ec5ff8a8c80fb151c55480778e7a2aca03ad10d0dda019a039c5ab0cb63c9c2eb882d105e213440192c70d4a436a032c61b071202348f185cc80c7301c2058bf28097004c559403f866a199c79640378672085a01ac0b111ba02ac05b8a9d006e2a8401f833b006a0126558873b156500fe2a385411552479455140358cce2a4c01a8aa90e7a55848f28385073211949908aaa806b199c37b845f08922a8c8978385073200d45554037815602dc0828a9c806b117c30d8a128047008c01a8b711f0d00d605f81b302d5008e0118b7911b9008e02980ed047e3e1a00cc0bf2ac1005e039806d0569005603b902e802309ec190400d815a3d2a003c453208d0006003800d19d60002003c001000e2c740064007801a000408680070001003600b800d00020b0400893d106ea2ba2008c0010026005c00082c1001a2ba488d8001002e1c2c0068011004603041608ae91f4e02ac00481cf0b6202a47ec8811002a4e1c0898f83055e0ef45c4895b040e007400c401585822ba40608009039e07cc2f591091eda00540cb8fcb242e0abc4ad88f6802b3e9c06080ab00120abc27881130a2203d42ce8fef084a044400a4023802e00342d880010582008c88c8ae88047000416080170022089c2f58035001a002401b81f3039e1c2c574848d18a6124c40890c500463db432094bd1909008e2818009006e02ac0e7803f2946503c09280810202008a01fc5030012073c15782c105e6485c47b40238012033c01140358002005c16080110a2e54a463c40178002002400b8fa7058200fc38380070192000400b8fa72a52140c0008009002e3e9c160803f0e0e001c0e7952902220abc28b80370c76019463a8e9706e24fe41e38e88802b49f406883bd08ca37d44b289f700c600545f9402388ca00646fa8082803311946fa89a4802f000400681cf0092004c004801700321cfc31d82af022226e484d82210d2a1b8c52093f9184a18840484019802e00340008011039e012401a85b50b9e1cfc1b88009018e004c16082af022226e400c8c65023e256c0258c21183e024200cd1a7022e2fb400c4017801a00040088009039e012401a85b524fa0ef402e80ab0026) (ReplayFast.packedGroup 6 0xc7c0a9406981062a94152814301062a941528068810701340a18069827203b2005c73d001500ce0098102801701a40058083026a147401981bb004a004c5378707153a008c5258703015216b438887050e0e2a8424186f90cb602cc86e904b1519020e005803303261c0c0548025002629bc3838069153a2aa454b808315561cec55881cb139a023c36b85ad01762aba047c45d0cca1c143838aa109061be40ca88371286437454687152b6d020e382870715421c0c0548797149501a617d8032801b0e1c045400b8e0602a40dd80250e0a1b949da800d00163d4c5b38b8d1676020c1c387e5093a2e6440c873b10061d345ce86650c2a05c2005c00d0e0602a40dd80250e0e1be40058a9d15522a8c54b8551015e2a4a005c00d0e0602a4061800b00d2022c0b78b4280d31c0c054800b0b5216f406180330576004c537808e8017030c0068705276a06ec0058b6d16f62cd42a8870301521c1437c8b010d9205847d188c507c6208c5c1949710824b545c3400b8186003438180a9004a002c0458b4308b20e7c1ee86150e762eda005c0c300660aec0068705276a1c0c05481bb004a004c53786f90dca1c4c2a8806916aa02f406e867d0ca20f8c0b0800a81bb2f5419981f8817b02f406e81f680d300cc06185510576003438293b50e0602a40dd8025002629bc37c80e301ce16b45af8b2701d601a2073c55103920efc0fb40e381861c0c05481bb0e0a144464981190115030e019800d0e0a4ed438180a90376009437c80c3174a2d3407185a90b5a2ef45e1873b0a22324c58d847502fe05ea071c713057652cc44340dd8b5216b45e8400d801a022c38280330e0602a40dd801314de1c1c37c80dd0e76039a06ecf71276a009430a80dd17222aa45e1839f0576345a06ecf71276a038c5508b9905760372071c45f01e62e0c0718bb281cf2f7c5e38ab1173a2edc2d682bb0391003638180a903761c1400680e70a22324c39d8b9d176e2cac5e38119873e1b942a8816107c6065c77640e7801a1c1401987030152004c537870701ce2f1c5588b9d17aa2edc15d85a903922caa073c0e70e0a4ed40198703015206ec01287070df21b9433e95070a22002c3288f1b07c60de40c0839f024a30c471d8ef1155204645de418195422e345c982bb0e2632ca092c39f02c23e2c6188e3b175a2a8c08cc5dd07160aec44340e780661c0c054801314de1c1c38280c316ce2a745b68b7b057616a4047c1c90015003638280330e0602a40dd801314de1c1c04780c316ce2a745b682bb001a2dec2d481c9160100360618b6716da1544350851116021b24649845f1dda0034772408f8e0a004c04a86a100661c0c05481bb004a004c53781810382023c5d68bbd043e283c2a8833901cd023e0e0801314de00940dd8703015200cc38293b50a22324c0e3808f0356022c501896f073e199c6188b0c811f004ca16808f0116280c30a839f08be199c14b81c4811f154404781190249071e38187050326324c28881c1015206ec5048b1b0c2a0e7c777829704463a220e0c0130222009438180a90302064c0e081cb1759070638180a9037600940d5c5510232022a0c0c1ab011500ce38180a9037600940098a6f0e0a29c452e8a590e76031c0198a7b0122198c3cb8a49030227241248a83026a29aca16808e83031c0c05487050026297453d81c7070a1e5c5248707143e07040e684552486424440c914d002624f453d8663105e210c0c08a6b02fa29a468a888a839b004c38180a90e0a29743cb8a490dca073440c8843229a164c055819922a2068c49e41cd8cc61d3413e86af2b2a2a0a0e3c29d247900ce0c981cb0e76004c0638a590e0a29742418703015206ec0128a6f0dca272400f942d038e345407791ab271600ca0e3c29714ba29c4054802514de14446498a3b0c2a0e7c22f81c5986244f20e0ca2d057e1c5424181cc8047008c55740b395422abc4a18483016506fe009811083771c1462741b98cca54220dbc7130a8221b20d9c63b140d06c6111909a835b1cf408841a98012004c4dc41a7891a41520d2c013013102ee2a2845d0cce0cd442f888b0cde1eac05d414d811628c4523404b85fe07fc0a6804a8343004c5dc419f8e7a29c20cbc7310ca1065600989bb21ba245a0c9c01300ed06462228aec831f292449e8045139106361fa82790ca105e632d8a1a82c3154478c84870df60e7c27c8bce829f1854045414384720c941a680ec80eb0dcc11c817900ea063432a41058012031a081c73b018d03762d6908d02c1030605280dd007a03040ad40dd820a00f2065c14f14f500ee029803b248502960008029014a004c08140a5805e0294285803c814b1224052933b217d02960148239091212a469d86ed06e6019a014c029005f3e4c01e4029802600f40c7850b0f3e00a401782a500ed00be2858489014a142c3828489005d00a601e850b031e1e7c382848900520294017c4e90aea00bc2b940a58e0a0374017857300f20eac272402f869608d40a14029807a06440c781930a16251439e80130052075c39d802f08ea0292014c5b5072e4ffc0658028832700f428587050026122408284a91ed2467a0c8c18b007a142c4a2821d002629a43cf8f710e7a2dbc021801317561cf4244873b095205fc1c291f701ad063e01e80010a161c1400984892a72)))) (q (q (ReplayFast.packedGroup 6 0x1eac09781fb145a29240c78159002a07f4115812b020b2b64082401594e207bc00f81a1002a019409e83e3028d0056538809f122e07b44eb801483fb29c404f891703de007c0c78a491116200c0fe401595121cec00a41fd825e07bc00f814707c60fa454195b90cad051e0a3841483f724f404f89c9122e07bc00f871507de1c8c3ed878b15121c541858a710346007c39d807b018e2924a29829705aa0c4442a41f7838a153c96a84f1251612a41b9816083c71cf4538873b018e153c0ef81ed25a901ce24380f300e507762428072813f00a4516871503de1ee400f8a8914521c8c3e8893d07de20fc53881dd013e053452e81e30a9e069c9a341e3951207745148029145a1c540f787b9003e1cec39187d1018e24f41f78a710346027c0a6883f01d607140f681190b25027e0148a2d127a04c404f41dd805228b438a81ef0f72007c39187d1025e027e172809e81170eec04541b9873e022a0d3c4f9011505f627f808a81d714cc075416d8a6a03aa0b0c53701d504f629c80ea82170fec07540e7880203aa06dc3f701d502d62b880ea816715bc07540a5827a03aa051c49301d5019624780ea80a31c4c05140358a76042a018c7150f2900a654480650052353c54480650e7a00a4028801f0e76031c01a8d1514de00c449e8a7103da0742018ca8900ca1cf40148051004a296439d80c7006a036400889f50196297406d808a80532a2439e80eb005250940758a890e7a29c439d80c70062046449e8a89005229bc39e8a71006a345400f9328806303ac0148a59090a2a24032873d14e214ec39d80c7006a036400880cb111e022a014ca8900ca1cf4538853b0e7600d4063802914ba022c243855109f2117c2c68a0527fa21041f1812f10464f1450f86ff09820e740188399034d00c6544873b018e019439e8a710116117c01a802914ba13e429d85510b1a20fc4258487140a0f8c06c801f01962eac30d8031016a4812032c03501b22a2439d80c7003e29240fd80e7175628a4538845d00ca03ac1f480a5005229745d884870aa213c40b6852b007a0e144be8a68814b292406c80eb02c22962032ca89145229c452480351a2a007c05980a513ea019452c40b39452039c544873b016605f405340b394ba28a453880e701962924544873b018e02cc52c9597146502ce544873b145229c40738bab1492031c01a8d15091602cc49e8a69016235848f7417d949200d406c83e901d60f8c5148a7101ce2eac54481fb0e76031c68a91bd21ea24f42a78a690283068c0dc40e783162a22032c93d14d2039a01aca890e76031c3af83c10152287c0be866f006a292403286cf1756072c39e898d028229c2032ca89006a29240fd817d0cde1cec063806501d61c4c1e08a1f0ebe07dc00f886d10f207040e581dc8383292439d80c7012209c40cf403595121cec063806501d61c4c3af80a903ee471c01a417d95121cec063806501d61c4c3af80a903ee38f401ac0cb17561cf4538853b006901960be8064835f1ddc01e411988be022a00fca89023207043438ad9018e19945248663019606bc56c80c70cc6032c0e5801e83832b6406386651492046433181c1019504260458a7109e2509427c810914b9046608c80d88367031c00f86650cc6292400880ca8233198432e89c9030e032a03dc1fd048e29c40d9807b023106ce0f780250a76078c075411983fa07fc5d58a6f0b6604640d941ff848e007c0638a2d065e1c54538886d10f2022ca06920c80f707f4ac0822b048e01ec30680c714e2022c90688790f4e21ca0fec0c7048e51e451681fd1e3a027a0fecb690f9907ee2a2819e83ef29a454483c100d22fea0eec2ff1319027e0008a1e80b71cec7018013127a063c0d1805b013e11ec66a40c9853e064a032c5bb0192032c0ee866521d619bc032808a83eb02dc0f9c2c9013107c609781e483bb07c40ee8a4883e30b2406b41dd801207720b9c2fb02e507be0f781f103e507be0f7873d123d07ce00081f303ea152c87841f5a4ea07ce02581f3001224f42a58a5883e724542a589a483e307bc1ae803c83df0edc00981ee80a31cec1fb8ba3072643d40288f4b291907be9e0800105f604442a3894283d7068c49341e980962652018ca7114ba24f427c803083cf065c4e441e1809626320efc56b01d5077602589a08103040c04041db809626920eac2fb151902ce245813d0165074e96880ea81b303645f141d198c2022a06cc01301b22a0a0e6c0c7003e07263338196838f0c7498641c5891603aa01fc297007d019e378837f00cd07061fc9108837b141c07541bba25e03aa0d5c3e3035314c407541a1a51a03aa082c105136d065e00093ca832b0b2439e815a83030b240ad417b89ea022a0b8c4f1170a022a0b7c713090e348c37d8f7e8197032c5eb41618fca022a0aac6f7066622320a6d2af01d5051e22c808a8197004c06541438de6329209dcbe502762f8a09ad25117a90496130844317c101661cc85b5031a0ac41fc8765040645b402c8624823303a401e40418082022a081c04b035101f60e5807c81e70e2404540e38586038a076c61b011503ae0d0814681cf07ac04540e3a29600f206ec2d70989027e04f81bc818708dca60825e817b053453840b39aae2e9a027c04f1f56059a02cc1550c9e0162057cae50079023e02782030107) (q (ReplayFast.packedGroup 6 0xc009942c80e3000c009942d00e2000c003803b0e261cf4012801314de043c44c88310a4e04bc19283270dda1cb432940718006004ca168001005e3c6c001800700761c4c39e8025002629bc087873b0a5622642a788310a4e04bc01b85bb040a1944337806900e2506430680750107107c027c04f08f901d6389817f2376031a038c0a9072a173c1b8847502fe3bec76f85db1c7d01a6001805980260762026c19b25050106389888b0e9a2234054873b0026032c0e080f1139a2dac5584037800e002c017873b256a010439c402f8e7a001c012801314de002c001810f0e76560431b942d07c600bc10f8037007614ac2a7858500830c6490c403b890a069201bc0030e7a043c39d802f0c6e001c052810b029a029a017c0030e7a043cac086870c6e001c0058001006d001e00080030e7a043c39d8013000e560438186370d0e00bc01bc3792b4100be001810f00761c4ca1680cb005e27240638a710a764eec43c80ed02323c82017c003019608ac087803b005e055c389853b006e0a5c9c0402f8006065a003c003000e065c00386f70e7a000c087803b0e26004ca1680010e7600bc065804100b20134558806781762a5a026c2fb000d010637b80a90e262f1c3338297029e01640bf8a57227900be0548003021e00ec009942d0e7619ac01780410a76055a020c5a90dee1c4c0cd888d1562060c5ce403b814a071401cc0e702c1001e017801300021cf4538873b0366000c054942d021e2974003834d0e5e3f542fe81d30a76121c2a8803922120f8c1bc852b186631042ef8c14807314ec38980a90e76004c063819b0195001e001873d00261ceca168a7114ba001c06380a906461bbc01c8091174e0dc431981190372056477440398e7a0c8c3778397174d001e0d9812f014a1c4c29d9007106200f444c80bf29ae2eaa001c0010006001c01d80530e5200e418d8152807300ec46c8003000e0d341a58041007201e2020c03b11b206640298169000e000c394873d067e01f406580410cba1c440098029284602fc0128153063247ac14588948077000c003806900ce0d341a5807d0082004c014873b00760294059804c80d3000c009820a80cf000c0098029032a000c020801300521cec03e803b014a082201dc0cb01ae055c1f480c706661c4437980f323dd001e00382350006019c034870500e200ec01c857280e3014c04188d880d301a4001873d046a01d401d8085031201c493d403b8076254203ac0030e7a014c46c831f0b0e054c005807387262e9a01dc73d046a1cec05080730272556401d87390726002a039c73b06461ba439c916d28cd01a611a80a511b200e4042820880cf001c11a822b0082000c009802900fa032c033807300d2029419186ef01d602cc05a804d80f20134057816680d3032c115819514ae0ccc2d5865d0e221bcc444930b07d201a2039c02f0e7a435c01281df06660bec98583e9152d01a654b80ad1675019e03e80cb008219742d58007045619bc32388630e22000c00980290e7a1cac03483230dde019c075406980061cf403e80cb008219742d5864710c61c440098029014a019e52b8154800f01f406580410006004c0148325014a001c8f5873d04be295c0af8067070a529c04440678b56197438883331479001e95c80030e761cf414583210dda1ba415c8325014a04e403e80cb008216ac32e8711002600a437980c900ce1fb415280070e721a4422681370152516452b811d16c60ccc08b4007825e1cec009854f0322112c003857328b202a452b811d02de2cea033c01303ad010600180d900d2064a001c1dd0e7e03f409c8075038e0c6c02080d900e60d142dd80030e16019a039cfd50f1d010607e8075038e029409c812f00fa032c000916323d603ec02080c116ca01cc5cf40fb83ba1cfc5f2407583ba03ec03a8481035d01d60ee80fb018203f40528139025e01f4065811b21c20c8437782b90dda0b140c281ff040e03647b2807503ae529c3f681b4840f1c4c37985ab10e220b410841ff80a60e4c8f8411b83ba03f40528139025e01f4065822b047203642d5811b046a014c20e8393085103ee07e80a5025e077403e80cb041a439419080d9045608d42d5820701f6083c0ff811b823621ac41882119e4e2d92107c333005103ee03e80cb03ba1cfc07e80a5020e081c06c8139025e1bcc4f680fb0b561bcc88f83e316ca1074a2c420d841e077207ec1dd01fa083208dc11b16c908360b381dd041a083e161820a841b096c193420b832a00a2104c0a301d50776040874080832d945c5804103b9081e2428b8a840305f453c411d8dee1c4452b8201023a21a4432888b10f2086454282b2840319c406341ff8b1600f20fec17b08c507ee02589b90012056a0b6c9cd008a2a5a0acc39308e904ae5e38f19173904260e284aa820b36ec5e440159452012c082893d002a027c0958159021227220acc7130e222a0c08580a3035104ae49e8a71013e272448b81ef003e29240c788550f161c8c544873b018e0a5c0ac401594e2027c4e4812f002a1c4c3888a8915061cec0638297025629240c7815988ba051e02d8c1d256e2fd2095c10b02d9005600a809f139224f456c80c70213007c538959d10f20464790932901da04240654015813e272449e8a710346007c02581ef122e1c8c3c5888b1006) (ReplayFast.packedGroup 6 0x160c0e281a906e22e9c0fb400b8026000c18580e5006a1c5403886f7000e01d40198095034e0db44eb40078026000c18580e500821c5401a858314de009444c88450066001c5248a5900ce00fc006848103c606ac8f740078006004c53780410616039401a8583004a00cc39d817f000e036406b80990e2a22347f48889102e222c401803f02fa00344eb81f908361d2c8f78417247a46ac0ba807f0a9e02e41f183e70ab6120441a813d0eba04bc26a8046800f004c06b801314de00d401980030616039438a80070b6602640c3800d024e1a72003c0350b061cec0bf84750026000c18580e50e2a29bc01980cb073602240768ed123de327c319400380261cf40888033000e02840208013000600bc48b81ef009a222c3d5804f00e2065c0b9804500150136050802f0006004c37b804d1279013e39d8013018e013c524404d8b06052439d80130dee2724063818f017a0a5c0d1805b00c500d600981ac80170a5c12a40078026024c39e802f00061cec00980071392031c0c78a71017a0a5c0a340078e7a004c088802f02e6000c0cb803300e2001c06580450e22036436b8719052e321c13b87ad252e201464f8860800f1c4406c873d005e000c39d80130099000e009800700062af451682570026039439d873d01fe2b8c06c81cb0196151407980ed1955000e06c800b006a000403a801300660254009802900060ccc37b804103de1c44878889910620bec54b805707d23c6439e815680af004c39e811103ca0504097854f034100d600580d9015601d4001801300520ccc0f786f70e22010439d889910622114038873d00ae00d404a405780ea261c5e3817102120fa409540358006004c0148333008207bc38886f7113201c439e88310e7600d402b83e9090e3c644f6814b12ed015e0f78899100a02ac0e28109095e13c41c2817f23ee104c0a883e312ee017c0d440358006004c0148333008207bc38886f711322114038873d0156044422e879b006a0182005c0010006004c01483330dee01040f780d90e22028c39e88991036002c39d8071037e015c1bc808f24ea453487882fb15622a84058806503be29b2047c0030026023c01440578e22000c39e81bf002600a419986f703de226440d878900ae07d40b940578006004c0149275229a0bec4a18aa10f9e01940ef805681471cf40208071037e004c0148333007e0262038c01301ad001e050873d000e1d7c0c580cb00664a5c03840a18026024e516800103a901c6065875f015216a40098029066607bc5d580410e76031c06b811108ba1e04445807105161d2409640718472024c552929f183a0db460440418e76004c020406f86f2107c092847480db1bdc39187c1000201c2030c1c513e1015e097813c802f000400180a3014208e403786ed0cae005c192806100ae01b4aa380e680c308e437686531eca0b0c55292b909da018415281d680c31bb40618aa50472195c05282b4802f08e403786ed0ca63d9432b937520de018402b8aa52572005c052c12306f24b1202bc3f900ad01be11c825121ca2334037916305122d2c1fc86548143000c05180cb14820284426815b001204ec4dc40a3839e056a050c1ef17ca050c4c4408f85f6038201dc02f007501ae52c800903b500ee041803b0e76060201dc03b00d6020a042c10b083d00ee000803b0302020a01dc0830592245c37b81ef00ea1cf404280e1139a250c55486670076068c14b86db0572357c4458895025e1eac19f80f706510216041819701060aec0b9803b80ea0694333873d0592245c0428713007604cc58640858592199c0888075034a02dc37b81ef00ca077c0a681a9025e0f8c04280d7037a03643888ba8810b01143c38860803b012c00e4083820601d452c893d003e29bc00a854f151215940ef8a710e2605f454d40758182034c03a81d880f329c408c80c680eb051401e4071859a012c15d898e80d70b24063406993921cf403d406794b2152400f9425001a46aa02ec0e5000650b2027ca69127a00542a78140809b017437b8001018e04440b982fb032e068c033816d052e2fc44df8bf48083031c33280d6807f003410040398222154404a4037801207a2017c00700022acc17d80e31511001e001873d021e001c05280a30071001e003800b00061cf4087873b005e087c068803f0e5a1cbca858037221100fe39e810f0b6600fc9078323064254441ca818d011e01e201fc3950e7a043c155803f063e080a01fc73d021e16cc0c6873b009d00be03480030e761cf4009800714de0094389810f00e20f8c02686ed0cae08ac03a8651007e0004017831f00821a3400586ef122601ac1ca808280d701ac389801314de0094436883f0e7611d40bf916b0b1a147c6e483651b9d01ae0be81a480831c4c0098a6f0e7a009439d88991036222c3a6865704561944347866f00760a2c0b2806b055e3d042128163008202ac0d8838502fe128c3598b86809b000c39e810f00ea01c41f18007005e0094000808506461cb438980a90e76004c884804d0195021604280030e7a001c389801314de009439d822b014200fe5e3803f141102860018013000e29bc39e8025007601d4042800b021e455c3898899106204bc291854f0e721934803801316c20252033c9cd1562019c554408580e20f8c001873d021e1954396832080eb))) (q (q (ReplayFast.packedGroup 5 0x1c4c3b787bb06661c8c04b808101ea0b3415c800d0472005c3ef8156801b001c31f80010006002417d80230022025c006800b03de0b24389848506661df401d817b012900360f9800980d60044006893d00120572006c103066e1bd4003801103de0204005809f004e2a24001808314ba120c00e8015102a06dc514810b03da18dc07c8385001a032c04891a8802b004437a809f0106297424189c9002a153c3ed882128a6000401280e0804f1bd400880150a9e020c52e8a2914e207b439a4007802207bc00580d90e2207ec0098a69000e29640418a5d03fa07ec06c80110026001c49e8a6914b229bc04f808314ba120c4e480150a9e07bc0bc88210fb60004070801d28a600960bd80dc803b004c0d1819e800f07ec009809903f600440098a6f01b21c4400580070906121439e801d02e602540ab81f102990076008801c800f004400e8006803f0d2416280d92af202a48a98054800f07ec009800b01b21c4400881ef14d21df439e80068023000401780110102007c0ca87408023007c0409381003e1bdc164805d0016009438a80c511161eac013801f0dee0b2402e800b0e2a031439187c111161eac00180d905f600441158bff025e182443980ab04b22732008c0030e2a0b2402e86f711161eac43688792b0202a40cd80cb002227340a78112804f000c01380cb00220bec1f289cc804f007c06282c900ba03b49a9402583aa007e00f802f006e28b200fc103003e28a4012401f943e0d0402e8a6f0e2a002c44680311fd204bc78e822b003e2a2400188d923d60664043401f9392007c39e81fa803f0c2c040815b00f6000a00ec0b702e5002e0fd800b0065005e39e8016801b042c88485b30cae0a0c0428427047a00bc013400b8cca002c0208b648017196c06c83f90cc6032c32d80d9001a16cc0058656801b0724350801f00120072005c39505b9001e0098132800700d40198071000e01d42c1801300060c2c072871500821cec23a800b14ba069c00681c5007e0f8c1bc8045107e1e6c0d1893d06e62e9a022c45d0a8a01d42c1880110da221461b8c2f070a022c28c81bb023e2f9a01fc007006a004c001830b01ca160c019807100ea002c52e800d038a069c39d847508ba1c540d481610a9e02d40fc8bab186e14646ac8397037500360d3845d013626642a8848717621b3406c92d507c6210431b8823015206e4260400b806a160c39d8475006601c422e8545000e01d400980030616039438a80410dee0274094883f10f220c400580cd0d6618340a780ed0cde02a406587030b621804301837922120364693800d030e0fa478c8e6b045a27e2006c07506f2) (ReplayFast.packedGroup 4 0x442000c1fb01961cec00580010c66001402c8011000e000c03a802d0152004c072873b0096033c01e80d5012a06e400781ef0cc61c5470d400f848e101402980bf1a0a05ac13a800f02423242008c00b0141000600880030002005440580d8802b1cf4009800b01ca001c06586f30cba005408881a70092014200ac0030e7a001c03a81c500e50006005800109c603644b1873d00260444005800d0e76087c0f7801301ca032c37981a7002a03b408c92df03d645aa00ac0cb0de607bc009800b01ca1cec10f888b109e513409a808d02010006001873b01961cf40008663020e2f1c5538637034e0f8c010810a8003032c009800b0e7a1bcc04f800102ae0bec0d38a8d0e2a0072006c0030e76004c034400b802600bc53481ef0e76032c00580d9020e1c442d58011001a0e1451e40118026001c03a8094801b067439d8017005e004c014800b01b2041c00680cb0de629a40f78711111216ac00887fd002a069c000801d8e762ac40e88942802b004c0178a6903de1cec3798bc715520c0c00f89ac8023000c39d801700de120424385bf01b6527a006c01314d2032c37981ef0e22222c39d80a904fa031a005c003033a001c03a875f02ed00260dc8c48800f020406a80090302002c00881ef001205cc37b80070c7e000400182fb0046)) (q (ReplayFast.packedGroup 3 0x2ac436881f096220fc278800917224d1c4b3400b800a50b400580d5001a001c00780008017001c00080c70016003e306814f191a02a2005c02f03de1c4c44586f7000e01d452e80010096263401e8971128a03a41ae80a909e2044401c8079037203bc216400580160012006c2970002001c3d5874d04aa3c84021845529b500160f38001000e01d404980050e761cfc5cf8a89020a045424386f703862622002c15b285a024c001800d000a0f8c96987ab001e031a002c00d012603540038075012a1c4c0868831090e3c642938131000a05ca007c2970002001c1cc937b084d002e0f7853b000b0004003803d0036) (ReplayFast.packedGroup 2 0x100fa040c0018007000a07140008075073200245d38019007900260008007000a0e6406d802a800b00040038005027e01da002c1cd000a000e001815a800b0014a1680090016079a004c02f03de000400383990e2601d439d873f0eaa04fc08280a901be078403686f702aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43058 : (runProg 6 (evenMask 217) (s43058,get4 s43058 0) p43058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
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
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h60 h63 h64 h82 h94 h96 h97 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u33 := (R u97 Z1659 97)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s43058 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3672,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u28 Z975 28),Z5289,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u97 Z1914 97),Z6173,(R u97 Z1914 97),(R u97 Z1914 97)⟩,⟨Z2660,Z7464,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z337 7),Z3831,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),Z5412,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,Z6852,Z2083,Z2083⟩,⟨Z2855,Z7707,Z2855,Z2855⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4887 u60 60) u124 124),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R (R (R Z5670 u60 60) u100 100) u124 124),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2255,Z7015,Z2255,Z2255⟩,⟨(R (R Z3043 u60 60) u63 63),Z7844,(R (R Z3043 u60 60) u63 63),(R (R Z3043 u60 60) u63 63)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5046 u63 63),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u97 (R u65 Z1704 65) 97),Z5783,(R u97 (R u65 Z1704 65) 97),(R u97 (R u65 Z1704 65) 97)⟩,⟨Z2453,Z7241,Z2453,Z2453⟩,Z3451⟩⟩,⟨⟨⟨Z156,Z3718,Z156,Z156⟩,⟨(R u82 Z1008 82),(R Z5328 u100 100),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R Z1972 u110 110),Z6519,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2685,Z7484,Z2685,Z2685⟩⟩,⟨⟨(R u71 Z369 71),Z3878,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1212,(R (R Z5479 u60 60) u124 124),Z1212,Z1212⟩,⟨Z2160,Z6885,Z2160,Z2160⟩,⟨Z2878,Z7770,Z2878,Z2878⟩⟩,⟨⟨Z590,Z4929,Z590,Z590⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5699 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2316,Z7059,Z2316,Z2316⟩,(R u62 Z3193 62)⟩,⟨⟨Z773,(R (R Z5146 u60 60) u124 124),Z773,Z773⟩,⟨(R Z1787 u33 33),Z5818,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u128 Z2499 128),Z7272,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3760,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1073 u69 69),Z5365,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u71 Z2007 71),Z6705,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2731,Z7625,Z2731,Z2731⟩⟩,⟨⟨Z482,Z4745,Z482,Z482⟩,⟨(R u121 Z1265 121),Z5544,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2210,Z6909,Z2210,Z2210⟩,⟨Z2914,Z7798,Z2914,Z2914⟩⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4955,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R u32 Z1554 32),Z5729,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u62 Z2358 62),Z7123,(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R u128 (R (R Z3315 u96 96) u124 124) 128)⟩,⟨⟨(R Z810 u96 96),Z5200,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1825,(R (R Z5845 u60 60) u124 124),Z1825,Z1825⟩,⟨Z2563,Z7305,Z2563,Z2563⟩,Z3570⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3800,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1129,Z5390,Z1129,Z1129⟩,⟨Z2049,Z6789,Z2049,Z2049⟩,⟨(R u62 Z2781 62),Z7665,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z538,(R (R Z4824 u60 60) u124 124),Z538,Z538⟩,⟨Z1378,(R Z5583 u63 63),Z1378,Z1378⟩,⟨Z2234,Z6971,Z2234,Z2234⟩,⟨(R u57 Z2947 57),Z7820,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z689,Z5013,Z689,Z689⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5749 u63 63),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2430,Z7171,Z2430,Z2430⟩,Z3380⟩,⟨⟨Z935,Z5260,Z935,Z935⟩,⟨Z1844,(R Z5870 u63 63),Z1844,Z1844⟩,⟨Z2634,Z7432,Z2634,Z2634⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3690,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u28 Z979 28),(R (R Z5296 u60 60) u124 124),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1928,Z6331,Z1928,Z1928⟩,⟨Z2664,Z7469,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z341 7),Z3840,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5417 u60 60) u63 63) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2112 121),Z6859,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2863,Z7714,Z2863,Z2863⟩⟩,⟨⟨Z564,Z4898,Z564,Z564⟩,⟨(R (R u28 Z1418 28) u60 60),(R (R Z5679 u63 63) u100 100),(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨Z2269,Z7024,Z2269,Z2269⟩,⟨(R u121 Z3058 121),Z7848,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5056 u60 60) u63 63) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1724,(R Z5787 u63 63),Z1724,Z1724⟩,⟨Z2463,Z7247,Z2463,Z2463⟩,Z3456⟩⟩,⟨⟨⟨Z164,Z3733,Z164,Z164⟩,⟨(R Z1021 u92 92),Z5336,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6611,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z2691 u60 60),Z7584,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4485 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,(R (R Z5492 u60 60) u124 124),Z1224,Z1224⟩,⟨(R (R Z2183 u110 110) u122 122),Z6890,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z2888,Z7775,Z2888,Z2888⟩⟩,⟨⟨(R Z596 u92 92),(R Z4936 u63 63),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1499 u125 125),(R (R Z5704 u63 63) u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2332,Z7074,Z2332,Z2332⟩,(R u128 Z3244 128)⟩,⟨⟨Z780,(R (R Z5170 u60 60) u124 124),Z780,Z780⟩,⟨(R Z1791 u33 33),Z5823,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u57 Z2509 57),Z7278,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3530⟩⟩,⟨⟨⟨Z269,Z3775,Z269,Z269⟩,⟨Z1078,(R (R Z5371 u60 60) u124 124),Z1078,Z1078⟩,⟨(R u71 Z2016 71),Z6733,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2743,Z7632,Z2743,Z2743⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R Z4750 u63 63),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨Z1288,(R Z5558 u63 63),Z1288,Z1288⟩,⟨Z2216,Z6916,Z2216,Z2216⟩,⟨(R u128 Z2924 128),Z7804,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z652,Z4972,Z652,Z652⟩,⟨Z1592,Z5733,Z1592,Z1592⟩,⟨(R u62 Z2365 62),Z7142,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3322⟩,⟨⟨(R u82 Z901 82),(R (R Z5206 u60 60) u124 124),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1829,(R (R (R Z5852 u60 60) u63 63) u124 124),Z1829,Z1829⟩,⟨(R Z2584 u18 18),Z7348,(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3591⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3806,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),Z5394,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2058,Z6811,Z2058,Z2058⟩,⟨(R u62 Z2789 62),Z7672,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z544 u67 67),(R (R (R Z4847 u60 60) u100 100) u124 124),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1385,(R Z5653 u100 100),Z1385,Z1385⟩,⟨Z2238,Z6984,Z2238,Z2238⟩,⟨(R u121 Z2957 121),Z7825,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5029,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u32 (R u28 Z1618 28) 32),Z5761,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨Z2438,Z7195,Z2438,Z2438⟩,Z3386⟩,⟨⟨Z942,Z5265,Z942,Z942⟩,⟨Z1879,Z6023,Z1879,Z1879⟩,⟨Z2645,Z7437,Z2645,Z2645⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3696,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,(R (R Z5305 u60 60) u124 124),Z989,Z989⟩,⟨Z1943,Z6431,Z1943,Z1943⟩,⟨Z2669,Z7473,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z361 71),Z3861,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u32 Z1193 32),(R Z5447 u100 100),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 (R u97 Z2123 97) 121),Z6867,(R u121 (R u97 Z2123 97) 121),(R u121 (R u97 Z2123 97) 121)⟩,⟨Z2868,Z7725,Z2868,Z2868⟩⟩,⟨⟨Z574,(R (R (R Z4903 u60 60) u63 63) u124 124),Z574,Z574⟩,⟨Z1461,(R Z5684 u100 100),Z1461,Z1461⟩,⟨(R (R Z2289 u100 100) u124 124),Z7030,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z748 71),Z5108,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1735 u33 33),(R (R Z5800 u60 60) u124 124),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R Z2478 u64 64),Z7261,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3472⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3739,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1046,(R Z5352 u100 100),Z1046,Z1046⟩,⟨(R u7 Z1986 7),Z6639,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2705,Z7603,Z2705,Z2705⟩⟩,⟨⟨Z452,Z4595,Z452,Z452⟩,⟨Z1231,(R (R Z5506 u60 60) u124 124),Z1231,Z1231⟩,⟨(R (R Z2188 u110 110) u122 122),Z6895,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R Z2900 u64 64),Z7783,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z609,Z4944,Z609,Z609⟩,⟨(R u62 Z1510 62),Z5710,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7080,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3254⟩,⟨⟨Z795,(R (R Z5181 u60 60) u124 124),Z795,Z795⟩,⟨Z1808,Z5832,Z1808,Z1808⟩,⟨(R u121 Z2535 121),Z7285,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3545⟩⟩,⟨⟨⟨Z289,Z3782,Z289,Z289⟩,⟨Z1100,Z5376,Z1100,Z1100⟩,⟨(R u71 Z2022 71),Z6746,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7638,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z503,Z4770,Z503,Z503⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5565 u63 63),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2222,Z6938,Z2222,Z2222⟩,⟨(R u57 Z2936 57),Z7810,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z663,(R Z4994 u100 100),Z663,Z663⟩,⟨Z1598,Z5739,Z1598,Z1598⟩,⟨Z2402,Z7153,Z2402,Z2402⟩,Z3351⟩,⟨⟨(R u82 (R (R Z911 u66 66) u81 81) 82),Z5230,(R u82 (R (R Z911 u66 66) u81 81) 82),(R u82 (R (R Z911 u66 66) u81 81) 82)⟩,⟨Z1833,(R (R Z5858 u60 60) u124 124),Z1833,Z1833⟩,⟨(R (R Z2607 u118 118) u122 122),Z7367,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3596⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3823,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),(R (R Z5401 u60 60) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2072,Z6825,Z2072,Z2072⟩,⟨Z2826,Z7684,Z2826,Z2826⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4866 u60 60) u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1389 u92 92),(R Z5660 u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2242,Z6990,Z2242,Z2242⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7829,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z710 7),Z5036,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u97 (R u65 Z1689 65) 97),Z5770,(R u97 (R u65 Z1689 65) 97),(R u97 (R u65 Z1689 65) 97)⟩,⟨Z2443,Z7201,Z2443,Z2443⟩,Z3422⟩,⟨⟨Z952,Z5270,Z952,Z952⟩,⟨(R u97 Z1898 97),Z6043,(R u97 Z1898 97),(R u97 Z1898 97)⟩,⟨Z2649,Z7453,Z2649,Z2649⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3712,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 Z1000 82),(R (R Z5310 u60 60) u124 124),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1951,Z6497,Z1951,Z1951⟩,⟨Z2676,Z7480,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z365 71),Z3874,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u32 Z1200 32),Z5466,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2151,Z6878,Z2151,Z2151⟩,⟨Z2874,Z7729,Z2874,Z2874⟩⟩,⟨⟨Z581,Z4922,Z581,Z581⟩,⟨Z1484,(R Z5689 u100 100),Z1484,Z1484⟩,⟨(R (R Z2293 u100 100) u124 124),Z7048,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,(R u62 Z3183 62)⟩,⟨⟨Z758,(R Z5135 u100 100),Z758,Z758⟩,⟨Z1755,(R (R Z5812 u60 60) u124 124),Z1755,Z1755⟩,⟨Z2487,Z7267,Z2487,Z2487⟩,Z3503⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z3756,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨Z1058,(R Z5359 u100 100),Z1058,Z1058⟩,⟨(R u7 Z1993 7),Z6675,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2716 u100 100) u124 124),Z7613,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨Z460,(R (R Z4721 u60 60) u124 124),Z460,Z460⟩,⟨Z1235,(R (R (R Z5530 u60 60) u100 100) u124 124),Z1235,Z1235⟩,⟨Z2198,Z6899,Z2198,Z2198⟩,⟨Z2910,Z7791,Z2910,Z2910⟩⟩,⟨⟨Z628,Z4948,Z628,Z628⟩,⟨(R u62 Z1518 62),Z5717,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2347 u125 125),Z7117,(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z805 u96 96),(R (R (R Z5192 u60 60) u63 63) u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1821,(R (R (R Z5837 u60 60) u63 63) u124 124),Z1821,Z1821⟩,⟨(R u121 (R u97 Z2547 97) 121),Z7292,(R u121 (R u97 Z2547 97) 121),(R u121 (R u97 Z2547 97) 121)⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3787,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1105,(R (R Z5380 u60 60) u124 124),Z1105,Z1105⟩,⟨Z2041,Z6757,Z2041,Z2041⟩,⟨(R Z2771 u125 125),Z7656,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z519,(R Z4783 u63 63),Z519,Z519⟩,⟨(R u28 Z1349 28),Z5574,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2228,Z6943,Z2228,Z2228⟩,⟨(R u57 Z2943 57),Z7814,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z678,Z5002,Z678,Z678⟩,⟨(R Z1603 u96 96),(R (R Z5745 u60 60) u124 124),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2426 u63 63),Z7158,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3359⟩,⟨⟨(R u82 (R (R Z915 u66 66) u81 81) 82),(R Z5250 u100 100),(R u82 (R (R Z915 u66 66) u81 81) 82),(R u82 (R (R Z915 u66 66) u81 81) 82)⟩,⟨Z1837,(R (R Z5864 u60 60) u124 124),Z1837,Z1837⟩,⟨Z2620,Z7378,Z2620,Z2620⟩,Z3614⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3827,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u71 Z1161 71),Z5405,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2079 u100 100),Z6837,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R Z2851 u63 63),Z7701,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z553,(R (R Z4881 u60 60) u124 124),Z553,Z553⟩,⟨Z1393,(R Z5665 u100 100),Z1393,Z1393⟩,⟨Z2247,Z7007,Z2247,Z2247⟩,⟨Z3018,Z7834,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z719 7),(R Z5041 u63 63),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u97 (R u65 Z1698 65) 97),Z5776,(R u97 (R u65 Z1698 65) 97),(R u97 (R u65 Z1698 65) 97)⟩,⟨Z2449,Z7234,Z2449,Z2449⟩,Z3428⟩,⟨⟨(R (R Z967 u67 67) u81 81),(R (R Z5283 u60 60) u124 124),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R u97 Z1903 97),Z6083,(R u97 Z1903 97),(R u97 Z1903 97)⟩,⟨Z2656,Z7459,Z2656,Z2656⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3675,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z976,(R (R Z5290 u60 60) u124 124),Z976,Z976⟩,⟨(R Z1921 u69 69),Z6175,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2661,Z7465,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z338 7),Z3833,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),(R (R Z5413 u60 60) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),Z6854,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2857,Z7708,Z2857,Z2857⟩⟩,⟨⟨(R u28 Z560 28),(R Z4888 u63 63),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R (R Z5671 u63 63) u100 100),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2257,Z7017,Z2257,Z2257⟩,⟨(R u121 Z3055 121),Z7845,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5049 u60 60) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u97 Z1706 97),(R (R Z5784 u60 60) u124 124),(R u97 Z1706 97),(R u97 Z1706 97)⟩,⟨Z2454,Z7243,Z2454,Z2454⟩,Z3452⟩⟩,⟨⟨⟨Z161,Z3719,Z161,Z161⟩,⟨(R u82 Z1009 82),Z5330,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R Z1973 u118 118),Z6527,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2687 u60 60),Z7485,(R Z2687 u60 60),(R Z2687 u60 60)⟩⟩,⟨⟨(R u71 Z370 71),Z3879,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1215,(R (R Z5486 u60 60) u124 124),Z1215,Z1215⟩,⟨Z2161,Z6886,Z2161,Z2161⟩,⟨Z2881,Z7771,Z2881,Z2881⟩⟩,⟨⟨(R Z593 u92 92),Z4931,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5700 u60 60) u100 100) u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2318,Z7061,Z2318,Z2318⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u32 Z774 32),Z5150,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1788 u33 33),Z5819,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u128 Z2500 128),Z7273,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3524⟩⟩,⟨⟨⟨Z247,Z3761,Z247,Z247⟩,⟨(R (R Z1074 u69 69) u81 81),Z5366,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u71 Z2010 71),Z6709,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2735,Z7627,Z2735,Z2735⟩⟩,⟨⟨Z485,Z4746,Z485,Z485⟩,⟨(R u121 Z1268 121),(R (R Z5549 u60 60) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2211,Z6910,Z2211,Z2211⟩,⟨(R u128 Z2921 128),Z7799,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R (R Z4964 u60 60) u124 124),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨(R Z1579 u63 63),(R (R Z5730 u60 60) u124 124),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2360 62),Z7126,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3317⟩,⟨⟨(R u1 Z823 1),Z5201,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1826,(R (R Z5848 u60 60) u124 124),Z1826,Z1826⟩,⟨Z2572,Z7332,Z2572,Z2572⟩,Z3585⟩⟩,⟨⟨⟨(R u7 Z308 7),Z3801,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1132 7),Z5391,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,Z6791,Z2052,Z2052⟩,⟨(R u62 Z2783 62),Z7668,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R (R Z540 u67 67) u73 73),(R Z4825 u63 63),(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨Z1379,(R (R Z5584 u60 60) u124 124),Z1379,Z1379⟩,⟨Z2235,Z6975,Z2235,Z2235⟩,⟨(R u57 Z2948 57),Z7821,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z699 u94 94),Z5014,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R (R Z5750 u60 60) u124 124),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2431,Z7183,Z2431,Z2431⟩,Z3382⟩,⟨⟨Z938,Z5261,Z938,Z938⟩,⟨Z1871,(R (R (R Z5871 u60 60) u63 63) u124 124),Z1871,Z1871⟩,⟨Z2635,Z7433,Z2635,Z2635⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3691,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z980,Z5299,Z980,Z980⟩,⟨Z1931,Z6333,Z1931,Z1931⟩,⟨Z2665,Z7470,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z342 7),Z3841,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,Z5424,Z1182,Z1182⟩,⟨(R u121 Z2115 121),Z6861,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2864,Z7717,Z2864,Z2864⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4899 u60 60) u124 124),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1447,(R Z5680 u100 100),Z1447,Z1447⟩,⟨Z2272,Z7027,Z2272,Z2272⟩,⟨(R u121 Z3059 121),Z7849,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5071 u60 60) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1726,(R (R (R Z5788 u60 60) u63 63) u124 124),Z1726,Z1726⟩,⟨Z2472,Z7257,Z2472,Z2472⟩,Z3458⟩⟩,⟨⟨⟨Z165,Z3735,Z165,Z165⟩,⟨Z1023,Z5337,Z1023,Z1023⟩,⟨Z1977,Z6615,Z1977,Z1977⟩,⟨Z2693,Z7586,Z2693,Z2693⟩⟩,⟨⟨Z440,(R Z4501 u100 100),Z440,Z440⟩,⟨Z1227,(R (R Z5497 u60 60) u124 124),Z1227,Z1227⟩,⟨(R (R Z2185 u110 110) u122 122),Z6892,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z2891,Z7777,Z2891,Z2891⟩⟩,⟨⟨(R Z597 u92 92),(R Z4940 u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R (R (R Z5705 u60 60) u100 100) u124 124),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2334,Z7075,Z2334,Z2334⟩,(R u128 Z3245 128)⟩,⟨⟨Z785,Z5175,Z785,Z785⟩,⟨(R u97 Z1802 97),Z5825,(R u97 Z1802 97),(R u97 Z1802 97)⟩,⟨(R u57 Z2512 57),Z7282,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3531⟩⟩,⟨⟨⟨Z270,Z3776,Z270,Z270⟩,⟨Z1079,(R Z5372 u63 63),Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z6739,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2744,Z7634,Z2744,Z2744⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R Z4756 u100 100),(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨(R u28 Z1291 28),Z5559,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2217,Z6925,Z2217,Z2217⟩,⟨(R Z2927 u118 118),Z7806,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨Z653,(R (R Z4977 u60 60) u124 124),Z653,Z653⟩,⟨Z1594,Z5734,Z1594,Z1594⟩,⟨(R u62 Z2367 62),Z7145,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3326⟩,⟨⟨(R u82 Z903 82),(R Z5207 u63 63),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1830,Z5854,Z1830,Z1830⟩,⟨(R Z2585 u18 18),Z7349,(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3593⟩⟩,⟨⟨⟨(R u7 Z317 7),Z3808,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R (R Z5395 u60 60) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2059,Z6813,Z2059,Z2059⟩,⟨(R u62 Z2790 62),Z7673,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R (R Z545 u67 67) u73 73),Z4849,(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨Z1386,(R Z5655 u100 100),Z1386,Z1386⟩,⟨Z2239,Z6985,Z2239,Z2239⟩,⟨(R u121 Z2961 121),Z7826,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5032,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u32 Z1620 32),Z5764,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2439,Z7197,Z2439,Z2439⟩,Z3388⟩,⟨⟨Z943,(R (R Z5266 u60 60) u124 124),Z943,Z943⟩,⟨(R Z1893 u33 33),Z6029,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2646,Z7439,Z2646,Z2646⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3707,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z990 28),Z5307,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1945,Z6435,Z1945,Z1945⟩,⟨Z2670,Z7475,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z362 71),Z3866,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1195,(R (R (R Z5452 u60 60) u100 100) u124 124),Z1195,Z1195⟩,⟨(R u121 (R u97 Z2126 97) 121),Z6872,(R u121 (R u97 Z2126 97) 121),(R u121 (R u97 Z2126 97) 121)⟩,⟨Z2869,Z7726,Z2869,Z2869⟩⟩,⟨⟨Z576,Z4914,Z576,Z576⟩,⟨Z1469,(R (R (R Z5685 u60 60) u100 100) u124 124),Z1469,Z1469⟩,⟨(R Z2290 u100 100),Z7038,(R Z2290 u100 100),(R Z2290 u100 100)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z749 71),Z5111,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u97 Z1743 97),(R (R Z5805 u60 60) u124 124),(R u97 Z1743 97),(R u97 Z1743 97)⟩,⟨(R Z2480 u64 64),Z7264,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3498⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z3750,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨Z1049,(R Z5353 u100 100),Z1049,Z1049⟩,⟨(R u7 Z1987 7),Z6641,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2713 u100 100) u124 124),Z7605,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩⟩,⟨⟨Z453,(R (R Z4685 u60 60) u124 124),Z453,Z453⟩,⟨(R Z1232 u96 96),(R (R (R Z5508 u60 60) u63 63) u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2189,Z6896,Z2189,Z2189⟩,⟨(R Z2902 u64 64),Z7785,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z615,Z4945,Z615,Z615⟩,⟨(R u62 (R u32 Z1513 32) 62),Z5714,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7081,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3255⟩,⟨⟨Z797,(R (R Z5185 u60 60) u124 124),Z797,Z797⟩,⟨(R (R Z1816 u67 67) u100 100),(R (R Z5833 u60 60) u124 124),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨(R u121 Z2538 121),Z7286,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3547⟩⟩,⟨⟨⟨Z293,Z3783,Z293,Z293⟩,⟨(R Z1101 u18 18),Z5377,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u71 Z2023 71),Z6749,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7639,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z514,Z4780,Z514,Z514⟩,⟨Z1341,(R (R Z5570 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2223,Z6939,Z2223,Z2223⟩,⟨(R u57 Z2938 57),Z7811,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z675,(R Z4995 u100 100),Z675,Z675⟩,⟨(R Z1600 u96 96),Z5740,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2406,Z7154,Z2406,Z2406⟩,Z3353⟩,⟨⟨(R u82 (R Z912 u81 81) 82),Z5231,(R u82 (R Z912 u81 81) 82),(R u82 (R Z912 u81 81) 82)⟩,⟨Z1834,(R Z5859 u63 63),Z1834,Z1834⟩,⟨Z2613,Z7373,Z2613,Z2613⟩,Z3609⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3824,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),(R Z5402 u63 63),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2076,Z6827,Z2076,Z2076⟩,⟨(R Z2847 u63 63),Z7697,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z550,(R Z4867 u63 63),Z550,Z550⟩,⟨(R Z1390 u92 92),(R (R (R Z5661 u60 60) u100 100) u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2243,Z6991,Z2243,Z2243⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7831,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z713 7),Z5037,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u97 (R u65 Z1692 65) 97),(R (R Z5772 u60 60) u124 124),(R u97 (R u65 Z1692 65) 97),(R u97 (R u65 Z1692 65) 97)⟩,⟨Z2444,Z7223,Z2444,Z2444⟩,Z3424⟩,⟨⟨Z961,Z5273,Z961,Z961⟩,⟨Z1899,Z6057,Z1899,Z1899⟩,⟨Z2651,Z7454,Z2651,Z2651⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3713,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1002,(R Z5311 u63 63),Z1002,Z1002⟩,⟨Z1954,Z6513,Z1954,Z1954⟩,⟨Z2678,Z7481,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z366 71),Z3875,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u32 Z1202 32),Z5467,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2154,Z6879,Z2154,Z2154⟩,⟨Z2875,Z7730,Z2875,Z2875⟩⟩,⟨⟨Z583,Z4923,Z583,Z583⟩,⟨Z1485,(R (R (R Z5691 u60 60) u100 100) u124 124),Z1485,Z1485⟩,⟨(R (R Z2294 u100 100) u124 124),Z7049,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,(R u62 Z3188 62)⟩,⟨⟨Z762,(R (R (R Z5136 u60 60) u100 100) u124 124),Z762,Z762⟩,⟨(R (R Z1764 u66 66) u100 100),(R Z5813 u63 63),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨Z2489,Z7268,Z2489,Z2489⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3757,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1064,(R (R (R Z5361 u60 60) u100 100) u124 124),Z1064,Z1064⟩,⟨(R u7 Z1995 7),Z6683,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2717 u100 100) u124 124),Z7614,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨Z464,(R (R Z4723 u60 60) u124 124),Z464,Z464⟩,⟨(R u57 Z1239 57),(R (R Z5531 u63 63) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2200,Z6900,Z2200,Z2200⟩,⟨Z2911,Z7792,Z2911,Z2911⟩⟩,⟨⟨Z629,Z4949,Z629,Z629⟩,⟨(R u62 Z1519 62),(R (R Z5723 u60 60) u124 124),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u62 Z2351 62),Z7119,(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨(R Z807 u96 96),Z5194,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1822,Z5839,Z1822,Z1822⟩,⟨(R u121 (R u97 Z2550 97) 121),Z7299,(R u121 (R u97 Z2550 97) 121),(R u121 (R u97 Z2550 97) 121)⟩,Z3566⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3789,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u82 Z1108 82),(R Z5381 u63 63),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2042,Z6759,Z2042,Z2042⟩,⟨(R u62 Z2774 62),Z7658,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z525,(R (R Z4797 u60 60) u124 124),Z525,Z525⟩,⟨Z1353,(R (R Z5575 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2230,Z6944,Z2230,Z2230⟩,⟨(R u57 Z2944 57),Z7815,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z679,Z5005,Z679,Z679⟩,⟨(R Z1604 u96 96),(R Z5746 u63 63),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R Z2427 u63 63),Z7165,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3372⟩,⟨⟨Z917,(R Z5252 u100 100),Z917,Z917⟩,⟨Z1838,(R (R Z5866 u60 60) u124 124),Z1838,Z1838⟩,⟨Z2623,Z7381,Z2623,Z2623⟩,Z3615⟩⟩,⟨⟨⟨Z334,Z3828,Z334,Z334⟩,⟨(R u71 Z1163 71),(R (R Z5406 u60 60) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2080,Z6848,Z2080,Z2080⟩,⟨Z2852,Z7703,Z2852,Z2852⟩⟩,⟨⟨(R u28 Z554 28),Z4883,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5666 u100 100),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2249,Z7009,Z2249,Z2249⟩,⟨(R u57 Z3032 57),Z7835,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z720 7),Z5042,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u97 (R u65 Z1700 65) 97),(R (R Z5777 u60 60) u124 124),(R u97 (R u65 Z1700 65) 97),(R u97 (R u65 Z1700 65) 97)⟩,⟨Z2450,Z7237,Z2450,Z2450⟩,Z3430⟩,⟨⟨(R Z968 u67 67),(R Z5284 u63 63),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z1905,Z6111,Z1905,Z1905⟩,⟨Z2657,Z7460,Z2657,Z2657⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3677,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z977,Z5294,Z977,Z977⟩,⟨Z1924,Z6279,Z1924,Z1924⟩,⟨Z2662,Z7466,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z339 7),Z3837,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),(R Z5414 u63 63),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),Z6856,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2858,Z7710,Z2858,Z2858⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4892 u60 60) u124 124),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5673 u100 100),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2260,Z7020,Z2260,Z2260⟩,⟨(R u121 Z3056 121),Z7846,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5052 u60 60) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,(R Z5785 u63 63),Z1712,Z1712⟩,⟨Z2459,Z7244,Z2459,Z2459⟩,Z3454⟩⟩,⟨⟨⟨Z162,Z3722,Z162,Z162⟩,⟨(R u82 Z1012 82),Z5333,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6529,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2689,Z7486,Z2689,Z2689⟩⟩,⟨⟨Z386,Z3881,Z386,Z386⟩,⟨Z1220,Z5489,Z1220,Z1220⟩,⟨Z2162,Z6888,Z2162,Z2162⟩,⟨Z2884,Z7772,Z2884,Z2884⟩⟩,⟨⟨Z594,Z4934,Z594,Z594⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5701 u63 63) u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2319,Z7071,Z2319,Z2319⟩,(R u128 Z3242 128)⟩,⟨⟨(R u32 Z777 32),(R (R Z5155 u60 60) u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1789 u33 33),(R (R Z5821 u60 60) u124 124),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R Z2502 u110 110),Z7274,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3527⟩⟩,⟨⟨⟨Z267,Z3762,Z267,Z267⟩,⟨(R (R Z1075 u69 69) u81 81),Z5369,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R u71 Z2012 71),Z6713,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2740,Z7628,Z2740,Z2740⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4747,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨(R u121 Z1274 121),(R Z5550 u63 63),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2212,Z6911,Z2212,Z2212⟩,⟨(R u128 Z2922 128),Z7801,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨(R (R Z650 u69 69) u73 73),(R Z4967 u100 100),(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨Z1590,(R Z5731 u63 63),Z1590,Z1590⟩,⟨(R u62 Z2362 62),Z7127,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3318⟩,⟨⟨(R u1 Z825 1),Z5204,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1827,(R Z5849 u63 63),Z1827,Z1827⟩,⟨Z2581,Z7336,Z2581,Z2581⟩,Z3586⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3803,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),Z5392,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2053,Z6807,Z2053,Z2053⟩,⟨(R u62 Z2786 62),Z7669,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R (R Z541 u67 67) u73 73),(R Z4840 u100 100),(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨Z1381,(R Z5585 u63 63),Z1381,Z1381⟩,⟨Z2236,Z6981,Z2236,Z2236⟩,⟨(R u121 Z2955 121),Z7823,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5019 u60 60) u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u32 Z1614 32),(R (R (R Z5752 u60 60) u63 63) u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2433,Z7191,Z2433,Z2433⟩,Z3384⟩,⟨⟨Z940,Z5262,Z940,Z940⟩,⟨Z1873,(R (R (R Z5872 u60 60) u63 63) u124 124),Z1873,Z1873⟩,⟨Z2637,Z7435,Z2637,Z2637⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3692,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u28 Z987 28),Z5300,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1933,Z6335,Z1933,Z1933⟩,⟨Z2666,Z7471,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z343 7),Z3853,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u32 Z1184 32),(R (R Z5429 u60 60) u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 (R u97 Z2117 97) 121),Z6864,(R u121 (R u97 Z2117 97) 121),(R u121 (R u97 Z2117 97) 121)⟩,⟨Z2865,Z7719,Z2865,Z2865⟩⟩,⟨⟨(R u28 Z566 28),(R Z4900 u63 63),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1450,(R Z5681 u100 100),Z1450,Z1450⟩,⟨Z2275,Z7028,Z2275,Z2275⟩,⟨(R u121 Z3060 121),Z7851,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5086 u60 60) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1729,(R (R Z5794 u60 60) u124 124),Z1729,Z1729⟩,⟨(R Z2475 u64 64),Z7258,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3469⟩⟩,⟨⟨⟨Z166,Z3737,Z166,Z166⟩,⟨Z1032,(R (R Z5338 u60 60) u124 124),Z1032,Z1032⟩,⟨(R u7 Z1981 7),Z6623,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2696,Z7597,Z2696,Z2696⟩⟩,⟨⟨Z447,(R (R (R Z4505 u60 60) u100 100) u124 124),Z447,Z447⟩,⟨(R Z1229 u96 96),(R (R Z5501 u60 60) u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2186 u122 122),Z6893,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2897,Z7778,Z2897,Z2897⟩⟩,⟨⟨(R Z598 u92 92),Z4942,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u62 Z1507 62),(R (R (R (R Z5707 u60 60) u63 63) u100 100) u124 124),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2336,Z7077,Z2336,Z2336⟩,(R u128 Z3246 128)⟩,⟨⟨Z788,(R (R Z5176 u60 60) u124 124),Z788,Z788⟩,⟨(R u97 Z1803 97),(R (R Z5826 u60 60) u124 124),(R u97 Z1803 97),(R u97 Z1803 97)⟩,⟨(R u57 Z2518 57),Z7283,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3533⟩⟩,⟨⟨⟨Z287,Z3778,Z287,Z287⟩,⟨Z1080,Z5374,Z1080,Z1080⟩,⟨(R u71 Z2019 71),Z6743,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2758,Z7635,Z2758,Z2758⟩⟩,⟨⟨Z493,Z4761,Z493,Z493⟩,⟨(R Z1313 u18 18),Z5562,(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2220,Z6934,Z2220,Z2220⟩,⟨(R u57 Z2933 57),Z7808,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z654,(R Z4991 u100 100),Z654,Z654⟩,⟨Z1595,(R (R Z5736 u60 60) u124 124),Z1595,Z1595⟩,⟨(R u62 Z2368 62),Z7148,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3335⟩,⟨⟨(R u82 Z905 82),(R (R Z5220 u60 60) u124 124),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z1831,(R (R Z5855 u60 60) u124 124),Z1831,Z1831⟩,⟨(R Z2586 u18 18),Z7362,(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3594⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3818,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),Z5397,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2070,Z6814,Z2070,Z2070⟩,⟨(R u62 Z2792 62),Z7680,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z546,(R (R Z4857 u60 60) u124 124),Z546,Z546⟩,⟨Z1387,(R Z5656 u100 100),Z1387,Z1387⟩,⟨Z2240,Z6987,Z2240,Z2240⟩,⟨(R u121 Z2962 121),Z7827,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z705,Z5033,Z705,Z705⟩,⟨(R u32 (R u28 Z1623 28) 32),(R (R Z5766 u60 60) u124 124),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2440,Z7198,Z2440,Z2440⟩,Z3390⟩,⟨⟨Z948,(R Z5267 u63 63),Z948,Z948⟩,⟨(R Z1894 u33 33),Z6031,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2647,Z7440,Z2647,Z2647⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3708,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z997 82),(R (R Z5308 u60 60) u124 124),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1948,Z6437,Z1948,Z1948⟩,⟨Z2672,Z7477,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z363 71),Z3868,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u32 Z1196 32),Z5458,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2136,Z6874,Z2136,Z2136⟩,⟨Z2872,Z7727,Z2872,Z2872⟩⟩,⟨⟨Z577,(R (R Z4919 u60 60) u124 124),Z577,Z577⟩,⟨Z1470,(R (R Z5686 u63 63) u100 100),Z1470,Z1470⟩,⟨(R Z2291 u124 124),Z7042,(R Z2291 u124 124),(R Z2291 u124 124)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z751 71),(R (R Z5113 u60 60) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u97 Z1744 97),(R Z5806 u63 63),(R u97 Z1744 97),(R u97 Z1744 97)⟩,⟨Z2485,Z7265,Z2485,Z2485⟩,Z3500⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z3752,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z1051,(R Z5354 u100 100),Z1051,Z1051⟩,⟨(R u7 Z1990 7),Z6647,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2714 u124 124),Z7607,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z456,(R (R Z4687 u60 60) u124 124),Z456,Z456⟩,⟨(R Z1233 u96 96),(R Z5522 u100 100),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2194,Z6897,Z2194,Z2194⟩,⟨(R Z2904 u64 64),Z7787,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z620,Z4946,Z620,Z620⟩,⟨(R u62 (R u32 Z1515 32) 62),(R (R Z5715 u60 60) u124 124),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7107,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3256⟩,⟨⟨Z799,(R (R Z5188 u60 60) u124 124),Z799,Z799⟩,⟨Z1819,(R Z5834 u63 63),Z1819,Z1819⟩,⟨(R u121 (R u97 Z2541 97) 121),Z7288,(R u121 (R u97 Z2541 97) 121),(R u121 (R u97 Z2541 97) 121)⟩,Z3550⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3784,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1102 u18 18),Z5378,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2030,Z6755,Z2030,Z2030⟩,⟨(R (R Z2769 u118 118) u125 125),Z7652,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z515,Z4781,Z515,Z515⟩,⟨(R u28 Z1346 28),Z5572,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2224,Z6941,Z2224,Z2224⟩,⟨(R u57 Z2939 57),Z7812,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z676,(R Z4996 u100 100),Z676,Z676⟩,⟨(R Z1601 u96 96),(R (R Z5741 u60 60) u124 124),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2408,Z7156,Z2408,Z2408⟩,Z3355⟩,⟨⟨(R u82 (R (R Z913 u66 66) u81 81) 82),(R (R Z5233 u60 60) u124 124),(R u82 (R (R Z913 u66 66) u81 81) 82),(R u82 (R (R Z913 u66 66) u81 81) 82)⟩,⟨Z1835,(R (R Z5860 u60 60) u124 124),Z1835,Z1835⟩,⟨Z2614,Z7375,Z2614,Z2614⟩,Z3610⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3825,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),Z5403,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2077 u100 100),Z6835,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2848,Z7698,Z2848,Z2848⟩⟩,⟨⟨Z551,(R (R Z4874 u60 60) u124 124),Z551,Z551⟩,⟨(R Z1391 u92 92),(R (R Z5662 u63 63) u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2244,Z7001,Z2244,Z2244⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7832,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z714 7),Z5038,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u97 (R u65 Z1694 65) 97),(R Z5773 u63 63),(R u97 (R u65 Z1694 65) 97),(R u97 (R u65 Z1694 65) 97)⟩,⟨Z2446,Z7225,Z2446,Z2446⟩,Z3425⟩,⟨⟨(R (R Z964 u67 67) u81 81),Z5274,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨Z1900,Z6059,Z1900,Z1900⟩,⟨Z2652,Z7456,Z2652,Z2652⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3715,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1003,(R (R (R Z5312 u60 60) u63 63) u124 124),Z1003,Z1003⟩,⟨Z1957,Z6515,Z1957,Z1957⟩,⟨Z2679,Z7482,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z367 71),Z3876,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1205,(R (R Z5471 u60 60) u124 124),Z1205,Z1205⟩,⟨Z2157,Z6883,Z2157,Z2157⟩,⟨Z2876,Z7732,Z2876,Z2876⟩⟩,⟨⟨Z585,(R Z4925 u100 100),Z585,Z585⟩,⟨Z1487,(R Z5695 u100 100),Z1487,Z1487⟩,⟨Z2295,Z7053,Z2295,Z2295⟩,(R u62 Z3191 62)⟩,⟨⟨(R u32 Z770 32),Z5141,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1765,(R (R Z5814 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u128 Z2497 128),Z7270,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3758,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z5362 u63 63) u100 100),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u7 Z1996 7),Z6695,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2718 u100 100) u124 124),Z7616,(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩⟩,⟨⟨Z478,Z4733,Z478,Z478⟩,⟨(R u57 Z1242 57),(R (R Z5540 u60 60) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2206,Z6902,Z2206,Z2206⟩,⟨(R u128 Z2912 128),Z7793,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨Z635,(R (R Z4950 u60 60) u124 124),Z635,Z635⟩,⟨(R u62 Z1520 62),Z5725,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2354 62),Z7120,(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨(R Z808 u96 96),(R Z5196 u100 100),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1823,(R (R Z5841 u60 60) u124 124),Z1823,Z1823⟩,⟨Z2560,Z7300,Z2560,Z2560⟩,Z3568⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3793,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u82 Z1114 82),(R (R Z5388 u60 60) u124 124),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2044,Z6760,Z2044,Z2044⟩,⟨(R u62 Z2777 62),Z7659,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z526,(R (R Z4811 u60 60) u124 124),Z526,Z526⟩,⟨Z1358,(R (R Z5579 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2232,Z6945,Z2232,Z2232⟩,⟨(R u57 Z2945 57),Z7817,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z680,Z5009,Z680,Z680⟩,⟨Z1605,Z5747,Z1605,Z1605⟩,⟨Z2428,Z7166,Z2428,Z2428⟩,Z3373⟩,⟨⟨Z924,(R (R (R Z5256 u60 60) u100 100) u124 124),Z924,Z924⟩,⟨Z1839,(R (R (R Z5868 u60 60) u63 63) u124 124),Z1839,Z1839⟩,⟨Z2626,Z7421,Z2626,Z2626⟩,Z3616⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3829,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),(R Z5407 u63 63),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2081 u100 100),Z6849,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2853,Z7704,Z2853,Z2853⟩⟩,⟨⟨Z555,Z4884,Z555,Z555⟩,⟨(R u28 Z1397 28),(R Z5667 u100 100),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2251,Z7012,Z2251,Z2251⟩,⟨(R u57 Z3033 57),Z7837,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z722 7),Z5044,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u97 (R u65 Z1701 65) 97),(R Z5778 u63 63),(R u97 (R u65 Z1701 65) 97),(R u97 (R u65 Z1701 65) 97)⟩,⟨Z2451,Z7239,Z2451,Z2451⟩,Z3441⟩,⟨⟨(R (R Z969 u67 67) u81 81),Z5285,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R u97 Z1908 97),Z6151,(R u97 Z1908 97),(R u97 Z1908 97)⟩,⟨Z2658,Z7461,Z2658,Z2658⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3689,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u28 Z978 28),Z5295,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1925,Z6305,Z1925,Z1925⟩,⟨Z2663,Z7467,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z340 7),Z3839,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),(R (R Z5415 u60 60) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),Z6858,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2862,Z7713,Z2862,Z2862⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4896 u60 60) u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u32 (R u28 Z1411 28) 32),(R (R (R Z5678 u60 60) u100 100) u124 124),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R Z2267 u60 60),Z7021,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 Z3057 121),Z7847,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5054 u60 60) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1723,(R (R Z5786 u60 60) u124 124),Z1723,Z1723⟩,⟨Z2461,Z7246,Z2461,Z2461⟩,Z3455⟩⟩,⟨⟨⟨Z163,Z3729,Z163,Z163⟩,⟨Z1015,Z5334,Z1015,Z1015⟩,⟨(R (R Z1975 u110 110) u118 118),Z6587,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R Z2690 u60 60),Z7488,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4041 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1221,Z5490,Z1221,Z1221⟩,⟨Z2177,Z6889,Z2177,Z2177⟩,⟨Z2885,Z7774,Z2885,Z2885⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z4935 u60 60) u124 124),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5703 u60 60) u100 100) u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2320,Z7073,Z2320,Z2320⟩,(R u128 Z3243 128)⟩,⟨⟨(R u32 Z778 32),(R (R Z5163 u60 60) u124 124),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1790,(R Z5822 u63 63),Z1790,Z1790⟩,⟨Z2507,Z7277,Z2507,Z2507⟩,Z3528⟩⟩,⟨⟨⟨Z268,Z3763,Z268,Z268⟩,⟨Z1076,Z5370,Z1076,Z1076⟩,⟨(R u71 Z2013 71),Z6731,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2741,Z7630,Z2741,Z2741⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R (R Z4749 u60 60) u124 124),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z5557 u60 60) u124 124),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨Z2213,Z6912,Z2213,Z2213⟩,⟨Z2923,Z7802,Z2923,Z2923⟩⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4971,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨Z1591,Z5732,Z1591,Z1591⟩,⟨(R u62 Z2364 62),Z7137,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3319⟩,⟨⟨(R u1 Z827 1),Z5205,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1828,(R (R Z5850 u60 60) u124 124),Z1828,Z1828⟩,⟨(R Z2582 u18 18),Z7346,(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3589⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3805,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),Z5393,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2055,Z6810,Z2055,Z2055⟩,⟨(R u62 Z2787 62),Z7671,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R (R Z543 u67 67) u73 73),(R Z4842 u100 100),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨Z1384,(R (R (R Z5586 u60 60) u63 63) u124 124),Z1384,Z1384⟩,⟨Z2237,Z6983,Z2237,Z2237⟩,⟨(R u121 Z2956 121),Z7824,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5027 u60 60) u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u32 (R u28 Z1617 28) 32),(R (R Z5759 u60 60) u124 124),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2434,Z7194,Z2434,Z2434⟩,Z3385⟩,⟨⟨Z941,Z5264,Z941,Z941⟩,⟨Z1874,Z6009,Z1874,Z1874⟩,⟨Z2643,Z7436,Z2643,Z2643⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3694,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z988 28),(R (R Z5301 u60 60) u124 124),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1937,Z6341,Z1937,Z1937⟩,⟨Z2667,Z7472,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z344 7),Z3854,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1189,(R Z5445 u100 100),Z1189,Z1189⟩,⟨(R u121 Z2121 121),Z6865,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2866,Z7723,Z2866,Z2866⟩⟩,⟨⟨Z573,(R (R Z4901 u60 60) u124 124),Z573,Z573⟩,⟨Z1458,(R Z5682 u100 100),Z1458,Z1458⟩,⟨Z2281,Z7029,Z2281,Z2281⟩,(R Z3069 u124 124)⟩,⟨⟨(R u71 Z746 71),(R (R Z5100 u60 60) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1730,Z5798,Z1730,Z1730⟩,⟨(R Z2477 u64 64),Z7260,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3470⟩⟩,⟨⟨⟨Z184,Z3738,Z184,Z184⟩,⟨Z1044,(R Z5339 u63 63),Z1044,Z1044⟩,⟨(R u7 Z1984 7),Z6633,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2699,Z7601,Z2699,Z2699⟩⟩,⟨⟨Z450,(R (R (R Z4507 u60 60) u100 100) u124 124),Z450,Z450⟩,⟨(R Z1230 u96 96),(R (R Z5504 u60 60) u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6894,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R Z2899 u64 64),Z7780,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z599,Z4943,Z599,Z599⟩,⟨(R u62 Z1509 62),Z5709,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2339,Z7078,Z2339,Z2339⟩,(R u128 Z3247 128)⟩,⟨⟨Z791,Z5178,Z791,Z791⟩,⟨(R u97 Z1805 97),(R (R Z5830 u60 60) u124 124),(R u97 Z1805 97),(R u97 Z1805 97)⟩,⟨(R u57 Z2522 57),Z7284,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3534⟩⟩,⟨⟨⟨Z288,Z3780,Z288,Z288⟩,⟨(R Z1098 u18 18),Z5375,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u71 Z2021 71),Z6744,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2761,Z7636,Z2761,Z2761⟩⟩,⟨⟨Z499,(R (R Z4766 u60 60) u124 124),Z499,Z499⟩,⟨(R u82 Z1322 82),(R (R Z5564 u60 60) u124 124),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2221,Z6935,Z2221,Z2221⟩,⟨(R u57 Z2935 57),Z7809,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z657,(R Z4992 u100 100),Z657,Z657⟩,⟨Z1597,(R Z5737 u63 63),Z1597,Z1597⟩,⟨Z2401,Z7151,Z2401,Z2401⟩,Z3341⟩,⟨⟨(R u82 Z908 82),(R Z5223 u100 100),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1832,Z5857,Z1832,Z1832⟩,⟨(R u82 Z2602 82),Z7365,(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3595⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3821,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),Z5399,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2071,Z6816,Z2071,Z2071⟩,⟨Z2825,Z7682,Z2825,Z2825⟩⟩,⟨⟨Z547,(R Z4858 u63 63),Z547,Z547⟩,⟨(R Z1388 u92 92),(R Z5657 u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2241,Z6988,Z2241,Z2241⟩,⟨(R u121 Z2963 121),Z7828,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5034 u60 60) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5767 u63 63),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2441,Z7200,Z2441,Z2441⟩,Z3413⟩,⟨⟨Z950,Z5269,Z950,Z950⟩,⟨Z1895,Z6041,Z1895,Z1895⟩,⟨Z2648,Z7443,Z2648,Z2648⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3710,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 Z999 82),(R Z5309 u63 63),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1950,Z6443,Z1950,Z1950⟩,⟨Z2673,Z7479,Z2673,Z2673⟩⟩,⟨⟨(R u71 Z364 71),Z3873,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u32 Z1197 32),(R (R Z5462 u60 60) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2145,Z6876,Z2145,Z2145⟩,⟨Z2873,Z7728,Z2873,Z2873⟩⟩,⟨⟨Z579,Z4921,Z579,Z579⟩,⟨Z1472,(R Z5688 u100 100),Z1472,Z1472⟩,⟨(R (R Z2292 u100 100) u124 124),Z7046,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,(R u62 Z3181 62)⟩,⟨⟨Z754,(R Z5129 u100 100),Z754,Z754⟩,⟨(R u97 Z1746 97),(R (R Z5809 u60 60) u124 124),(R u97 Z1746 97),(R u97 Z1746 97)⟩,⟨(R u128 Z2486 128),Z7266,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3501⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z3754,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨Z1053,(R Z5356 u100 100),Z1053,Z1053⟩,⟨(R u7 Z1992 7),Z6673,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2715 u100 100),Z7608,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨Z459,(R (R Z4703 u60 60) u124 124),Z459,Z459⟩,⟨(R Z1234 u96 96),(R Z5524 u100 100),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2196,Z6898,Z2196,Z2196⟩,⟨(R u128 Z2909 128),Z7789,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨Z625,Z4947,Z625,Z625⟩,⟨(R u62 (R u32 Z1516 32) 62),(R Z5716 u63 63),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7111,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3257⟩,⟨⟨Z802,(R (R Z5190 u60 60) u124 124),Z802,Z802⟩,⟨Z1820,(R (R Z5835 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u121 Z2544 121),Z7289,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3563⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3786,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u82 Z1103 82),Z5379,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2036,Z6756,Z2036,Z2036⟩,⟨(R (R Z2770 u118 118) u125 125),Z7655,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z518,(R (R Z4782 u60 60) u124 124),Z518,Z518⟩,⟨(R u28 Z1347 28),Z5573,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2226,Z6942,Z2226,Z2226⟩,⟨(R u57 Z2942 57),Z7813,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z677,(R (R (R Z5000 u60 60) u100 100) u124 124),Z677,Z677⟩,⟨(R Z1602 u96 96),Z5744,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R Z2425 u63 63),Z7157,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3357⟩,⟨⟨(R u82 (R (R Z914 u66 66) u81 81) 82),(R Z5247 u100 100),(R u82 (R (R Z914 u66 66) u81 81) 82),(R u82 (R (R Z914 u66 66) u81 81) 82)⟩,⟨Z1836,(R (R (R Z5862 u60 60) u63 63) u124 124),Z1836,Z1836⟩,⟨Z2619,Z7377,Z2619,Z2619⟩,Z3613⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3826,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),Z5404,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2078 u100 100),Z6836,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R Z2850 u63 63),Z7700,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4875 u63 63),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1392 u92 92),(R Z5664 u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2246,Z7006,Z2246,Z2246⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7833,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5040 u60 60) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u97 (R u65 Z1695 65) 97),Z5774,(R u97 (R u65 Z1695 65) 97),(R u97 (R u65 Z1695 65) 97)⟩,⟨Z2448,Z7227,Z2448,Z2448⟩,Z3427⟩,⟨⟨(R (R Z966 u67 67) u81 81),(R (R Z5275 u60 60) u124 124),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R u97 Z1902 97),Z6075,(R u97 Z1902 97),(R u97 Z1902 97)⟩,⟨Z2655,Z7457,Z2655,Z2655⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨Z141,Z3716,Z141,Z141⟩,⟨Z1006,(R (R Z5325 u60 60) u124 124),Z1006,Z1006⟩,⟨(R (R Z1971 u110 110) u118 118),Z6517,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2682,Z7483,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z368 71),Z3877,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1209,Z5474,Z1209,Z1209⟩,⟨Z2159,Z6884,Z2159,Z2159⟩,⟨Z2877,Z7769,Z2877,Z2877⟩⟩,⟨⟨Z587,Z4926,Z587,Z587⟩,⟨Z1490,(R (R (R Z5696 u60 60) u100 100) u124 124),Z1490,Z1490⟩,⟨Z2310,Z7057,Z2310,Z2310⟩,(R u62 Z3192 62)⟩,⟨⟨Z771,Z5145,Z771,Z771⟩,⟨Z1773,(R (R (R Z5816 u60 60) u63 63) u124 124),Z1773,Z1773⟩,⟨Z2498,Z7271,Z2498,Z2498⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3759,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1072 u69 69) u81 81),Z5363,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R u7 Z1997 7),Z6699,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2719,Z7618,Z2719,Z2719⟩⟩,⟨⟨Z479,Z4737,Z479,Z479⟩,⟨(R u57 Z1248 57),Z5543,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z6906,Z2207,Z2207⟩,⟨(R u128 Z2913 128),Z7796,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z641,(R Z4951 u63 63),Z641,Z641⟩,⟨Z1553,Z5727,Z1553,Z1553⟩,⟨(R u62 Z2356 62),Z7121,(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R Z809 u96 96),Z5197,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1824,(R Z5842 u63 63),Z1824,Z1824⟩,⟨Z2561,Z7302,Z2561,Z2561⟩,Z3569⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3799,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5389 u63 63),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2047,Z6762,Z2047,Z2047⟩,⟨(R u62 Z2780 62),Z7663,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z529,(R Z4812 u63 63),Z529,Z529⟩,⟨Z1360,(R (R Z5582 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2233,Z6960,Z2233,Z2233⟩,⟨(R u57 Z2946 57),Z7818,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z683,(R (R Z5010 u60 60) u124 124),Z683,Z683⟩,⟨(R u32 Z1608 32),(R (R Z5748 u60 60) u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2429,Z7168,Z2429,Z2429⟩,Z3375⟩,⟨⟨Z926,(R (R Z5257 u63 63) u100 100),Z926,Z926⟩,⟨Z1843,(R (R Z5869 u60 60) u124 124),Z1843,Z1843⟩,⟨Z2632,Z7423,Z2632,Z2632⟩,Z3619⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3830,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),(R (R Z5410 u60 60) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2082 u100 100),Z6851,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2854,Z7705,Z2854,Z2854⟩⟩,⟨⟨(R u28 Z556 28),Z4885,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5669 u100 100),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2253,Z7014,Z2253,Z2253⟩,⟨(R u57 Z3034 57),Z7843,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5045 u60 60) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u97 (R u65 Z1703 65) 97),(R (R Z5781 u60 60) u124 124),(R u97 (R u65 Z1703 65) 97),(R u97 (R u65 Z1703 65) 97)⟩,⟨Z2452,Z7240,Z2452,Z2452⟩,Z3445⟩,⟨⟨Z970,Z5288,Z970,Z970⟩,⟨(R u97 Z1909 97),Z6159,(R u97 Z1909 97),(R u97 Z1909 97)⟩,⟨Z2659,Z7463,Z2659,Z2659⟩,Z3668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43058 ok43058)
