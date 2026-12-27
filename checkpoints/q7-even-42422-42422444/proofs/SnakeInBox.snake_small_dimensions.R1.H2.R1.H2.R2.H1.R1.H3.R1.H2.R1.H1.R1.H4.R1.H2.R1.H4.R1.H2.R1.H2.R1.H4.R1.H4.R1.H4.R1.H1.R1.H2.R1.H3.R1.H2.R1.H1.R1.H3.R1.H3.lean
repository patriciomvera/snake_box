import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s33231 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 123154631262304) (lf 548883) (lf 548883)) (node (lf 1450151) (lf 94566456623148) (lf 1450151) (lf 1450151)) (node (lf 14430150867) (lf 116555749556308) (lf 14430150867) (lf 14430150867)) (node (lf 1007723) (lf 7010528444612839030810) (lf 1007723) (lf 1007723))) (node (node (lf 112710479093893) (lf 10201366552) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170915) (lf 123157516910646) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769369) (lf 123153759010912) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162411) (lf 7969930293024530235454) (lf 3162411) (lf 3162411))) (node (node (lf 6641530511650192507012) (lf 102265050841116) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094124061) (lf 1008908578629353530) (lf 4094124061) (lf 4094124061)) (node (lf 123710025113761) (lf 1103478676735262756) (lf 123710025113761) (lf 123710025113761)) (lf 3359083)) (node (node (lf 33537319477261) (lf 810742498980167724) (lf 33537319477261) (lf 33537319477261)) (node (lf 14564335753) (lf 15704391786) (lf 14564335753) (lf 14564335753)) (node (lf 130307833036972) (lf 7453232278088559411208) (lf 130307833036972) (lf 130307833036972)) (lf 85771236016156))) (node (node (node (lf 7158066364012550996100) (lf 85772107743256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053936882281627786) (lf 12080414772) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 102762974726248130400632852) (lf 117655797973078) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105581) (lf 7969876233336327274528) (lf 2105581) (lf 2105581))) (node (node (lf 11879456909) (lf 954846691940007960) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025196665124454420) (lf 954863183272247350) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232909905947) (lf 128651317084266) (lf 52232909905947) (lf 52232909905947)) (lf 3522875)) (node (node (lf 963853893275631750) (lf 10469818396) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564854) (lf 117661435084876) (lf 1564854) (lf 1564854)) (node (lf 7181475939) (lf 1130507971483648042) (lf 7181475939) (lf 7181475939)) (lf 3252619)) (node (node (lf 8117414157133615939724) (lf 117659287601196) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 44535388921869) (lf 963882477154910284) (lf 44535388921869) (lf 44535388921869)) (node (lf 974965) (lf 7969687071156861091852) (lf 974965) (lf 974965)) (lf 12214919222))) (node (node (node (lf 11074183301) (lf 774702706844860440) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511147) (lf 954862083894837300) (lf 103915728511147) (lf 103915728511147)) (node (lf 48934106587207) (lf 1053959968065929302) (lf 48934106587207) (lf 48934106587207)) (node (lf 3162371) (lf 7453340380972290916390) (lf 3162371) (lf 3162371))) (node (node (lf 14161191059) (lf 83569729634328) (lf 14161191059) (lf 14161191059)) (node (lf 3691307031) (lf 100063612010550) (lf 3691307031) (lf 3691307031)) (node (lf 6241755165) (lf 1103486371437723656) (lf 6241755165) (lf 6241755165)) (lf 3473749)) (node (node (lf 2214797321) (lf 954848889755303964) (lf 2214797321) (lf 2214797321)) (node (lf 55531042021443) (lf 14228062292) (lf 55531042021443) (lf 55531042021443)) (node (lf 13208400242012121219110) (lf 1103503967247908926) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359103)) (node (node (lf 123156108083344) (lf 954857685043019820) (lf 123156108083344) (lf 123156108083344)) (node (lf 8707854109071898132676) (lf 112157703045196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023651) (lf 7010483405318030360596) (lf 2023651) (lf 2023651)) (lf 15033491552))) (node (node (node (lf 1187977) (lf 819738701910687768) (lf 1187977) (lf 1187977)) (node (lf 352295) (lf 1008905281033994292) (lf 352295) (lf 352295)) (node (lf 9076798002144061571270) (lf 8053899354) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227927) (lf 7453376411968333201450) (lf 3227927) (lf 3227927))) (node (node (lf 86321931657363) (lf 774704905331245084) (lf 86321931657363) (lf 86321931657363)) (node (lf 171531867439128) (lf 128655343566906) (lf 171531867439128) (lf 171531867439128)) (node (lf 15034212558) (lf 882782501033508876) (lf 15034212558) (lf 15034212558)) (lf 3318163)) (node (node (lf 1269787) (lf 1008892085954936860) (lf 1269787) (lf 1269787)) (node (lf 14430101703) (lf 1032282) (lf 14430101703) (lf 14430101703)) (node (lf 9224435015574619766954) (lf 1103512765488545886) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 83572212580376)) (node (node (lf 55528894341157) (lf 1008900881242652716) (lf 55528894341157) (lf 55528894341157)) (node (lf 1712209) (lf 963886876006727764) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 7969741119849947774998) (lf 2023543) (lf 2023543)) (lf 112159514984524)))) (node (node (node (node (lf 1204357) (lf 9329049700) (lf 1204357) (lf 1204357)) (node (lf 1351817) (lf 819754094939258932) (lf 1351817) (lf 1351817)) (node (lf 14430134419) (lf 116555749572692) (lf 14430134419) (lf 14430134419)) (node (lf 2056379) (lf 7969849208440028119066) (lf 2056379) (lf 2056379))) (node (node (lf 7526974222789667537028) (lf 10201530392) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388627) (lf 12214730806) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509781) (lf 128650377511012) (lf 123709622509781) (lf 123709622509781)) (node (lf 3424565) (lf 8781623061066245931070) (lf 3424565) (lf 3424565))) (node (node (lf 7822230220957683957892) (lf 837755299309240348) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685107381) (lf 102262635266106) (lf 12685107381) (lf 12685107381)) (node (lf 141302345441489) (lf 936838890701586468) (lf 141302345441489) (lf 141302345441489)) (lf 3506539)) (node (node (lf 85837127663781805736230924) (lf 8633895976193365557292) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1663051) (lf 1032304) (lf 1663051) (lf 1663051)) (node (lf 69826572574823) (lf 8781505937789120135176) (lf 69826572574823) (lf 69826572574823)) (lf 1008900883859898412))) (node (node (node (lf 2483101701) (lf 702645111464624152) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 12080578612) (lf 1417261) (lf 1417261)) (node (lf 119311307530389) (lf 8634085150467459645526) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007261) (lf 7969741127546529169444) (lf 2007261) (lf 2007261))) (node (node (lf 11879587985) (lf 963853889986805784) (lf 11879587985) (lf 11879587985)) (node (lf 103915996881045) (lf 954863185017077814) (lf 103915996881045) (lf 103915996881045)) (node (lf 104576584825608357357895706) (lf 134699570651148) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3162439)) (node (node (lf 1253401) (lf 10470015004) (lf 1253401) (lf 1253401)) (node (lf 5033746499) (lf 13691043916) (lf 5033746499) (lf 5033746499)) (node (lf 128658095751330) (lf 1103489672657010736) (lf 128658095751330) (lf 128658095751330)) (lf 3449251)) (node (node (lf 53328528777241) (lf 11543560236) (lf 53328528777241) (lf 53328528777241)) (node (lf 59928820162629) (lf 112156897656908) (lf 59928820162629) (lf 59928820162629)) (node (lf 974899) (lf 7453232280287582666764) (lf 974899) (lf 974899)) (lf 12483387450))) (node (node (node (lf 1122439) (lf 7822230218754297856024) (lf 1122439) (lf 1122439)) (node (lf 97318390243469) (lf 963869282344288308) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 117656200872022) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 8781505954281794551846) (lf 3514795) (lf 3514795))) (node (node (lf 12013756563) (lf 83570400739352) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 1053942375879884854) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804045) (lf 1103496267042521096) (lf 14832804045) (lf 14832804045)) (lf 3424599)) (node (node (lf 88520954929301) (lf 954848891365916700) (lf 88520954929301) (lf 88520954929301)) (node (lf 14295802051) (lf 14362116182) (lf 14295802051) (lf 14295802051)) (node (lf 109412288176133265261609034) (lf 1103490773510832196) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3473791)) (node (node (lf 11208532131) (lf 954857686519414828) (lf 11208532131) (lf 11208532131)) (node (lf 8707854107422429315212) (lf 112157703061580) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056371) (lf 7969741118750436147220) (lf 2056371) (lf 2056371)) (lf 1106022))) (node (node (node (lf 1400971) (lf 102264782405656) (lf 1400971) (lf 1400971)) (node (lf 909351) (lf 1053941275965571124) (lf 909351) (lf 909351)) (node (lf 9076798002144061472918) (lf 8053981274) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195163) (lf 8781559999676346351658) (lf 3195163) (lf 3195163))) (node (node (lf 117108525670547) (lf 7822230220953321111580) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178124558541550665754) (lf 918836584605384762) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690051161) (lf 1103478675661520916) (lf 53332690051161) (lf 53332690051161)) (lf 3490145)) (node (node (lf 10404369013426366930962) (lf 85769960849436) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 13356277897) (lf 15033303136) (lf 13356277897) (lf 13356277897)) (node (lf 7315742821) (lf 7674476113383164837896) (lf 7315742821) (lf 7315742821)) (lf 1053925885017407512)) (node (node (lf 12148056227) (lf 1008900882987483180) (lf 12148056227) (lf 12148056227)) (node (lf 14027448525) (lf 116554944168020) (lf 14027448525) (lf 14027448525)) (node (lf 8121147447) (lf 7305766419586253045782) (lf 8121147447) (lf 8121147447)) (lf 963886877818667092)))) (node (node (node (node (lf 1204359) (lf 9329049702) (lf 1204359) (lf 1204359)) (node (lf 3959791659) (lf 7822257255745224917044) (lf 3959791659) (lf 3959791659)) (node (lf 48933972369477) (lf 1053958869091172436) (lf 48933972369477) (lf 48933972369477)) (node (lf 958525) (lf 7969732118148251156512) (lf 958525) (lf 958525))) (node (node (lf 1187979) (lf 918817893578801176) (lf 1187979) (lf 1187979)) (node (lf 1482805) (lf 8265060179407863906358) (lf 1482805) (lf 1482805)) (node (lf 123709622509721) (lf 8456634468) (lf 123709622509721) (lf 123709622509721)) (lf 3424567)) (node (node (lf 1252030384833749010) (lf 837755300651417628) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 12685058205) (lf 102263037935674) (lf 12685058205) (lf 12685058205)) (node (lf 9445746397716005191888) (lf 1130507971215212582) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3441009)) (node (node (lf 121506572230805) (lf 837764095402262572) (lf 121506572230805) (lf 121506572230805)) (node (lf 129206375243971) (lf 8265096220299510841420) (lf 129206375243971) (lf 129206375243971)) (node (lf 1958122) (lf 7010429357724455305228) (lf 1958122) (lf 1958122)) (lf 12080734260))) (node (node (node (lf 4630618117) (lf 94568200896536) (lf 4630618117) (lf 4630618117)) (node (lf 33538124898341) (lf 918833286070501428) (lf 33538124898341) (lf 33538124898341)) (node (lf 121510330671253) (lf 117654590095446) (lf 121510330671253) (lf 121510330671253)) (node (lf 1810621) (lf 7969849213937586257956) (lf 1810621) (lf 1810621))) (node (node (lf 1204243) (lf 83569595334680) (lf 1204243) (lf 1204243)) (node (lf 9002857884217955877012) (lf 1008906378532306998) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6241869909) (lf 134703462965318) (lf 6241869909) (lf 6241869909)) (lf 3342663)) (node (node (lf 1677910025) (lf 918820092602056732) (lf 1677910025) (lf 1677910025)) (node (lf 15235326147) (lf 13691240524) (lf 15235326147) (lf 15235326147)) (node (lf 13134604257418382426180) (lf 1103500667773452336) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3219847)) (node (node (lf 88521223381137) (lf 11543756844) (lf 88521223381137) (lf 88521223381137)) (node (lf 100344827939109294114897932) (lf 112158642487372) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 811091) (lf 7969786150348663422988) (lf 811091) (lf 811091)) (lf 102263910498362))) (node (node (node (lf 145137145552900) (lf 810731503327019032) (lf 145137145552900) (lf 145137145552900)) (node (lf 8707709976289488486564) (lf 963869284357554228) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122610110881943) (lf 123152819290202) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260681) (lf 8191264187117543702566) (lf 3260681) (lf 3260681))) (node (node (lf 46732801122323) (lf 83570937692184) (lf 46732801122323) (lf 46732801122323)) (node (lf 1107986125593821334) (lf 100064014827574) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826911) (lf 720652914045222924) (lf 1826911) (lf 1826911)) (lf 3277145)) (node (node (lf 119307817394327) (lf 85768618590236) (lf 119307817394327) (lf 119307817394327)) (node (lf 14295801989) (lf 14362280022) (lf 14295801989) (lf 14295801989)) (node (lf 131407546245291) (lf 1103492972668338246) (lf 131407546245291) (lf 131407546245291)) (lf 810731504870522904)) (node (node (lf 11476983971) (lf 963864884968865836) (lf 11476983971) (lf 11476983971)) (node (lf 14966989007) (lf 1053954471044661324) (lf 14966989007) (lf 14966989007)) (node (lf 9224480056518695862450) (lf 8191210134026410508308) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1138800))) (node (node (node (lf 1206988891270258692) (lf 837753100285984792) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 11879678096) (lf 1053941276905127988) (lf 11879678096) (lf 11879678096)) (node (lf 66526426882133) (lf 123153356193888) (lf 66526426882133) (lf 66526426882133)) (node (lf 3490077) (lf 7969876249829001691198) (lf 3490077) (lf 3490077))) (node (node (lf 117108525703317) (lf 810733702887145500) (lf 117108525703317) (lf 117108525703317)) (node (lf 9224227824150620029098) (lf 918836587021303866) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555800657) (lf 1103490770692259866) (lf 53332555800657) (lf 53332555800657)) (lf 3391845)) (node (node (lf 837755303000948874) (lf 1053928082228723740) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1777863) (lf 15704342628) (lf 1777863) (lf 1777863)) (node (lf 7584194637) (lf 5903633718300100444168) (lf 7584194637) (lf 7584194637)) (lf 810733703893778460)) (node (node (lf 12148056197) (lf 94566053871660) (lf 12148056197) (lf 12148056197)) (node (lf 14027432081) (lf 116556286345300) (lf 14027432081) (lf 14027432081)) (node (lf 7986798679) (lf 8781505945485701529622) (lf 7986798679) (lf 7986798679)) (lf 116557561512020)))) (node (node (node (node (lf 1597579) (lf 9329115248) (lf 1597579) (lf 1597579)) (node (lf 129204227498147) (lf 116560312827956) (lf 129204227498147) (lf 129204227498147)) (node (lf 51133264076821) (lf 116556689244244) (lf 51133264076821) (lf 51133264076821)) (node (lf 14020074998952721350716) (lf 7674701306558673305632) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1695879) (lf 8265096191712208519192) (lf 1695879) (lf 1695879)) (node (lf 4094074917) (lf 918834387595395126) (lf 4094074917) (lf 4094074917)) (node (lf 14564368537) (lf 8053981286) (lf 14564368537) (lf 14564368537)) (lf 3391803)) (node (node (lf 118207768879251) (lf 117658213859356) (lf 118207768879251) (lf 118207768879251)) (node (lf 8523341883) (lf 102262635364410) (lf 8523341883) (lf 8523341883)) (node (lf 9445746397715736690848) (lf 1103503965637296166) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3391859)) (node (node (lf 121506572181645) (lf 837764096744439852) (lf 121506572181645) (lf 121506572181645)) (node (lf 1053954476615417994) (lf 954875278705459276) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129856716849) (lf 7674521151578461880332) (lf 62129856716849) (lf 62129856716849)) (lf 98965375369268))) (node (node (node (lf 10000343173) (lf 8264916047727113371672) (lf 10000343173) (lf 10000343173)) (node (lf 33538393350181) (lf 918833288083767348) (lf 33538393350181) (lf 33538393350181)) (node (lf 9003002017000365523092) (lf 1053959967663243350) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884496544902529086) (lf 7453250308979743342630) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5570256915) (lf 1008889886260592664) (lf 5570256915) (lf 5570256915)) (node (lf 3691405351) (lf 1008906380142968886) (lf 3691405351) (lf 3691405351)) (node (lf 6510321741) (lf 1103472077786349576) (lf 6510321741) (lf 6510321741)) (lf 3342673)) (node (node (lf 2214797333) (lf 918820094346887196) (lf 2214797333) (lf 2214797333)) (node (lf 14161633475) (lf 14227898452) (lf 14161633475) (lf 14161633475)) (node (lf 13134604257418382180388) (lf 1103490773108179006) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3441021)) (node (node (lf 88521156264080) (lf 918828888695078956) (lf 88521156264080) (lf 88521156264080)) (node (lf 130305886871693) (lf 1008918474234003532) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023669) (lf 5903633724897170210836) (lf 2023669) (lf 2023669)) (lf 14228217940))) (node (node (node (lf 17716936713) (lf 7527091320773662916632) (lf 17716936713) (lf 17716936713)) (node (lf 8707709976289488437388) (lf 98964502954036) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 118211661586583) (lf 7517012058) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244301) (lf 7453340383171314171946) (lf 3244301) (lf 3244301))) (node (node (lf 46732801187861) (lf 94568469331996) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120623157) (lf 12482986042) (lf 8120623157) (lf 8120623157)) (node (lf 69825364451415) (lf 855760902866583564) (lf 69825364451415) (lf 69825364451415)) (lf 3473755)) (node (node (lf 972865490711134356) (lf 85770363420700) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 179226167271490) (lf 835674) (lf 179226167271490) (lf 179226167271490)) (node (lf 129207851638955) (lf 1103512764146368586) (lf 129207851638955) (lf 129207851638955)) (lf 837753102903230488)) (node (node (lf 15235113123) (lf 94564711612460) (lf 15235113123) (lf 15235113123)) (node (lf 16040714443) (lf 8265105231896812109908) (lf 16040714443) (lf 16040714443)) (node (lf 958549) (lf 7010483406417541988374) (lf 958549) (lf 958549)) (lf 1138814))) (node (node (node (lf 95118293082253) (lf 116558433779736) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959873587) (lf 112162400469046) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882073) (lf 1053965465624068192) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277089) (lf 8191246185913173721150) (lf 3277089) (lf 3277089))) (node (node (lf 99516339626117) (lf 819740900799725596) (lf 99516339626117) (lf 99516339626117)) (node (lf 9224227823600260169882) (lf 963872582892437562) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944727638820388896) (lf 855771898385514528) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3359079)) (node (node (lf 18143888236557) (lf 85770363666460) (lf 18143888236557) (lf 18143888236557)) (node (lf 1777861) (lf 15704342630) (lf 1777861) (lf 1777861)) (node (lf 7315497005) (lf 7010456377123196321800) (lf 7315497005) (lf 7315497005)) (lf 954848891969896476)) (node (node (lf 12282290339) (lf 94566456541228) (lf 12282290339) (lf 12282290339)) (node (lf 1728595) (lf 8634085149367948017748) (lf 1728595) (lf 1728595)) (node (lf 16577642678) (lf 7010483408616565243930) (lf 16577642678) (lf 16577642678)) (lf 117657073287254))))) (node (node (node (node (node (lf 1161964990027153412) (lf 123154631278688) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1368201) (lf 94566456688684) (lf 1368201) (lf 1368201)) (node (lf 14295916739) (lf 116556286427220) (lf 14295916739) (lf 14295916739)) (node (lf 1007707) (lf 7453250302382673575962) (lf 1007707) (lf 1007707))) (node (node (lf 112711552835717) (lf 10201382936) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170899) (lf 12214632502) (lf 12148170899) (lf 12148170899)) (node (lf 12691792317210438565912) (lf 7517028452) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3375405) (lf 8191291221909447508030) (lf 3375405) (lf 3375405))) (node (node (lf 7822122132367603810436) (lf 7822257242551085383708) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094074925) (lf 1008908579166224442) (lf 4094074925) (lf 4094074925)) (node (lf 123709890961617) (lf 1103486373316771876) (lf 123709890961617) (lf 123709890961617)) (lf 3391851)) (node (node (lf 85837127663781805736280084) (lf 100067101294636) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1712265) (lf 15704457322) (lf 1712265) (lf 1712265)) (node (lf 1957999) (lf 7453250292487068925960) (lf 1957999) (lf 1957999)) (lf 85771236081692))) (node (node (node (lf 1089541) (lf 7526974227183351070744) (lf 1089541) (lf 1089541)) (node (lf 1053944578930204810) (lf 12080431156) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 102762974708232082422267924) (lf 117656200626262) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2105565) (lf 7969903254934091546656) (lf 2105565) (lf 2105565))) (node (node (lf 14026940557) (lf 963853889181499416) (lf 14026940557) (lf 14026940557)) (node (lf 103915996995749) (lf 954863183406465078) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232909840411) (lf 128651317149802) (lf 52232909840411) (lf 52232909840411)) (lf 3350935)) (node (node (lf 7896026202252887867526) (lf 128653330300956) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1597507) (lf 13690945612) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 1103512761998884906) (lf 7181492323) (lf 7181492323)) (lf 3375481)) (node (node (lf 8117414155484147122316) (lf 11543461932) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 42336231399437) (lf 963882478497087564) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007735) (lf 7010483400919983849484) (lf 1007735) (lf 1007735)) (lf 12214951990))) (node (node (node (lf 13221666949) (lf 774702707247513624) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 954862084565925940) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775721031) (lf 1053959968602800214) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195139) (lf 7674701309857208188966) (lf 3195139) (lf 3195139))) (node (node (lf 10403111059) (lf 83570400722968) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730988573316399126) (lf 100063075156022) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101305045) (lf 1103489669972656136) (lf 15101305045) (lf 15101305045)) (lf 3490133)) (node (node (lf 48930482233353) (lf 8634031075386093895708) (lf 48930482233353) (lf 48930482233353)) (node (lf 55531042086981) (lf 14228111444) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925227) (lf 1071961172771455038) (lf 1925227) (lf 1925227)) (lf 3383707)) (node (node (lf 1335331) (lf 8265096202707324796972) (lf 1335331) (lf 1335331)) (node (lf 8117504253868195217548) (lf 112158239916108) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023635) (lf 7969714097152671875092) (lf 2023635) (lf 2023635)) (lf 15033524320))) (node (node (node (lf 1253513) (lf 819738702581776408) (lf 1253513) (lf 1253513)) (node (lf 516139) (lf 98962892423220) (lf 516139) (lf 516139)) (node (lf 8191327264458147414166) (lf 8456552538) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3277079) (lf 7674755355251759988778) (lf 3277079) (lf 3277079))) (node (node (lf 99516071190675) (lf 774704905868115996) (lf 99516071190675) (lf 99516071190675)) (node (lf 1531963) (lf 12483166266) (lf 1531963) (lf 1531963)) (node (lf 123160269340878) (lf 1103490769752735756) (lf 123160269340878) (lf 123160269340878)) (lf 3342687)) (node (node (lf 50031738724379) (lf 1008892086491807772) (lf 50031738724379) (lf 50031738724379)) (node (lf 963883583311200390) (lf 15033204832) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9224444022773874507946) (lf 1130534363252768862) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 1008889888743620632)) (node (node (lf 10773132750418740527108) (lf 8634085127377715462188) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 62128917192781) (lf 963886876543598676) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523817079) (lf 8781397859094644441110) (lf 8523817079) (lf 8523817079)) (lf 112159515000908)))) (node (node (node (node (lf 1335429) (lf 9329115236) (lf 1335429) (lf 1335429)) (node (lf 1450121) (lf 819754095744565300) (lf 1450121) (lf 1450121)) (node (lf 963886882651390098) (lf 116556286443604) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1007725) (lf 8191210137324945391642) (lf 1007725) (lf 1007725))) (node (node (lf 7527046280383705464964) (lf 10201579544) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824099) (lf 12214796342) (lf 12550824099) (lf 12550824099)) (node (lf 14564384981) (lf 128650914381924) (lf 14564384981) (lf 14564384981)) (node (lf 3473717) (lf 8781650082664010203198) (lf 3473717) (lf 3473717))) (node (node (lf 7822230220957885309060) (lf 837755299443458076) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12685107373) (lf 102263037919290) (lf 12685107373) (lf 12685107373)) (node (lf 123709622460577) (lf 1103500666968145956) (lf 123709622460577) (lf 123709622460577)) (lf 3285391)) (node (node (lf 88521223397525) (lf 819749697698054188) (lf 88521223397525) (lf 88521223397525)) (node (lf 58829979623499) (lf 1032312) (lf 58829979623499) (lf 58829979623499)) (node (lf 8523751535) (lf 7453367386077380771848) (lf 8523751535) (lf 8523751535)) (lf 94567328940076))) (node (node (node (lf 4630585349) (lf 702645112806801432) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 12080627764) (lf 26941055131685) (lf 26941055131685)) (node (lf 117112149942421) (lf 1008923971792142422) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007229) (lf 7453250307880231714852) (lf 2007229) (lf 2007229))) (node (node (lf 14027071633) (lf 963853891194765336) (lf 14027071633) (lf 14027071633)) (node (lf 1098981675319574692) (lf 8265105215404137693238) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 104576584816600607743361050) (lf 134700510175258) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211591)) (node (node (lf 1677910037) (lf 7822338307344378200092) (lf 1677910037) (lf 1677910037)) (node (lf 13356277955) (lf 128656551526476) (lf 13356277955) (lf 13356277955)) (node (lf 59930162520133) (lf 1103490772168654896) (lf 59930162520133) (lf 59930162520133)) (lf 3473785)) (node (node (lf 158331889221656) (lf 128654404042796) (lf 158331889221656) (lf 158331889221656)) (node (lf 44535388872717) (lf 112157031874636) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007715) (lf 7969741114352389636108) (lf 1007715) (lf 1007715)) (lf 102263910252602))) (node (node (node (lf 1237127) (lf 8264952076524132401176) (lf 1237127) (lf 1237127)) (node (lf 103915728511117) (lf 8265105214304626065460) (lf 103915728511117) (lf 103915728511117)) (node (lf 103367511432038939215151126) (lf 123152013983834) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178761) (lf 7453367402570055188518) (lf 3178761) (lf 3178761))) (node (node (lf 14161240211) (lf 83570937610264) (lf 14161240211) (lf 14161240211)) (node (lf 855784546461073558) (lf 1053942376416755766) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832803997) (lf 1103500665089097736) (lf 14832803997) (lf 14832803997)) (lf 3490135)) (node (node (lf 84122774184073) (lf 8265105201110486532124) (lf 84122774184073) (lf 84122774184073)) (node (lf 117111747289283) (lf 14362132566) (lf 117111747289283) (lf 117111747289283)) (node (lf 109412288176133265261609002) (lf 1103492972534120516) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3506559)) (node (node (lf 11476967587) (lf 954857687056285740) (lf 11476967587) (lf 11476967587)) (node (lf 8707854109071898083468) (lf 112158239932492) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859795) (lf 7453250299084138692628) (lf 1859795) (lf 1859795)) (lf 1138790))) (node (node (node (lf 1663115) (lf 7822257240352062128152) (lf 1663115) (lf 1663115)) (node (lf 909375) (lf 98963563528244) (lf 909375) (lf 909375)) (node (lf 9076798001593970114710) (lf 8456634458) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293467) (lf 7969849220534656024624) (lf 3293467) (lf 3293467))) (node (node (lf 117110136283283) (lf 810733700873879580) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178115550791936065562) (lf 8265060181606887161914) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690018385) (lf 1103472078725873686) (lf 53332690018385) (lf 53332690018385)) (lf 3514795)) (node (node (lf 102814874558611) (lf 85770363502620) (lf 102814874558611) (lf 102814874558611)) (node (lf 14564335815) (lf 15033368672) (lf 14564335815) (lf 14564335815)) (node (lf 7315742797) (lf 5534689829625983565832) (lf 7315742797) (lf 7315742797)) (lf 83572212760600)) (node (node (lf 99517413499043) (lf 94564845912108) (lf 99517413499043) (lf 99517413499043)) (node (lf 123709085573325) (lf 116555078385748) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523800679) (lf 7453340372176197894166) (lf 8523800679) (lf 8523800679)) (lf 116557561413716)))) (node (node (node (node (lf 1335431) (lf 9329115238) (lf 1335431) (lf 1335431)) (node (lf 58827831877675) (lf 837768492777685044) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933972369429) (lf 1053958869493825620) (lf 48933972369429) (lf 48933972369429)) (node (lf 893021) (lf 7453232291282698944544) (lf 893021) (lf 893021))) (node (node (lf 1187975) (lf 918817894384107544) (lf 1187975) (lf 1187975)) (node (lf 4094074931) (lf 918834386253217846) (lf 4094074931) (lf 4094074931)) (node (lf 14564384921) (lf 8456700004) (lf 14564384921) (lf 14564384921)) (lf 3211577)) (node (node (lf 1252047977019793426) (lf 837755301054070812) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 12684992669) (lf 1053944574903140410) (lf 12684992669) (lf 12684992669)) (node (lf 8302034753247350751392) (lf 909818392046288934) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3457393)) (node (node (lf 88521223348365) (lf 837764095536480300) (lf 88521223348365) (lf 88521223348365)) (node (lf 129206509461699) (lf 954875277900152908) (lf 129206509461699) (lf 129206509461699)) (node (lf 16040935630) (lf 7969660049559096819724) (lf 16040935630) (lf 16040935630)) (lf 954862086109429812))) (node (node (node (lf 2483200005) (lf 7822194189957278826520) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 8265060178308352278580) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834406084) (lf 117655261184086) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445858999802391134396) (lf 8781505953182282924068) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1812111379) (lf 83570937511960) (lf 1812111379) (lf 1812111379)) (node (lf 1098981675319459988) (lf 100062269751350) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6241869901) (lf 1103458883646619656) (lf 6241869901) (lf 6241869901)) (lf 3391821)) (node (node (lf 48929945346057) (lf 918820092736274460) (lf 48929945346057) (lf 48929945346057)) (node (lf 13624729795) (lf 117661971955796) (lf 13624729795) (lf 13624729795)) (node (lf 13134604257418382426148) (lf 1103503966308384816) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375485)) (node (node (lf 123705863938201) (lf 7822338316140471222316) (lf 123705863938201) (lf 123705863938201)) (node (lf 130306155323595) (lf 1008918473428697164) (lf 130306155323595) (lf 130306155323595)) (node (lf 811059) (lf 7969849200743446724620) (lf 811059) (lf 811059)) (lf 102263910547514))) (node (node (node (lf 145137145552900) (lf 810731503863889944) (lf 145137145552900) (lf 145137145552900)) (node (lf 8707655931444491223180) (lf 963869284760207412) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311441649815) (lf 123153356161114) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326217) (lf 8781559997477323096102) (lf 3326217) (lf 3326217))) (node (node (lf 29139004497941) (lf 83571340345368) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974220062870) (lf 112162668904506) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332690034775) (lf 720652914447876108) (lf 53332690034775) (lf 53332690034775)) (lf 3359067)) (node (node (lf 119307817394325) (lf 1053928081825939484) (lf 119307817394325) (lf 119307817394325)) (node (lf 117111747289221) (lf 14362329174) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307900334251) (lf 1103496271203270726) (lf 130307900334251) (lf 130307900334251)) (lf 810731505138958360)) (node (node (lf 12013854883) (lf 8634040091381441675308) (lf 12013854883) (lf 12013854883)) (node (lf 16040730831) (lf 112158240014412) (lf 16040730831) (lf 16040730831)) (node (lf 2007157) (lf 8781505944386189901844) (lf 2007157) (lf 2007157)) (lf 1106040))) (node (node (node (lf 1207006483456303108) (lf 837753101628162072) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 1466419) (lf 98964100481076) (lf 1466419) (lf 1466419)) (node (lf 48934106603545) (lf 123153758847072) (lf 48934106603545) (lf 48934106603545)) (node (lf 3522845) (lf 8191237178713918963774) (lf 3522845) (lf 3522845))) (node (node (lf 99516071190661) (lf 100066027552796) (lf 99516071190661) (lf 99516071190661)) (node (lf 9224227824150620029082) (lf 954865381624414266) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332287299617) (lf 1103496268250480666) (lf 53332287299617) (lf 53332287299617)) (lf 3424613)) (node (node (lf 102264984453258) (lf 1053928082765594652) (lf 102264984453258) (lf 102264984453258)) (node (lf 1630345) (lf 917604) (lf 1630345) (lf 1630345)) (node (lf 7584194605) (lf 7010438362724686807048) (lf 7584194605) (lf 7584194605)) (lf 810733704162213916)) (node (node (lf 99517413499013) (lf 94566456524844) (lf 99517413499013) (lf 99517413499013)) (node (lf 123709085556881) (lf 116556688998484) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798647) (lf 7453367393773962166294) (lf 7986798647) (lf 7986798647)) (lf 116557561659476)))) (node (node (node (node (lf 1335443) (lf 9329164408) (lf 1335443) (lf 1335443)) (node (lf 129205167038635) (lf 117659824472116) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933972254741) (lf 117654455795798) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056413) (lf 7969849211738563002400) (lf 2056413) (lf 2056413))) (node (node (lf 113259362467974) (lf 954846690597830680) (lf 113259362467974) (lf 113259362467974)) (node (lf 4094074901) (lf 7896161326730020814902) (lf 4094074901) (lf 4094074901)) (node (lf 15101272217) (lf 8456634470) (lf 15101272217) (lf 15101272217)) (lf 3440955)) (node (node (lf 118209782161559) (lf 10469720092) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819316918) (lf 102263038017594) (lf 12819316918) (lf 12819316918)) (node (lf 9445746396616225063072) (lf 1103512761730449446) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3424627)) (node (node (lf 6936696433977169445004) (lf 837764097147093036) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1053955576127045770) (lf 954875279242330188) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657386792662171728) (lf 7969669056758351577100) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 1008905281906409524))) (node (node (node (lf 10000375941) (lf 774702705502683160) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 918833288486420532) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834291348) (lf 117655261200470) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 14093884496544902398014) (lf 7453277330577507614758) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10134659219) (lf 1008889886931681304) (lf 10134659219) (lf 10134659219)) (node (lf 3691405335) (lf 100062404050998) (lf 3691405335) (lf 3691405335)) (node (lf 6510321693) (lf 1103473177297993736) (lf 6510321693) (lf 6510321693)) (lf 3375445)) (node (node (lf 1677893641) (lf 7896161312436369653788) (lf 1677893641) (lf 1677893641)) (node (lf 15235375299) (lf 14227914836) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 1103492972131467326) (lf 61029808136231) (lf 61029808136231)) (lf 3473789)) (node (node (lf 1008894837687255184) (lf 8633995055385167888428) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 130306155323589) (lf 1008918474770874444) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007267) (lf 7010438369321756573716) (lf 2007267) (lf 2007267)) (lf 14362402902))) (node (node (node (lf 10268778629) (lf 7822239225953552613400) (lf 10268778629) (lf 10268778629)) (node (lf 401451) (lf 1008905279423381556) (lf 401451) (lf 401451)) (node (lf 122609976533143) (lf 8053882970) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195157) (lf 7969849217236121141290) (lf 3195157) (lf 3195157))) (node (node (lf 46732801122309) (lf 774704904525938716) (lf 46732801122309) (lf 46732801122309)) (node (lf 8120623129) (lf 123157785346106) (lf 8120623129) (lf 8120623129)) (node (lf 1576312652513886294) (lf 1103486371706159116) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3490139)) (node (node (lf 972861642219094152) (lf 1008892085149630492) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 179227241136199) (lf 15704342618) (lf 179227241136199) (lf 179227241136199)) (node (lf 9224444023324234498250) (lf 1103500669920936016) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 10201686040)) (node (node (lf 8338730055520019054755) (lf 94565516918828) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966972615) (lf 963886875201421396) (lf 14966972615) (lf 14966972615)) (node (lf 958517) (lf 7969714098252183502870) (lf 958517) (lf 958517)) (lf 954875280517398604))) (node (node (node (lf 112710479126669) (lf 117657945423896) (lf 112710479126669) (lf 112710479126669)) (node (lf 92484965266054652776169490) (lf 116560447045686) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 66526963769429) (lf 1053965466160939104) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326241) (lf 8781541996272953114686) (lf 3326241) (lf 3326241))) (node (node (lf 117108525670533) (lf 819740901605031964) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548349) (lf 1008908577555562554) (lf 1548349) (lf 1548349)) (node (lf 123710025212113) (lf 1103500666699710496) (lf 123710025212113) (lf 123710025212113)) (lf 3408231)) (node (node (lf 33537319477275) (lf 6715425585324827770924) (lf 33537319477275) (lf 33537319477275)) (node (lf 14564237449) (lf 917606) (lf 14564237449) (lf 14564237449)) (node (lf 15906726093) (lf 7010483398720960593928) (lf 15906726093) (lf 15906726093)) (lf 954848892238331932)) (node (node (lf 100066766635142) (lf 1053936878321745964) (lf 100066766635142) (lf 100066766635142)) (node (lf 5839167571) (lf 1008922872280514644) (lf 5839167571) (lf 5839167571)) (node (lf 8121147481) (lf 7969714100451206758426) (lf 8121147481) (lf 8121147481)) (lf 123154631229530))))) (node (node (node (node (node (lf 1106053) (lf 123154631426144) (lf 1106053) (lf 1106053)) (node (lf 11879620745) (lf 100067638165556) (lf 11879620745) (lf 11879620745)) (node (lf 14295916691) (lf 116556689080404) (lf 14295916691) (lf 14295916691)) (node (lf 1007675) (lf 7969759136447480545306) (lf 1007675) (lf 1007675))) (node (node (lf 112711552966797) (lf 128653061865496) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550856883) (lf 12214648886) (lf 12550856883) (lf 12550856883)) (node (lf 12691900407449987498008) (lf 8053899364) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3457325) (lf 8781587032269226901566) (lf 3457325) (lf 3457325))) (node (node (lf 7822230220957885309074) (lf 837755298638151708) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4094074909) (lf 1008908579568877626) (lf 4094074909) (lf 4094074909)) (node (lf 123709890961569) (lf 1103489671851704356) (lf 123709890961569) (lf 123709890961569)) (lf 3441003)) (node (node (lf 85837127663781805736280076) (lf 7822239236948668891180) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1777801) (lf 15704506474) (lf 1777801) (lf 1777801)) (node (lf 62129856929895) (lf 7969849198544423469064) (lf 62129856929895) (lf 62129856929895)) (lf 85771236130844))) (node (node (node (lf 872488965) (lf 7822122132363240767512) (lf 872488965) (lf 872488965)) (node (lf 8633913990596238000266) (lf 128654940913716) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102762974726246480931749908) (lf 1008923970986836054) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105533) (lf 8781650066171335786528) (lf 2105533) (lf 2105533))) (node (node (lf 10805715081) (lf 8265105198911463276568) (lf 10805715081) (lf 10805715081)) (node (lf 103915996995733) (lf 954863184077553718) (lf 103915996995733) (lf 103915996995733)) (node (lf 104576584825608357357961290) (lf 8456700016) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3547567)) (node (node (lf 963870386017198214) (lf 10469900316) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4765294659) (lf 123158993305676) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 1130534359763107882) (lf 15772442819) (lf 15772442819)) (lf 3408249)) (node (node (lf 8117414157133615890572) (lf 123156845821996) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 59928551710733) (lf 963882478899740748) (lf 59928551710733) (lf 59928551710733)) (node (lf 974947) (lf 7969714092754625363980) (lf 974947) (lf 974947)) (lf 1008906381418037302))) (node (node (node (lf 13221798021) (lf 6862999526919656341528) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 954862085102796852) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775720983) (lf 117655798153302) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260675) (lf 7969849215037097885734) (lf 3260675) (lf 3260675))) (node (node (lf 12013723795) (lf 83570937593880) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 100063612026934) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305037) (lf 1103490769484300296) (lf 15101305037) (lf 15101305037)) (lf 3539285)) (node (node (lf 5972959257) (lf 954848890426392604) (lf 5972959257) (lf 5972959257)) (node (lf 11953868503918561476612) (lf 14362034262) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 59930565173323) (lf 1103512763341062206) (lf 59930565173323) (lf 59930565173323)) (lf 3408255)) (node (node (lf 2617548835) (lf 954857685714108460) (lf 2617548835) (lf 2617548835)) (node (lf 8707800064226900869260) (lf 112158642569292) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023603) (lf 7010510426915794632724) (lf 2023603) (lf 2023603)) (lf 1106020))) (node (node (node (lf 1155211) (lf 819738703118647320) (lf 1155211) (lf 1155211)) (node (lf 909355) (lf 98964100382772) (lf 909355) (lf 909355)) (node (lf 9076798002144061571222) (lf 128650377511002) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326231) (lf 7969903260431649685546) (lf 3326231) (lf 3326231))) (node (node (lf 117108257235091) (lf 6715425576528734748700) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638576050203) (lf 12483231802) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967029966) (lf 1103496267310956556) (lf 14967029966) (lf 14967029966)) (lf 3408225)) (node (node (lf 1270046982634954770) (lf 1008892086894460956) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 14027382981) (lf 15033221216) (lf 14027382981) (lf 14027382981)) (node (lf 1941613) (lf 7231754255613330292744) (lf 1941613) (lf 1941613)) (lf 83572212662296)) (node (node (lf 10773348927598900822020) (lf 1008900882047959084) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 184724396580940) (lf 963886876946251860) (lf 184724396580940) (lf 184724396580940)) (node (lf 8121147495) (lf 7453250300183650320406) (lf 8121147495) (lf 8121147495)) (lf 112159515148364)))) (node (node (node (node (lf 1597573) (lf 9329164388) (lf 1597573) (lf 1597573)) (node (lf 96768164659336) (lf 819754096281436212) (lf 96768164659336) (lf 96768164659336)) (node (lf 1744981) (lf 116556689096788) (lf 1744981) (lf 1744981)) (node (lf 1007709) (lf 8781505947684724785178) (lf 1007709) (lf 1007709))) (node (node (lf 7527046286980976582794) (lf 7822338305145354944536) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550824083) (lf 12214845494) (lf 12550824083) (lf 12550824083)) (node (lf 119311441764505) (lf 128651317035108) (lf 119311441764505) (lf 119311441764505)) (lf 3506485)) (node (node (lf 1237015) (lf 8633913981795782049820) (lf 1237015) (lf 1237015)) (node (lf 12685107357) (lf 102262098411578) (lf 12685107357) (lf 12685107357)) (node (lf 141302345441441) (lf 1103512761596231716) (lf 141302345441441) (lf 141302345441441)) (lf 3375473)) (node (node (lf 88521223397517) (lf 819749698234925100) (lf 88521223397517) (lf 88521223397517)) (node (lf 113813212455107) (lf 7896161338824648720460) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826438324327) (lf 7674728314962298044424) (lf 69826438324327) (lf 69826438324327)) (lf 94567329103916))) (node (node (node (lf 1409392645) (lf 6715389545532692463640) (lf 1409392645) (lf 1409392645)) (node (lf 33538393350187) (lf 7822338320538517733428) (lf 33538393350187) (lf 33538393350187)) (node (lf 121510599237781) (lf 1008923972329013334) (lf 121510599237781) (lf 121510599237781)) (node (lf 1941725) (lf 7969759141945038684196) (lf 1941725) (lf 1941725))) (node (node (lf 14027202705) (lf 963853891597418520) (lf 14027202705) (lf 14027202705)) (node (lf 1098981675319574676) (lf 963870382527004726) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810525) (lf 134701986570288) (lf 1810525) (lf 1810525)) (lf 3227975)) (node (node (lf 18143619768329) (lf 918820091930968092) (lf 18143619768329) (lf 18143619768329)) (node (lf 13624713411) (lf 13691125836) (lf 13624713411) (lf 13624713411)) (node (lf 55531981545509) (lf 1103492971191943216) (lf 55531981545509) (lf 55531981545509)) (lf 3506553)) (node (node (lf 1297089471455658008) (lf 11543642156) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 100344827939109294114947084) (lf 112157702963276) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1007699) (lf 7453250294686092181516) (lf 1007699) (lf 1007699)) (lf 1008908580441292858))) (node (node (node (lf 1368199) (lf 810731502521712664) (lf 1368199) (lf 1368199)) (node (lf 103915460010125) (lf 963869283149594676) (lf 103915460010125) (lf 103915460010125)) (node (lf 103367511405016791359471638) (lf 123152148201562) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211529) (lf 7674755353052736733222) (lf 3211529) (lf 3211529))) (node (node (lf 7748434236364146507923) (lf 83571340263448) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220161190) (lf 100063612108854) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832738461) (lf 1103503963624030216) (lf 14832738461) (lf 14832738461)) (lf 3178841)) (node (node (lf 119307280507029) (lf 8634040082585348653084) (lf 119307280507029) (lf 119307280507029)) (node (lf 14295867589) (lf 128657222615126) (lf 14295867589) (lf 14295867589)) (node (lf 109412288176133265261412394) (lf 1103500669115629636) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 702645113813434392)) (node (node (lf 12013838499) (lf 954857687458938924) (lf 12013838499) (lf 12013838499)) (node (lf 14027448523) (lf 112158642585676) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 7969786154746709934100) (lf 1859763) (lf 1859763)) (lf 15704612970))) (node (node (node (lf 1155085) (lf 7896044216647034552344) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 98964100399156) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 8456699994) (lf 1777753) (lf 1777753)) (node (lf 3375389) (lf 7969903263730184568880) (lf 3375389) (lf 3375389))) (node (node (lf 86321931657349) (lf 8264952078723155656732) (lf 86321931657349) (lf 86321931657349)) (node (lf 94905178124557991190806554) (lf 918836586081779770) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690018337) (lf 1103478675795738646) (lf 53332690018337) (lf 53332690018337)) (lf 3539297)) (node (node (lf 85772310036618) (lf 85769960865820) (lf 85772310036618) (lf 85772310036618)) (node (lf 1712327) (lf 15033417824) (lf 1712327) (lf 1712327)) (node (lf 7315742765) (lf 5903624711100845686792) (lf 7315742765) (lf 7315742765)) (lf 83572212826136)) (node (node (lf 12148121765) (lf 1053936877919043628) (lf 12148121765) (lf 12148121765)) (node (lf 15101206735) (lf 1053958868151517268) (lf 15101206735) (lf 15101206735)) (node (lf 8523800663) (lf 7969849206241004863510) (lf 8523800663) (lf 8523800663)) (lf 1008922874092453972)))) (node (node (node (node (lf 1204363) (lf 9329164390) (lf 1204363) (lf 1204363)) (node (lf 10994736881380184383522) (lf 837768494790950964) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 46734814781461) (lf 116556286525524) (lf 46734814781461) (lf 46734814781461)) (node (lf 892989) (lf 7453250305681208459296) (lf 892989) (lf 892989))) (node (node (lf 1695889) (lf 918817894920978456) (lf 1695889) (lf 1695889)) (node (lf 3557187621) (lf 918834386387435574) (lf 3557187621) (lf 3557187621)) (node (lf 15101272277) (lf 128650914381926) (lf 15101272277) (lf 15101272277)) (lf 3277113)) (node (node (lf 1252047979033067543) (lf 112160655638556) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1564735) (lf 1053944575440011322) (lf 1564735) (lf 1564735)) (node (lf 9445746397716005191840) (lf 909818392448942118) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3482023)) (node (node (lf 121506840682645) (lf 8633913990591875072044) (lf 121506840682645) (lf 121506840682645)) (node (lf 927853687049044106) (lf 954875278034370636) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040935630) (lf 7231799293808627335180) (lf 16040935630) (lf 16040935630)) (lf 954862086377865268))) (node (node (node (lf 4630814725) (lf 7895981166252251250712) (lf 4630814725) (lf 4630814725)) (node (lf 33538124898317) (lf 918833286875807796) (lf 33538124898317) (lf 33538124898317)) (node (lf 9003002018649834406036) (lf 117655798054998) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826438225983) (lf 7969903257133114802212) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1812127763) (lf 83571340165144) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 1008906378800791606) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 1103466580228128776) (lf 6241869853) (lf 6241869853)) (lf 3457357)) (node (node (lf 5972893719) (lf 918820093407363100) (lf 5972893719) (lf 5972893719)) (node (lf 14161600707) (lf 14227816532) (lf 14161600707) (lf 14161600707)) (node (lf 13134604253569890156580) (lf 1103512762401538096) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3391869)) (node (node (lf 123705863938193) (lf 7896125292435443646508) (lf 123705863938193) (lf 123705863938193)) (node (lf 114912724082829) (lf 1008918473562914892) (lf 114912724082829) (lf 114912724082829)) (node (lf 679987) (lf 8191210129628363997196) (lf 679987) (lf 679987)) (lf 13691347020))) (node (node (node (lf 17716813828) (lf 810731504266543128) (lf 17716813828) (lf 17716813828)) (node (lf 8707709976289488486540) (lf 1008905279020679220) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 135804250415255) (lf 123153758814298) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178765) (lf 7453277332776530870314) (lf 3178765) (lf 3178765))) (node (node (lf 46731190542357) (lf 83571340410904) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 116560715481146) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701915) (lf 738667312957390860) (lf 69825498701915) (lf 69825498701915)) (lf 3391835)) (node (node (lf 720660063086346376) (lf 85769423896604) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 954875284410613892) (lf 15033172058) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407411962059) (lf 1103500669249847366) (lf 131407411962059) (lf 131407411962059)) (lf 819738704125280280)) (node (node (lf 15235080355) (lf 963864886311043116) (lf 15235080355) (lf 15235080355)) (node (lf 13893198023) (lf 112158642667596) (lf 13893198023) (lf 13893198023)) (node (lf 991349) (lf 8191264177221939052564) (lf 991349) (lf 991349)) (lf 1138808))) (node (node (node (lf 1207006484530044932) (lf 837753102030815256) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 3691421747) (lf 98964503199796) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 123153356210272) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211553) (lf 8781532989073698357310) (lf 3211553) (lf 3211553))) (node (node (lf 117108257235077) (lf 7527091322972686172188) (lf 117108257235077) (lf 117108257235077)) (node (lf 9224227824150619963546) (lf 954865382295502906) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12986944728738600517712) (lf 1103478676466827296) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457381)) (node (node (lf 1286173) (lf 85769960947740) (lf 1286173) (lf 1286173)) (node (lf 1712325) (lf 983140) (lf 1712325) (lf 1712325)) (node (lf 7315693645) (lf 7969669054559328321544) (lf 7315693645) (lf 7315693645)) (lf 819740903416971292)) (node (node (lf 810742502000967812) (lf 1053936877919060012) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15101206673) (lf 1008922871475208276) (lf 15101206673) (lf 15101206673)) (node (lf 7986667575) (lf 7674728322658879438870) (lf 7986667575) (lf 7986667575)) (lf 1008923973604081750)))) (node (node (node (node (lf 1597587) (lf 6346382606463792283672) (lf 1597587) (lf 1597587)) (node (lf 129205167022243) (lf 12080332852) (lf 129205167022243) (lf 129205167022243)) (node (lf 51132995510293) (lf 117654590013526) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056381) (lf 8191210140623480274976) (lf 2056381) (lf 2056381))) (node (node (lf 9731940489) (lf 954846690732048408) (lf 9731940489) (lf 9731940489)) (node (lf 3557072917) (lf 954863182601158710) (lf 3557072917) (lf 3557072917)) (node (lf 1008925627905638552) (lf 8456700006) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3473723)) (node (node (lf 118209782145171) (lf 123155772080156) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819316918) (lf 102263038083130) (lf 12819316918) (lf 12819316918)) (node (lf 1859683) (lf 1130534359494672422) (lf 1859683) (lf 1859683)) (lf 3473779)) (node (node (lf 8117288054694580748428) (lf 112161729380396) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1679437) (lf 954875279644983372) (lf 1679437) (lf 1679437)) (node (lf 1657386792662171696) (lf 6272586616372495335436) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 98965375467572))) (node (node (node (lf 11074117765) (lf 8633850929201975492632) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238059478307651620) (lf 7896161325630509187124) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1761367) (lf 117655798071382) (lf 1761367) (lf 1761367)) (node (lf 14093884496544365527102) (lf 7231979452087373643814) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10403094675) (lf 1008889887468552216) (lf 10403094675) (lf 10403094675)) (node (lf 4228309031) (lf 1053942375477182518) (lf 4228309031) (lf 4228309031)) (node (lf 6241820749) (lf 1103475376321282056) (lf 6241820749) (lf 6241820749)) (lf 3391829)) (node (node (lf 48929945329673) (lf 8265096193911231774748) (lf 48929945329673) (lf 48929945329673)) (node (lf 8338874188302428700867) (lf 128657088397396) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65427854647335) (lf 1103500668712976446) (lf 65427854647335) (lf 65427854647335)) (lf 3506557)) (node (node (lf 123156108116120) (lf 918828890037256236) (lf 123156108116120) (lf 123156108116120)) (node (lf 114912724033677) (lf 1008918475173527628) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007251) (lf 7010456383720266088468) (lf 2007251) (lf 2007251)) (lf 14362435670))) (node (node (node (lf 1122437) (lf 7896026202248525037592) (lf 1122437) (lf 1122437)) (node (lf 401447) (lf 1008905280094470196) (lf 401447) (lf 401447)) (node (lf 135804653068439) (lf 8456536154) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227925) (lf 8781505956480817807402) (lf 3227925) (lf 3227925))) (node (node (lf 83417800140907063963435012) (lf 774704904660156444) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8120606745) (lf 12483067962) (lf 8120606745) (lf 8120606745)) (node (lf 123710025162959) (lf 855760903269236748) (lf 123710025162959) (lf 123710025162959)) (lf 3539291)) (node (node (lf 972865490711134344) (lf 1008892085283848220) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 13893165251) (lf 917594) (lf 13893165251) (lf 13893165251)) (node (lf 9224444023324234498218) (lf 1103512765085892696) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 954846692946640920)) (node (node (lf 1351717) (lf 94566053789740) (lf 1351717) (lf 1351717)) (node (lf 16040714439) (lf 963886875335639124) (lf 16040714439) (lf 16040714439)) (node (lf 2007253) (lf 8191075027137100775446) (lf 2007253) (lf 2007253)) (lf 112159514902604))) (node (node (node (lf 112711552868493) (lf 10201284632) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282405043) (lf 117659958689846) (lf 12282405043) (lf 12282405043)) (node (lf 53332287332377) (lf 123153356292192) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178789) (lf 7969903271426765963326) (lf 3178789) (lf 3178789))) (node (node (lf 117110136348821) (lf 819740902141902876) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094124085) (lf 102261293006906) (lf 4094124085) (lf 4094124085)) (node (lf 123710025179297) (lf 1103473179177041956) (lf 123710025179297) (lf 123710025179297)) (lf 3424615)) (node (node (lf 15944730714125) (lf 98967589650476) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613961) (lf 983142) (lf 1613961) (lf 1613961)) (node (lf 15906726061) (lf 7969714090555602108424) (lf 15906726061) (lf 15906726061)) (lf 963856091224653852)) (node (node (lf 11208532105) (lf 1053936878858616876) (lf 11208532105) (lf 11208532105)) (node (lf 6107603027) (lf 1008922872817385556) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583256) (lf 7010510430214329516058) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 9328967770))))) (node (node (node (node (node (lf 1138821) (lf 9328967780) (lf 1138821) (lf 1138821)) (node (lf 1450149) (lf 7896026217641687826484) (lf 1450149) (lf 1450149)) (node (lf 14430134467) (lf 1053958868151615572) (lf 14430134467) (lf 14430134467)) (node (lf 2056427) (lf 7969786158045244817434) (lf 2056427) (lf 2056427))) (node (node (lf 6346382602072256233604) (lf 10201464856) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282388643) (lf 128655075131446) (lf 12282388643) (lf 12282388643)) (node (lf 12691900407449987481624) (lf 8456552548) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3309875) (lf 8191327250706466537534) (lf 3309875) (lf 3309875))) (node (node (lf 7822230218758660702340) (lf 8264979100320919928860) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094009373) (lf 102262098395194) (lf 4094009373) (lf 4094009373)) (node (lf 123709890896033) (lf 1103490771363348516) (lf 123709890896033) (lf 123709890896033)) (lf 3457387)) (node (node (lf 85837127663780156267462668) (lf 819749696892747820) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 972891882010476680) (lf 983152) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 69826572574827) (lf 8191210127429340741640) (lf 69826572574827) (lf 69826572574827)) (lf 11543863340))) (node (node (node (lf 1409359877) (lf 8264843990133075312664) (lf 1409359877) (lf 1409359877)) (node (lf 1053944578863022218) (lf 12080513076) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102762974726248130400518164) (lf 1008923971121053782) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007277) (lf 7453232293481722200100) (lf 2007277) (lf 2007277))) (node (node (lf 14026940553) (lf 963853889852588056) (lf 14026940553) (lf 14026940553)) (node (lf 99517816152213) (lf 954863184614424630) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584825608357357961242) (lf 134699302215688) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195205)) (node (node (lf 963870385950048390) (lf 10469965852) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5033730115) (lf 13691027532) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 1103486374122078256) (lf 15772442787) (lf 15772442787)) (lf 3424633)) (node (node (lf 1318945) (lf 11543543852) (lf 1318945) (lf 1318945)) (node (lf 51132727140421) (lf 1008918473160212556) (lf 51132727140421) (lf 51132727140421)) (node (lf 974931) (lf 7969732107153134878732) (lf 974931) (lf 974931)) (lf 12483354682))) (node (node (node (lf 7231862348606289805445) (lf 98966247473176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915460059277) (lf 954862085505450036) (lf 103915460059277) (lf 103915460059277)) (node (lf 48934106488855) (lf 117656200806486) (lf 48934106488855) (lf 48934106488855)) (node (lf 3482023) (lf 8191210143922015158310) (lf 3482023) (lf 3482023))) (node (node (lf 14161207443) (lf 83571340247064) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 100064014680118) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101304989) (lf 1103492968507588616) (lf 15101304989) (lf 15101304989)) (lf 3359063)) (node (node (lf 5972893705) (lf 954848890963263516) (lf 5972893705) (lf 5972893705)) (node (lf 13758931139) (lf 123159664394326) (lf 13758931139) (lf 13758931139)) (node (lf 61030076604459) (lf 1130534361105285182) (lf 61030076604459) (lf 61030076604459)) (lf 3441023)) (node (node (lf 2885984291) (lf 8634031084182186917932) (lf 2885984291) (lf 2885984291)) (node (lf 8707854109071898132620) (lf 1053954470105104460) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056403) (lf 7453232284685629177876) (lf 2056403) (lf 2056403)) (lf 1138788))) (node (node (node (lf 1269899) (lf 819738703521300504) (lf 1269899) (lf 1269899)) (node (lf 516135) (lf 98964503035956) (lf 516135) (lf 516135)) (node (lf 9076770979996205891734) (lf 128650914381914) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162395) (lf 8191264189316566958122) (lf 3162395) (lf 3162395))) (node (node (lf 99516339626131) (lf 98966515908636) (lf 99516339626131) (lf 99516339626131)) (node (lf 94905178124558541550665770) (lf 12483280954) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843297) (lf 1103500665357533196) (lf 1843297) (lf 1843297)) (lf 3440993)) (node (node (lf 1270064576834273307) (lf 85769423978524) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1630405) (lf 128657893703776) (lf 1630405) (lf 1630405)) (node (lf 7584194667) (lf 7453115184498247565320) (lf 7584194667) (lf 7584194667)) (lf 83572212678680)) (node (node (lf 11611185315) (lf 1008900882584829996) (lf 11611185315) (lf 11611185315)) (node (lf 184725470322764) (lf 1008922871206723668) (lf 184725470322764) (lf 184725470322764)) (node (lf 8121147479) (lf 7969786155846221561878) (lf 8121147479) (lf 8121147479)) (lf 963886877550231636)))) (node (node (node (node (lf 1138823) (lf 128652189450342) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 102266661453876) (lf 1400875) (lf 1400875)) (node (lf 51133264076883) (lf 1053958868554301524) (lf 51133264076883) (lf 51133264076883)) (node (lf 1007677) (lf 7969903251635556663322) (lf 1007677) (lf 1007677))) (node (node (lf 7527046286980775231620) (lf 918817892907712536) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6863008549520194945170) (lf 918834385582129206) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101272279) (lf 8053981284) (lf 15101272279) (lf 15101272279)) (lf 3522869)) (node (node (lf 47832447000599) (lf 837755300114546716) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058221) (lf 102262635282490) (lf 12685058221) (lf 12685058221)) (node (lf 141302345375905) (lf 1103478676869480486) (lf 141302345375905) (lf 141302345375905)) (lf 3408241)) (node (node (lf 86322065875085) (lf 102266124582956) (lf 86322065875085) (lf 86322065875085)) (node (lf 129206509478091) (lf 954875277229064268) (lf 129206509478091) (lf 129206509478091)) (node (lf 8523735147) (lf 7674755336560062316552) (lf 8523735147) (lf 8523735147)) (lf 12080701492))) (node (node (node (lf 2483134469) (lf 6862963498122637312024) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 7896125296833490157620) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307415701) (lf 1008923972731666518) (lf 119311307415701) (lf 119311307415701)) (node (lf 1941693) (lf 7969786163542802956324) (lf 1941693) (lf 1941693))) (node (node (lf 7674638256168252833928) (lf 1008889885857890328) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1098977826827436180) (lf 963870383869182006) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510321755) (lf 134703328747588) (lf 6510321755) (lf 6510321755)) (lf 3260743)) (node (node (lf 2214797335) (lf 8265060165114212745244) (lf 2214797335) (lf 2214797335)) (node (lf 14161584323) (lf 13691191372) (lf 14161584323) (lf 14161584323)) (node (lf 59930162274341) (lf 1103496269726875696) (lf 59930162274341) (lf 59930162274341)) (lf 3187075)) (node (node (lf 158336117121048) (lf 11543707692) (lf 158336117121048) (lf 158336117121048)) (node (lf 100344827939107644646129676) (lf 112158239834188) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007667) (lf 7969759128750899150860) (lf 1007667) (lf 1007667)) (lf 1053944576715079738))) (node (node (node (lf 1630343) (lf 810731502655930392) (lf 1630343) (lf 1630343)) (node (lf 6936768500368374268044) (lf 963869283820683316) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311441748119) (lf 1053965465221333082) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227913) (lf 7969903258232626429990) (lf 3227913) (lf 3227913))) (node (node (lf 1220629) (lf 1053925883742339096) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161174) (lf 100064014762038) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1008927826794610844) (lf 1103512759717183496) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3211609)) (node (node (lf 88520954929289) (lf 963856090218020892) (lf 88520954929289) (lf 88520954929289)) (node (lf 13758931077) (lf 14362214486) (lf 13758931077) (lf 13758931077)) (node (lf 109412288167125515646877738) (lf 1103512763743715396) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 702645114081869848)) (node (node (lf 15235063971) (lf 8265105209906579554348) (lf 15235063971) (lf 15235063971)) (node (lf 14027448519) (lf 1053954470507790412) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 7969849205141493235732) (lf 1728691) (lf 1728691)) (lf 1106032))) (node (node (node (lf 42334217805837) (lf 8264979098121896673304) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686289) (lf 1053941276368257076) (lf 11879686289) (lf 11879686289)) (node (lf 53332287348821) (lf 123152819322976) (lf 53332287348821) (lf 53332287348821)) (node (lf 3440925) (lf 8191327243009885143088) (lf 3440925) (lf 3440925))) (node (node (lf 99516339658901) (lf 810733702350274588) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015911211163) (lf 918836586618650682) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332689952801) (lf 1103478676064174106) (lf 53332689952801) (lf 53332689952801)) (lf 3375461)) (node (node (lf 102265051635850) (lf 85770363519004) (lf 102265051635850) (lf 102265051635850)) (node (lf 14027382921) (lf 835684) (lf 14027382921) (lf 14027382921)) (node (lf 7584194661) (lf 7010429355525432049672) (lf 7584194661) (lf 7584194661)) (lf 83572212875288)) (node (node (lf 11611185285) (lf 94565517000748) (lf 11611185285) (lf 11611185285)) (node (lf 15101206733) (lf 116555749474388) (lf 15101206733) (lf 15101206733)) (node (lf 8523800631) (lf 8191210135125922136086) (lf 8523800631) (lf 8523800631)) (lf 116557561495636)))) (node (node (node (node (lf 1335435) (lf 128652189565034) (lf 1335435) (lf 1335435)) (node (lf 102815948431523) (lf 112162266251316) (lf 102815948431523) (lf 102815948431523)) (node (lf 51133264076869) (lf 116556689178708) (lf 51133264076869) (lf 51133264076869)) (node (lf 761917) (lf 7969759139746015428640) (lf 761917) (lf 761917))) (node (node (lf 1695883) (lf 7896161310237346398232) (lf 1695883) (lf 1695883)) (node (lf 3557187605) (lf 918834387058524214) (lf 3557187605) (lf 3557187605)) (node (lf 123709622493337) (lf 128651317035110) (lf 123709622493337) (lf 123709622493337)) (lf 3359035)) (node (node (lf 100615582834835) (lf 116558702215196) (lf 100615582834835) (lf 100615582834835)) (node (lf 69823216705591) (lf 1053944575842664506) (lf 69823216705591) (lf 69823216705591)) (node (lf 9445746397716005126304) (lf 1103500667102363686) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3359091)) (node (node (lf 103914654638221) (lf 837764096207568940) (lf 103914654638221) (lf 103914654638221)) (node (lf 1053955576194228362) (lf 8634031101774372962380) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1958094) (lf 7453160222693544607756) (lf 1958094) (lf 1958094)) (lf 963869285364187188))) (node (node (node (lf 9463472261) (lf 774702704831594520) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964941) (lf 918833287546896436) (lf 59926403964941) (lf 59926403964941)) (node (lf 9002984002601856041108) (lf 117656200708182) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14093884496544902529118) (lf 8781623046772594769956) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3422773267) (lf 1008889886126374936) (lf 3422773267) (lf 3422773267)) (node (lf 4228309043) (lf 1008906379606097974) (lf 4228309043) (lf 4228309043)) (node (lf 6510321749) (lf 1103469878763061256) (lf 6510321749) (lf 6510321749)) (lf 3490125)) (node (node (lf 18143619751945) (lf 918820093944234012) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235342531) (lf 123159530176596) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076771388835266596) (lf 1103489673596534846) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3416479)) (node (node (lf 123705863905425) (lf 8265060173910305767468) (lf 123705863905425) (lf 123705863905425)) (node (lf 112713566560397) (lf 8634085144969901506636) (lf 112713566560397) (lf 112713566560397)) (node (lf 111830139851395718072385586) (lf 8781505939988143390732) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 14228185172))) (node (node (node (lf 145137145552900) (lf 100065759117336) (lf 145137145552900) (lf 145137145552900)) (node (lf 8707709974640019669132) (lf 98964100300852) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609976631447) (lf 6845923418) (lf 122609976631447) (lf 122609976631447)) (node (lf 3195149) (lf 7969786166841337839658) (lf 3195149) (lf 3195149))) (node (node (lf 46732801155093) (lf 6715389547731715719196) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691421721) (lf 117660227125306) (lf 3691421721) (lf 3691421721)) (node (lf 69825498701911) (lf 1103478675124649996) (lf 69825498701911) (lf 69825498701911)) (lf 3440987)) (node (node (lf 7969714099905612644488) (lf 85769960767516) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1630279) (lf 819290) (lf 1630279) (lf 1630279)) (node (lf 131407411765419) (lf 1103512763877933126) (lf 131407411765419) (lf 131407411765419)) (lf 819738704393715736)) (node (node (lf 12013887651) (lf 963864886713696300) (lf 12013887651) (lf 12013887651)) (node (lf 14966972619) (lf 112158642733132) (lf 14966972619) (lf 14966972619)) (node (lf 958565) (lf 7010456384819777716246) (lf 958565) (lf 958565)) (lf 1106046))) (node (node (node (lf 1207006484530167821) (lf 112160387203096) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 3959857203) (lf 102266795671606) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348761) (lf 123153758863456) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244321) (lf 7969885257028256448574) (lf 3244321) (lf 3244321))) (node (node (lf 117110136316053) (lf 819740900128636956) (lf 117110136316053) (lf 117110136316053)) (node (lf 9224218816401005428890) (lf 954865383637680186) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12986944728738600517664) (lf 855771897982861344) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3506533)) (node (node (lf 18143888236565) (lf 85770363600924) (lf 18143888236565) (lf 18143888236565)) (node (lf 14027366537) (lf 1032292) (lf 14027366537) (lf 14027366537)) (node (lf 7315693613) (lf 8191029983444245594120) (lf 7315693613) (lf 7315693613)) (lf 10470121500)) (node (node (lf 1368103) (lf 94566053888044) (lf 1368103) (lf 1368103)) (node (lf 1008921229322190992) (lf 1008922871609426004) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577650871) (lf 7674755344256643710998) (lf 16577650871) (lf 16577650871)) (lf 117657073221718)))) (node (node (node (node (lf 1597603) (lf 6862891440528599253016) (lf 1597603) (lf 1597603)) (node (lf 837764100167843978) (lf 123157382692916) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 102762974726248130400632900) (lf 117655261102166) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105589) (lf 8781505950983259668512) (lf 2105589) (lf 2105589))) (node (node (lf 10805715085) (lf 954846691403137048) (lf 10805715085) (lf 10805715085)) (node (lf 33538661720085) (lf 8265096208204882935862) (lf 33538661720085) (lf 33538661720085)) (node (lf 52233044189259) (lf 128650914431082) (lf 52233044189259) (lf 52233044189259)) (lf 3506491)) (node (node (lf 819738705199775878) (lf 10469802012) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1564858) (lf 116561923440716) (lf 1564858) (lf 1564858)) (node (lf 6913040483) (lf 1103478677137915946) (lf 6913040483) (lf 6913040483)) (lf 3506547)) (node (node (lf 8117414157133615939732) (lf 116559775957036) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 44535388921925) (lf 963882476483821644) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792527724592) (lf 7010456379322219577356) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 98965375615028))) (node (node (node (lf 13221601413) (lf 774702706307989528) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238057828838834188) (lf 954862083089530932) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232775721043) (lf 117656200724566) (lf 52232775721043) (lf 52232775721043)) (node (lf 2105568) (lf 7305766428382346068006) (lf 2105568) (lf 2105568))) (node (node (lf 12013707411) (lf 1008889887871205400) (lf 12013707411) (lf 12013707411)) (node (lf 4228309015) (lf 100063075139638) (lf 4228309015) (lf 4228309015)) (node (lf 6241820701) (lf 1103478674856214536) (lf 6241820701) (lf 6241820701)) (lf 3424597)) (node (node (lf 5972893717) (lf 954848889621086236) (lf 5972893717) (lf 5972893717)) (node (lf 1613893) (lf 14227996756) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219142) (lf 999903578733396030) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3539325)) (node (node (lf 123156108116112) (lf 7896161321232462676012) (lf 123156108116112) (lf 123156108116112)) (node (lf 121510062301325) (lf 1053954470105088076) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007219) (lf 7969687075554907602964) (lf 2007219) (lf 2007219)) (lf 1138778))) (node (node (node (lf 10268844169) (lf 819738701776470040) (lf 10268844169) (lf 10268844169)) (node (lf 516145) (lf 1008905280631341108) (lf 516145) (lf 516145)) (node (lf 135804116066455) (lf 128649974825050) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162391) (lf 7453367404769078444074) (lf 3162391) (lf 3162391))) (node (node (lf 83418980840614172431630340) (lf 8633850931400998748188) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 171527438237720) (lf 12483084346) (lf 171527438237720) (lf 171527438237720)) (node (lf 15034212566) (lf 1103489670241091596) (lf 15034212566) (lf 15034212566)) (lf 3162463)) (node (node (lf 972865490711117960) (lf 8634085118581622439964) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 14430036163) (lf 983130) (lf 14430036163) (lf 14430036163)) (node (lf 9224444023324234301610) (lf 1071978764957499486) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 954846693215076376)) (node (node (lf 55528357404707) (lf 94566456442924) (lf 55528357404707) (lf 55528357404707)) (node (lf 16040845519) (lf 8634040113371674230868) (lf 16040845519) (lf 16040845519)) (node (lf 2007221) (lf 7453232285785140805654) (lf 2007221) (lf 2007221)) (lf 1008918476045942860))) (node (node (node (lf 95118293049477) (lf 123155503644696) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550840499) (lf 12214550582) (lf 12550840499) (lf 12550840499)) (node (lf 66526426865689) (lf 123153758945376) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195173) (lf 8781560010671462629438) (lf 3195173) (lf 3195173))) (node (node (lf 117110136283269) (lf 819740902544556060) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094124077) (lf 102263037837370) (lf 4094124077) (lf 4094124077)) (node (lf 141302345490641) (lf 1103475378200330276) (lf 141302345490641) (lf 141302345490641)) (lf 3457383)) (node (node (lf 18143888187405) (lf 8264952087519248678956) (lf 18143888187405) (lf 18143888187405)) (node (lf 1777873) (lf 1032294) (lf 1777873) (lf 1777873)) (node (lf 15906480301) (lf 8191075019440519381000) (lf 15906480301) (lf 15906480301)) (lf 85771235934236)) (node (node (lf 1368229) (lf 94566053969964) (lf 1368229) (lf 1368229)) (node (lf 6107619411) (lf 1008922873220038740) (lf 6107619411) (lf 6107619411)) (node (lf 1040507) (lf 7453232287984164061210) (lf 1040507) (lf 1040507)) (lf 9329115226))))))
set_option maxRecDepth 524288 in
private def p33231 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbae30282ea85d31814174441f8bb2107a31cc5ff0c7118f62ff863c8e033a5449245398bae14e2298c5d70a6114ce2eb85328dfb1ca438d46f38e521bf2364c7290d911a4639486908dd71ca437946b38e6e1cca352c7370d651976390865c8c831cbc32046a18d4a1a82347c6a50d1d19ce35286728dd31bac37446db8dd61b6a365c6eb0d951b0e37586c28d6f1bac35b46718dd619c237fc7150e0d1be638a86fe8d6b1c5435a46f58e2a1bd2322c7430c891b8e3a187008dc31d0c37c46a38d461b8a35cc6a30d7109ee370827a8da31c2c36846958e161a5233cc70b0cf1190e39886428d4f1cc4353467f8e6219fa30cc73f0c311cd639e86188e671cd430c471f8e66186238ec73b0c311c5e39c86188b6f1c7c2db46878e3a16da322c7170b6d09ee343827a8007191400146438c86000a320c64100053bf62658efc9eb3180c7ac463b8bfe18ea77bc3091ded3b6e0208eda872b01ac1ca408f80ca023a045c06501150abe2ef82ae8563177c158439980d60e622aec6070ab907ee02681fa844f01a4113421f80d2087a110c06904413a9e0348ea6844b01a411242f38c120bca21ac5dd0869158630385609d5301a4754412580960492093c04b024d02260328088810f0194043408d80ca0232091c04b0245048602581208877177421d44378bba10da219c5dd086510e62ee84388abf181c2af45638c0e158a2adc6070ab50ab62ef82ac8567177c15942ab8bbe0aaa17cc60905f10bd630482f485e31824178416d80ce05b20b8c06702e13b3e2ef8ece9d1f01347474f7b84b638e2796c04b02923cb27bcc52500413dde05d811f8096047a342c63f0c65067638a868483370674318819a9ca313bc7284363809e0d8a7bac2bd057e377a333c72f0ccd3dce00e83549ee3007c1aa4f6f822e03327b6c49b0a353dae0568f6987a2026a7b3c48f038113f627e84669ecb1aa43254f6382a207027a1c06901350e5e0358396873701ac1cd4d21809a026a68ec3f1013534466888f431a3a09946a34d118c1234746888f551a4134467a18609063e34426a3cf131a8d34767a18f631eaa34727b1cf43062a3442692c02500e9348618f8d209a3b098c6924d119a3a09a41358d109a3b34741338d469ec30dc423247198e6e1c642db4f5f862e2b62028c02900a134961358d2488a3012c22881208d631a8c358465b804e05dc029865b01b93d560348f549ebb01c40298f5b8c9e1962088c0b502213d6625783ff09a6129a7aac6070c123d527abc7450d331cdc34c4f3580ca02841248f349eab07441134f538c321c9439b87349ea311ac0a884608c9319243614f4f8e8a1b5639b86d48e4f1ca43934f4d8d961bac3a546bd8e6e1af231dc5ed09ae18ea7a5c279062e0ba2790c09f1e411d063a187411e11196e32d87310c993d261e9809a9e8f0a740f14f4587be1382799c09d1e653d0e30385908d031cbc3404f418cee193e390864e8d2f1d0c34b46578e62195a755c5b70c323aac38b4f3f9e7618ea79ec5d51e123cee30c8eab0e813ce674c86ee9e6f14cc793c5b71e4e1bba79ac03d010d3cce0328037010d1ab639086ac9e63064c0dc4f2f80d60f3404d46618e421982790c06503263c8232fc72f0cbd19a639886688d531cbc354416f80ce05ba796c0bb023d3cae32f872f0c953ca6398865a9e4f1d0c38b422380d2088a761c06b1d853c9614e803303c53c8e3a287038e6e1c0a0b9c067018605ca790c03b010d1c4e2ce86478c8e1c4a78fc5e30c723c7674d85fc9e37267c23889a09e33019c0b94f1787b6139278ac3db0a213c4e304831e9e2317741a684c908651926324872c9e1f046c1684f0d80f60f2a785c16303053c262f18ef89e0f0c440778f058bbe09f41564eff9dfe13da781cec500413c062f7863a9dff1af439b86e49dfb06c4078819e9df71774200848d099603c421a4ef98bfe18ea77bc5dd04fe03dc156471b8e3616da337c66f0d7f1ca435f4ef58db61bac34f4ef38d761b4e3a186d29de31b4c3a187229ddf129c2db86d70e521c6a363c7430d8d3bb630482f305ea0a2c11046898e521a22775c01b003a14a2774c5f508ee3b9e087844a9dcb17fc31b859b0e821d0c3864ee38bfa3b8627a86e78e4e1ca437341cd839a072c7694edf9da63b7603481cb04413b6e15380bf020111a619984689db301ac1ea833307353b5e0a48ed58176040217bc60906160bda769c60905ed3b4604a84e08cc71c2c3314ecf861209fc1554ecd812e02640104ecb8ade3b262eb85391d8f186437987290e713b160e681cf0ba13b0e1eb839a9d830f7c04d440b8182102a75fc4c5078d3af62e085cb08c91b7e39786de9d7702ec0814eb9898a0f2a049c093037d143e4d7830b15c9141e054827088d301ac1ea839488c711a42e1846289ff143c283863289f713fc27d86329d6f0d942314eb58a023ace1e884e09d6313343194eaf8966180c1c5856b1d5b129430c86d31d571d0c3994ea98aa2088a753c1d1043d3a9639286f18e6e1bc2751c6190d0a1c5439d4ea18c0612cc1c584aa9d3f12bc2534e9d87da0fd404d4e9b8e463a663a1874097c32f845fd847118552f8623a847b17c13a5e492830115c53a5618389ac9d27100c20280209d233a2c73c853b1c8d3a3e0e881fa9d1b12bc30184d307fe12922fec5d50bf9) (ReplayFast.packedGroup 6 0x161c72e4e9b9d363be27dcc4cd010a06927dbc5891dc9378615f8de09f6b147c2994fb387f611bc2104fb18a821b84377461187f63ec2307c6150c22183c79bc51f1e6d3ec6237863b08421afc3a34faf81de0ab27d6c4c30865042e05e8170820b042c00481049f57161c31c4fa9869a10ea7d3c0a307ed3e962988fa38dd61c127d0c71d0c8e167a7cfc0a301153e7636187349f3713547ccc4af09ed3e5e13f8ed29f2b1af437885310b62107a2a6c5670a993e4e13f82ac9f2309f47ba4f8f8bee0b3a7c6c401086d3e2e031815e9f071c7437f854e9efb100421a4f7b84fa0aba7bcc49508653dd62fb811b059d3da610d82f68a9b161c2a64f678d7e1a6a7a9c31505e53d2e33887349e9317dc08d8f478926119279ec5f7023612342324f3189aa12a278fc6d71cd31afc2104e6787c615c41d64e6381f610e2730c6e30e3d397e23d8421083e033c19f81a50796069c1f084f89cb30c2c31944ab896212aa72ac1b50135394e0788434830b069c0c24e51892a1442336c6970cd9393e10d855c9c9b1c7c13b869705d539067a985fc9c77086c1784e3984ee0baa715c0fd0565389e39387049b0336047ba82c11c813856290854e89570ff42554e1380ca027c04d4e038c5e18c41e04dff807e02226f5c39707360cb475c412d815604b26f2c6570d55377e7b280549b9702ac7b44dc7898e06926c1c037011136067ba8dea9a2b030c0b8473b8afe0f2228cc49b0a271464311851288a701c47be81ac858b032413f8170806300c41d58074817338ec05c82c50416360c22981411c29114e1058d830252051c098813b1cca37946e580bb024210f42298e610e7636b401280550c961aa41ac832506f2397a39dc0a91e611a0e2938f78858b09841624679899618ca162c0b91caa360416281411c25114619b83350ba10b1605c81291caa36040a38e4f0262377c71d813b1b8e02ec090823d81523d9a10ac3110555059e08384cb0341052637e86d7094902e60b38e3b01723454713823d1b96380c1628dad004a014c325865f0222379405d81490c9a195c03882290ca219e410a8e15035a09c40568e631e3e13bc73284511ccd08560548214858b052411e8dcb1c06019405082c50326385402c864b0ca2197c33c8111035a379402582691cd23d247608e6309de399a0a4c23d1b96380c0ba82c51b5a00940bc80531c2a192c05481b90cbe05246ff42c59c06028479e8f35010e38ac028864b0cbe04446f28321063e0b1417b423d862a380c13680b3004e014c325864d0cce195c7948e391a26037414d82970e7636b403880730af208f4341869705ce059239dce03004e014c3268f291c72344c39d8e2a9c73009c029864d0cfe05d40be8dad01423cf479a80871c5608a40e28f469c4f059c05c82671cb137fe0888de49b5309f41554d1582ce38ec1058d829a2702cc7bd473b83ca3cd239bc3db06c51cbe01283ab0493014c7ad8072846f15ec2b04215829206e40f2c31f06420c347c5416784c202e206fc04b013502e671d8d131bfe345471c8e551b02037c6d480250e5e07941248e13042a02b472680531eba192c3268651046a08dc10886670cae19e40b2816700e606b405c84b309de3ab210ac0250429092671d8dff1caa360406f8da90e5e079401280a9042b014c32686571e8201c20f2c02502ea05e40be8e131b8e02a40f281b8825b14040df40df9c7602840328e551b0237fc71c80df1c2608541318e41025a00a4713824904e104b6029864b0ca2197c3338679035a1cdc6ef80b5025a1cec0b24737809609947298f491d8239447264681899218ca10ac0a102ea05dc79a8dc71c4e00ec0e38029010e014c114864b0d02098c10a8f831c81037e71d80a11caa360471c8dff0e6e098c7208f4b1c4e00a406f4f4b8e863e3206fc0530c9a3ca406f81931b8e02cc7a54e4b85ca059239bce3b014239546c08e391bfe05d479a8e2704c6390406fc1b90052071c02980df1b8e07960a487371bbd037e326867f1e52192c059829d0c82078c0f280df04520d04043803f1c953e3618f83211f170a147694f898206042c05f82aa9f0f122c2008f109f0b0c941ac4f8385c60c7a7a0c22904e139561058e3b9e8238ec1308e549f0302ec0934f4980963d227bfc04506a93df632b86749ef700cc7a5c29d01b93d0612e8f7a9e7f0f7c2cb4f3d804600ec01e803f00a6372c7158e5f0c9a02cc0e2829d1e5219fc32180df06820792228c14d08a13c7e27980591e8206b2088c2c10221000e3318002877f028c0cc83bf01113c0607381e900413a7e2b0852703e9094e76281f4849f094c317824e9d2b15bc3594743807a027c1268197832e021a39fc57b0c651cf67638536818b006c06282ad03e91cee15a82e306351ce62be82548e6f1cc415a8320837702ac0dd473386620cbc2e8473180a63cac088412d825a0442169c1210bee0b32165c2cb0b8a0b4a397ce4104c638e2394c5ff1e7d196e059865a8e4317fc79e471b8c0a3d2a38ac5ff1e3d1c2e2ff8f008a9b18042a6454f8c02153a2a5c6010a95152630085488953180c25444a58c06129229ac5d70a6914de2eb85368543176c15044238bb2108a213c5d9084d10962ec84248843176421046378bfe18da173c60505cd12ae30184aa894f180c25347078c063a7a176c60505d9)) (q (ReplayFast.packedGroup 6 0x420e23d846f14a140d625f9034a07f130481f4f0183e23c02062c0bb0189363e2f58d8e9ad312346b44ff98ad23fe2226c5e708993c2e1808f0aa08f15f48414075805e01d23b9c4b10ee5410e2c390429f7f17748234f318ace3efa0e2c0290389196e2578f30826f04dc32d4f7989863de2836c4cd20d93f762b48fdca06f159c81b4faf86223eba7d9c4b71f653fae0518feaa15709fc855478b8af21e2a1dfc03b077d42ce1eb8396a1630a1416650af891610ca856c49308c542ae18482f0832f027c0cb50a984fe0c2417950a7824a3e040af408d814602322c9c3d90aae164a852c13100ad428e17e8846a1430104084509f95aa0c0448b509d86022462496c4b112593fe61a18fdc979f2f045e785710ade2efa5e7cbc1191215d45e74bc18ace15ac2b48bc0889b11c41fd844c925b12fc25e892c9bf70c1418389809b233644704417f82fe3fe46fd509b898610d284cc5f10bce17b464e5097815a02a428950958ade3f842998521178d424e605834317953d760128f5ca12340c42ce4d83813a360a847c0390176052c0814f0b896a3c2a78ec5e31e3a18da846c1d10441032e0658f18a1170f5c27050898af614941c8855aa10f11c45b55085839207ea841c21b04a13ec628f8fe10b123ec2840c03f010d11de239847708f22ff283fc5750a6141f626681a4a0f7132421c4fd1831a02226d0c4b107fa107a284cfd109f1140e28185090c6505fe0bf81771b4141e62fb82d480eb08ec03a4ff389b61a8c3324d8f8b1214fa6b4c5f71fe50e8e6c783a31ad11d7e258875ea0ef191439150758a4215a429950738b96170423347718bbe1dc2838c51f0a6141be2f18636a0db15fc04283caa0d707842bb8538a0d3033c0d38154a0cf1a9c3265065862a1842831c4af0e51418632586a906b1417e6f28072a0bb15bc816505b87f6107a82cc04f009610042334fb98bd616242b78ee49ae304d46b84d6b825e35aa6b6cd71025635b26dcc141027604c46dc4eb186263ee23b8c3111d611d363b8874c9e5717cc77741159e56045282bc5cb0b9e076a82ac28506160bca7b1c0951ec5414e1db9051865a0e52827c30d1d614136203833b867617423c9c48f0a223f5c74e4779817a3c623aec71d0dfe15223a8c6ff0db11d363a6875d01b21d423b8c7930ee2035c3bc479381aa034c3c9504b8e4a1bc42984eef896a180c13c81631ddd40d60378307206941262f285fca08f10042fb85d0a08b148429850438ace135482185b10b4e15247918636a08713542b38fbf207141062f185fc882b16c420a85368c2312dc308503f860e15e4037871d0d6a0ec281ec5f708c13e962b785870a423e942a4503b850603ac1585039895e135425250378b0a148c2a45035831219bc2124f7380123dca819c26d0b3940c63758710a05f0cfc21b4de39be20af46f15017898a405a3cfc79f01b21e0a805c4b70bb209e418b81d89beb15ac8054d998a3e175c7554d959bea36641cf8d949beb0e841d18df4a05b3f4427b502b87de146a80bc06b00ca15ec80b50298d86107a813c06302b540961c58e8ca04713341e347e18af21f82810c4d10e41407e2cb8562a03b126421a501b82c60ba280cc06302b9405e1f783c68f1715d43c55015898212d43ee468b8dea1a2a809c0cf0345404626184891ef9403e29085328fc315dc3f0477b871612923b9c47d0ebf0ff421047538ee61dec3a980d90ebd1dee06a80d30f291dce3a7877301ae1dea806c3fb08e61082805c521042640261c5854e82cf019400a800700ce059c0cd42c385861f526d1c30f1b45401638e86470b351a7637f869c8e271c4c38e4e658e3a383e37a85309c031bfc2a54df99cca1e8a6e0cf3b0c71076630282ff03b1368e0f682569b3f019403386918d22367a161c2c30f7d36466e7817d1b651a466c88dc102fa368a161ce0f0f520c6c3d18e65021a1ddc0b183010bd209e4034806705d2380434d869104c20b0a6cfcd9f1bf1400e3618420a00313542534f5b9c12386c0bc8db29ccb0c5c3ec4d25804a014c7ad8d249c1f1ea400a811f024e019403390010faa400c18d8e0f0c461894732500380ca019c316862f1ccb068479681a29c1f01ac6888efb00d2019c80285df062203bc1568633200e1734266856120061ed43df87cd0716399473e82e51c1d401e0328067098e06cc0d050058f460b643c850038f8611ec3dc46498c921082800c06500ce05340a8819a9fff1bf43a34e699cd21c5a7fecf9d083d3fee2ea85fd0e4a36f637886b30b5614ca6cfcdbd02fe367a6c8c17702f236427fcc17d1b493fde26a87aa9feb00fc0454ff382361004219836708cd3fc62ff856d0b1a1acc3a28fe483b315b4109871f0d2e0b9a0ebc1d703b217427f7c5d103b23b4a7f6c6d50dca13da7f5cf9f062602227f4c0ad07ed07160e281e288b303cc159433588b20cd41b14fe78142090c0454fe58bd618e27f1c0a901353f862b78fb48e831d043914fdf86be00827ebc04b1fad3f7629085369fb716747ecc6470e553d3e7a784a69faf013c2314fd59bbe0d6a7e9c025074201ca0b2c0b502c93f4637487349f9f15ec2ae4fcd81923c627e5c04500413f2606181269f8f09f418882ac9f8b0bbc10f4fc38a963f0618a820f05e13efe36d874b0db21bfc2c385491f7b169431b4fbb8426) (ReplayFast.packedGroup 6 0xb645405039895e180438f86d30e3a1bfc26a865b207205842d885a70a9e1ca410791e4a42b135c23a8f1ca297136431b4a91956212cc548501387fe452a11fc5870a92169431c419d8bb61c5c38e8689033a0a8411f806d2025484e1f1806f0759484664f857313f933560378cd49913147c7f086ef0dea3a64370872b221a363c221904893f71b2436b49ed93f615cc2b789ec93f732242bb89faa41f00ec0434953897612bc4a9520d860626aa905c5af05410bbe17782cca4130c0c4d45207860626928eec30303c2477260dc4d51835481690284b3095e2eea902cc5309722eba901c5b30541480618188e2a16342c417851ff96be12bc5b551fd860626ba8fdcc5b095e31c28fcc03b0142021a8fbc4d909aa30b2519ca33096629528fad08d05e1469e14291a7017a3b4a8f9c4c901020d4c1e5422184423b4a476d1f311da12d452a51f3895e12ec4754bbd977a12bc25c8bb0a3e30b6416e8856a3df0b744184bbd977a12cc62a51ed895e12e459151eb9d4a17f28f4c5b523a9479e48d84af123939062ea8e40a3cb0c5417a51e389b230928f0c5cd05e1477e25a84bb16a9477638b91d58d121bac15091d50a6d474e8e98b6aa3b7085c12b4bcd8bc617945e651d985ba22028d2c5692349475e16d8a04a3ab0cfc0678438a3a712ec49351d1a3a224dc25c8962a3a3130425d8bba97672ecc25c84bb1261473e8e78b25098224728e7c4b9097624525d9cbb30982256a8e6d1cd177a13044b251cd897212ec49c4f539e1205847a951cb97d612cc5ca51c997e612cc5ce4ee19dc2410215dc4750575471e2bb86b2a05340a437b51c5896245f28e1c3fd07f630828c7c343165d45de8bb88e6a31b0c148c74f0d897e4632746c4cd1e190aee2698e8d0dae1b2437e82bb08952ea625884bd1751470618181e11d9146fe2bb89aaa37b15d41a18ffca377033c150504f8c12413a8dcc4b1097a2ec28dbc1a70a2546d625884b716a946ce39a8eab0d860a5c21051b18b1a17ac31b51af86863e528bec30322f946b61a19183a3061b0420f4ba7896212f425b8ba6a357058417a51a9813e021a8d3c28502da3b4a8d2c56d134d468e3758fb4a343083c70a519f8e3a1c5c37a8689054216cc2994427884e1bda8cec4d70c6d466e25e871ca333389c2a4519785b2260a8cac2750be619128c9c3570a7d464623d8a5a9ffb17647fe518f860623628c6c4b71239462e2fb811b08c90be60b0831505f146267e08638a30f29d42c68a6ca30b29ac51550b1a11a42c28c1c6f520893e0e01e808e875f0d0c2b585d90e6a1c5c7c186b70dd60ebc1198ff886770ce419d517b8e3a1bfc8bd518188e211ec612517f8bb245f60f09154a2e315a48b8517b8a4616342a45179868641fa8bbc30712f945d638b86eb20fd2efe181899e93772efc2bb857513752efe4f68579177d45c62b6856b13713a8e751823e925f2cdc25d8916925724bc8b8892b097224f28b8c4bb09822e42497c4bd096e12fc497492d925a45c28b9c94709822e6a8b8cb1f0982245a8b7cb41227744ec50c516d8d160a828b5c92722d343a447351678ad22c9a8b2c56b0ad22f0a8b1c0a30111458683f8ea52081457e2b585691261109e3618426a2bb179c5a950db85b22a32347c3431f2a436a346c68d0d1e1b0c30c85ad08493e767ce8426a2b731c42378c34a2b31c9423885fca2af135c816494b88e2252a614c4711851455630085210ad2454e76385328ebb180429085690eb939663048e58a2a302541cd514f86fe41b28a6c2dd10fd436686c9036a297136425251498bda1364394514787360f341e550cfa19e247a27bc4f70dcf1b9c2fe50d3a1a6289260dc4d71835451638286eb2089450e2ea85d714c945063e982d90f4144fe17e8ae4a27b0b7443c513b85b229ea89cc2dd111544de16e887ca26b0b6453f513385ba2212898c40700414336213841f053a105270ac5691c29397e26687250e5a1af43748e5ea17742ec866512f941e058c473512d9e4e14d2895c42522531b0c37b5127a23a28a2892c49108c1448e2e585c108c144862c48714a23f030c0b6511d860a249a88dc3ef0a21446688083fd08f63c7a826d04d0735445e19f8424a22b3d2c0c451138d861092888c51f0ade3992887c70f0b3544362f585890c6d442e5c0858916f14426182891aa20f0c144925105860a24a2881c10f1bc529ae2c3858d14d544061fe90389de30ff481c847b1de24102205c40b0ba143fe010828d21fb10242e850fb86f21442779c3fd09563bcc20f4c2789b2309a87cc0d901ae208287bcc7b09aa319a853d0a702b938e617e8e38a1eb161460650f38b0e3c72878c471084243be361872d208143b639685fca1d7161c38a50e985b223ca873c6ff0e9218e2730c5ff1cc143964ba80d91829438e2ea85d9148943862c48fe4a1bf0c1448e50b588ea42d286ec5ff0d66436e3929040a1b3389c82450d79f4614ca86ac567191d39862a685671cc1434e1828922a1a31c942fe50cf83522202866ca0f21970c0447350c982b20dec0aa50c794320c1448b50c596ea430e16c8a82a18302f4084489788ea225a85fc34f079542f62b3856918013e0e30085691f05393617e8e4c9f0714847c14e4d8c0a393285dc2fd060a240285cc2d9150d42de64f856f191542d62c484d71e39))) (q (q (ReplayFast.packedGroup 6 0x6765af84af0c0608e426592b90462175c1868a2923fa1c5c38f86d3171613545cf820f033a0584741870703c20fe42d891e8833b175c30186b30e8a0c34179831522923be44ea85a903392fce19f843a84634a7c11c89e304622fca957c5692559228e23a8481114549a67ee838b0dde1b4c254526789163df216ac12116a24a8c18a82d48beb0ffc2fa5263867e488286dc1e903e20082118c30d0dae2d6c23d85e30ad208c25f9cbf3167942a62fb90b097e708e44f192751e0e2fcc240887897e74abc2f1823093c708e45f989e3170a1754515917d136140e686d8a2a93c72d0c5f989e320722e14783922b0baa0c342b487170d7e42a28c3c315216142a65b09263111540e65c28b4316c22fcc1fe861508f60c3476781dd24d1278e5c2847b0ad24acc546458f83ba4ab211ccb7504722daa1d7c2750bde1bf211cc9af1682163c95c922d215209cc1428b8b170612dc5af85d724b21c7c36989e302c20ff41868521075e3aac2669039047217bc2a3819d141942a65c18b41096e163c1d78b412572163c92c8b8b0bae48b425b871f0da642a40b089e316bd42a65a0858f17164ae491690a8875f49645af83af165d42a629085d7096e496438f86e3061a3b4c107854b0d661d1417983152422133463084d50e5216a40ce91869e1f17dc787458f8b1e2daa36cc5870459163e5a08b8b170612dc95c8b5f24ce42a48558161041e278c36c86ff0b1e4a4a933cb5f09aa12dc18a926702c2278c36d874b0b1e18f295cc5770ad227f2791c58724ba3c8c2a552b79e4e3ed295ad19712f944d689a8a1ca4d3403c93486f6a56717a4118d1a1255908b62bb85d7045a1acc38f91550e1e1b8c2ce822b252508b6116870f0de21c0c8078231252545168a29292a4eb29ec16d9274a56349fc8cb5077a0ee17f2957c5770ad2271a956c5fd1d4a403a955c47f08e22292954c5fd0e4a3ef637886bd201e3ef421052a790f20b6c53d45f58bea043c26989faa54b09c405080a9034127ee4fd84a6875f18041d750b1850a42c2951c5ed07fe13647a78ef8a4770c3400d923aa40f481c50f52a18c8a1bbc807529f861a296283ec08120f94a763758fe0a53709d42fa86fc97e712dc2578bf2a533162471b50d7a5263c8c31e43af87160eba7dec0cf03ba0ac25cfc4d5095e0bc4769831502c21ca42d387068a130f8c284423989aa176435982390e8a3ef2307c1dd05550a4e149860e8473135425786b30e3e1d1436986e30c7a278c2a58315173d08b6290859d045a08e486b9292a52f45f451549eda34a27b2911d2231455307e26a84d7183d06760f0819ca52b135426b88a2a43f135490f50e7a1ce4a4e290854aa5230c0c4d34fef8c123fbc110528f8c023b1c822528d896e12bc5f45245861a4912700c71d0a423802945c35d06794a261a6922093f727ec2254d1d87d23472943c4ab250b1d442a45283884a44a482251a183ba3b3a779c38b0686368477986c102c21bfc8d08ed2a5032ce450c899f24ff175c8be527d88a20d8a93dc5d722a949e61a18da1225214e293bc3fb16890f6e232846707b61382271c09509c5445e0679116a4eb3ebc43c527388fe21fa938c40706be0cf2934c6c324d149be13f8faea4c7498c3b9526d880e1742935c3cd072d1b5e26a83fd096e09fc23d926b0dae1d1c4f18f0902c20c54854526b8d7e49a69318420a4cf09fc1868edf1d9d499636984a6a4c7033c15652618dae1afc6d0525fa00200fc0d14fc3871640da386c32105e51536387870d0e063a6431b863d0b4a3f0a11fc70f0e1a1c0c74c854d1f8208fa92ec5870bde18da92dc6b30e8a18da564c2d915913bb61908eec9fb3485c7ec9048974f268c5ac8ff10b1a148c7e14b97974e2e3a4d9c9b30af215ac4e349b3972e15b44d9507987fa1c1a800c19f0346027c0454be7823641e25c8c3fd1d412e3e5c884b9095e2e3a5c8cb9109662f9a5dbc5a71ff9278e1fe9000936f278c2b5856d136d278e5db857913c549668fe8a2897db180c3008beca4af17542f2852320ee412292ac5e90bca2a8a75bcf2d1d6d494e25b84b118a5494616b88469dff3bfc20f400f80ce003c91f4ef389623bca927d23905e149362578bf0a497019c00b8220a49302ac7464ac78bc617a42f28ac69dfb132c0788efd1fea068a923c5230b0a152a503c5e90bce281a922c27f14b303f41564a49949229642698a529493135c26a8a48a4870e2c81c522f861a48ba920c4b9095e28c291fc2f305ea01a491c523d80ce01a417a4167812207040b3523b82d60882741c9dd1eb2275270cce191d0613cc70e4e1989da13ac70c44ef9c363a042778e86a4730a2c1468020a46f019c03281a2a46b17a42f38a7ca46707040d0523188ea120443d522f833e068c04f81c0a45b180c3008c66a457180c3008b5aa3eb12e42578a8e85af47c454582d71111451e8a383c885ab47d416a52298b0e41ba857c401099642ba913c38b2085489620090aea4470c0c4d849bba2e226ea908c5230b1a3f0c7f251aba42215b42b389fe973f083c8d5488f88ea12045cf8efb111d488626580f1093210ea7dbc5e31f6d487e26b8b44a43b05841794e618bfe0e2c2598e610e3a1c7c10786ff1d320bc418a823ea437161c39287230e063a642a6849f20dd486626c906ea42f16242cd51e596d6) (ReplayFast.packedGroup 6 0x49da24fcb3d17da14848eb91dd138227244e690f30b0e410424f9198a3bb0c3411f4fdb8b0e3f6c820423f966a2cfc5a1823f0bc6161c82092ad0b3a08ac90d51d7933e475659f86d916853b9e1ff8ee6a38b123c81551bf8a9a2e2a8cbc007020e48da887c6f1221d44e689c8b82a30f0ff425884c702c2129c25584d10712144c0c683c2a2ff277450184b10e3a1acc37f8745242227da89cd13916814136289851b09ba188430f904d1d7d44e685489aea187134428950a9a45a2e2c5af89d3170d407611f859a9ea7499438f41ab8bda06ac31b4f4f8962223a2a6c5ed0bde2aba11fc5870a9a127c11f4f4d89ca0fac28d4efd8a42175c0f0827525413ba62f684d907fe3d3c31b4dd5812a1392612cf3b21c12fce5f984b109662e6a5f9cbf1097a2eba5edcf271fc12e9e7f08b7c94b31bd47f04a3d87de3db2503c3fd07fe2f8a1f9c585045905961f983eb013502de05b816516c5228e2658434911f136451e4751916e11e461244a98ea23a820b2c165016e2dc2177c475140d05960b280b705de02dc451888f02ca02dc2548efb14b22ac68ec8a2094b34a7c254c88f02ca02dc18684a905ae46942fb85d5134e28845bb8b570606178c26a91870e51223e05b888f114712bc5ab488fa34a05942ea8601016e0c34447929f1145281e24088a69147059430080b7234a175418684a9111f28849488b7716922d5c90f8a3c89530c3425446d788ea2f6a254cb3916ee1b5c5ab42ef850a09fc16bd0c3144105965ba80b782ca02dc14291e5016e09fc0b28a1e833b12c45584165816e05940ce82d7050a42e216bc16517050aee078901c833b059405b827f1449059615d819d016e0a140b28efb05ae0a1413f8a051df609fc16d884682cb02dc0ce828502ca465c0b280b7033a0a1413f85d7226a12bc8be4165816e09fc0ce8285226a059423d8a1882cb059481c42bb85de132c0ce85210ad2180405b828504fe09cc2e782bb226a12bc8cb85d723b90aee177819d016e0a1413f91350c760aea177c19d016e0a1413f82ef095e44d2177c2ef033a02dc14292b085df067405b828504fe223c52488a3207108e62a48751095106764d7819d23fa08e426585210ad2180405b82730b9e175c0f091d50e2e12bc5af419d816e09fc51440b7816e2d9c50382ef1df629640ce80b722990bbe52c819d05de281c14880b7240e2d542eb8b4707fe13647578b25174e11e4944887e974f43cc5b44a59816e2daa51ec3ff0e6a452436d8315243a129a503c0b716ce067405b85d7166e26948e28b5493c711c4617419d833a02dc50f419da53e02dc5b380b7033a287a4e9c4b10db106764e98569033a0bbc05b830d05563ebc0ee900f0dde3a64371921124e62fda4e9c19d05de15a42f1830d0b1f163c15549c789b209ea4dac479117d20f61a5843885df02dc5b6419d816e067452f41ab9e9a112a0cec30d14b208e205bc30d033a0bbc25780b7035611d4240847b136a278c26a89fb13a620f477d89c693f7178c30185d70aee078418187290e2e1cd418a86eb0db60bcc0b084a70b6214ca4f1cb85136b06740d5847b090202dc17784af13c649fc4da88311df6267a4dac4d50ad2120423a84af0bae0c345cf84df106a48840789289067e3bf41a489b5073205841c5924324d20a7c6ea467b8b6a129a27ac0cf17e506ae05b82ef033a06ac27a867b09aa12bc18689ab241a15dc16c8a3d0e422a1c18a8f748cf70c342eb920d237e135425786030e421cd45a683150db648747ac44f5970a06ae05b82ef033a278c5038569095e135418689fb02523bec0d5899f07fa09ec82489a8835712bc2b484d521e6180c2eb830d02ea0c0c3599243205a1b9427a81ab07ce1ae433d49fb895e135418689fb147b1c8416b83152151281e18684af09aa281c4d083ff04f64102503c4af24fd27ee18191ee93c7278c05b82ef13f612bc30189b10a4215a42eb81e106061c5c37592630a6d27ee05b9139033919ae1fe827b8e4a1c8c36a8e991ea6129a118c20f0e064a4a05bc19d016e1204118827b0c763bec423463b88ea286a13dc19d016e11ec1188a18816f08c451280b704f610042ee82ef033a08c4186866b09aa18ec2fb8fef02c227ec8c38f0893f71d1436a865b07163e1c50b466b846228aa31dcefb05c7475c423427b85de067411889e302cb135445140b785de06741188a07056a148425785d7061a292451585e314360ffc05b831505e20bcc846816113f6043416540b787fe12bc301830d02ea0b8c951863b02c21d143a382210e321b240e180b7089609ec3358164940f0bbc0ce8231147a0aee5028a070a42180c2eb8a1b09a60ffc15d838b142e17f439192890d8e3ba44234a3d833a08c44f18a49114743cc513488f88ea420c51e42ef84620c34177917f143a2d844d185770606175c4478f8723d9223e2ff871d0dfe2e9a177c9a322fe06748f484b905de228c944888e85df0bbc0f0857716c206742f192ad16b547a617783030aee2d842eb85ff0e3a1bfc1868ba7974e2d6a8bfc2ef134645fc25b8b34a2ff0c0c59a917f16b52e7e23a847b137d0bbe1188a1c833b08e40ce840116be12bc30185dd257208c418685d723d217dc7f78b8b256647f439a86db173e423417752b394e249649218f87147147a611c819d1df608c4741c2d71451)) (q (ReplayFast.packedGroup 6 0x11b491580b7140e29c42c78b5d2156289a2c7c47f08da163c4e984b103662d841f790c3232d29c623f922b1e0e221c23f89d2940f17dc1868a07167e28645a181e10bc6403c37790b11d320c547d54a07967e17dc9158285016e131c186860916862cd48ea8587203a0f8415582ad1dbe063c0c5904c875f0b8c4f6823124560a142eb830d075e281c4e5925922fd281e8548b40847f27b411882e3050a175c18683af047e47b45038b3d08e22d32503d22b140d08fe11882e313da0ebc11f8f1b14e211c45a284b124fe286a5a2c471168929c659a852114322d0c59f8b3303c2178c2c384d90a66282e79c8636847f27b4171823f0461281e6088ca318ce3d3c621423f88da02dc1f783af24b248b42eb84c7061a2d7c5038b4109621c5c35f823f036628f4289862109a213947d483d702c20f0488b819e875f0a1423680b7098e0c341f782ab055a3b7c0c5818f0a36144c310838d9d7e37ac1c68ec285c708c41d78a0b248a02dc236830d1c5211b42638a7105c5282e1d7908d256a42341d7823113da127c18680b71fba401c0d983ef0a32134489d8a0b02c23bb2505c6010bae45f48cb913916ba282c1818fa8a32f180436c9229082e1d143789044a2fb488c7d48b60a2730b645134fdd9fba4a9a855c4b124fd423613f8faf211a0ebc118899f08fe20c2846c231075e09fc7d7908d167a11fc442508da45649d423f888713a721f44e9888a9fdf00548cb49bf937e11c423f8834937f26fc23c88329cc339845994fdd88fe4942730c47910f10ebe4f682311cc211b405b888f1706148491692590bae2d045148b5f07fa12c438b8b8b075e2a2a7d4c3fd09623d4a779cfc902ad3986922827f046211b405b830d07de39842898b4109a21c345c1816116be12c41fe84a70db61d2c5c38a8b24ba2e2a730c27f061a483415649f59dba42aa2a3c9cb13aa11cc42042d5968208fe5a88473111108c611f80b7098e0b5411885cf050a46cc21a80f10a8d1a3e08f846684630b5411f91b3046227b405b84c70d1e3df421d833f1c6e1c9437890450a6241ac28f89f49c6f41048ae85fc8d1f08fc16a823113da1a3c11f80f1046244cc16a468f81e20b74418868f11152b3e2f185e9159d38a626391f114e33bec07881b3240e27f67e4819e911f131c1a683ef1e2210ec201888f0c420f2c1e0819313f908c67798a2513da0b54779830d145608c451349fd9d86144a447c4c70a3614440c98ec30785153e26c92288a8f3bcc1ddd1f105c50e66107854e85ab46cc779823f0bba02dc263830d0c1227b492c8e37050a492c16a9011080217dc7df80fb08663fbc82c87330a52062c0c782530b22075c1dd83990a8e27f45388c9f194632540f092988a8f175c2a3921b227207844ee8a031cc227fa1ddc16520990b5671b82851de649644f685d7061a0eec447823f1c6e0a141dd922d1de649644f691b30bae02dc263830d243645f416a843b067e3f7437a871d16be12cc59742d5861a3bcc4f6922d077638dc142823f0bae496490d917d247646cc05b84c701e203ec7148fa902c22e2c16a8433067e3f743778e990dc648445be4fa9898e0c340d08f9f01163d366ea85129c5302dc263830d050a062c76f8ed3211a4a94714825d1c5d0eee11f9289047e46cc05b84c71f52487c05b84c7047e38dc8d9921d031e0eec7a68f10a43b0a1491d830d1da64234090921c9e9b100c21591468777131c3108f4d0775487e05b84c7047e38dc142923b236604847d4830d050a062c769908d243b0b442e18f10a43729cc52b8a391cc229d2906c30d23df062c3864e37847e3bcc8d98e371df63a0a71bc0b7098e47bc71b8fc91d06481e07881589c6f0c3471b819ea3df02dc0d98e82a3db483451251e9916612cc44a42d5850a170c16a51d78bd630f28bed25922f946ce11f8495016d153e1c4854ea33327dc0f08a6c911f48b46338ca31886223c5e8517d8bae44e40f089d513ba280c447c4b3111d38de0788e829c6b06cc28d43bb898e0eec0c585148a8f38b471a85471c6d44e64de81e1147143ce29085489de7491411f42d5965e2d7c5c584b305a92b261c58ba2877710ec1dd851094df2b245374ee789b23b9a13dc4d104f508fe89c823f04fe0a14779849ea0ef12c425e8a8e9de73bcc11f828504fe09cc89c92b50bae44d425883fd22fa148430085d7140a17a483b4ef3a27208fc13f828522751a3e2f181e12559127e85c8a24847f44e418689ed093e08fc91585d7144e2cfc8798b89170226b418184b107fa178c29091b2847f44e424f830d245627b42eb90f3047e12c41fe868f0bae163c4be89b10bc6437482092ad053e19222c7c5d70db24a5a11fc9ed167a267c11f858e8d1f289490690dd1709163e9408b3c893f27b489c830d093e163c8cc830d21e63bcc595868f17093bce1fe8ef3179a4aa22c7d22b093e175c186858f0c2e475c8e451dd97de12cc5cc51d7963e2cd459f8e611679163e8eb8b3c893f0c3424f858f233312c48795187a1b60aaa879cb6116b62d74118c5870e2a410418a872504620bc22c7c30d21e62e245c085e30b1d43ce91580b7061a43cc5c28b5b20820ff4392827b0d7a1b547ca84d908420cfc5a680cf091e0ac41f791871dbd43ce87989b11346178c1fe92a8a1e71b641f98b7e97db12c45ad49c187fa) (q (ReplayFast.packedGroup 6 0x4b9c81b532184de09628a0c26d228119e62ee83130cf10ce619c839aa367177416891b31f7e048298fcf9521a14c7601d808ea1fb43f4010531b8c5a18bc0d04013803e005c009800b061a493a971c4011f3f17dc08d84669dc7179c2698ee2813b132c9714037806e027201ec03d1f3d3cf62008f3ca63340442618489008610ca3bdc3ff0ef54c5e2c3854aa62b132c21c5313a5ae2352988cc3d119611cc605501d8b864072987cb7f15be0c5c542530d899210ea6dfc511015614523c2c5d9097e1aca3c0c7830f0a1e047db877e9b27364c6df81791b853bbe28f8eee9aeb04bc0a081451ae94c2e05a8112a613075c10f5307892a426a063c0c7024d38fe13c82e89ad704e40d38db91ad50a3e00f801d051e1cca017c179005e01ca70cc2c11c7d13be70c84ee9e6b3cd412181da9dab00e476a43d587aa0ccc1b1530596da222c0d48928a60702ec091530194f20b6450b52ff8236057297ec0f705653e662698f98a5f701147b881f4a5f301140fa52f79d36008407182aca5eb0c2415850f187f643c2979c56f25e3175c7fd85a50b46454a977c0f7093210da976c0fd1f8d3ffe7ff8ef8a5d7173c2e28464937f26fc41c847b10654ba64e589e708fa21024dfc48108fe270a2a3c9bf0a8d4b9e1cf859aa12316248488fe0a5cb3ec415e92d6a5c73a4c21952e18c6210d296fc56f0b1214c43778e990dc243842a092dd862a07dc16652db8df21d2296cc40908cd4b5e8708f391fc14b5624d8fdca5270c0435951418a421bd437f92930a6544ee0228e2e9f4f0ed47d34ef59dea129a700c5d71c013bfe0ee8258940f44d489d928107fa11ec77f47c186520d623ddc32508360d123dbc0a3079a0ed4044800d07291d5650387c10fa611d423d878f0f761edc2fb8754940f1f4c3c78a070f8245043dd84d70fad45062fb9140940f0134025878f05b21e841658a070fad394e2658e52a5a7058c7ac42bb89960aea968c27705fa0ba2967c26d041938fe15f8e3ea59b0cfc1f083868eab026416c82dd0eaa12342708fd6a2eb147c2ba9174a59704240ad466b89aa19aa819c64720654b262e685c105a14b1e30282770c894b161398644a5873ed475290488c9319242fe52939e1a077410782509c770c2c71d518d9c9e086c8f04e4f8afa393a882d10514553ec62f58fb0968b02145a2508d86224232879c56921e53c362b49292925f3c344975177a31a45da822c5692089411e18590469f270c247c951438bfe2baa58bc5ff162d41762ed9142878b175c82e43c3878a18b41e151c78bae471a6dec5d71b794b062598716a57f179c23c85fca57b0c3c0f682aaa5770c3c31952b585060ab2959c1dd0a714ac624b909aa55b07b4767466f896a0ff406a84210cde3c2a8b2c0630236124c0ad4bd1a2ca327c2b88bd08e831d0482052a989aa1c2a914c06700ca48a2953c06500d60f22952c11d20e543f64ef90fca54317dc741529f822e0b4294cc2d90f4549062e185c50199003e186806700d20794007409d813a022a519d2411465492e9258b23097a2cd294bc4b1097a1f7294ac2c302b9395e0d88e56a503479450f4e8387763a0a93bc5cd0b820b3a93ac1f903b5475e2f191d6a3ef0ff42125139a47244e28e4c4051e31059e265923701e2059a89cc4cb1d26472401041078086041a629d1f72272314a936c02102d648fa934c407067949961428f0ea4c717dc936526181e206cc24b819b019610d2880d2612201492e25884b3163d2c5e3028601162d2bae301860515fd2ba65748afb09662baa574c4af09722ba2921c06700d23b4a919d23317fa12e45cd5233896e12f45dd5229812248ca72bcf19034138be03592289c5b0c440b580e70345369e6d38e571b6208cc7174da79b4e08ac11d8dae9b4f369c1178e2ca477267c25b89a4a45f072c11240c38186047a564cc211592310a914c32d0041487e19c8394a43b10e490dc5cf0559483609082d0a40f3be43858f4ea1c7176c87151d7a132475a8f8c3110b9a41cc7d782ad01ce047a0d5c10d0355465e8cb8a02a3db0bfc38d42d385a60b2a8eaca7f09aa2a028e4d0ab01d20c340b580cd033e054491751b985fe2b9a8d9c2d1018e17428cbcca304262c7287ec5f721f9461607380209d370a041418020940f178c82083151d35277e143918488ab0134503444f88aa113c2e849d793d2277c26989d6a30b0a24010517f8c6e17ac5be517d95ca0c5c545513989ae308288bca870b1a2a12861d18514490b5617182d4a16317dc20482890ba142ae2658e93004203a421a463d8c7a3f9463084d518e9408e0429022a153046c165508d81de0aca826d03d0bee40762e782cca01f222c5c582dd145539362ed8e4c9fbb06cc2894f4f8bd62b12457cac70bf9229694a88af09b2229278dc8b509a622b2776cad5062e29ea730cb5f09aa2daa05fc0bf018217422a6c5e30a9938a604a81c09bd706840a981a2968b133439d4a7189664522503c04b063e0b2a4fdca1d09b2286a2c7c5711c810ebe8dc91c885c739842388e6108fe21ea11fc23108da02dc447823f135608c4171823f050a02dc1d78b3d0b1e11fc236830d144a2e145ad888509620fbc0d990c313f5163e59e847f1e0e22121d7cb83047f0b8c11f89ed046211b405b83af0b1e267c23f883113a706cc08d90188b1f) (ReplayFast.packedGroup 6 0x8f6760809b07ba08f206dc0a50bbe29442ee8be301ae1b3c45581b3185a12dc14e829b186a31142b78c3d1fc21bd452b40a581b602940288001019e177c50d8a210926356c698806322ca289c50285990bd217f4392872b0de21be4511851f0cbb3f842a081dd083b07dc10640db814a033c16c80db169e459454440db85b2029406780db1692459454140db85b2029406785dd01b62ccc8b28a7a81b7000414d829d25e615bc05280db096e107429c86f50e56412432e849309362d1a32ecd4d06ce0df46aa8fd51995029600085dd07ce029414d829d05ba1966443887925e612c443e40a58bbe000432c87530bba211c3c78a27143204ec06a88e7014a123c0da40a58c4e177c0e08a1f014a332c66483e306f2492450b46598bbe21ec16e8a1a882707dc2a043e79102177c16e8a20847b16e42de8f5080a3014411e83e7053a16e42df8207040233ac1688cfd06b20b0455743e78bbe286a11ec051047a177c0a88a1b00020a741038d0a87cb3d74673435985b229f211ec0010bbe081c43d813b06b20a7450d40518002082c103820107ca08f40548d171996342c09d8051053a193433f8f4103890f9610080010b7e3c3c2498d1704ce0c8469e435999720e14685418d86c2119a000c3590002106c1f380d70cb2197406b84190826106c1f288c1119217fc14e818c87cb174c33383e51185199e2f185ff0a3e0a7414b912c87cb17fc2e9829b07ca220232ec3590002106c20c83e701ae174c46388b511a623342b786030ca9196646288ab1196147c468856f0a621bbc74c865909a2443446a4659918a147c2b785310dde1b8423685b90b7a11841ab8d8f11a90f9e23685b90bbe16f432c8a5114ca29cc5368a750ade147c2f585890a621bbc74c86e1221a0f9c29f46598bbe16e42df847f109a214442785fb10aa4b7c928465585360a748d1871686b3000409f8358836b4cd40da81c28c9f1c8c74c872b0df216e42de8d8f221a0f9e1ab84d108c10f962b7871d0dea0a747f043598bba21e2194cf270a61070e314861f266e026a0c6c29b1d95000623680cf00c600040af41699eca015a068c7bb20ce015a039c3b706a901c61de8dfe8003033c2ee85df0efa45948b78caf00c619a40008027006632e40ff8cbb04d23d1466740018832106c236877d0b7a16e473284670232033c8b28caf00c64cac33481290bba00046628cc306ea33240b481bf013e02a46598f2b00e20cb488f8355196a0e74059817d00e6196432a86ad0c9e197433380dd06420342038ccb3199218a431385df198e0f1c1d080712602036451c41699986329c26881a7025216ec2ee85d30c4e177c0ba8169031a32d40598359198e0ca43e08a070d562dd479486431a2603740e18cb905364be41228ec922aa158485b435987ae414a0b4c175196601c48458cc680e31f041d0905e8003106c7328caf0cd2018c094846d00ae192c32686a90cae00041c38d4901560f4409683f70f8205d41ce8d4b1f4e01cc66f40018efa399409480570c9632bc067916500020f5c1ef83210d5201c43e08d5904d634ea038cd5704d634e2000c46d0cd21df4732841b0252015c1ba864d1e52195c20c85bd0b72119c06791650ba600046588d5300e206fc0ba816919c6063467880b301ba479414d847b16fa2dd48888b8682d305d4039839d074241446a84071825217742ef809f0362338c88f8cf102fa344c03980711a0e0e7411492fa800311b4031877d1cca04a402b864b0d520dd432986b90c9a195c33385bd0b72119c06791650fce4cac2ee809b013e02a40d88f2b21d20d541ce911f00023394679817d00e5000620c841b0ba6177c7ea83e507ce0d6423d8001224e4c9c88886030c0a32ac654817d02d14c9e2ef8a6501b225a2874c32306b13cae00580451ddf07ec1064e65995e033c3be846d00c64ca2657c0cf0efa459423686690b7217742ef85bd08c245bc2ef841b083232bc23d9280995f32bc2e985df16fa2dd45c38a2905364442725c51f1cc932be1b38cae94af174c38e860318411df62ee8b330cd22d1c23d8b508cd3018c99e850108da19a41c381b3019e4ca4993466986ce06cc33493268d9f177c99c4669a1d21b4432886cd0d521b3c334846d00c64cf426881b30efa04a406785b90b7e18ac2ee85d30bbe16f48b284670232447c386831d22de104c0688eef16fa283453288f1142a295c28f8f2a81a3036406880db00ae331465a8cc1053a1f047258cb9198e32f40e5913aa1d311b499e84d10366139c09480cf0b7216fc31585bd090a120c209932722ca119c88f870d1dde03648744eef958e177c51085d30bbe288c4738a05143a3bbc507533d8c5211b430f8511036616e42de836d08c24c9a96fc51f25bd1df6995877ca51f15a4947533b8416056a99cca510bba2f8c06c894ea66f13743c95335a65618a430f8e9d0a354cce5fb848111394cc623d847f11714cbe4a380d711e11d4e06786290c5617742ef92370ea54cb623d847f11751e7e06786290c5617742ef92370f3e1fca3f3c5bf0c561f9a995c5b90b7a012c0278466a653116c0ad47e7a4860b0a3cbc3f5036e146a3bec5dd0bbe1f9c3be80d90f2d4c9e2ee85df1666286c06c89189e37229478d88be847315ac1c584b304714c962f785ff062e0c046e053239f563ce483a52e78b0a))))) (q (q (q (ReplayFast.packedGroup 6 0x3274652858519454d2e48f856f12494b6e28f910d25b6363a9a4c5970ab54d1e2c48d74a68b13242194eb78a223adc28a534388ce02ec3475341843a076a99fc27705fa0a8299ec4d123154ce61c584a90a914cde28f9178a66b15ec827533381de057a998c4111d554cae30282790e31197628f865ca6531344886530d83ba4232275c4eb221919763a2865d0e8d1bce28f85e50ade166c38787110cbb1bc4379865ca5f311bc7b2503d81a6035c48b4bd997b214a4775800b02013f7e65a903d023a3f7a33dcf090e8a1a6436a867b05d14bd646c82ff12014ba618389a49f3b0c1c18089989b9317647ce4d8d9b9a09746e44d8b9b1a0e846c54df39b2a37ca96fc00b0036040a965d25d1e724112949c60525254aee2c38f0ca56711a41c383cd072941868308054a557377c3e0529784263f2a942c7170b5614c2941c343250544c60609130a4a7137428983cf08c5494626180f7086a173c201840521b60aba7a5c3011e963c2a926c0bd02d9458e01d91629fdb12bc26a8fed094d414e2b0825707b2414a924cc531901491e00f821ea3d711ec72051e78afa086c1858256a3bf0f8c2cd4e018ad23802851c0f92145476e1878e9b056146e61a9907aa347188c1e5515584fa03cc157512d8b4e168c25f8e68a22b0c4c0cf50ed84fa3c3a874c5e316c1428e0f98d92a0cf06dc28c4d7f897e35fa82fc27d257935fe06a8e6897b30074006810088ef11dc6bf847f09022f62818c3cd076a0e5a811d3312665407e03583d7013535fe23b8d7f185937761f78eb89aff11dc23e8be29aef134c1f18ba498a3134c6234c1d983a135c626489998a2307c6354897912e22f4450846f1155225e44b92ab1131225e23d889699a7334c6ee81311afd334e0a0812f1aed0b3e2e185cf059d33466688cd3222935d62b7851f0b3640c42984cf39aea33ca80cc33f0f753fd62468f7c9d470c1c2bc806f09823a8a7eac5df25753f2e2b392469f530d3498649c787fe271a173c21304f20c5c17f82e69f2f11c47b24f71867e4aca7b2c3fb068612f420f49fd93fa05527a8c57d043615827a0c1eb23b51e7e3cf84bf09762ff2795c57b0afe02da793d253249a2ff278fc6230c420f041e48ee58146021a732c6030bb23ea26dcc57f204536b62e685c10599368e42b888b062e21a26cec5910b2e0f642b043b7876e3fd26c9c27f25e90d6e354835a858f11d423d8b3283a7074c16381fa9ae30f4c2cb4d6d8afa09626b5c557044d014e0a180529ab7198c32880589ab302a406f4d558e663f2a19cc3d7067113f627e846a9aa710d4729810a904f2094413847b105535468dc89b09a1721dc50b82dd165d18f631c85e30c7932c66588d0b12f9352e23f848117e9352624990189a272d8c23d8b389a1732c417f8a0e9a0f2a0c18b8adc99fb260c4c78317136133ee6758b43111611f423f8c8099e733cc6be81311bb533ce0a38d7099e345f45c54ceba2fa339e776847b15020c5c56d4ce596862db423d8b8a93d3280c4f4847b1399338e23d8a1f08f6036448e4cdf9682249c06c8a28996f267c4d2847b135d26fe4df92e8996b17dc2324cb186060bf44c74caf899a0f02365d0a310d1112e22586cb21d932168498c84995700ec0844073807e17740394ca980860422039c32d00e5329e2ee800b1ee131561fe8f1f0949313e6dc8d6b1ad92e5625f84c117292bee00392ca8feb03f43fa4a5781b210923fac311099648da3f6c0ef246d142625c85088fd31fa4238847b0fe91fa63f484750fd9281e04881be89f30f8c27c495f860601bc06c818892b30fec23884208ff70ff406a84208f5f084c3d747f180ca01a46d147ef8f7e1ddc3c388510fde1ea410987cc8fdf21443da87af80d60194034806700de36b46ce838b02c61eba0bfc17f1b251fae3b3847f0fe11f7e3b2847f0fdd1eae30186050f551f763f587df095e1f723f5c4b309721fea3f0c75b05ba1e423c5c7e10f1626723edd2970fd612cc3ed495380ca01a439c4907867e4892482c38b0ad64a1425248d380ca01a4310862504ad1d762eb875c902b165c2af481187fe129a407c06900ce0a1417b48038c5e48da3f1c8111006203c40a87fd244e1f8a464c09700d601a480f48c18802122423341ad82f206b242ac69725a12146034806706123e5a427c1ed211921360728119091a056a3f3c6010ad6130435947bba3d641123cfc947096e258a3c7c78f15f612ec482478f896a12bc483477d92b212ec62a44f187960f1c19f83891f4913a630984e909e23b923a9d1df23cd1c4e1ec83948d9f086c18590470d73095c044c0a101111ab64a9895f096a313a355c30f03da0942334c5d50e25029618384bb0d65014602886690d560a7414d80a50002033c2ee866716922ccc031815f169e126c97984b7168d1aae0528051019e199c5a846698bbe286c02880a5019e199e2498f8a81b7046c06d4659868641121f3c56f0b39036e2498158814b014400080db027604e405240db81b600042ee83e70cce0a6c14e86588ccf177c42340db8bbe199c06d88528ccf014409d81390002029667d8385196d01460528667014a014406d423d917a0f8c44a40db8bba222406b8b4080a302945c380db0926000402880a501b6199c3cf8d5b1a624cac2cc8d5d047a17740d88b4101b2249a333c5df1451) (ReplayFast.packedGroup 6 0x18bc17d831f1c26026c80f9277078e01a43df87b90f6a15841fe8eaf0f99013e08d85f7009a013c233831f0b9e2f9a001c09f0c4a18c424880030a22146c26e81b701620c2c0bf814b0236056c08d85f7063e0b3c1b984fc82ff12449c7814f86ce4b8a0a5c30b08aa0c7c08d8313061e18ac30e9277215242c498c8109195642840038fe3049d02c6189830f061608a49b580b1020a058c8b5410594ee4df4507407780ee2402058c09f09220c2c18e831302de38240588e050482097c70340b1813e1244185831302de052a001c30b0626027c0b78491061e18ac30e828f000602c41208e05020a052e18e82631c110416248811b020a05740ac831f00723e3c1448108820b046c0968fd708c63af41e790b11fc60dbc57d40b180060c2c189809f02de1244703825f063e3822016c16f0636381c12f8e088007189404f8631000600b408d830b05861e4a016c0b1013e18942488631000636fc147812909ce10f4189830f08c600b4082849108c60f3c7eb809b000e0054084933a820b39bc736814b1bcd02c604f849100060c2c058937502360c72058c09f092202c4123825f0209052e2518ff32615041612d8e5a8163027c31284910c62000c28a81610252139c21e822904be3a1c0588ded08c64c2c01686651cfa1a8c25184da816336cc094811b1e5a053c6c88f5d1b09029e0f381ef004100b6312911b08d1000e147809f092204a4273843d06161374280802d0006029c0588db1035e19dc330930b1b36046c18e825f1b6502c61858241015a36bc18f8db305ca099c3d4824a814f027c248828f0a020c4c1878625014e28f46c14003825210f4189830f045236943db8247049a01c47118e171c2238840e38035064e029c0828cab029602c46ed8003261504166e180b31e4a190433e40a782ba057c08c8caa80ef0414494402d8a021374268828f013e12442738313061e00b40ac815d009200e40538109002a026a016c30f21c601b4185914302c204a4189863105f608a408d8119058645bc9b584b107fa00b403b817d02fe31547348ca907120e9439d937680ef012c1148f5d1afa029c04d402d87fa12c40bc81ad08a619d40168e690cae31541d28076851f027c2488313061e0c2c315861d0c4a10048088f3d271e0394038874d0096046c22e82c3051e4d7c78181d7103f3dac127474d89224e3c3128f3d0a020ddc0ae424b9a4236aa082c31711e5027e04f8313061e123c808917f020202ec9c783672542230204fc30b063e0c2c189938902de13741878105271a123c31886250496146c0d381b9013e02a46c8874d103e21140698902908b2874423866f1431207e508881f10891d3612f8dcc84970c2c189816f061e041475a817f00ca092c051809b020a01343a68d8ca7130c4c24793889423034c06a8a10a71f10047d6538d86260c3c9c04855862a21529c5d381271a2d7c5a0850f1112058c9c587faa71b4e0416e887d10f221a4258816307fa0364210938b8d761a5c18c92d0a71318c4312932f9b7e06e428a485390a64cbc06a80d31489214e450882b01b2214a9c3ca0f0e3628124b0c4b9098225829c2ce991fc94e0e63e847d18294e06473882105ba249a9bfcb3b0b1a2cf2481c0d910f1207e9bf890301ae207a9bfc0d901a621aa9bec2d90a1d3d5e268871b1eae1c2a9bdcb730ad22e029bcc0830201224e448856f11254dde9808b2e8eab1d5482c537586da118a7b0cf6108d5341e6838b769a4b0e8469241718ade4c92064c0c902e14dce6298c6ca6bf039407a80209e7b130c79e51af8aea46ba561c30515851fee25887faa237131488d504fa66a413a8cec5ed233931562588c54a62f159c98b477b89661dea0b3c7f502cd223e24a888ea0cf12649af4ed587ea419a41ec4c91079052e0a58ed4a6e3009402a52e3891a4b8a7d3c3cd1f4d4dbe2218f84a63301347a1400f8032003a8bfc401263101c605180708b1f17942c7506fa0de45fa77ec5771df949b6186926ca40f3c2490350e78ad2439a86bc56921ad46b62b491ac845b180411646d98bfe1b62791c5671e45484e25d92128d1b176434651838ad2460a86ec5d521b9498626392609dcf17b477343f38c020fca93cc57524f14a6e2ed929aa23312dc88c40c580120312007c007001d1f863f087d4a2bb178c8ae4a3d898a28f28e2c4c52389399e25c8e66a28b15a48a2536d8ab60f7404d4dff813e37fa9b5d13516bd3f4604f8fd09e0701047814f998a3e11c47cc531f89720d0c23d931ea6d303dc7fa44f9897213e29b3c26d07c2167a97cc51f25f244a48bc504d86ae07dc826504f816e15fc8275365862e44829b1c4d7062e1ca299fc5e50aee39027ccd33f20b505ee7ac817b1f314d8672085fd0b56412a9afc0f506a210da8efc57123bd4d762ec8e68818f031c7c08434a6b70d24219535981e2057a9abc4971ca53d4e25a81631ea546be25e91ae9aff17646bf535581aa192288dc49b22353cf624b8f3c9cb315fc72c5353860e15cc38b4f3d9e7a40442008eb71f594d462488462a67f44a4298503586860fec06a9034a173159c7ed4ac381b212fc0c1468b8d164cfa537cc6b02c625da535ca2715120b645c34a69a69e29ac2c38589217229a2535ca6f14d6163416c8ac2a69f4d3c64c858d193d4d3e2c38589192940e681c8b8aa69b)) (q (ReplayFast.packedGroup 6 0x24e34d869f0d7e19c436d875f158613b483c402d950615d453c400580060c4c3a980d701261814002802d0baa0c3c318862b0c3a0bec16c80db0916489493383491f0e1d5404f8e8326d64a6454188f314f203940b18575014e4a4c39a8e4d0e1e19c4107818700da093c1368a6b02730f8c2cf409f89161d547c392250692499c1a882dd0ea618142ea809f27021f848ec887d0202342c0b189df017615d47c788550e3d027e2458755244a027c9718a0706d24bfa06dc0d7000a0b7400183130ea6024c302802d0baa0c3c09c80db122e45bc43c8b3901a6069c7a5856f167d036e09c800505b2000c18987530126181401685d5061e0c2c17d822907fa11ec06d8e690d8a19cc0c181a703aa034c541856f151107569c5900e83070c4c785934a8273001416e800306261d4c0498605005a175418782fb226a2d5c59a887d08f6018c24992ff034e04e42b78b5c827339a481683f92679035e0018b630006035c2b78b6881af0014049802d00060c4c3a986050baa0b748f28b55123a21fc7a5849300c6069c97f409380060c2c56d830b15be0c2c016809315aa11ec56c80db0d861cb4824409386160c4c002830f0c6218ac30e82d905ba29dc3d387a9013e21a2002c0d7061e000c016830b000a283c50f8a1d090206a478586730dda3e6c5154005861e001442340398c62499a002c003061e0c4c00287910071001600280110092012c049815502ba12340844039861e0c2c50780d700060c3c18988ed005a18c4315861d05f6124c50f8a1d02c604e404f8a1901b61aec36286d30ce641e40c184d1034e3d2420480388273035c1878a1d02c6000c50f8605062623b401685d50c5e0bec50285e904f204e48b783fd08f6036c73486bb0da61a5c32284ab05d614742a28389041e0c9a09cc30f01ae28740b1860500060c4c47685d506160bec7c38a17144215d430c86a1270e40e206dc47b0ebd027e2008ff5244a419c1a4809f26be277c0ea8f0e81af0c3c18988e681a7046c6a4402d80060c4c18780d705ca00b406d80d311cd036e067813f027211ec8b2884881a7036c0694139a2ca212a06dc139034e00b418780d7019e036c42340d385ca0c3c00180d701a6287c50e8a1902c60ff47f68a2a864f1584512402d861e035c0168a048633277c01085271f7d0a3e2688f4881af00b4189828f01b223cc06c80d71042033c8b2428f851e0b9631880cf24cd0a3e189802d019e40f453d916510f1090628e871881a70c2c1898631061e034a016c63106160c3c189802d01a7033c4808a0f01b2034c56a8ff510d100b6067800306260c3c185824119c60ad4741936b05b2124c33388e7037e058c054802c849b247423d891684830ad4067830f0c620902125d137143909067418ff522dd08e61c4855e835f0194127414f8a4608e20a5c6310c4a0f3c78a41059b3e1e0a038c01d001a0422027c5cd0b96047406640398236056497f80390211000e001846d06260c3c185862b0c3a08a4027917f20224e3c038814b0f4e1ea404f8104829701c417d86250c3a18ac318830b061e0c4c001846d009e052c187814f035e40e20a7c071000611b4027938f202245fc189830f0c561874858814f020106be0d782d900060bec3128631061e0c4c236804f20224e3c2008eb726d623cc12084d10495052e9c7901122fe10044938b5f0faa2e2c3e98163013e3adc545917d1ead027e8588fbf0202027c4ef4071835e0c2c1878313009e40448bf85cd029601c2123c4b510f909069b584b511e5052e00a87d502020c7c7ba929880e301c4293804f000611b42e09059271e0cc4808917f004202ec0a54071809e000c23685c120b24e3c19886250c3a18ac318830f062640448bf8401048214a45ec81d71d8a3cf412388c11dae146c038881e848f0d9c9c742418662005c29441af85f60c3c189804f000611b49c7830b143a28a42ea88e7096a0cfc8a18a23144e4444510414b86ce41ca04fc32b25c5013e001846d009e18c43128313265e000c027846d013e046c3128631000611b428883ed1b7e0c2c04f82c301bd027e312863126ea1442027c00306260c3c185822909a2013c04f887d166a11fc5af409f813e286443c82dd1681027e9c082fb013e052c434847f0a1d052e1fe84b102c6129c36e8673048e214c44481451e15027e445847f1715013e268831306160bec04f804f12522b9c5b08b4302c60fbc5988b890ae23992027c09f07c213440278b5f07de2c8c5ae85711f6e2d62027c313009e12d42588916809f06bc1fe87b902960c2c001846d009e3a7404f41af835e0c3c0a590e30616000c236804f013e134418982fb04822e1c492824b82c6091e18c867a84830c2c8a184d107de09042b8856f164d090618982fb1ea61ddc74e41af82960c2c001846d009e027c3d48e9c82970c2c2688313061e08a40a59038835b12fc0b183fd0359052e17d936b22de04148b584b107fa058c25386dd0d424e1c058ce3904c64b4204fc30f013e40e4312809f000611b4318851b034e0c4c18782290162052a0d6cef51c7d052e17d850f124e28a45af8b411516058c561866d0e3502c60d384d106260c3c18582fb04524dac8b7810522d212c41fe81630cf6129c18b86dd140a19cc561409f861e1894871830b000611b4027811b0c62146c0db84dd09a2) (ReplayFast.packedGroup 6 0x13242018e051cf20d4c21d49b59a423f1a456c9b5185e120445649b588ea26d27ebc1b326b13c363028f0c9cc7132c2e789df06a2398a18cc6070631274e24789d29f9703ac0104d7f87f635fa7decdd51da93e8e144929e9f3703a402445098ae214227c2c30514413dae2ff8dc09ecf2dc47d58b769ecb047470c4f5783e245527a5c30b23193d2605e81029e870e4478f4f3d88fe4d5206bc301062e4aa426a816301ae1d12736c4971cd93cbe244938e9e4b0c1c8e3452b87fa14aa78ac4c50a353c3617f91c69e1703f40cd909a9e07084c8734f0189aa418a38dc163096a1c6a6d7c5871b5d1c6e38f86970e353bd62628df69dc7131c0d9819f02e6056276bce8904d239120ebc1d7044933460378cd09c570c4471544a982c60ffc2548df48beb058c2fa4ec18dde1b8c7864eb78c5a096275ac0f71ef53ab634185809d3b09bc04d4d67861e4bf415681f303d6173c41e8e38875702540dc43a3899610d42028e9a873f212c0988345868a0e8c1cf83ab1acd3a6e78c81a29d274d9c8364db1895e3b8a4fec12702b511de1898db0877b08244fe419b862203f490d40cb83f2008201fc4cb24c24d5c0788497036629a428d803f077a032c0cd42b1a5be0ac2024c04908ed1b1602486c494230124508444980921122481c0491205152602485488633012418c40a78092029a73cc04926bd39be024936c9cdb01249284e658092476a72bc049226139560248fde9ca301247974d5580923552727c0492275070e02481c2836b01240da4e4d809243fa04ec049013938fe024924e9c73012497b4e35809249b2717c0492271389e0248e2e9c4701248554e2180923a6a0b2c04902c9277e02489de9a3b012468e4e198092436a70bc0492471384e024923e9c2301247a14e0f80923f8a704c0491ca9372e0248dca8137012404d4e0780923a72010c049004138160248e929bfb468483a4df78afe3f526f9c1dd20e937a613982ae97b7147c2f88bda9bcf09b41f34de581de3ac26f1c4bd068619742d285a7205241fa6edd1af21a1375e0ee80cf1ef53736266807b1cad370e23f8d7e9b7f058c3fd8f671c7d36ee01f81968a574cac2958da09b6315fc04282569b5f191c2b791410b3936ae0ee82ae9b4b09e42f486fc94ab0e2c52a418780de061a6cfc51f0651366e23886489b2f086c8f08f509b2b338c0ee80cf1b25363630585ab20964122341c0490d05362e0718d7d8092461a6b7d17922523d926b2c6031d59356e0248065195600847498d4986964d12690c04901f246121a2cd8b1ac90c96192834499c7168c2d6864899bf0fec9ae4bd9860206b23ebc7cf05611f4e1fe8d7e8f9f173c84d47c98b9e10e20cdc19f1fd6066a3e2c60325811b0618980850afe096204cc6c10ade02623d0c60124ad19762ba931e857f12fc5ec40998a3e383a026c0fd0622486c98a404b9c3237a2024c7d30f8a1f242f287cf0132013402580490fae165c2c4865d21c20c5416587a1057e378a639c4c31ca12f9e2b48fbc8b37159c2c2859a97c312d49494bd988e2416a5dcc21d1da52e7e2eb911095f712ec7204ac385fe0c044714aaf9bfa0b046eb4a9ba6121582534c4cb087529862c283a98752166a4e7c4bf01aa25624e1cb9f139e11c44e14011803a00447e38f011b5129568228a499f4643ca351ca490d462952529c4e50a25292e428831e94270c2c1784a118bee119c83985c70b9e11224b0c5d70bb2300a44bc495098610ea23bce930871112693190fc888f11dc44b4445888e11242228e76888f39e42238e86920f31c46498c8f1916410c62d4903a6be10da460c3ff1669217605e817502d9216e5a38471166d21560d984c72229214e25a8b34909736546f98d97075637da424c57f1bb92116788834d07de446c2018737070d207e30184b3222119762b78749206619722c7c4bd08e2163a3dfcf5107b2393a3dbca17060a24523d3c88705ba289a3c9c5ff0c0a2c723bbcbe118fa31142378c148eab31bc61984d719211d360fc820c826715f429382190ab9044e0998d5b02251cee098812b1add1ce66dd813b1ae51c1e185821b0e711bb618781ed05651b764b0893509762ee2018cf851bca00c2362c0691d811a8e53084d914951a7e8f18c728a931494293935e87530ea41cf85488d031774340469ba092389c7e5467d859207ea33dd173097e12f449b467794a611c4523467593e227fc50192d713ed19be31685608cdb19b4337886508e22172337c47308fe2aba336c85b153611e45534665983211f4640466194d240e2320c62d0c4238d20a7cca318da32740a78bd68b6b4d3c9a641699f0a00ac0b44427897a0d0c21391788a8b0f1c84083c08a1f02142bf914689db13b45e1857913e113b62bb8575137912ae2bb85751339128e10c852724e9117610c81da88ab018c1c34453880a4de21d2c4991f51036e10c852703b502c62368158812717ac26a8ef8800b0e0c1e54003800a000c5b5800516be00145c3800501262d045be86310626180c001875301b6176c17d8b75120e4442049c0db000a0c4c18782290126143c0b1892681271034287892719be024c058436f8ade3662193c1a908fa19ba172c6030c0a284a127c5d70ade4a4a0ead12f1439060e2eb928e81b70c3c0028a2881af1a6436a82e90b6a1c1a04fce611715))) (q (q (ReplayFast.packedGroup 6 0x227644e9310a32b176c8ca539fa4a22df2848c56f212146b625e91aca42715e49094e3fa47a38fa9cec30313050e6623b83991689265647981a9150124f649e847b08ea24ea486c0431f11237e46f830705fe243246fc9950602237a801d2af0dee169c801539b933e0bfc56a419b81fa066c451539997ce4e229cbd38f08f24e4a9cac2db272720841838830a72323cc1838982a5d34ba448e538f93420c1c48c4be78a422f9a9c6ca77060223ca962c821060221a284ec91d06022b6a4a6d09d15ad250e4a1895912992f9e1fd92c517cd4e2e4d582ff15c14e264cf8307122d4e1e48a8307133926c6494830713614df64d5830712454de69ba8ddb213d4dd6569830112294db6570830112454d9e44282db150d4c861a38ddc80fb15fc03e9320a6bf089c23b53238e66420602183549ee302441384c798b9e10142018e19055d2c06683857719f92ade3d28f7892ef3bb45a14971a1022cfa487cf71009923ee5b4847b167d0b9e487897111f62384173897692cb279463c8ab718fe0b9c58047698ed24c8c3b2477d8efa12bc25a896492a312bc25d8950a6b71fd48ec834b00992ace47c84b515654d6648f84b516ad4d567e58e19056546e61408fcb237238829a8c2db1109067625b819c9fb70b6c43c4b8d971a21e26e1caa10f0a23e212dc5e90bfa1c9438185211fb6096c98b466d85b619b247fc5d50d661c948208e410b4e17a44338aa91b8623fa9a7cb330f0a24629a6c4bf123123064608b329ecf341c7b353099c424c22734d2351c8121662ea87170dd61acc39285fd0b4a169c2f4934d14f645e4734885901aa23d29a6c5e90b4e2a8442f8dc311f148fe3fa923e8f4b0d441a48fcb1c0a4c1a3bac77509761e929a5c4ad0fba10cc21d84031f9548269048a22977f2efc50c533d816e32c2948d29114414cee4a28307139119ae30b82fb0cd5242699d8909060e264299dc2ff0602236a3a8c75115b94cce10782f6a65b02dc8165273a4e6243c17f88e0a4e70c0418389969d2f4ab474b47518602247a177c2ef0ea1463624d81b323192e3623d927294b7296c25b8a40911b223423c8b8ca63f28d425e8a40a61338e400d8d7ca0c712c483152ff81ee4042785c4951e154bde0919303080a426a7a9c3ff09b23d4a6c5c3091b163e4a898c2731d55208e25e8822957b2af45a14a4d948211c45264c39943611c450c4b95819e264e24d8f8a92bb11c461c4941928212dc25f895c92832fdc25d89409267264c5ca8932973344c45cc52f581b2256255acab5097623e2968c3010e354b06550847115594a86600847118654a7e511830512414a3e0af80bb02b94a36185870ca4eb3e1448f4b99973213044a2526d89163e32931cfcb055949861a880410875495670291bd020200841a48048a37b126421a849926b639e260dc75f12b2308a34fcc1b0d3d2f7e747825093c711ec23a8bde90b7216c23d89e2a1fb2d4c2388b4286d70dac19e49a38716268a5d4cba9172612cc5f44feba1fa2a82613d28d16c524c64988fea952b169c2f485e524aa309c54a518186862cea36bd1810dad309e8de8aba983b307426a8c26a4af3e5c5a55139967611fc4414feb9fd624fa4c9cb95128107560ea9386921744e448f48dd92162374180899292170c1c17f890aa4a32a1416c8a22a323248418389a89a974644520489b9a96226a927c2ff15b548fe07e8311009a48e615691e586a20d2471051e38776018c77d80f109320aec8f0c40513f926264c48856a3b70b6c83bd07714f5476669081f103d22e728ced16f096e4a028c6c0632665461e2e782830d1d34861888215056603e47104b9d8622388469082ac929329dc17f898292732e744a484bd12712e7625f84c1173946168bd82db22fb208425f8878a2f723cc25f8a7a926312fc25e8930a2e70b6c4794abda2e6267a4c4c88510620b9c4344987957a261c2b48988957b15b42bb8abc9dbb0c8476e517395aa0b9c59e4edd84fe0c247678edd05e10ac614082b0a2d713044734f63964e130448f40cd85b6220a03cc31302d6068c17b819f019a01e42868f631c21313625984b918990bae13c821302c60baa8aad155151124d68b58935096625528b5c4c1096a2eb28aac2db110d29be5378b1aa283123420084c91a9244f673c8ff4951f130425a8a8ea27744a45415139860e269a89bc9ad05fe2b8a898c4bf097a24d2897c5ad083d44a616d8880957f0b6c55f511b85b2288288ace191b2543fe2588b56a1fb12c455950e7806e069205fc0bf0205438e08d9350a1b7381421950b1860a1f9a79dc4b91e764672855cb2d0af226b2840c471169d2fee1429210913f4cb45fd8481113d41fe70289b6a0c712f45d64be5a27a28624dbce79256126ce4d1830712350636249818c90b72ffc23a8be4858f0b1c42d494b936e11ec4d9493d929624f282cc3d50785412e04a81be97bb3bac05f48a991060b74511489190522244037883a913b22a45ee8479113922a623f8471115124ce25e8932a06715ac1c5917aa05b269c17f8adca03f26a417f8ade9fe7120423a88a8916f3bac858489b916e11ec44d4fed8692388a4c7d2f506020c1c4c74feb89822e4a34fc69f18952f164b589f300de2f12351cf1b05ba1a8a36bc6d717e93f2e07f8fca9fc713247efcc2f086a10cc1a58e78985f) (ReplayFast.packedGroup 6 0x91c2ea8497098603dc21a843b07f2173c19f82ad061e27b43d4827902f61f1c73647a99dee1ea4736502583d639923f3c127081a091c3f382d9223645bc4738a1b07f612fc2389183235a0cfc24d806326ee13141f7838707aa29ac92883c107e615fc4be47e7a2360b6420688e7024e091c0318df30fce25f489a8a6b096a0fcc9284df3892e478484d47e7848e14842b482d9081a239c09384c3092e18043f38df3067e0d340c184c1260137ce16c879101ea039492a88e70bd21754219913507f212d47558e9311ef0c2c54447e78f2203d426180e524aa239c17d83011512283a0bdc6010a420ca2093c40d02f617a430082470baa049c163892f0bfa1c9439188f713da1f9c99e48f7858e17f4392892f11ee2d245a78919255a093c56b48f78bfa1c9435e892f0c02175447b85670d661bb495680cf12b2427a3f3c6b305f64e64485412781ee12643769027018e049c31880c5207518ee30086b30fce459a0bdc40d05b24a04473863b14d60b6450d85e90bfa1c9436a872d0dd2180425d85671c8205ec89a4be78a4218043788719208a0fe4817463b8c76287a544c28b042e273e9268ed2881b091c206887b8366126c3ebc063214d00fe312830d007d1a5e44b87a503d61f5a2b6c1dd0d8110362f48697081a180412385d5166e2d1c94083fb01de0c4415682b30dda09cc0ee8b6513da2d8c29192b6881b1a5c16385e9048e17f439286f10d7a15b443d86010bd226248f58569081a46924c4d16f16720c446f982b28adb17a434b82c70bfa1c9438186f1048e2a244c4856d20ea273c0ee908d26212a262f48697058e17f43928a8910622d22544c2470d2e409430b82fb0bd20b1c2fe87250d7a1c8c16c86010baa3ecc067856d17ce2a22812d16f01de3e4c376939a9ca7493c4d249898d7a21ee06780ef05b228647d98a1a90632c848d78b328d2f091c078869708da394c202806313f91d6e8689221067e1bc436a90450eb51a5e12380f10bd217f439286d50d2e29a419f87bb0eb74a245938b63169240945ab46978932091a2b6d32d081b1bb488d4247a6ce091c42b8247081a11fc53d840d090211e41238a7d15022a0c7978f87067e29e488b8a5514fd091e34b82db1042091c43c84bf10f620c42b69393081a220429086010baa1c5c93d8183077607742088ecf1b4a21a234bc2db048e21ec206846d10620b543ad856d11160eec8ec8311001a44e4701821503ba220483a86ef1d321a5c37192111311091e16d888110f60b6c418840d08da0eec0cd88211106091c1f9915490f7103481e82db10f60eec2ea882110f2220425f8569257a09fc89c915510d21614992888a90f70b6c3ad887b0776103423692bd0b9e47947d6487b85b60eec206875b10fe11d443d92bd26f61bb281ec40d08da0eec0cd82d505b61d6c95e86ed01f2380a749c27527492a8e2d88648921f243c7154a9f83ba41d45414a9da1f240f443c41879216247c4d38f63030e2c9a546d06d1c4e36e2544ca1b142e3e5c50c440d881a2a2454346c19d261b02544c40d151243ac5464a8593062a0453d8a85150612dc99f4093953e2a8c55480931539445e88b8a8ca1d742e412f90ea881b10349a84bdd97ba040a80ccb1f07162cd2442c99f167e2cec94b8ad48d3720c416e897c881b44a42f485fd0e4a1a6c20689ed110a18049ca87852032249234dc69b22514e9613c8a0e8d37103411882db019a4554418886904261a6a9d1c90b13da1e1448f53a1a1ba222a99cd1eb16493f6e4ce82ff15a510368948885077607b47ed8569081a17a42ea85fd0e4a0b6c8c293391d9e4a4c434501984b624a27edc3bb110a07b42f482db257a3b3c140935f1bb621da442c8851fb52bee5308b3e910b0eec9d086010bd222144f682db22524e8c99c939315f640647974afb95f621fa9d1d01900990bae5aa82eb15b54e8644282db257a1bb43ad937b81fe122c701c5c5230e0d7c71049cf8ad2273a442c885150e22149a84be184e60aaa4e7d2af0a421eec0ee833f0731208e25f8822910b48d444285fd139e1c92547d38f269d273e35e86f1246a18042ea83bb151e29ec42b8a7d150a0fec4e785230e324ce41398215257a07744c38fb515052a3e37886010baa033416d852310f221ec1fd8719265609cc43492bd1d9e20c40ee856d1f6a44a220ec26d083923de30085d5167e2da49bd88f705f647aa47bc7230e4a180459f8b69096e2f9c5b94885a46a17f43928885150e0eec91f93390baa1bc454190750ad207747678a7717c229fa47ac3ef1ef21894701833918e51f1654788f50f8a23da442d2350bfa1c9c39285d507760b6c06688850a4644a4300923f10421bc483a8569208a077419f8ecf258a21a438b932b09760fe47bc887ea67b268448c8b470ada029282bce05042e415a99cd1731041433e8678b62a373173c8dc5311a67a45da6c5c27f1b1542c62ed90b0a58f176c9634fd7892e3f5a6f1c47b1bc5004618880109b6311d46d852858ade41c26cbc30b1b2d25862ea8960907b100c41e46558bb6195272fc4b71cbd414e829855ca507175c9424e4d8c1239327ffc5ff1ffd44b62ba92828b43168489651eb896e47aa77ec6011df94aae2b59338a39300ac9554e018c0238026a9d1c91aa5257e260895e920b12cc48246cf8afa1b3a0dac48f0369)) (q (ReplayFast.packedGroup 6 0x134489249b18a4218044d98ad904f21a1a48dc3fd08222b6448d830103051fbe13f8f93249a4a32307c5690c1d13ce2f48b3f09e62d0c3a48fab255a3bb23a8c247024e060412d884f0dd218042f4892f0fde2dcc68987510ace39023f7c247024e060412d86e90afe213c49789b10c0215a429087ef0baa11ec5b492ad16ca427456d8b9f0e2e10446d247ef8ad2000c2f4860f8baa17f4957872503ba1fbc30749b396ba36bc5b047ef8e4a0ff476787ee9363000c30085d516722cfc85e8c4b13821c724cec75f16ad1fbe48d929315b11ba626493688adb0cfc2b6425b8302049c374825b05b229ac88d903912fa239c36c84bf1f0e286212dc1270302091c77d86e9234a17a42ea82d914d6446c8b7903912fa08fc12d86d91d26105c207817a8dfb32c411f92908dd306042bf8127000618042f485d505b229ac88d8521207236bc2c387490c720adc3438f8722de0ff450e46b5891a10049a244f1a0720fbc27844f3a05e2ce2126d1091439060609381810d6a091c126894b09e626ec97f86010baa26c438e86f50fde1ba437e8b27133a1b6459849b1a70e26cc1c59389270e1c044d8890b06863e924a5c4910366131c07783111b8e067c01b815702e6364c19089f48dfb180432c8b5716ee40cc5b746e9967240645a1937f0eb913ce12392ff1259093637e84f3049a18042f482470baa2f04427892d0dd21acc38b871d0e1e1d1437586ff255a4af43f782731ece14840c18eab08222c7c5308b3a8dfb0934279924b178218042ea82d90e2e286450b8a210dd61962279c4f312961d4437e92ad26e91bf64a584f31d2e093462583430cb21bbc74c86e30bd24ab437e85871f5629547af49899f26033c89644f3929609343db84f324e9252e123884f0d691fbe59f8b730cb22cb237ecb6117123f0c5bf46b5a6ee0934279911a8c770f8496a44f3a2de0bae81c913514d60d0c2c38a54849b09340c081271e5e0cfc1238efb25fe0baa1d6c4c10966246a175c2d92602446c47384c1030509360c081271e5e0cfc1238efb25fe1edc882824d24e909968838a26849b0b645138fa5071644d20c0c24703020934132863b239e45c417583ad164a1bf459b43ad83020bac126917104ca473c123863b0c02175423d86b30e3a2c7c38786ff1a26148457d818285d709348b88265239e091c09381810c760eb448e89a50c02175430c92810d423bdc17543ada2e211b430085d505b2186438e86730d6a0eb407b93691f1a18c43f79238875b45c44738a1712fa01bc1d6833f030628821d6c46d1f1a033c50e8189071613cc1d6463b931e45dc974847b1dee4e22132c181049a02dc12381271df609944a5863b166e2c9425e82650dfb18042ea87170dd61964689463b8c02175423d8b8f163e03bc25c87170dd62622132d39b08f6394a126cde504ca30dc0938003030218042f485d5239e37a41268d130c7615a4290818324f61c3c38e871703ba1bfc15582730dfa104458f8afb95f62cea6f4ca89048d37961328c370302091c5448c4b08f64ab484e4c4ba55a427a544c0f70dd9099661b91cf04ca0b64980911b143a0e2c3ae8a230b0a29aa132cc3724ea30dc0c0895b08f6431c3db8127000611b412382d90f22018c42682650e1e2a247be8f8d0cce056c3168349209635646ff80a704b12a260318c4b141e1e44200906700062a248de802108620d7c1c3929f07c2166c5134c4b85fa432a132c703143a0e2c1324c37848e213c12381271df62e3c0c04be784e64cca5c7d28108f645ba396ce410e5a2e3a4add0df143d1cb62ea86b323d612f459241818c0217a412381810e5a27b44ad8b63164e12e4720932d1215256e2f4895b239e1ba49c3898f25d24abc6f181dd271203dc6c9495b8bd24c34957472d8bd21cb48e786e90e5a049c0c0824712b61d46956875092b717a42fe8725255e07744ad8ecf26f1256e246895a8e5b06044278246830306042f49281223645bc32e93008303049c2f482471df6473c0c086e98c0217542fe8e410e4a18ec8af4181848e049c77d85e90f6e17f4392872d0d4a1ba416c9281226a239c513838b09f206047334be183663792547cc0508e230da4adc30f0baa03dc5f08be684cb43cc1328e148feb130c24b80f70fea06cc18881a5033e1a5c01b8ef29203312c25a895a8fcf1fd407b883d23723eba3d4c3ef092e130c21d80f501e2018c1c3884507aa3c7a3d0c0f10616490c5448e78881b12c448d4127881a18042f487e70f52049c5a4891f16720fec23884bf16de2dcc2b387a11c8209cc95e890a883b1af42ea83fb12b21c640678de8824f1ea43f38127081a17a412385d5083a434448087250bfa11c448c89a1169e12fc1f98b4a920314842b48601151e426c1fd82fb06124cac3c28900a1a314842b485e90baa2ccc59f899f16760fcc2c2892d0936018c1f790d10df61c9429f85410bfa0d5c22082b9070e0cfc0bd50d18de21c0c83a91a11109107629085690c02091c2ea830f083a426c39285fd08e2246495692bd097e253413993310305426e2b486010de2183c83a83fb03ba4d3c767894c883b0c3c29085690baa2cfc0f68b3b0b0a018c84d86fb0e1e150420e859ca1372304307c5210c021bc438c907504e6183a81ec3d5070d40be59f89c19b5e2d0a460c9c111811ea63f381270bd2) (q (ReplayFast.packedGroup 6 0x148418782ab04e629ec3c284110bf6191220ec1850baa15a4300871d0dea0674093849e830b00b4123818505d60674093841d09e24e44956938c883b00b4093824705f629ec53c841d271a26241fe8a7e883b12440d984c701de05640cf8f9302e50616175819d0c02049c12385d5246a06145568aa125820fec2fe8abb0e4a148c38c841d04e607b47d789872722370a0c2c18505d648d40ce8601024e15a42798e4114f611c453e44f3a46a00b409382470baa0bec2788a7b14fa426c8ac4185824e2a0c093818505d648d40ce802d0c02091c2ea84f30e3a1bd424f44f385f602c49c68a7b1f2629f453c80cf07f644b2058c1b3098e03bc846819f03ba3f2405892ae89e32f8411f894885d70b5c2908569033a45bc0168601024e091c2ea82eb260213cc24884f103061acc19f86fb07de018c92883870bca19848c944f1805a131416b81270ea21bf42bf808509e229aa279c5690c0229f42f384711c8221ec3a842eb85d60b5a24fca790cb229ea0cec02d048e067407b92ff00c637ca0cec02d048e049c16b819d2602049c123802d23c61d44261849703060cfc79783ef0f52018c1ccc3870afe0f541e0419d85ae478c3a884970baa060c19f8f2f1f5a29f41fc91351d5e136481c402d805a049c123849f033a13cc3ad419d8732049c2b3819d0d69159e24f8399005a049c12386e901ee48d441e87e7156a1dd495791b91b55127e1cc802d024e091c8ce928109764a2447943998c02159c1cc8127093e1d6c54246b5824e29ea1ccc1271502091c093802d0732159c35a8a7b061e11ec54187858c0215a493d8e4103ba169c15980cf26b91ad653d8a8108f62a0c35a938d1d9e3e4c0ee8a9f019e400a35ac30f010a03bc2668faf03463e4c7e645678732159c016449f893e4e421ccc6b50c020b5c940916f0ad21e1435a8b8f005a049c1cc87252092494235ac02d024e4a0435a847511091ad616b8569005a049c3008247121e060c720833f0bce1ad453e490f805a049c1cc87250bfa179c442cf8714f90e6638186f10c2a2a0c9888521208a41d419f81dd07321d423c2d1eb0bca49423adca8108f629ea3a8ca05060a23ca016c127005a1a768fa8a90805b049c016869c82e32a54720402d824e091c01681710ea23bdc54486010baa061438e86ff14f22a0c4c18a771bea29fa3a8c69d1dee4e3234eca8114f22a0c6f18a7a82e3049c0b88246893f02dc4a4417194f205c454141858ad215ac549402d824e180412385d514f200b45418a0502e223cc182871d0dfe29fc1c5911721e505c65408de314f63bec53e923508ea1d6a093c12716e205c44f68185093e26ac123869d09e62cf43a8937d1246221458b8ae10f0a1d145bc8b81170a0c5c870488589e62cf425f85d504fe0c245c08b850bfe4d4c37582ab03ba1f367da8b788ea3049c1238171093e06142798b3d098a08fc0d980ef0622067c0b08bed024e2b8458b8171271626ac2ea86190d4247b45c2469d824e2dc424f817113da26ac2f48b670d3a2cf425b847b0bfa1c947868ae1016e4df43a8469d824e2dc40b889ed030a127c2b3c24709e703dc1d24185824e2cac24f81710bd2091c2ea818509e62cf425e83431bb611c45a6894b26fa2de42b39071162e3b1a2b3cecf03ba48ac764452b8e4a1c9c378928289e7049c3e68e6d048d06164d585e90baa2d9c25c865d167a03dc77b938b162e2b8430c871d1c8219cc37a8475121e2d34491866716b601bc0b1818482e3049c2b3849f0a5613cc12385d50f9a248c5b88b85110a2b8434e8b3d097e2e0488581708d3b03dc24b92b10d3a002c617469d81ee125c958883d204a30ba295c127093e159c27985e9048e17545b88b670d3a221458b8ae112362cf423d91eb0bfa1c945ad86bd0a55246e3e680f71acd2216956849e8ea311ec8f58d951b791a76956936c8d0f13448db456789e6049c4918b2b0982091c5b885670d0e127c97f8b3d06864ab45bc8b1726da2e7c5c046978a6216c421246878ace049c5958b710aea13cc49184c10f9a091c5a6849f0d0e2cf41a18f9916f11a1e187849701ee1a5a2b3c12716562dc42f4824716ce197459e8a89093d13ce123884f093f049c24f439b88e2376a12dc3fb1cbd0606034806504ad049e2798247024e060412d86e90c0217a42b387510d0e1a741cd8b7327461d147b3439b898a091c248898f13da2214317862507de146c28881b709ba0e342a28087001a0e6a442c40d0a4218042ea927b1c82077448d913105551a7655e869d11091d462b384f313da091c093818104b61ba430085e9125e1a1c4c787511c8232dc47d83f30fdf2d9423d8b3a8ea32ce48f58b628d0f096c13f83090ace13cc307c2ab1f26493476f456784b6049c12380ef0622159c248926f1dc5159e12d83110302133412380ef246e13cc09380b71f5e173414191d9099a124c031834706be0e1c93490311d3513ce12381270302096c427857f00061ba42ea84f30c1e2dcc48f8b770ace12fc9568587264a2b72307c24704b6049c0c086e9000615fc42784f30c1e103625f840c8c1f096c1238181024e000c427857f0ea217a437484f307de1fbc4dd85210c021754307891b13621a1c37a89b2937709cc95e49b38a4213142bf80030c0241d482281dd067e0aac1e085cf04e617141c48ed90292) (ReplayFast.packedGroup 6 0x22ee4dc923511762702561cbdf041924d610f855e90a731b45688853183120264dc9273126a3b244044abf97a630544ba8c8f206a311245dc5fd1c821c9437888ba95772aec46a41bb87de16040dd4abd913a2a1a55dc7290bde3d3a55cc54d0e5124ce6248bd71926306481a8978922324c45cc893325ae24e20d6c911105626ac4598865114206b4439485392f2214c58e4ab5891e380a559cc6d17ae324c93c8c18955b08241c34909919211223b9c6dd12c23c9c31e87450de21af4359877305fe2c6246ec52509fe3b342cb48bd872208da45dc9091fc2237245cc8bd117622fc89088b88ac714942b14a918de23f82372c38907221b9463e8c15191e2f4c6348ca506864402372ca8913ba13e437286f10d7a1dca4eecbd7175e27745cd4a8997fa2eec638842718e91dce54387731fc223123b9ca871fc2316c6388773180520b65cb9143115e05c439287230de21af474c882d15122a444f982ff161520b6416896905fe3ed4586447d9196302c23e8c749553199446a496da70623424b4cc010ebe31623e9c9610bfe1f4c87092d70e8a31c405289688fa725b44658c0b18c20c1c3e94aa392ea32646348ca518fa0c1c2f58f00940324bc56388af0e4a1c8c37886bd1d3228045448a9595222a546024a918ade2a8a544cac722422a442b9856f13d5280645787250de22b1c5448a93192215dc5004a898d7a24bc2ff87150e82160c268846b0b82156c1c4882d151239048e38abf11bd2a965e98c8f1932109c60a4aa39fc214cc5518c0c953f0d0c60a4a958ebe3172549cc9b1f6a3242548d121012619243af85b10a66315a049c09317ee4aa45f54a89860e4cec3af89548c47227c46843818c461884799838106f60f2a543cc610ebe302a542c8ff21ba181458549b9a15615cc2b8856f137108e611c89ec93ab27546494a61a28624bc93988ff105d08e62b282390d91134e60e8c6309a630fa4b2cc1d18ed238e46f883e905f25d460a8c69163223441938c7c8efb15942af89ec8dbb15cc2bb8c8e8d9320bc46f881c8beb314c924937309a63122173cb1713da0b9c48891d30b6a238c2fa86c90b390b9e58b88af0dba1c94356877d0d3242e44b284bb05cd17d64ba8c4511a22b3458c8c7d0bea31a24b3c9ff193e2c6463e8acd182a402c65248378b8a173c7b0482f8e2220b42b789d913c227cc4e2911913e120b650089e5139227744ed481d905a20744178839106e035c42148df8ae615dc46147118ae615dc4b38c6f160e30041938c588dbb39a493988df21b2237234ec721115914fe36e91d10d3a47343c793650a7d07ce8a181f3122226c4364859f047a334c924937318a635da364c70f0e22471c3648c351926316c5608ee7118907ce4578e690e5649cc48488dd060e0bfc32383e70b12244a0f5cd2103d607cc5ce4a498b8a173c270846a93eb2ae463e8c7b19024b2c63844fd9e5a13f24eec4d518a924465618f9d122127564b48c5b16124b44560494b99462b2c46f90f7129526264c48aca93831b749398e40829b11ac0a6846082273cb495a811e816b02d408949bb9e324c6a4d9d0512691261e48d806b065a261a4c4cb171946322c4b98b151312319a4d8c8d11132334a4d5c8ab1166136446a48e3a3a621044ee898d1332279c4ea85f511c526262eb92d0930f38849314985a43610da1e4c4c90791257e03583912611157e6ce855c89ff15742af806b0d0506ee27f81ba8583257c16082bd1bd9257e6f08e44929725cc6088b15035a319a4a4c3011ea5251600e800d020524ee7c482b29247292483a491b808601141594899988a31a426c8ca4911b223444c490f8b9a0cf2486c82b10ca4c9443948f591aa32040d48978821f22f40878ab88427084c4e548eb897e12c44ab48e992d22c245608bd918b522666158c7f09b22262446cc1f18a22262442c0ab07ed21ee15582ad00823aea429c3011b7d209625f860506024d723fac90d0565109e28f84268fcf2234260882508f224ea3e2cbef096a25123d4d06323b914fe6268bab095e2ed2291c5230b1a46c4221853e8eb71d6c59c439980c60fbc1cc4785925212d45b04775974211c45c9475b88e22d221d6c3ad164612d448a46fd8dfa23ac25888e88dfb12fc25a8a3e8dd3214c48b46b5a69a2cca330d0ff167116861a688f482c7247c0b18b568acf168472044f1964a0d0c59b449f8bce11d4720441da2ca046c2fb828524ca0bdc0fc93191cae0632093cb8d090211fc59b402d824e00b45434247834e257a0c2c0cf0c9102c69ce8a04805b00b40938247030a107424f8feb005a10740c282470162049c24f917b092203bc18884f1129608fc77144f197c241da058c247024e00b40c2841d093e45ec1238127005a061420e849f1fd61074188802d048e48d4058449f895a184c30b85d5092e03dc21d833f093e2acc82286eb074a1f1224fd2ff111e1fd220ec185024e091c20e849f22de12c489a449f9df623cc2608f87260110760c2802d024e091c20e916f097e21ec479441da3c60bae47984b52269067653c84c111e506160938a83005a091c175819d0c02049c2b48521030a060c93d833f03ba107424f84f1032e09cc56384f38baa4cc4720419785560abc317862501e637740cb8a3c89e3261455486d91549127e93d81dd030617542b486010e3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb046d188b9157e0c743d2898f093a1da441b84d102da1cc4557879f105623440bb83c4847307744c7886b1b460c743d28abf0d92217c153887b04720b02364c9bf0c46209c46f82e70a3e4b5c57d84bb117d0b9e81188ca8473033c55f831d1b461e944c7863f0bbe11b442c86c9010e025410f859704721ecc25682e70f3d08e606782388f672bec47f851f11951b2655f8379093a0dc41bf846d02060304067831d1b461e944c7863f12c2177c42c83c3071220743d98f610af61cfc2688a01095a1b2455d481d88da1784497881d0d9229847fd87d311a9216649589b910b222544658427114121ae0de886b055a313c141811e90d706f406782a710f633cc236869c8efb175c8678cf68edb21bc43a886d0c2221aa3abcb531afe2d0a297cb4f0a5e17fc3028b1a8a5f35fc59f42c5837624ec15982ab0fea0b1402e85c90eae1db44448ecf063a368c3d292c50c7e00b4563913b0afa3f5425681271c6239c42978e408edb0acc0de8b0c8eaf06ec49d82b300760aac162805d1d9e06f4236849d0efa20dc26887571d9e0c745838cf10eda00b41368d6c8f5b15c42b78bc28f4b06f42ff930519f11df67bb82b28edb01dc6838cf1261e25dc45784bf0e4a1cac35e86470ff62d741f3824f0b122bfa162c05d00763b3c18e85c50b9e033c0de8f77058a1da46798da315c20f6c2234769837a11b424e883709a21a743abcda30e9f2224398c74111151c2e76889968d3b263c18e8b07045b01dc67e8d0719e215dc4bb84bf03e7338c2b341bb83e607a40f8822d085a21440dd442d9c0a2ada0ddc22d092a1d840f981f103da07a4104849503ba0a9c21692f70bf206ec679869d1c0a138c016876c8d3b12542618433156e0dd404b8a5289c7172c4648e048377177c1d581bb0f4a02440dc41bb892a3eb42e385cb1c0a49f446481bb070d10b624a8f8708023cbc55b833f06ce024416187ab10124d0c83981b919e617844648da30ed21dba1b2c51f15f508b60f98209045a07cc0f881ed03d20d9415680eb13b203ac0de831d131e1d3c7e58e051a920d247c189b92696042c8a1842d0246137c6798da3103a3c6c3d691c71ce6382c70e8d871bde1d14982802b0e161cc2216c349086618b46a4835f070e4d0c2e0821f067a2704935436584fe0a9c3a791e5130908b61c28365055a10a4075848b03e608b4428860903e207b42ef85f90ba21a0c76e422d89160d94156842d085203ac23681f30e9e07b44c7831d055a4c0c31f81bd03e207742ef85f90d3a1cfc8a184df005a46ac4c485b519e226c48e98675045a138a34ecd110c663ab42e8436584fe0d948f2837b0e9d0d960f981ed04fe122c1418123054e173c0de921d20f612b48a189b9131e11b41c28c4f0ead07ce155903b0b9e171414081f30efa1a742618f79156e024404b88d303724cbc28d84e506ca1a3a34ec2b305563b3c07f81f3114a4c0c3be85cf1e221a746c1837d04163adc219469d837a173c788831d05021d3c67991e51b464b14414934b1e36271434e88888efb0aac14085cf0efa3de455b809106fa265a3bec2ab03e60acc3be85cf1e22171414089b9112522962e285cf1c060b0c1ed4893837a3c44767898f063a080c1b9837d0706082c9a1934b2606137c41084ef10c2043c456869d11222292087c4df185a17d40878dee912311e45a348619c8a097473548219b4633c4430847905b61204555477d837a173c78880ff011e3b3c18e874f1c062c3408584df1e36368c7058e1d1b6a05e4410474f863a1d3a0f9c2ab05661254245842d260607cc0de8ecf063a172431f8fd51bee15942be802d19e247441c285910b6a2c1c6a1853f921a23520f9c38503e5138e0de90cf18e2324c61a8cf722ad07ce159848b260610bc24a82ab0502173407f8ecf0a7e02442718fcb043e1df423682810b9a173c767837103f60cf4106838904da07ca29fc2ab0502265a173c73f005907ce4c781bd063a0b9c4e1853f10c207cc583881c90cf09fc7c98f490e19218e062811e90c3450c67883ad1cd1217e431886110be4b5c43348719822076457b4829912615c42ba88c28f9f15bc2ba8a9717aa0c5c57647b38bbe3e2408182a701823bac68885d08e7f181c39f47ada2862244453882910e2231c4588cd91ea51d8e1cf8b2e8ec31f3c15647598eb237b40988d848eb304d40a38d728eaf39a4444474f8586025c0de84e10e9e2c1c6698df90f5a3fdc3d9474f8eae1d8c3b787590e9e035c3b04691858601940338c4f1b461a443a741419b0a050470d4b25805a4744439886504f22c560168da3108221cc46288cf0bae0762586cf7719e52c1e5838141025e35ca583cdd9026235ea4e1c27f1c42491c4e14afb8bae454a570cf5b10412afe462912910bd2786303834b1e861a0243ec87d09aa21fa42bc2c110ad276e6d189c493b305b438649c9a2e6249a4e2c4df1e363a1a4cbc2711ddd22ae83a8fe1192912a6467882b115622cc43988c5112a12a44204991a3864d72470c363070d236e4ff8abf11a10c9e2b9856f107626444e289d913c20c9c46d47118e22237a41fc83f11c2265c4e489e5064e276a4e1c5cd117a388249ec6030c0a2bf240fd27b1d9242547da8343180d1fe649e885b0dae270c18385ff1d951fce1a1881e8fd31fa43f9880508de1fe24e0c5250abd) (ReplayFast.packedGroup 6 0xba40bb814d03e207a44af857b02f2173429282ad1c72038c1adc06911b909e60168b7c83b32c245608c8b04f20762174c14d01920774174898f19e213b43c9896113aa24ac38b86eb0cea2a8c7658fe121250ba60bb8063029a07c40f4850b075603240a689b9063a3e0c17481d3131e0d6c689892b02e10d6e064814d02ee018c4dc850b063a3e0c17481d3125607744c7835b12c21c7c74c87170dd63ed45b2847b01250d6e0e98961125626e438b87271b6636141e2904926e210f41af864b06b639da285c31d029a3e0c17480c902ee263c2368493078b48d40e9892b13723902174c0c9125605340ee898f05d10eae71c8a0725290ba65808d0705d217fc3028b4315e2378c58242e99a0e258438b86eb1f6a4c3a0e9c5ff0c0a33744898af100de266a0bcc21f046d054e9798acf1ff505360bb82b30556054c0e980c9131e0c740bc814d0f3e33c4174896683a7018c8fc8f21041a074c0ae42e98f2625848d586b30e8a0aac14082250b6a16447198e5d1b6e465c11990e113ed05360bc8cf101921e7c0bb896102a60aac2e685c50b92173c15980f3131e0c74082808f1372053426f85f51d0e2ae46da89e917ae01bc4bc4179819205dc4b08153055617342e285c90b9e0acc07980cf131e00b4082892b011e26e40bc82e9058e053603182ab050217342e285cf056603cc464870b26120d7c0a642e9a286263c4dc87170d7e0c746d982e912d22f142f1858b1b810ba68a182e91b921d7c1a18b2285d3450c53d85e91c8105e60bc8ce719c905e68a189610d661c94824930e82a70aac0bb82b301e6033c064846d02a6124c0bc41bba016322a0bcc5cd0b8a09cc2e485cf131e25841d5879f19e21e4c0bc810523562644174417999e21e4c3cf8961131e0c7404789b90c321a840dd85f509be36d455c8e1d02f225e21d5c5cd0b8a17242e7898f005a48d4082892b1372450c72041d9961207644f842e990e2272a0ddc2e915c904162ef895f0af62a6a064c98f063a05dc07b92fd055a07a414181bb19e204149aa883d1f06474427680c9075612341a48984875717d426f8d3f1c1637446da817d129e25e48a48956820b281c08241bb82ee03dc97e81e9005a126415685cd0b8a17242e785df086a26143168987153505de0dd81771d9e07c443341ad8bfe3fec1e2417782ee06ec0d692bd03da1bb43fa893b128a258401d805d10920eac96288290a161e4c439886511aa20ac38d88b28a172124016857d0eae0b5441492c5125a4e821d5c177037606b40f687f50dda24ec01d884900ba251495e831d0a1a33c433693030eb22c1c1d5850b072a1d8a336c283091e047c3ac450d82ee06ec0d681ed0fea1bb449d803b109201744a280cf257a0c74016857d0eae4c0c28687591a0e24b416a866c8a1b05dc0d686ed257a06ec0f687f5128a24ec02e803b109200b42be87572606172418e8505160e24b441a45058a1a14147ea483582ee06b4016857d257a11b437681bb03da1fd44a2893b00ba00ec4248757019e341c336c7cf00ee19b4987909f084e4dd23abc5cd0b8a123c8c38361058b4acc9a441ad835a0b143ab48239046461445084bf1055208e4c7888905aa221c9798abe8eaf368c0ee8381870214be46888cb262623121c0c85f22aa033655f80cd25ae222a162c1ad03ba0c740dd82c50a5e208c1c0802d139212fc5a04381908620d4256884302ee06ec2ef886b0cf61cfc1c0875690d706ec8c24823837606b40ee82c50a5e25844c78823005a46ac91686b30e8a0b54916886b10da15347d58c4312e635fc608486d988a30546bf897490d7312460c8d7f12f1210e0628122904f15346e04823837605dc18e81ad058a07740f8852f104625844c78209104e069c08991a90eb211b41bc883910861e4c33a893311b615346e088638b122df2421d2351ff62a12411c1f10bbe26e426290170e7e270c43d82090eaf209c28687588a5f263c03b8cfd1a0e33c42bb82d50a5e183425f8eed0ead14be979852e858b06ec0d681f103ba0c740bb848f058a208c41ac2090eb104d601685910b6a3a2409a8df0904725844c7807719fa341c678930f0aee17947da86f505b6461438e8a7b0b5a3cf2158c823119d06b60dd82b122fa06b2411c87311a221047dd88d48fcf208c49c867b0fce1d020d6c2ab03761fd40bb82b3127600ec1588273162a20e44dc88351b46263c8a181ad05aa39a241ac2b11b4606ec15587f512c224ec159803b04e6263c0bb848f1eee4bac268914322fa2c5441c89b90d661d14903888a856306ec158893b00ba20cc159803b0fea0c740bb883526062c1c4c7807719fa341c6788577005a20e4496866c90730fbc2bd8eb88cdb33c491a866d0bfe16b479e8b428cdb19b473448359276017415882b3091e3ddc67988338a0e3bba308c61110851df60de877c8127024c6064611906620e4308883490b30c1c493483786862d02413c863160d207623f90231136120444f92d717fd1ece4e481a983522daa332c6dd0f3e11f43328c2512d91da616089951c351cc6678897708fe263c03b8cfd1a0e33c44bb8577097e1b2606a81f2858b21ec16180c51c06048a0bbc2c503e207b40f481bb041207fc4338176878b338c60242398aee15bc4d6417783ba0c744c7886b1b46217c3d28abf0d9208e41568283023e)) (q (ReplayFast.packedGroup 6 0x1c9435e8ac70ebe113c6ed8a8318b2315c57e936518b9113e5d68bab22422ec2049cb3f012644845a143ab8d7a341c4bb91af0ebe2c8a155c077065a06540268b9722860c744dc844f05563ebc846827303fe2ab423684930756137c1cb85f51c8e09a47454397958e22bc7208725205a4e6c8d78fda855701dc0ca844f065a26e40268b972286003400c831d072e2ab41c382ab040609cc701844707563b5a227c3930a4a007400f8fa707ee24d405589ba872f01dc286832d009a127423689b9172e0e4c1c485250c0e177c10a82ad072e113c0ee80cf0bc2167c41685c9034e1b92286c077065a013424e8393003a047c52443dd8fda48a20cac19507ba165a199c06b066647620ddcb0919262b044f88c03037631c220ac71d1b923ff437a841488fb15ec26692a7168a0cbe8ec85250423491c45e419580ee065426685df0c7e1cfc2c841eb812a165a0cdc5cf0b9a066a0cac077032a07ac7d785cf0b8a423414180ef041227f47a2846083d701dc0ca8faf0b9a173c29683790b22066e19e88c923b1065610892bd0b9a173c2c5852d00ee06541be820b067a16444a981ea832b18fc0cd92bd0b9e0a0c2e2868f088e1bb49818229063a344433683750b2215f47ea8195033233cc6d185f2842314b403b8591042201741be82090556173c2e68281067a23245ce4211937201dc2c5819b12c214b42c1866d067e3dcc48d8355065e0cc410881dd040e07fc286844719f61a3c2f081270f2648cc4b68aa908fa370496b902c8a1b07744dc831d10c2341c67885391d4a22ba108c59100ee066c18e8d110bbe0acc15580cf04e617148c3811f1536111c754850d1cb61d6430882110ed914364b08d0719e225dc286930f1b1a48d41fd8d9e8cdb35c41c3458b80ee19b42c591d88cdb025c2cb458b8a5a01dc2c88525247e12741bc92688757341c678897707562b1c2c5425784ae06647ea450d8a1a2d4a2cfcb010b3d17a63b986748b932e5c4dc846d03ba0c741c2859f105a2c1c297459f9a0e33c44bb84590b17376c7ed43978676181c1cb452d87b2165a286ca7d062e2b5a269c3ef07850f7e1f7834715590f1660b90f518250ba602f81b702b9093e2ff925a83c7134c4b241c5982e4bcc60241ad8bfa05dc39286bd1836305c2b989cc82ef06b472041698c062d8203bc17700ee21446c5801d04fe27620a6cbfd182a0f8c5cd40c995ea2fd449f8c0517d2035c55040898bae427c0c18c072222303a03bc0c9257a17240f68177029a071403b8ef5098a234c984806309360fbc1a3838706be0e6203bc0c903da08a418e817702520a440318077005a33c40f1407782ee071403180c903da4bf44b086ed019e4af42e685c504e617242e78229063a05342ef857d0fe2133c984810b00ee3a3c106826d011224b41ae83c502d20cfc19689b30ab60f7c2c1912516fa2dd48a1830120e20ba437b91c3222505a6747849b02520e1c19e83e109f6164c8928ed70bd2450c4b08c851d2222640b487ad0b3e16244ea870f12f2093c58e43c586ba450c24d8961063a04a41e2833f065a26cc1ba855b07be160c89285f30a5a162c41387170a1a2a3c37590708be736cc7408e7d1a4a36121aec33306b90f16747849b09ce0c740948387067a0f8427d8593224a3b5c1e285e99c7a09a473a43c5863a162c296914312c214347488fa12542147c1e2458b82f21dd42b892a08a5b427c238894c878b2b1c8a1831d082213cc1e241699b1239ec22181688a1b2d2c2388b3a85d3427c17443018ade15d45e94077a286258413980771a0e33c43e7892d12ee4c3c56383ab0a3e4dd4180834315b20ff419444cf8d7209420e2c177029a0324267857f0fe24c2495e81ed04520c74094829100c60d1c286802d0b2233c42da8e331cea362401a81c48a1b0d1c2e685cf12be0cf41aec35d2691133e0bb80c903da08a418e81290522133c0168cf100c6078e2da85911c6636240e3c029038b015c326867f03c607140e38e491d1e3972267c177019215f40f692fd257a172431f84cf1fa90ba64138c1882f315bc2ba8b2c82e300b467881d8819305dc0648171020a0ba40bc450b80ee12fc4bb42798a3e301a0bcc9ed162e00b44c789610b6a33c426d86b30e8a09e47f28b8a820b05344af9017020a4c240f4852502f1136e4758bf1096a251a206c40d0dd105c618e8177029a023c0b88d0703a6032417489311372263c4b0871f1d3212865bb8b7321c22dba0b8c17701920ba4496817089072c5c01685d70b6a33c438b871f0dd63a6413c8fe51946306432c8bd682e326e40bb814d011e0324174898f063a05c40ee845903a610462eb87170dd63b2457d8fb50b4a16cc8498e4108222cea22cd30f0a3e450c57d4171819205dc2eb89b905d2263c15982ab019e09cc14091430e2e1c7c37586bf1d320eac0b884590d2e10462088343090636645944483979a424c2f98a9888b3263c8a180630756175c38f8e991686481c2688ed5132d0f162eb852d006a3aac21f84830d9a1b4436f865100ae35e425084da82e305c45438aa521c230643af8c6c8757175c38b86eb19e24c3c4bb8ac70a3e13cc83842e9892e03dc3b0414d83e21162082c60705660aac07985cf0b8a173408240c98192263c0a681dd12c20ba4016922d0f3e33c40ec92b90e2e1bac83a894a85d3) (ReplayFast.packedGroup 6 0x2ad424792bd1d1208941588135028a044c70f408b8e761ce2025cdf10262362201ec077032a0ab407e80e7042a07c47d792bd006200f4091804b23b201ac80b83550115012e7d785f901fa08544b080cf03ba4af430385df0e660cec23e91431372012c19b8bf30cea08f439a871d0d861bd45ba80b91f6a227205ccb871fc22a1a045c0cf009626e40ee831d041207fc0458759066614ba045c0cf00960c74236837f01722c1c0c9808a8173012c297885f033203343d4408b9372450c1cf8fdb01162fcc5d18cdf1735022e8ed8198807b01dc0ca82ad01fa033c10a81dd1f5e0c7401884c7007a476403380650586405c46481a10b96170427e848f0096022c1b9875881171dac3b7876725ae1d92025ccf1158e066a01ec077032a0ab407e80e7019e08547d792bd0c0e00c42ef84070a4a17442f0848f06be0b9c0cd803d155a0cb403b80310c0e065495e82151f5e0ab4073803d087a07c40ee8543063a131c10481ff0116156c310851b023e062c3ac885f00963602045c43d098e07ac04581e308c61d64362885f1e3202e4025caaf00961f0435786b10cc6194c98580591ae500f626385df007a078c2318501137613ea0f1c0c3022606820cdccf112ee368c23f81e2832b00c403b82a7032a01dc2e688c923b200c4263800d03da066a0fdc2db14f1066e2e68077119247640fd857d06ba00c41738e2b0566033c153831d05820e141be820b0406066c355859305da33c41cb42ed863a2b1c16a81e31dad0b062e68077119247640fd857d0c0e00c41738e2b0566033c14182a7024609cc18e82c119e222243ac8505160d0b062be8123001a232418e84c7158e0b5445781e305821c942c186990ab613fc1c9820f1d1e0834704824303422c1c0b082ed10d10b0656388af03c61c5439283af16a61af44ac8b4283f701dc01885cd119247641738e2b054e0c74160833719e207ec1c28203072f0b5476b41fb80ee38ac01885cd1192476417382a7066e2fcc67889b912c20a0c091831d03f611b42a38759047a26ac55d41fb80ee00c41538e2b0566033c2e688c923b20b9c1608337154a0a0c091828103f60c745be8a8b11122e2c5a8858922050cde4dc82d52286492c1cb42c180ee00c42e688c923b20b9c7158283054e048c0068281063a07ac0458271132e0e141be83730406066c6b5833705aa0b046d3898c866f26e4199c2d522860c741cb82c120ed0a9e03b85cd119247640068031098e07b484680770062173446491d9001a2ad20f6c2a703da0a0c4e18f1920010b9e1a3857b07220fbc65742ab98da12c460c423d85fe2b9210fc8cf10e6231446a8f031081078e2fe83ab0e4906ee2ca81ba832b131c077908d03660ef20a6c88d03c64b5c34f403180623b3c0ff820900ee09fc7c98faf248a053424e844706423ddc179818b19e6215a0a6c0311d9e214413f8077248a3ebc7c991d9257a02dc292814d211208240ff82071eee07741af8407032a0aac19e8463067e3b440e0832119e6215c1738623024e08f446a9347118906562ef827f0c1202dc29284070ba217845cb835f13723ddc06783890726422c231846d06fe065418a821f156622bc39286f10d7a2a545494235933a2ce210fc21f046a1d0462a8b5e846b21f473082db23a9087e59f8b4122422cea0cac27f10a20bcc04d818f031602ba0c8c88d03c63f8434f414d806201dc13f92bd016e3e4c13f86090bbe18fc19082f305e206442a88632806301dc0ca803123b201a4003801502ce0f7431684ad099a1fc427f802d029906ee034831d102e1e343d8881b103233c47dd414d8f16001c034831d0b6a33c41aa880b12c22c5c73a8e5d2126465c10985eb06863f6c6e04093961e27dc64a8c9d18ea402c562404d83063252018c093068e087c0498077003e0654844814d248e00b418e804d13da06ec31f85b512ce351c72e8771232e08d41af8030846b153431c87450e921bc432388ab0b3a0774115908d137e12747444031a11216d473d92471cba465c73a804d03762c5c21e8031089e49a410a8faf055a47c40ee80cf08da17a2018c3b307723c9c31e8e851b6e1d140188235238d084e608821315ed0cae9bf83c4843f06540499089005a33c20a6c1ed26bd024e03b80930656013419b8333032a0c741af837106da087c0168cf10b6a39d47428e89029a106c22380ef1ba50c8e89b938b0b0a407a10fc01f043d076615e8fb081270c8c03b8093005a065418e923f19e216d473d8e7f03b20cfc1be837906ea36247448e85028e053402c864b0d521f04237844313e9076601685b519e22584919801f063a113c73a92bd042a3214112896703b2077472e92d7232d113e2e7890e86470cb403b8195012600b4678804d07120c8c00f831d0b6a39ec73a844f257a07b442785c51c6600d42868e89230e111a286c385093a362421e9060889f00b467885b512c248cc5e8831d044a259c0ec8e5d0906465c729938b20862d7a049c01f032a1494049821f8ab6158c2be821e84d337141348dd2855748fc292837924d2066c7d7849c84af1eb41808c8e833326e48a18396812701dc19681950c7e01341c983890c0e0c7415581ed0dda15f412b80cf1faa3a3c0cc825904163fa41c3846d012633c45528a8913ba0f8c72182691d09024e45787250e463a641d58093115e))) (q (q (ReplayFast.packedGroup 6 0x7ec0918f330225048e018808f0c620aa405f800502460c44184831d061e0aa424d8f8b0e860bec31781dd03f6044e6ee8112824700c417d830906220c3c04781dd0c620aa405f81fb011600c4318830906220c3c002808f055202fc17d81230c4a18bc6ee87432389048e0ee81fb063a3e0c089c9b903a6258448886b30e8a1044250410b891e022e092808a811f047c0028031062218c4312808f00c601841c28383018706e428d408f80620a94002862f061e0c4418486310c4a0bec0618113011e038c0798197066e007c29380af072a4d22047c31d26064b7c419810b011e146c67983ef1b46023416a8ae0811f4c0c4b080cf063a11b41bf822d0a2e2c1c268808f007637744dc8122811f13440478ddd1baa021a047c9611372023c091c1d30fce39a455d4113806200141878311061218c4317849501fe03ac7d683370b96100c05793490376078c1ca40c380620a94002830f06220c2431886250c5e3cbc24780c301c603cc0cb8337003e149c05782c48187123c96f8833126a146c2e585c106da4d0a049cdcf025627246f680c31b21022e0ee831d0116208a002c03106120c7418783110c620bec002802d0b2227b40ca85b519e2350c01e9225029a0c240168cf1063a0c3c18880eb01ee048c0de8df11c3e4c14097854d043d00f60168cf1162e1e7c01e86b301261d147f282b28097489407b804b119623542f5821e800b00c4184831d061e0c443188005017e04dc0a28063037a0ccc10482af02a20a0c10184470246044a0a8c063055e17141b99186828b04dc0188631000a02fc184831d061e0c4430e82fb0bbe047c0ee82a303f605142fc81511f16056c503904b01be49f40558aac82a306f42238154828b001408f81f103d204dc018830f06220c2431781451f16056c50381190d0624d20a2c031061e18c400280bf0612047c0ee82fb062207ec0a8851d028a0c743d28961125e2bec18e87a5227627520aac141070105460188309061e18bc002811f03d224d20a2c711064e20fa09bc0310c5e18c400280bf06120c74187831105f611b40c9849d00c6047c0ee81e903f604dc0aa8743126a14741bf83cb137224ac0e988bb15f62dd209bc49d08da0a4468a8151228624bc26f81370bea051473441379ba2387470581371b0d07ee6838b010a1611620c9c0310c62001405f815380620c24188830f09260ccc23682fb023e07741c08153105e214c33a83270fa5054e497913b02a64bcc388883e823f00c418783090c5e07ea05fc193087207a40f884e2800b00c4184831d061e0c4417d80cf05da001405a80bf023e3ccc02e80631e9206f42238ae11eb6272208fc0bf0bf200141768031054a0c3c18883090c3a18bc2ef833b037a4c0c2238cf3023d02fe0188311000a0bb4153908f017e0dcc83940bf80620c44153805d000a018c847806105f60c24187862f019e02d4176831d0c6218742ef80bf04e21784799896107060dcc10183cb08c621844dc892b09a21ca467242a780620c24187862f05da0a9c00580f3126a172c2e08f7707b50a9e00282ed00620aa4152862f061e0c4418486310c3a177c15380e3066e149c0579349037613fc0f18ea7243e083428385d11fd2057422f8386854f4b7c081893501760304087c5c107b502d64bb8cf1045a11ec6758b6c800b0bb401882a90c5e0c2418e830f062218c417d922501fe03dc21981bd2606172c20184e3021602d40308271000a137c0de8383040613bc430887f1122043a002cf33000a0a9a05ac31d09be33cc0578da3023e3c6c1b18def1c16361c22280b485db00c4152862f06120c3c188861d0bbe0bb4179849d0bf20cee07180f3066e007c293840a866f02e449a42f3819e124c96f83370206017449a85cb1eee0bca19bc49325be033c05d80c1070a0bca199c7311b450bce24981bd08da24d41b885c10d3a11ac6d184d10e9d0bb6152861d0c5e177c24580ff01d610a42fc85d10583149c05c42b3805a2e2a156c0ff21b50a9e4dc882080973624025813b2606374a0fdc2af0b9a0a0449a41ed91be15bc41d41e38aba3a9c07e820c837715540cdc5931b39066605789b2832b00b404b81ba83271f24157414d98f210e20a2c88d029a15cc4eb413189c610e208fc31d13b5044e3b4885681fb47e413880ad079502e61ad8682815f02542af827103a2083203bc4511d9a49f201ecc11273630646058ff1139500c601880770bbe00f4304885104fe3b3c7c991d9257a02bc2fc833b0e6602e476f818f09a601dc01e8f9304fe4af476780b91dbe063c7d78031005a222430485df10a2476405785f90e660cec7bb91ef0b0208243048cf308da140c118839f178502e601e860904fe177c03b885123b200c405785f90e660cec2288ecf1f2647bc0678faf248a0b9c1908e07155a11b405c8aad070a3ddc5838f77062a0bcc0c7839f03f61d8a057c03d1d9e01dc018827f1f263ebc7bb91ef10a2123c929870d031e02ba066c35f091e0f7a057c2091c0e026c10380ae8173220443c8877084e220a01ec077007a00b405c87d523b102e60188077231a007c01e80cd0dda08940168cf1063a16442da8dd3003a02e41588123025637c2066c077007a00b4678831d01de02e49818889005a16d42c88135070a012a05cc03d005a00c4678831d0b2216d40068019003e) (ReplayFast.packedGroup 6 0x5dc9618ba883230514816893d1c8217945b74145828a16942d185e5203e2bea0a2c5fd1ff61c94378814482ef472c25884bd1755051689b902d1fc2407a060c12f032205147678f9303ba033c20680c10b4617948c881ac818317f40608176837343740dc41ad8baa437438b8e410d7e179463188cd181a1fec4b74147a1ba17945bf4145832200144c7840d0baa051c39290490bfa168c38b86bf0289066e28f8540832300147ab819b1f26033c76781e903ba21446c583090c1209f42ef81130a4a11248ae85fd0e4a1c8c3788e99035210340bb81ad0aca26e44af90892692160c0f583d30c6e021c75f8190837305dc0e285a30b4e4d720d4c90b0e023f848c8419b825e10348a1898f000a175430c90dd1c821a842d4915d0bca43a47c88b1112de0c5480d41999dca0f020cbc4211675051e37886bd0d6616ac302893d0a66375c0a341958c0e3d5c13e85df21da05bc0fc89090172172c0718f6e83271f1425f84b112a905f681e83c082e31cb43924155862213341ee832e82a715dc4c54151a6722c7a0a6cff316c9051e30185ad08422bca0a2cb591676220c3fd89208283221c23f8b3e827f2ce423f888082770c2442880ff1f9604de2bd89e0826b07b4471412f825e15cc2bb8b72825f26b42b789a6824b17fc3018c6c824721644d7411f8bae392a089d24d0441043e44481a9124d042e5c183f3135d0376360833f250903261a1912b22f1023e0479334818f180c57d40c18e4a1c044858a91232102d65be8b2f06864442057c043007620e2049c085068e2122047c2e70c7d022e19082f080af0d247e5404b8dba27fc2b789f0807b21447e59114806308f44d74027a54e0532002c03106120c74187831105220014025812900c600f424d808f02be056c68a808b005a16442da8cf11b12374c70680270166015c3268f2901ba05f46dd8db6811700c4184804b007a126c031808f02b6057c318808b000a0c3c312862f023e07a40f88743066e3dcc08c83ef1d7e14441c784e4811f00c4025803d00c218c4031808b02520014184831d061e0c4431782910552010c0718087011e00b42c885b519e236247198db7038e08cc1118e5c811f0cdc160801f015e4d241388355033608347478fce807b00c4318804b00c6022c002833f06120c7418783110c5e0bec4b0803d011e077415481e903e207ec19b809302be056c8258119210a165c8a1892f1dae1ddc3fc8ecb0bea23a4064409386f20012047c03105f60c24188830f0c62012c031808b12c200f4002862f023e033c02180e3016a023a01ec02d235616d401e408f92c20cfc18e83370582007c057934906aa0dd41bc819b1f9e450c4978ea7041a141c27084ef16c6023c38b86eb20e22d92047c5770ade2792045c0f71fea1264063815a80c3126c31886250f2d012e002803106120c7418783110c6218940258061011e022c01685910b6a33c46c480930552222409d8dd28127024c14092df055d024e030837910660dd428d408b811e00c43128631062200140258061061e0c2431782fb0182077415481e903e207ec08583371ee6022c312863107de030c0f582fb03ba07ec18e91c50e8642141348381027e024a060c08f006218943188311000a012c030830f023e010c4a292df06aa0de4419902a811f00c4312863106220014025806106120c741878495069a26e4047802d0b2216d46788d431d1236240a391e90a7d023e0028351009600c404782a903d2138c983408f800a0d441a680310c4a18c4188804b00c20c3c184862f023e03ac1608199066d0186030837b06ee030a025c03106120c74187831105f6012c047802d0b2246ac2da8cf11a8600f2047c04b00620c2418e830f06220bec199808f0182047c0ee83810f4a06f408780931e660502087c961137e207433240c1811e012c0a9849c811f00c41848311061e012c1998005063a023c1bc80c1088e2712060c0050062012c18892df06f20c240218103018202ec187862f021e24d2047c0310622012c18480050086040c05d830f066606f4047404b80620c440de8005067e0c2418e830f05f60d344dc804b022600b42c885b5164a1ecc70f411380620c241888005037a0c74318811306fa0de43488c790869044e01882fb06120c441878005067e0d344dc804b06a206f430e862f0bbe0a94075842f08563ddc08982c10ba217e48e7831d067e0d344dc804b0f4a1df438b86eb157e0cfc1b3907108c6232c81088cc822700c40028309011f0c741be8b06809733c46d191cf1a0e14ac16d88af09022a02002c0310c5e0c2418e830f062218c417d8005011e00b42c889ed0b6a33c46a1804b1e66018c6ee81130cf6120c0b84113805a33c418e8495244a4bdc09a84a88097023c2c8803106120c740168cf10b6a39d41878195000a18c46c4804b055248bc0a68dd31cba04ec10982b10836126c744404b811e16440188309063a00b467885b51cea36240158d43061e27b458b800509ce0bec02581290936015c74486510da21214243843d082e209c159404b811e00b42da8031061233c418e85911b120c3c30e85df00960abc6e985cf0b8a04ec0eb82b0809700c4184808f005a33c42da8591063a0c3c188863100964b7c112883305623ddc583408f800a00c43178309063a0c3c188863105f6023c0ee82a9017e)) (q (ReplayFast.packedGroup 6 0x3bdc07b8f05055e18bc31881dd03d210ec21a840518f2389c3e3846d086a172c034856113da1eac21d833f131e3b241d283ac811300e4236800504fa177c057808905c617dc060860910a20c247678f93116e35f40f88bdd0e66114406380b68183001401c808905c602bc13e80c11f8e085407c81dd03d204140a0889b0fbe04fa0a0c00504fa00e4057808905c603047e3821503d203e40ee81050282227c3e8813e8283001401c80af011209f4060821503ba06541718fc703d203e408285f7026e1fac811813f819a476209bd2d725ba3ec2082c1050c2e44dc816901f06464e2c7ed892307e6268a082c46d162e27b408287df1752395c0a084d11ca904169258104818302bc01c808913da03040ee813f131e2c5c206810595f6147c89c40c1800a00e404482e30bee02bc236827d0bbe3dec6d492df128a189430e86310a521744093932f08ae04da044c0af000a09f478380890612183a044c0051eae00e4236827d0bbe02242fb8f9121da046c0608a4b03f228440108f1308a102260c9809709ca02440358039000a3c1c163846d00c6022426283ef0a8a18842884089800a00e4057875b058e263c4f6810503ba3dec6d480cf0111064e0028039015e3c1c3ad82c7131e27b4236819303ba04147ab8f071f7a065c04381a8820b2c5c206810524f62bec764841b04f106a61f7834720b22ab2082cb170baa04142068ec7103d065e0f48f572612008415481968327001401c80af1e0e1d6c1638f5713da09f47bd8da9026a033c07180210c5e018c7de8089010e4c82044c98f162e11b408281a907c2064c19f840d0baa02240c1911112b906a60d485210a3e2de20c9c6310c4a144478b8386820b457458b85d503261acc38b871f0df61d1435f86d3020a06e40dd8523169d06ee2ea81930e2e1afc632894318823d4c58941b9994231ac60b8a6f17222f520d4c98f162e175487e840d0e2e4014375832b0b0e16248bc8bc6832f045c813413583f2088c18f8dad03b504165e48c3b1f2e3022063ce071559030613e80e301820aba057c03908da001413e85df0c0e02bc42883091d9e3e4c0ee81e903e2065c17185f71212395c28e85250d06476408e92a5234e041465a8f8f05a20d842ac855309a20c5427081fd09f63afc7908cf3272604d48be8721118e031c45a4105800a00e413e80af06123b3c0cb81dd10f604142fb81ff05a1065e2ef800504fa00e430380af10a20c2476781e903e207747838d8b0a4a1124082857b12be0646844934903d60f4c04383470785041608289b9032e17fc2068190832f17545478b4308e230fc5d28c230fe6311a082d38908e24e3a057c6070072001413e85df020a0b8c2fb80af03ba07a40f889090a3a14948a1819702aa47644dc8a4b0fd61f7c3ed82cd15f607dc89b8fb11aa1065e2ef800500720414171827d0c0e02bc0f481f11212149428e85cb032e15ec0a382c0832f263c8a181dd000a00e417185f708da26e4206814115f613443ef8f6508c902be0028039020a0b8c236827d1ef636a410a82fb0c4a18c48a18127028e040c99784d1015e10340a0c9b90baa1acc89c8745032a44340a04195911611fc5a14147823a04de18f8f8e820b181c002827d0bbe3d5c09b81e9028e038c0828f911212292c3414105828e04dc15481dd000a3c1c01c82c7020a10344dc9143131e06462ea87170dd61d6c7648fb523022ca20a3c13703d200147ab803908da3c143178147066d04de0028f571e0e00e47bd8da901c618bc0ca82c1126a07e409b41478182170449a4137858e04c60318061025f09c410640c1822e3e8c0fe815a8073001406092ed04fa00e4304885106123b3c7c981dd03d207c407581130d0604ec7df915d0bfa1c9437881a9075a26e486e8ffb16ed00e600280c125da051c0ee81e903e200e44f681910f0a4d642f181b880730774976827d0c0e00e415480eb025e04c47df82c10af60eb2098c4ad0c2603ac8ae85fd0e4a1bc49ac83ad0af604dc0cb8020807307749768f050c6204c419f803922ba17f439286f1025e184c29c9358825f04bc0c84147800a0304976898f03762c5c4f681c5028e1d4c2d08da8832f065c95381d7867e41c20a3c1471c8107164c783ad13da2c5c2ea8e410e3e43742f28bcd0dc6071464b8b1118c637d44fc41d3892a31cc6ea80c2837700146d4861d0c5e03047bd80eb01fe4bb413e82c11f7e23240e389b90375071e6d486310c3a18bc7bd80f725da09f41088fcb03f246cc2e1834d1e2203f41c2820c837745741d685fd0e4a263c2ea86b321ba2baa0d6c51f0289065e3bf84b50ff905160a2853282ef179c2f28c30828b1bd43958e3681cf46cc0fc8e048183001413e80c1042a07a40ee8fc701f2033c07383110bbe051442889b5025e05dc11881c70e4a1af411a41778c121a0c224915d0bfa1c9435e82350de214cc29c8fb50b620cfc0cb84ad02ee1cfc1c8857b0c7e0f041f59348832f1af40cb4145818200140a289ed02aa26e20a2c00504fa030410a81dd1f8e033c0a281ad0376055613e821503d23f1c07c80e702aa15ec80b80b9042226d20e3d0412092321a0e2cc8719222c2c4f99297191906e62fe92af0e4a1bc43e64145828a40b40dc41bb8cc206ec2f290e909622cea0ddc5fd255e1c943788fb518be12c460341ad8322) (q (ReplayFast.packedGroup 6 0x2b7205ac0b512ae12cc49b40b5898212d45d740af9c0e146a047d15b1805015e1a19174809f29f49698a768087003439b403998522fe200ecc4318f611bc608401992a22402008c4cd0a1d001602b80190bbe00743048851061209fc002905f1b5207a40f8804f089200e40088683008500e600e8851061200146d481f103d2177c13f8609009e11247828e570bee015c01c852908a203047c389448073007400283091b5200e4027c01d000a417c42880570032177c02791d9011e010a027c01d061200146d481e91e0a417c13f8113003a001400c830920be36a40f881e903ba3c1442880570af604ec0278d8b12be14940c8404f8246012c067812509b60b5405f4043847e2dd201ed0b70ad24352013c21b139d007600c8027003a001482f803c803b0074002905f02aa015a01ecb4116be12c4085402780ae4d6c00ec00520be006400e803d020a009c0028019003a417c01e4027804e010c15481e900ae03fc07b84c9003200742da8591000a417c0278621015e0fbc0e9404f869a132400c92a7085a18fc26f85f51ac61a02021c0051b52009c07b8019003a16d42c8905f2356263c02b85a1037a474c26f85f51abe389447a91d7049d00f626d810a803b001413e80570af600f400e804f016a010c0f880b88087001402b857b007a013c00e80b504fa36a431880b9000e010c01d80e39a3a0f2a05cc147020502d6303827d1f7e03ac07f82c0809f001402b857b0c0e09f42ef8f7b03d207c448480b902de013a01ec0570af6001482f898f00321e4c01380cf007a012c4b080b501c603cc16088c9037208449848e190c6204c4031820d01fa0cfc3cf87170e3e1afc3698135030e04740a040b592c2012c067898f0f26136c5c387170e3e2e2c35f8e99157a44340a689aa807b015c2bd800520be03dc07580ff02420b0401e81e9038d009e0138019000a417c7bd804b03ba263c05a4027800a015c1a68026838b15bc5c34187928e253c7d9896282832f8c5f892d317f904d657b8af91f662c0a08ed1c30849009e2648f050c5e009a087d29d0e2d04167c38056816b25843c98b7509b62e1c7638ba6815f474c085405780ae02bc7c98ecf03e207a413f92bd10a2476492286090bbe001405a85f708924c8c2288525016e381c2478aac817f25844c8871d1816300c52c8c14816b015c057827f1f5e3e4c00c80cf248a043a057c0af00ae0c4400c800520be3f1c6d489b9019e0774018914317e60712057d23f00af00640928057015e19ec13f92bd024602d2057c01900ae09fc95e8ecf09da3e4c0f480cf1f0607c44288ef70209015e002905f00ae00640c34057800a02fc13e80190802122c0a080eb01fe1f5402b92251e5e18c46d48d7d03d20d7c0578e5480af122c00284010282417c02b81e9026902fe00c800520be02fc08e41c592c21c7437a8b75032e32147f081a8817f001400c905f017e061e4c791430cf602d205fc019000a417c05f80f701fe03ac090868309da4c74067818703d204162168104830f03dc075800520be09f46d4862f0372061a05fc0051e0a3dec31881e903e202fc2718379028106ee2eb873c837307e449a41a9953e2f4a0cbc7350e3a1b0c37a85370b62147c2128c0a832b20dc5974193987a302c2378c7482c7205c3c187b10f1a1f943d787fe816b258405a8b86829b2d448068b40820b06f48e88123020904761d6810b970e2dd40858b7c820b04144d740b596ea02d45a0410f96ea0b545be8b2f084e2d02082c927165e043c66840198032417c00240c3812a2382060c4931f3d00e60ff8038807b048401e403983e207a4303827d0bbe17dc48482d1059a149408e8a4b1c3100767c88039149600746c5831e81134e248d79386807b1a0c108802080733d5c303827d0bbe3e448768a4b03f21a0c2244019800a09f404480c1007211b409a81e9007a030c00c85291a223efa061c46d080205040f480eb0bee09f42ef8fcb018634446aa40c3880217dc236827d0bbe3cbc219861b1f7e114489180af9d662ab201ec005007211b404480af018204d40f481dd0802050407580ff25da09f42ea86071f7e147416085250d061594310862d0af600f404887ab0866263c19f810510124cbc06184d107c21e0480a8ec9200a20342c48806826b10040a080eb01fe09f46d48ecf0c5e18743188fbf08660b0419881350a510306057800504fa03040a68015149607fc169414d829a27b406081f103d2077401c80af000a0224976939708da38140a08fcb1a9248ac0b1414d818207c40f48039015e0014044846d09c60504075812100ae022406081f103d2138c01c846d000a050405780eb02423f2c6a489b903ba4bb49cb8fad26960bbc45685ff0299048652588c9024249da0b1c05708da3eb49a582ef029b2bec28f814c82834b8478240c1807202bc002808925da4e5c236827d1ef636a476780eb0c4a18c40b18b17026a050404b80c11496048427282cf265e10cc78882ef0fc60cfc3ee8b9e8283001401c846d01123dec6d486310281058e0028da90c6218bc0448f7b01d63b3c057803908da09f40b181f9030f0c7c169416381fe03ac16088c90283015c156413f8c3219cc56e8163030d04162ea87ab1f0e26e43ee87170dd614c43b28481100103063fb84790ed502be002808925da00e4236827d1eae) (ReplayFast.packedGroup 6 0x5a48ae8e4083e3023401181f101a6018c8b2904b140e0aa4971884d01ea0d7c70782d38e9a0082154c023055a339404681f10046034c0d3857505522cdc1578b3e855b008c2ba85ff055a0b142ba85d50bfe1acc86e82d3093e2d2c16d8b4e85a7008c2ba90dd0baa17fc38b86eb0d661d1437d85e3123a2d1c5b285231f6a2d9c0f082ed12922d52162ca1f093e286a156c08d03e2008c0ab80230aea43742ea85ff0e2e1afc37586b30e8a0c1c15682c483e300140f8900e85a30b447204235a29a287a0f8c0230aea43740de82dd10fe17542ff86b311520b6c3d341bd908e120450f4023875a023401181f105a605fc2ea89291d6a28ac2ba8b7f171206f45c286012162060c38f870f0dc608d20decb7f0fb2125c097833f06a20d2472589df20fe181429381bd15cd0b4e0118005201d0b46301824a83e3008c2ea81f084fb00142ba915d04fa286459d851f167e230459a860315f60a541b7427d8aea175415484711436246413e8b4a83e305a45a1805716fd008e0028022822b1ef423887b880e30d0c2124023875a023401182d3022a01c414285ff0aea175438b86eb0d12437423684c3025a0cfc219889708061e840f8828113520b444d641f192fa289436c8a26825b060c7258b78822b023416980230aea01c40bf85ff0baa1acc3a290dd08da178c1938b4b16f62de42a78b5880e317fc2ba85d50e3e1b8c359870f03d214840c181f10f4d008e046857505a624b42ff85d50e2e1bac18e8023061e0a1486e846d02363dd417483150e4213448c590e3081245941b08109000e026a011c08d05a617fc2ba85d5125a1c5c375831d061e24b4031812921ba11b415a843d02360bcc069916505124bac0968071210232ac08490b3068a212c011811521490c765f2865903d10b4e1d6808d05a60c740ce83230bfe15d42ea87170dd64374236817f025e0cfc7258a2320d626a2169c08d063a0674169412f80c6130c21988971f7a172c2e78403119239e40fc81c7025d0c761d6831d064615d404690dd08da178c2ff85d502fe0c9c5a58adf124225245ac43278bfe1c5c375871f0986147c7258fb5067e10cc1fc8645052a239c5078a1d1292286a191c08d0c0e17fc2ea85750d661bec86e846d0986178c454851f1c960cfc21985c30b96173c3d391b30b12104a18ec2d3011a24b4184857d0aea4374236830f02360bcc17485cf0b9a3e7c464810a861f17fc2ea85750d661d1418782c596760b1459f430f8bfe15d42ea87170d7e015c92b43098bfe17545f2805711510bce18f8f7485a724b416985ff0baa0bcc4cf805713510bce2ff85750baa1c5c344830703c20bcc9018afa860f286402b8a2285e717fc06c865516750b4e2ff85750baa1c5c375891711ce23641a1906a833b0a143678f69001205b2046c005005a02348bb81fd2175023600293770aea067494091cf1d0600b42ea830705b2018c53583e3011a15f40fe830914ed0236002937705b229ac1f188f32532378c8b78575130607841798d09011a0b4a183c005033a4a049bb91cf0aea3a0c01685d500c629ac1f1830712fa15f40fe8a0f0613181424f8fa105de09b40018ac2860f00149408a6b11ce1e446f1916f0aea0c24179c3e3000a3a0c24c8063005a175439a849f1f4240fc35b82ef04da0cfc9098f8d041a48941c485491d1e19ba176cadb03fa26920cec00505da0c1c16c819d207200141798e82860f00149bb916b000a0c1c81c43098c062872183c0051d060bb4179c49714d649442b785d50bfe1acc38786fb0a3e392c90b8d8f067e0f841ab845485db00149bb916f125a0bb2177c35914350bb600282ed0c0644d2176c0050baa015c92842db8e8a1c3c275921685a7078466a42c58bfe0b12168c5d50bfe1c7c74c82c58b124384160c25f0cd10ace2c486f2854b018c002820d054a28d2158c1e125e10abe2ea850909f2168c373427d8a3e015c06c827c855b11ec1a19179123a16c452b42a986860482153c00500c6178c1068d4b054b07dc28f82a38b121502141d10d0886363a140c1e120d62bec19f85b32376225a13ec5ad019109e63068ce284d3149445e42538806352211ec601206505263018148846b15c4973422d892e2112112c5d70651088e2f69362844311cc6bf421f800a094a109c03b1ab508462eb8bda826304c448e420387fe241209cc6070afa19e446981390972477c1f1826d0b060964099806d00fe399c1d88e0507120cfc2ad931501d21a0a0fec6cf001200340fe85cd02da3da20fecf510f7e0e520fdc57d0436157a0f8c587075107b66ea909683d344cc512417182e217f20f1c10d020506462fe81e30e4a1c8c17d87031d3206420f1ce4121ba18045c241d38802123448141c783f211720dec1f9268104862ea81210e4a17f42d18bb682431af409041b985f6064630a90d3220a42ec5fd929e830f04240af4157880212342fb811b07b505562ea85e31b81053625c8fa080f3385c2658e231c0a00842178078828f0874717414186ea43ea09dc37d06f2057c9478ca8826b0c1418188d682630c1c182897e824344bc359411da0960562089cc1d0b122232085c4691cdd041610c90528207179c22540fd9b063f440ab40f39786316c1c58c8a81d73b0483a40c195c62b7c9428adc817f2f242ba8c8281732b4c56a8adb0cba))))) (q (q (q (ReplayFast.packedGroup 6 0xe94219825301ca172c2e78c2f014e07e40e3820d1e6a451a013c00502f2008c0ff81ef03ce077403b8027091610040d687e10f4e22a472a8fb509a21bbc74c910d201d06b697180d31e1e0d7c50389de804f00140bc802303ba009c104846d035a22a2104c49900ee055c013c0230412081c0ee8077000a0ab401391050f6e099494f82b319120f8c5a3402782d2008c0ee91cf02aa49ec2ba92f11d920b3419f84370866033c31882c5050a009a166cb4d08ea2d9a162c5d722862bec38b85b30d120a8416242ad8b86173c2028403059901de24a800500ee0cbc3f087a71152032c19f837d06a20d247318e2303f2079c10680db04da07a42c2856f055a41c2065c32f1ef2225c2e185c70b96173c202840301f6032c8d9432f80c63f5a03bc07701cf125426180051f0e0d347888fa910920e64229407781ce130c0028023075a07740f381ef065e01dc8828265253e3224183432f83ba17dc9338d691db61e9c4548137201d01de0ee81550aea01dc195c33f1d9205a62ff816880ef12542ee8f79155a170c2e385cf080a01da073c00506ea0fbc7bc88970b86171c2e585cf080a100c166922101f61f8407342cd8046029c0ff880f063e0b32194c4c703663db2193c49901e20e8a179c30d0af647cc17980a4864715ec1c88347195d04d618684cd02690bce2bd834b072232ba083d017000a41b46dc838f1c12021418984cd1d62041c0d042ed899a020485f42eb83ea072c74f407b8af63afc2ad823700f61b1216ec39100410ade12984cd069a3c447d482b701f611dc10c8e04856f079c0f78f9b014d093659a84af166d04d609881f1026900e64f1803884830fc47464203a0821cac37c85e30a3e44842c482670a8107c60b580e1033d041e05e810683ab0de48a7419d87ca332a09ad0891f9e0874010413181da41f206bc33f215d033630282fd0d6502960ce8e34809f013c046c0052071013e002808d005a15ec2eb9135019a4a0426a84af009e0b6447380d7014a45bc09a85ff20823c743a087250b060c547928f4b12f9029626a85e30bfe11ec77883fd20823c743a083890e4a160c15b82410ab5013e89a80cd250212bc26a802d011a04c402781351e3a1d042c183151e960292027d135095e13541dd90bb009e04d623a8f8705dd013e01685e30bfe410478e87411c821c942c18b010daa04cc3d19141009d033689a83bb011a00b42bd85ff0bae131409a846d03e20b644738791096a03348b78a6b0ade4b44507824d1e5e40448a0833f11ee45dc0ea40cd85b2239c25a802d0bc602342eb847107fa0bbc9cf8a6b0b1215bc9928a0f05ba0bec8bb8203043607740f780cd1c7e0c5496b42dd8bfe175c6cc82b71b8107c609a846d011a13141dd802d0af604c40f8824d869a0e647de83a5241e37720f8c13114d60bac2ff8f2f067e2814479830503ab2e7c9cf413182620bac89a85e30bfe45bc1fe939f0a3e2814479830502a707c46cc4135a26a00b42ff808d20821c9434c813505b21e4447381d5096a3c944be830b0406086c0f782691c2e022a09ac13105d61d4486e41318ade29aa052c5d702a600142f185ff20823904392813502622394052897a82a715bc0a94247899212647ef40d79456283c50f80d71439080e185821b23ce09a404181fd864238fa027ca7f009e23ca0ead0bb03aa28aa0ecc51f2329022e10d808a833b087471f412f87de13141a68c73092a3de444b851b06723c841e1408d800a0232085cfb5270a1bba046d301207245a42608575004607742ff808d060a042a046c02303ba17fc2608575140a042c9288fb50dde3a64046826482172bec28f9250811b0764870402380462c9c002819d011a008c0858bb3123e2d245b18f8503fa127a085c19d011a008c7b1891f16923e140858ab1025e2dc45bb8a210bce3e1486e90b10df61d142918b6e825f02340118f63033a04bc5bb41fd8c062d5a097c7c70bfe4374236875b025e018c5b7835106922dcc83f85890cd207e4967419d8ae2008c5b9410b80460b5a046c005011a100401187c7021600b455892e322ca419c1af80e513be008409fc1f91e1d042e011808d0f8e042c16b92e308024594833835f01ca0c62085c0231561023600280231ec6247c7c2808d16e217545b78b57047a2dda046c0231ec6023416b8b770bfe042c0ce89a68217288448f8f8516720b7444085d50af21864339824701a502360118a21123e3e147b18b3905ba220406c87c715ba181416b808d0afa042c68985670ae22dca085c11b09220ba417984910b9e17340858f9e811b008c56e8605123e2ce451080d91f0a3d8c2ea89a70af204fa011c08d00460bec0fe8da90f6d07f601182fb011a36a401190bb22ee0bb418381fd220a099486985210b0e093426c8202863b179c1cd430794360c1448c42ed804645dc85d82ed12b607f48698265220a489c12642ed804642ec8bb808d033a434c882824d07160c1c8638f2f067e0bb2183c38b06860bb67d2826485832c8459890f1163d008e1d68022855b1bc438783e68047008c0aacb3116522cb42ff856f0b120b040aa42a9922a2c7c50b8b21118203646cd41f1852a2bea011c023239e001401182ad03e215d415485fb05da11d45a942ed943e2d1c5b282ed0c062d52176c51f15f60a546cc83ff16a90aa615681f10aea) (ReplayFast.packedGroup 6 0x2e430b84e902a212f459b40b98bfe175c066847b09e21f0c725841d05fa02e2066c5d70f722cdc20e82db019a02e2060c07700220014060915d17ca1e9c45482e31bb615bc2fe851f028a342c392872b03ba1bc432380dc8183018c03b83130022457406085650ade05e44b884cd010a07542fe815516d22cfc12d8b4e8183018c03b83130022001406084ad021a15fc04281d5036e055680381b307de024c1cc8ebf251e04c40aa41b7a2ba0b1c2fe87250e561bc432381b714b606e47da9071096e077419f86c114b906de39286f10e4618342eb81b7096e2d945a3851f1f6a0fec14a8644836f1cac32387250de22cec0db8b3e821b03043068617000a457403180770022064424d81b302ba057c08680cf03e64c7c0eb85fd0e4a1cac37886f90c8e3ed483881dd03ee12f451b8a3b054a16246f341f7945a290c52383a71fb1075e24d8063000a25c433b81f707c24b54268910d25b61d141ab86f103ae0e1a0fbc313200e3edc2688e0725a907ce8ae81f30bfa1c9439186f10d7a20c436381f7097a0fec2268b29165a2cc42118357259a3f620fbcb3b16862cfc58f8fd9074e41c20f9c60d22ba25c487e80db097a11c459040db8bae2cec06d8b330a3e0a540d78719087e110496d41af8df61d141414191858e05c2060c06300ee0c4c0d7849b098e401c0d9928f02be03b40c881af0936018c03b81b302be033c00280c122ba004461c85fd0e4a1af450c8ddb12b228ba0d7c0050182457403b831300220b1c2fe87250e561bc432381af0afe02140dc8f95067e07cc5a7825b14b907ce36081dd1f6a288a0dcca43148206de7da856d20e106be8ae82c7143206766ed8a168273180c51840c180c601dc18980c10936131c80381b3251e057c0768139032315fc04283ef01260e6475f8155951a4b5415989df09463b0a09cc49b00c601dc0d9815f019e457400882c102aa04e46ed415596862cfc06d8299061d04e64b890fd061e0a6406d831d169604b696b825f2121036e59d8c8916650306031812900ee0c4c0ba801104520b1c06084cd0afe02140ea819d1a221a1206bce4125e20a7413c40c1a2ba0b1c2fe87250d7a20c4060831d12b20a6c0aa40c196762d0c1018b3e80ef01dc00880050182036c2b787a7004f035c01340db818201dc008800501b6035c5f293810f4e22a480785ff040611fc42385e50a3e12fc1828b9f15f60a5427940d7800615fc06981b7025a08040ff81f904b2094403280831eaa035a096d265063e42a206dc0c100ee0044002802717ca1e9c454823508f60ab203eca9d060a07ca013c0030afe034c503904b004e08040ff825100fa3842013c0d300c6009c707820c818301dc008800522ba04e426280c10c2615bc3d3849b07320cfc4b885fd0e4a1af40d78a4f11de0afc52140c1800a457400880db040207fc0608be527020b8c80784bf21ba064482390ba8183001400880770272036c0ff820103ee13148ae849b07320cfc09685fd0f761c9437890710a6214e494f85b126c21bf4060904716f104b6206915d0bae04b433b8a4d0bfe147c8388e4b0dde099437082a2825b457487e85ff1182045494f8299052504562eb87171c961afc5a5892125ea2cea06dc0050022036c3d388a905c60ab206dc01100ee04e41f784c5000a457424d806307320cfc1a783470372083406d85fd0f761c9437890710a6214e494f851d0b624d8408a81fb16f1045637e80c1853a030449088251675036e1368005022a10342eb828901b619dc2ff8a4d20e2392c37882650e1e16241f340db8bae0a6487e80db0bfe3e8c09685c103f50a262eb85390dee1bac36182890cee17fc38b826521224a7a144c5d7035e43f484885ff253e1c5a08ac00521760c7c1658117081a036e2eb90fd022a17fc4ef802101b604b20dcc33f000a175c0ee82b30a720a2408b86ef0dd60b2c0ad8e990dc6430418f8f69037205a42068716856715fc0f38e4f014e019475f42ad8406403a09cc00500220b1c8ae85fd0e4a1bc435e82b7027207744978191055a080482382b2855b001416385fd0e4a1af415b892f055a0a147b481fb223e4b2215bc92f0ade06bc51342b3925e0ab685d82c70bfa1c9435e8e410c0a0b9414e8ad715b63ecc56a41af924a2d3c97a8b3e82733ed494f894125e101de008802303fe01da06bc48f0136070c26e83611caa448c2e7844880ef008c0ee800502f224b403b85f7004e1e9c454851f201e17fc09b8afb050a42ea03bc005125a01dc13e815480ef1edc863831d060d011e5f28d0b1bc608d2013c5f7000a45947d190a08023009c26580470afe07541a68253254e0adc0084047804e01dc023405d80d206ba023c209062600140b381790f4e22a4685851f0bca08d41f1804708da122c2fe81450e4a1cac0ee86a50c8e04e42cd81e8808f011c2658005013a0a1c0fc81e701b607a42c2805d1aea035c156405d8b86170421981db067e083c8a2404780fe07bc02e835101f6011a156c01b050e07e4906409d9fda0272104c4cb0626018c9108499057603c41a883490b96173c20292371c46029c0fc81db041a415c7f38326817f14d429c851f0ade02fa0e3ce052379009e00280271f0e457426480770bba175c31f8e59217606b43d388a9201e1a8c2b785890ea6093a0d6c57f09920d3495380630932)) (q (ReplayFast.packedGroup 6 0x92c7c38d0b096604ac1a4831903d2430c52a412b8aee4702081c011001a1a6c093813717ca0b540ab884714364afc1fd87250d7a4034095810313f6403a09bc1270022003434d8577018a175c09b80cb067e403c45485ff1c960c0c0a5c84708f2286a09bc0110d36055c4238a1b257e1c947868a0f050a0c3480789c70495049e006812717ca12c41254127801a0314065834d1a1612cc1254115a1ba403a062c00d002208d4062811522ee4e0425d869b0aee04dc5f2812700fa1b24423413780221a6c11a9381097617dc2ee8401026e11b40de927f03d23e1c3038023043e0d440208f8c826f004434d8577270212ec8bb92f103ba054208ac00d022a049c0a541158022003434d80c5026e05c40de8303022905c6006814b849608d40a5900e82af15dc18182b08297135409fcf1d027309ac3a04137818a003411a84b91f0e342a08ac4cb001a42bc933833f06920d440748183063207a2062c00d046a004409b80c522ee4e0425d869b0aee041e97881e11436179c16840c5801a04dc11a8011201e38dc2ff85e30d3615dc0838be523d632c418182850189041e008800d046a403c09b8e370e4a1a6c2ff8107238e1a8c3a08ee1022a0c541f08cb105e64c4208ac137046a3b8468583e30f4d041e0068235095e092a006c005001903163358a1c801b003406280db82361244174809b09ba0d8487140c58022036c0068033125e034c8b2904b019e383c11c9177018a1fbc6728cb70a3e17fc8e38afb0df607740f082a7144d03168bb80c521ba09e42b3892881b70034063c06100ed03165df8a190562267a059d1b5049901de08d85f722ca124c07080ed0042395c1af846680c30a1c09f403382fe055a006c005018a00340948011056a018c019823900860cfc0308a23143628645138a2b01123e6425f88e680c308e48ae806112e243f403085ff01b611c45a589a101120c0c35a811480c317f439286f10d7a01da021c3ef093613140be83870c4219041ea8a3d0a220f0c02191a88067457416385fd0e4a1bc435e86d500c2288c50f8a1b12fa0b7c50c851f1f6615dc34980c70a6600cc1a081df0c8602cc7ac8a1c80c3457416385fd0e4a1af42eb80610c1615dc4cf89a5135226847d9851f07f60a5c38c40618bfa1c9437880611f6a14cc9048b3b16ca16ac8f5406180c2078491d40c78de241c452d8f9480ef14e403b8530818b004411c80c522ee00342648499074a0d340318fe304a63c4407a828703f20fe48ae80c704e2021c10681dd0396041c8a386210c5e273c1168139059a148483a927b0dde23b4963878e82734bc495786ac820f15ec07140c7812a0fc447040c5a5120032023c0f1092e06cc9ab8fd7007e3f8c53485cb00be3b8c6e383b7047e087411b400d800a0044255800d008e45dc011892d03ba4bc42fd827d0551011e0068047002203148ae80630366126c0af80cf0956031c4b88c3921fa0b042ff80db08e20d0c0448b4a818f45742558e370e4a1bc40838061143246bc50b40c5801a492a044c58920e235d437783e11d324ca496a40778b62078414e8423133d011e00880471e0e457416384ab004624ac2fe81dd25e202243924047a2ba004425582c7008e17f439286f1020e018403b819d177d01de02382c7002212ac0b893610c0604e41a18a3e80c30a640f080d7133d0036002800d0022018405f9177095601dc067802303ba45dc25585d7075a05a438b8afb0d1216cc28f82a1144502fe26181b301e2439c7eb4061801a004401f8023092e01840ee82fb09560eb40b48ec901360cfc0a580c680ef008c0ee8897075a0caa006c005001a18c40088077004648841a881c70932018c0fc80c5041901de24c800d0c6218bc17d80111372175c0ee926100c645740fa801b039e072c03b80f124420aec186815f067e0fe40d880bf0dea1cac2fe8155162e0b34764817b146609dc574415589fe15841ec809a80ef00440fa81cb039e007c00d81dd00ee051e27f81138e261582062c0f10a0e057a006c011018a077400640c5804603c426592210576497c1a483510b96173c2028e051e3207e40ed8147016d00360318499002226e40ff815502b6057c062800d24420aec19f901d017e0c5437781691d3205e431e81131e1105e69118bbd1d91003600889b922ee473c0b6904b037e02ac0bc800d008a0d8c556417983ea007c0e68363070e0cfc8a18ec882ab00444dc80cf008203c40fa9177239e0a1c0e589cf058905467c38022828b01a40328254826f48c411a4077a39e01dc93d82cc821b130c0e341079f6a2ca46ed8b3a81bb4a2410440cd82d21d4c359408381060d3c42440c186ea4a9a05cc25b0bf901de0bc92f0808f185c309860d03210046060807700220014023857f010a02e45f287a71152033411a83ef10923afc083833f0712403c7d281e8819b15bc25b847b20921c9439586f11f2a191c2b68fb4817315fc266916501a60384076818b0362037400b92a706ea2a32023c5f7000a011c4e98be50f4e22a468584bd0686147c8079161061211fc42386cb05320a1409b4047800a011c002916501a6033c076818b036203743da80b9019a1e742138794817303743da9165019e02e43dc84270f95037608d85f7083a026c0c6831f059d03363cd847b0f2902e62fd817911f61fbc67285ff0b12) (q (ReplayFast.packedGroup 6 0x2662013c005001a009c037806100ee449a037c00d00de009c5c3833f019a001492c912716d641b45be83e117163ee426b8b508207078457d40d78bfe16248024027819a0044006810300c2459403b80cf0f3e009c0258125000a035a081c011000a003408a856f022e040c52f8c75185a0fec2f88f27024a042628f8152820704540068109024a00140068a29096e15bc2eb87350d86147c57d800d053a040a08bc56f001a175c5fe8be318163c9c60c80d58be2162406a4115801a2e1a063c00d1681031679c928480df0044002800d00de449c5c38b7d250a1bdc36180c716d62d0430b8115018a416c52841158536040e7d98b5080df00345b5800500220334081800d1682049c08a806f004f018403b802680df15bc006812b032601bc2ff8c9c822b0014008800d1682049c2b7811b22ca033c08a810714d904568b280cf0d1a00142eb81172332045208dc56f001a046c095d285173e1bdc30185ad0d86107c2378c208237175c8cc81930235049e0068f26823710542d585ad205214da081c0cd002200140068c7d182a12dc64c810300c201dc08b80270095045e8b280cf020d04569058196820f147c2eb85311c961bdc2d691128207147c0068c1518fa12dc53985d70eee31141fd85f120b61aec36192c716320a14081860b009600f42db8e3b052e41946524103801a29cc08185d71b920a7420a40cd802200340ca800d00220014083912716fa2dac06380cc820f0044083800d24660424086c125173d04260068b7c820f003418092330bae326472581038bfe329206ac4d7049d03365a88b4125f22cba062ca5f21062912037c5d70e3a1c5c37a86bf018a4a1403740c594e6433460a40ad824a0052037cc0b219a29b2026cbd706863062023c1eb04e100460238011251206b2008c011001a0c04023800501ba449c03680f5021a0a1c0f381f9019a48b4026806f1ef101362eb833f016a0132036c49709864ac421d840508060d44053810920fd011e0088047092e3f8c03080d4808f003400880ad01ea033c023800524b2012c031810d03f2031405a812500d90316008800d015a03d40728115092e07b413840ad874a049424b84c308760cfc023800524b2012c05a8014808f00fc02380be80db0014083820c8023004405681ad001a0c0406280f501ca04548e88005224e175c03685b5245a1c7c74c85f502060c2c8d3820f1c02327c64a910d1945040e8e883010bae48b438f86d31d3216d45c181030eb9045603092e306be0082081c5f5020641bc08b406d89320c048e8806301ca03d406780050afa152408a801f08060d241ae9255070e0cf4318812522c60e4c0368fe91dfd045e1c58c6c822b039407a8e79014e277c25140c5815a004424c806302b6057c08b904b1ab206fc05580c506920d4405382d2809b392c026410983f201be82b806e819b079c25140ad819a00440029177001a126403183a51e220d347c380cf01ea04948e9804b015a041e0ee806c818713240cc83c8815b100c70281f9041a09c405680c282072e8c5dd8aef126e4b4c5d740cd801a004400291771372474406680cf024a035e03680d7135d01b62eb871d0dea3ed40368a6c81af078451440cd80c61264002917702be056c092904b01be02ac00a833f018b10dc19a8386802b175c00a8e4b13ed004606e8011251226e2008d289002101be0fc831f203900562eb812b1c9629b2008c00d135e00340029259240a049451484cb093201ba006c011001a00143f04011801a00443c38577002200340038017000a07d400a80c5019a1ee406b84710f7a274c084916481af1e1c003801703ea01940348f710936369a066c0cd00463e1c066802301ab018c1a68042819b00fc80340c5800a00343e180c50f7211ec0068005018a00540038011019a45dc08491650f861ee46f187b500d6019425b8121067e0f0c1f087bd0bce36c406b8798819b003400287c3018a1ee46f187b5096e03343de811b0bee025c034806703ca13841678f46819b13342f385fd0e4a1af47ca8959067e033c40192a6818b00343e18011000e005c0fa80c500460334392810308ea0352081c5fd0bce03567c387bc819b00448bb85d7019903160b38efb01e20c343de87ab018a11b423a8a6925121e243cd833f0fba04aa062cefb0f7a179c0b3830d0f560bec72092890fb901f62eb8f3680df078409584f500db175c8cf400d800a003400885d7018a040c8bb938100fa03540838be50d3615dc037811508da11fc423900f153a49fc0f085ff03d22bec7648735049616c419f867107de13142bd83c110720e240368d650d0e0622037c57717ca4e048bb80231a16077497d8f8300de0d0c6708ec8820f45fc8088101003607d40a840d5a702130425f8d0b1f0e2f9203ec00d02064e040089177018a1a6c2bb8127020e2f9416a807d108e286c06a82790441041e008869b0aee45dc2eb81070496180c38b86890dd60a040a5410780221a6c2bb9177020d049e0068103270212d41254103801a00442eb869b0aee040c5f28127026e11fc423900f060607842ff871715f63b2434485b308360a8209bc127001a040c5f280110d3615dc0628115196208c480785e32082376c3928d0b1f2a15ec1f7833f195e3a341c7809a8207040c008800d0d3603148bf90111e5e03a4807833f0bfe) (ReplayFast.packedGroup 6 0x180c4a4417b8bfe3cea064c4bd019105e6428809a829b0f8c0a641779e621dea0b8c30b011505ae2b5900881b70034940407d869a3e1c1f7849500fa036c9078f211e99055e24d80d282a706cc06941518932034a0a5c3430a3e4a146b786f1035d04fe2628e58826f204c40d858d102d042e0858a0c825f003454541018252034e00280d2810f451c0439151018502f618a9054807700345354039807602f40c78100803b00e400e40538056014a095c00d000a45ba093d0e514e5049600690a68243085c10e823e823717bc18b8f00822f17b42c3914a822b1644747855e821f00348b7410d801a4dda085c8fd01b22a9a084c00d05ad041600682ef16a103ce1e8809a81d72f2c5e9910d17ad038607d8e04802300446fd88f081bb0ffc26c814881b718848d1406580ca01ac1e340d5801a013a069c00d1d050336006802c819700349cf40c58ade043a05cc0c5221901de7b485cd1ea101862ec919a803312547d4400d803200343e3403381e6241a00cc0050066036c0668033001a0384030801922ca034c03b8b7316c649d459380b9034e2ce423d82ae803300cc0708061019a00348a0916501a601dc00c8b6f16c62ce406781a70bca11ec32484f707f20a3a05cd2e306be39e2041c0cb227e2852019c00d00662dda036cc8b01e640da019c00d01c202e40198b3916922dcc04185ff16de16240668b270b1e11c478e85711f0a3f64268863b123d00ce05c84c3001a0384019808301ba01b407a81c703ce008c5ba40b9810600345b98b4916c62dd45938b5707c636c2041c0e10066003405c84c509362d241cc833f069a020c5bb8b75123e2ce415f847121dd02e601980e10afe003406a8313010a4a245a48b6f16c617c406682c701722ce206ac03301c2003400c81ad16922dbc2f88b75123e0b1c59c83fb0c920364510404387f6035426b81e2806700cc02180db81b60382021c0431372010c07080630066126c066800d16922c9c2f380eb065e06cc59c815f08e20fec25e818481d70034593800d019a247c260929116e617545bb85ff0e3e3a645b7858924322d5a021c0e100c600cc24d80cd001a0fbc5b98b49134e4a442b98043069a03ac59c891f08e20fec5b781b325aa2ddc0ae84d10b1206aa021c063008503ae19f834d167211c425f812081c303340068ab080fb0fbc2628c73025e01f427240d7993232946348bd3047a327a019c033001a2d8a06ac5e309ae43c483484f680670334006929116ee2dcc2ff85e3134e15cc8f5803316ee2ac494880d501ae12ec25c8c27123e4a2459340d781ae15cc3aa8c3308ea04fa06bc5ff02ee175472086b3093e30cc16d8c3081ab27bc4f989d1216a27aa019c00d156200cc59c40cd801a2dd2063c96b14ce036460240838626126c26381b30afe021475883ef0106024c4248ebf034203847ee8021071a0e3c78c8527020a13940e49264817f4a24013c03f017d00466fd9200801b001400887e1001a0014013912724b2032c572807f17060034002801101962b941428b7d201e031c14c8a2880ff0a147b4807f03f5032e17e8a28818f163430a82fb02163f04075407f8a4a05ac34180a700fe479a056d16d1fc1027e1c78cae812b03ec1a8931481130e4c1a4928a80fb15ec04a838f07d6151202bc5870bda093a013c00d004e2d040088005201e00340028b870ade17fc5be85eb16be0ff425881091451009e01380571e5e0cfc0088005201e12240068b8716fa147c2f58589250a1bbc74c86e121c244346c7819b062a13448264057801a004402b8005201e2d445be85f116be136480785d7170e15bc2c4824e80af009c0088005001a2d7c25a84b32702342c1a680ca804f00340088027000a3c9c5be900f0bd6175c5c3856f0b12027c1274027801a00140088b7d16d6175c5c3856f004e47fc7c38d0b07c6035c8074027801a00140088b870ade2dac2eb91ff201e2d4406a8b7c802b094c711835301f610ea008c011001a1f52008c027002a001400691270366034c0068005002a009c5be8b87224e131c0088b4124b2185424d8b8b01120cfc1a18399165d005605680050022009c03e806301b6005424d8285001a031c02b84c507320cfc066810d0bfe04545cf803d188a38ec7b4831502c24a8c634410d821a3292066cc9d193217fc2b7811480af175c06681170bfe015c59741178bae2f5c0928056818f126c30984ad096231845f98399067e0aac26d808918d102b600880c6802b003408b804b09360054021833f015900565a0804b019a463c00a81070bfe033c53a815f01b206cc4bc40cd993a17fc0664117968212fc2588bf300860cfc6308927009631a404482aa820715dc08140cd8602424c08a407d8022009c24d8005001a1e4c06d807d1682045c06684c507320cfc0e28114819b1e4c1808b2f0686045203ec063000a2d04025879302362cbc021833f16a200541fd9099097e033403e8a7514da0224478407da1320fec3c9807d0832049c28f9071044a1bc413b81af1639049e58789f723321a2c835411b897a0d0c00a41158bae392c08a8a6c822f12c45af40cd94e62c640668c98822b175c7648717053a1bac35f869680fb1e4c309807d13ee2664066c51f04ee089203ec6130f26078483586f70d86108c14b807d16f901be037898105fe2852037c30305fa)))) (q (q (ReplayFast.packedGroup 6 0xbe003837f06da00ac00b8d291a5632fc6988cf51a0200a40038d2900a6193435386570c961aa40a1839d07de00d41928ce9005e3e9c69687c108de421a017c39d000e335c017802510ba33ba01ac13d01a1005e00b8cc3006a32e2015c1dd0bbe00ec092802a808f03342da402b87c2177c01d80330ade032c8878fe0805317742ef8033021e0d0c0864017805600a468240078c56189c0238007040e0602003c5df008e001c00b81f5029d023e36b808e808f034c05480630402177402380af0166041c236837906fe003419086290c4e177c0828033021e00ec0658099068604341e583c10142026c1eb80df01c504960ad80ca820f011c09240af8c52187c24d80ae815308042ef80cb007617740878033008e041400680a90c5216ec313818d064216240a58107021a35c42cb8d9d04e20f6412183c68277177c01d40e39a82099c68c40df8bbe036c2ef810509ae0632023c00d0276011c1908166808f16ec313855f01c605fc103814f0c5216e431585bd03d6011c2cb8f3f03f6090c1b08f6102e6044c2308deb01bd059e0c48b7d0402177c0b38107820e346a09dc189040216442da8d1b0642041e1338d4481c7034c249818902fe2df410580e3015206fa071c0d30bba02cc2ef91270c52189c333928f0276033c65580e304ae04340198107021d05fe103814f091e061c0bf4189840e053c30f8189036a008c8e281870a0d06262ef8138830f09bc0e1417f8c52187c28380ae82df177c01941678076056e2c4818c82a332ec662853b199d053e315862703023dc20a6c5870e0a1d1c8c492ba828b0a2c5dc41398086042209bc4c7200e3fba08ec017000e07d2032c4c507de019204cc09920b5046e9478186822706843bc81a481bf38a406f40a5861a0292083c343020d03f60a8834d04a6451a072c0e5046608ec68f40e599fe08bc680401d8eee161400e409d892a027205ac003166d022e13f808a8087003405a8005021e036c23d80b3011a17fc016804f01a6018c07283430316133482080430e4a041424981910a3e00ec31f81950c9e0bec39f40e5800a02d408780db08f6023482087250d7a36840c140b5801a013c91f800d009e034c77d808d01b6041423a921509ae04e2053ca17266e2efa044c0050075020694480d280ef13342bd8caf079602040d5406d87de3c52033c06900d6025c40a40338212062453240099df6034a001c0d30012489420092ef20ba018c0448f87091649b403380770c5a3cbc06c8efb001a000c016912716fa48b45e8803306be49c41c3851d077e096438f81dd0dc62bec0368c8e8067019c00492251f0e00340168bd108024bbc77d912720ba000c3168089028a49b40728f2f0916036483381d3014e23dc01984ce8113019c00492250c5a10049778f2f091603648338efb1f0e0034001808906be41745e7802d040e449c0c084cf03a6085c019408984da019c004840125de3cbc24580d91df63e1c006808907c241745e7802d224e48b47d08b868113122c004845480ef49ac234845480cf0024797848b001a000c07e808900ce01ac4a9816700ee081494a40898012122c7c38401011202d4481408980c60024797848b1f0e0d7c9368549011203f4912840125de036477d800d070e0efc7f487072176077482e81130233013c0844113a286095c5be8365023503f6004922524da18b420090671df63e1c00680030302133c2a4821903a60d7c9388e8f0332018c106826f1ca1002620090671df63e1c0068349001203f42618431016a046408990c92096138208cc119223e008471380770585044e24580090afa3e1c75e90ad08d20d849a440b58afa149c05a40fda4ce039400483490802419c7c381130a9203f489e41138afa005c03488dd022503f6004857d06923e1c05ac219022500ce107811b02fe16d4700400980120d2420090670066005c05a80f71cc902d677d80091f0e0cfc05a40339df63e1c004802306920cfc2008033026e26da019cefb1f0e002401181af0692000c0199369227a48f45e78b1721760532019c009035e0d2420090671df6122c7c380030c5a10c426781ad0232089c08e81190006060420090671df63e1c2458e1301fa3a7412c4009835e0d2419f840120ce3bec7c3800d000617740ee81b102b6384c71f8e1702c2447c0e5819b20fe00242f0802d00660d9c856403396fa13445e785b50066053c28f8a0b0a6d056e0068d1103620d242009067091617740b78ec5004239e408c81a702b505be77d81b7023203940b79240836f00340d88349014d046e5608c7118b6324c08d8b0883630cfc7c3802d026f04dc3f2880b0ffe295440b414da0ba01743f28819100a09b40a641af801a0c820cdd243033600820d6c00324ce49b43168351030200820b3c167140d06ae03582dc8227044c2ae41a786d20dec96c419d8606040a0cdc16d0399002600d80091dd6393208fc1e10159036625684330165035e50480d911f1032628f80c8816b48ac5e7905d00462df405a912701ae047c38f86e300d906660318493070d065e13481fc8207147c08141958bae3a52012c025049102262018088802b132c00a4193861a07c2038c4bd00e106460069250831b003481c418b801a4c020c4c00d2189061625891f6811b00340464183801a4daa0bfc03d1311038e95380e282fb) (ReplayFast.packedGroup 6 0x385c0b84015800a0412000c001209d004606983a501ee00540068f87027228a48df8011002a0e9407b813915ca00bc0088081002a0e9407b834d027200cc8e990bb0992126421983f90c0609dc01d836f16f9005604080e7005100460088019002a0d34795824109924a9c0068439107a172c202801d009200e404280b700ab0c840524039a54e451c10e8154803b0d347958241061a48840e0907c802b13241a6801100323cac95380e901f6007400a80e1004200e404280b707220c8c341836a80730044264834d00323cac00e80fb01d20f240d580fc803b03ec1a68f2b09920c34006801f003a451c10e8196803b0c34042818f028a02da00cc011061a0d34910888f00320fbc785883901d201dc01c814480230d340088495003200a47bc82530afe0c2c42488f7080a00741094011801a01642bd802d01a63e1c2fa91d3001a46fc02c857b0afe18bc2b2802f0c060d342648499074a03d407b843304a6417400883f90e6a1c7c38b80550db63a6425381611c260c5477c8a751892328c5688521253501667c3802f0c060d3426492a700ae474c2fa80d309320e9407a8247086623dc1fc80c30712129436d804b01ee004482e8734803b03fc26492a71f96007447b808680af010c00b40558bea324c6458c8f186a47ec02b4053800a0432028c0050211013604a809c808f02fc069404581e23b8a020c27f000d00d61f4809e805f00140c1402b800204fa014c07d003100960278016803b006c0b68144802f0014019400b83661244289813107d602942cb9088800f3ebc069400181a6018c09d80070016000400b820d01a604a402c86510d2a04a40ee861f0bbe00cc065801d05c24b940c6401d801a00aa000c13b0c4e002c314801d00020f0404c40018002002c6648599199e164c65e801704c232ea00ec00b0c52189c012813b003a0f1c0068cb30016332400080070c56189c2cc8ccf0b26095465e822f008d007600e800b199217740128cb30bbe329c7b98e4f198e0e8408640258bbe00ec00e800b004a00a412280730c4e16ec2b08001199216642c88cce80530034023402580e6007402280171976177431385df04520bac1b38379198a332c006810f0066032c016853d14522a2c5c1927f081e3bf200ec017005d000600081750016001c6978cbf002e0404656861f0bbe034c106832903ba00cc01d80db0196010c1f18035004a043492c808519ad00060008007197e005c6878101003a192c32f85dd0bbe083402090a1218202ec677811119d9000600580071a5e32fc00b8d0f020200a40268ce90bba177c006805300a2013c00080c70276035c15e82d92242298a026c00719ae007432686570c5218ac2ee817503463d7439780251fa608a4694839d1a5a0cb46538f7f01ca099c7e28d268053001c67480d30052013402880538bba177c087405180a6177400685df0216049c0058007002e343c6568051057208341fd81dd04222df2029c5dd264e300a026c0290016001c6978017195a187c2ee85d30bbe0ca4059816f01b600ec10683e303ba0434065808524b20312014c00b0c3e177c0148329027100a62ef800d023100062388000802f00a40068e8f002e001c315862704a2002c023c0d30c3e177c01989af0057013c1948042802f00a4006802b002d00d62ee80b30ba6177c01d80c50065005e74780070b76189c08a855d002d00ae3138e8f0b7604542ae802c80530034842401d8202016200bc5b51a6a34341158d2280170dfc2dd85b90c4e16f400583cf079a0f4c1e883ed0ab6118406685f50b6a3582005c0170c5216e431385bd00160dd41b68d4d003a345c069802907e24a9c079846100690076003825d1a61002e1b680170056001c2ee801d0016111c3f4820d006b00d40ae80ab013500d633e82c900363e044fe400b803a00ac00b85970b7616e431385bd08ce00bc33e82c9001607442ae400b8016005c01580070c56177431385df00a622141fb80a304b2034c18d80b70235007601585970b76189c1fa801d1c22157401a80f2803b0fd400e85bb0c4e38442ae8046803b0db402a859706da01341ba8cc3199618a42dd85b90bba189c2de8ccf02a200340148e8f07de0fc4953855d01e6118400e4055998a332c2dd85b90c4e16f41e683d307a20fa4663855b199a11840668443159101362ef80ca805f001c1064017805e013430f802b000e18a41b6837f0282005c032805d00aa097c6994055800e015412f8d2880bb377c02e4055800e015412f8d3080ab001c02a864b0d524dbc12f8d2a80cb001c0508cbe809b16e401785dd0b7a014c6b8837506fe0db42308065198633046658ccd199e023c31a885b009901960158375002e0db41bf8d7100aa192c354805d04d60192023c59100560dd41b6837f002e015432586a9008e01966ab8d5d1a9e4dbc6b0405387d20fc401580530135017669b8d391a7a4dbc6a040538c52189c048809700ce00d406083f6806b18ac2df9243000e01742ee86270bbe00d2017c02b000e16ec2df862b0bba189c2ef83d1005e01a4035805d24861584270803580ca04dc0118162805f00ac1ba801706da372c017803507de028402a864d0cae014c1ce807504be34dc69c8cdb076a34ec8e4843d09bd028612f8cc0806b00d401740998052330a029c25f1a0500d6014825f1a6d)) (q (ReplayFast.packedGroup 6 0x2400f833f01b2004c01d89b900f2005c036801f20ba1c74323803723be162402181030059002600b80790036033c001801f0032002403f401f8bfe16bc0218035023e00b200dc003091610047c688a3002e0cfc03f802f0c0600148bb807900332e7c01d400f80ea001c03640018002009407c8f928003001401581dd002e01e428f80190002008c00380b7001e15dc2eb830d00da04740fa814502c200bc301801b0e6a021c0dd862d0db600fc19f80711eb24894033401b8036007c293802080573b3c012c079003200040118017001e013c0b4819c800300640004023812200ba00cc04100310086010821d028d0076002804e802700fc0248a1f03c2021a007c045000f06bc0038023001e0fe4040400f800e008c007830d003a0bc400985cf009900760038003003a00bc0b0800f002e083c10d800b007a148401280510e121bfc36d87491d42015c019811700a9009610b857f010a00ac0b280251d71008e01780231c76002c01e8059002e148400e802f02c2001c007812b00b64aac9438053071205946dc405987fa04aa011c023000d00760038153003901462a5816b012500761868007098e0684003801d004709fc00c401d800e0bdc1228215003300640274007805e0224000808d003a005c04880230016161c00380510716020c879875d00ca1c1400186eb0d7e13c459b8ff9030a0774067829f1b26013a003c00b0b0e005c29085d7061a1354913805900ae000c02f83fd000e083c79190d7017a0172003c4d505ea3b4c18a8273050a3ffc2f7800680b3489c2ff83ff0bda01dc3a287030e322f9c98b4023803a0c3410d8f6905ea0a14190401d80c2058404680170bae003400e804f00b2002c2908001001612bc26a80070bde09d401192270b0e4974774874500ae1b54001907900bd008e02a838b0292023c1fe80670006008a02cc00d011a13540b081af1b2e3d2c1c485830cb61b6c3a586370bde012a00ec00d02c20234186808b003a12bc26a800b000e025c3a286d520f23d6404a8058812f135492e8088812b0e2c32d9013172202d403240018c7e000202dc0890b0e023202cc0570006017a00ec57f099a02148518e2d003a2a341f483f102f100de02d8055006e0164181800d015a09d402e409380aa161c0194091895e12cc028408f8bda0372043c5d70189020e1c584d902ed02069ab80d2804f009c06940778066135c03b407f875a0044206403780b2078402d4007800e00da00cc007003101f6003886280f7001c0974079800e2df203bc00701d501d6003808280e7001c0914071800e06a2018c007006101be0038cf080db001c92c406b800e4472034c007224d00f6003803c80cf001c6224065800e30b2031c00715c901860038b6a80bf001c5cd405d800e2a6202dc007137901660038a3880af001c5d14055800e2f4a028c0071775013e0038a288097001c5454049800e279a022c007135d010e0038a02807f001c63e4035800e3292019c00717ad00b60038a748053001c4934023800e3052005cb83000f005c003800d01a6010c016804f09360c4c005808b01de00fa005c00d000e013c02180d30366126c0318993251e3f5c076812b0016014c18e80230209002e1f7809300160acc836400b8366002c23b4025869600a2005c0850afe0fbc28c80931d7e2a3476185570265001e06a8043004a002c2ea808d01a617fc0d980bf0256001c0298061068612f437a85310e2e16c435f8b9500e1001e069800d0366126c01684c7000e0fbc2bd806d202e1464176862500c600cc0ae928f08b61a0c6e6811300f60edc1c340258ade0222003c0d301aa001c02181b3001e0c3411f8131001a0112003c043061a001c00589b9093600d2003c27f000d002e00282fb196245dc911800f0bc6010c006802d004a17f4069846d0066002c0768023008b0b9c02a4025801a00b4021804522ee32c40079223177e185c17d8725004a15ec06983ef05ce0bb4017849b0366144c70b83fd04f500963788045004a003416c80b0808b00140224007801a001c0274045a2ee011c021403f86223b8a012c0a72411008e01181dd000a005c046803b025a032a011c0250cce033c00280231df600bc0288053021e032c1fe80c8804b003401281b300ad00de5668acb244e2a6200cc29101a60064197810e8033034c24d8037007e034c1899007008a00642bf808502ca0e347ee40458522034c0c6803b002e04341a180451fba134405c80ca808b005c148810d0686063401d83e1268e032a01fc017052200dc024831301a6011401f810e808b125c02240498ade00ea01fc00d151600346788291031a44fc00b85d7007617bc01c88631ed500de14880d30366131c01b82fb0c4a0c3401f810f052206340068a8b0bde005c4d7857719e2175c0ab851509a21ca401cc4b1005d00de01c804b01a6005c24d829123fa00d600680350017131c0d98193200e371c0cf815902be3f2402f805b006e08fc0cb8683026a04847e286c5001500d601780f1021e03b4067818d0bfe131c0d98193200e175c1fe84b10e2e1afc0388185021a0cfc11f857b0d0604d401a859680730a44069800d002e175c037818d0f2633c401d804b09360114087802f09621acc3a290e1019500ce0d987d680530d4c03c401d86163d0200cc0850436479c03f826903de) (q (ReplayFast.packedGroup 4 0xe0048003002a0234030800b00a612e4000800700c6005c2ba85d7000a01d400c4001802e002c0298575011a002400180150bae003400080630062004403084b90033088c03d4011802200360028017011a002c0298019008a01cc027801703c20024014807f0016014c2ba808d0bfe175c751820f00360034069401b802e002c0298575011a17fc2eb807f0e3e1b4c0048003002a173c0178a7109b2004c17c8810803301cc03f80610aea0024001801509ae175c0bd85ed04d61ca2009c0170bae00240018015005202340be80628023011c004400f899603c424b8d5310a900362eb87170d12125c9588fad019e0cfc00982a080170044004c169003a0034025800b00d6176c03f80090e3e003c00b81d900f1003e09583fd005d002e0068001003a0a440878009003a0a44007806f0bb60224025808d007217bc03e8f6a801302242b78016800f003419080070012086c509828d061605b417a4009801a00640468017000e01a413f800b061600243758dfc8033022400b800b0a4200f491585d7000e01fc38e871f0dfe3a640468587262e098c7f2807880130224004804a802716cc0dd40098bde0532001c0030022006c06780091e5e0cfc00b8079000a01b400f8019004e01fa004c005000601b400b80790036033c008848b0802) (ReplayFast.packedGroup 0 0x40038003002e002c0298575002600ba001c0090002001c001800f01a5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33231 : (runProg 6 (evenMask 217) (s33231,get4 s33231 0) p33231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [57, 60] 1 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [34] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  intro h23 h28 h32 h64 h79 h84 h96 h100 h109 h116 h127
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s33231 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4652 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5311 u120 120) u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u121 Z2112 121),(R (R Z5776 u114 114) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7334,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z291,(R (R (R Z4832 u32 32) u96 96) u114 114),Z291,Z291⟩,⟨(R u121 Z1270 121),(R (R Z5436 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2261,(R (R Z5852 u124 124) u127 127),Z2261,Z2261⟩,⟨Z3517,Z7787,Z3517,Z3517⟩⟩,⟨⟨Z487,(R (R Z4966 u32 32) u96 96),Z487,Z487⟩,⟨(R u62 Z1510 62),(R Z5569 u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2489,Z6358,Z2489,Z2489⟩,Z3801⟩,⟨⟨Z666,(R Z5206 u124 124),Z666,Z666⟩,⟨(R u100 Z1862 100),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R Z2821 u114 114) u120 120),Z6812,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,(R Z4112 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4738 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1072 u87 87),(R (R (R Z5346 u32 32) u96 96) u114 114),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2159,(R (R Z5794 u109 109) u124 124),Z2159,Z2159⟩,⟨(R u126 Z3201 126),Z7464,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4866 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1313,(R Z5467 u114 114),Z1313,Z1313⟩,⟨Z2308,(R (R Z5870 u120 120) u127 127),Z2308,Z2308⟩,Z3596⟩,⟨⟨(R Z541 u79 79),(R (R (R Z4986 u32 32) u96 96) u115 115),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R (R Z5599 u32 32) u96 96),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127)⟩,⟨(R u57 Z2512 57),Z6460,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3854⟩,⟨⟨Z702,(R (R Z5238 u32 32) u96 96),Z702,Z702⟩,⟨Z1928,(R Z5719 u114 114),Z1928,Z1928⟩,⟨(R u57 Z2933 57),Z6928,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4318 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4782 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1104,(R Z5377 u115 115),Z1104,Z1104⟩,⟨Z2191,(R Z5811 u120 120),Z2191,Z2191⟩,⟨Z3317,Z7599,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4889 u114 114) u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1349 28),(R (R Z5497 u114 114) u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u62 Z2368 62),Z5994,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3712⟩,⟨⟨(R u28 Z563 28),(R Z5016 u115 115),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1720,(R (R (R Z5615 u32 32) u96 96) u124 124),Z1720,Z1720⟩,⟨(R Z2635 u52 52),Z6590,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3880⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5269 u109 109),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1971,(R (R Z5740 u114 114) u120 120),Z1971,Z1971⟩,⟨(R u121 Z2955 121),Z7073,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4442 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4808 u115 115),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R Z5402 u127 127),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨Z2236,(R (R (R Z5830 u109 109) u115 115) u124 124),Z2236,Z2236⟩,⟨Z3425,Z7667,Z3425,Z3425⟩⟩,⟨⟨Z467,(R Z4934 u120 120),Z467,Z467⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R Z5517 u32 32) u96 96),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6071,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3756⟩,⟨⟨Z599,(R Z5039 u120 120),Z599,Z599⟩,⟨(R u100 Z1796 100),(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2770,Z6706,Z2770,Z2770⟩,(R Z4020 u109 109)⟩,⟨⟨Z882,(R Z5292 u114 114),Z882,Z882⟩,⟨Z2030,(R Z5758 u120 120),Z2030,Z2030⟩,⟨Z3018,Z7223,Z3018,Z3018⟩,(R Z4532 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4684 u114 114) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5321 u114 114),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u121 Z2125 121),(R (R Z5780 u115 115) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7366,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z295,(R (R (R Z4836 u32 32) u96 96) u124 124),Z295,Z295⟩,⟨(R u121 Z1277 121),(R (R (R Z5440 u32 32) u96 96) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2269,(R (R Z5857 u114 114) u120 120),Z2269,Z2269⟩,⟨Z3566,Z7793,Z3566,Z3566⟩⟩,⟨⟨Z491,(R Z4973 u114 114),Z491,Z491⟩,⟨(R u126 Z1533 126),(R (R Z5575 u114 114) u124 124),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2497,Z6383,Z2497,Z2497⟩,Z3808⟩,⟨⟨Z678,Z5218,Z678,Z678⟩,⟨Z1871,(R (R (R (R Z5651 u32 32) u96 96) u120 120) u127 127),Z1871,Z1871⟩,⟨Z2830,Z6855,Z2830,Z2830⟩,Z4228⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4745 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,(R (R (R Z5350 u32 32) u96 96) u124 124),Z1076,Z1076⟩,⟨Z2166,Z5798,Z2166,Z2166⟩,⟨(R u126 Z3205 126),Z7497,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4871 u115 115),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1331,(R Z5472 u127 127),Z1331,Z1331⟩,⟨Z2319,Z5879,Z2319,Z2319⟩,Z3642⟩,⟨⟨Z546,(R (R (R Z4990 u32 32) u96 96) u127 127),Z546,Z546⟩,⟨(R u1 Z1672 1),(R (R (R Z5603 u32 32) u96 96) u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2556 u114 114) u115 115),Z6502,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3861⟩,⟨⟨Z771,(R (R (R Z5242 u32 32) u96 96) u115 115),Z771,Z771⟩,⟨Z1936,(R (R Z5726 u109 109) u114 114),Z1936,Z1936⟩,⟨(R u57 Z2941 57),Z6965,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4372 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4789,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,(R Z5382 u109 109),Z1114,Z1114⟩,⟨Z2207,(R (R Z5816 u124 124) u127 127),Z2207,Z2207⟩,⟨Z3337,Z7604,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4895 u115 115) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,(R Z5503 u120 120),Z1384,Z1384⟩,⟨(R u126 Z2391 126),Z6010,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3719⟩,⟨⟨Z573,(R Z5020 u127 127),Z573,Z573⟩,⟨(R u100 Z1740 100),(R (R (R Z5619 u32 32) u96 96) u114 114),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2740,Z6602,Z2740,Z2740⟩,Z3884⟩,⟨⟨(R u65 Z840 65),(R Z5274 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1975,(R (R Z5744 u115 115) u120 120),Z1975,Z1975⟩,⟨(R u121 Z2960 121),Z7103,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R (R Z4450 u32 32) u96 96) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4813 u32 32) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R Z5408 u115 115),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨Z2240,(R (R (R Z5835 u109 109) u120 120) u124 124),Z2240,Z2240⟩,⟨Z3443,Z7677,Z3443,Z3443⟩⟩,⟨⟨Z473,Z4942,Z473,Z473⟩,⟨Z1470,(R Z5534 u109 109),Z1470,Z1470⟩,⟨Z2455,Z6126,Z2455,Z2455⟩,Z3762⟩,⟨⟨(R Z624 u5 5),(R (R Z5045 u114 114) u124 124),(R Z624 u5 5),(R Z624 u5 5)⟩,⟨(R u100 Z1848 100),(R (R (R Z5635 u32 32) u96 96) u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u62 Z2777 62),Z6726,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4036⟩,⟨⟨(R u84 Z892 84),(R Z5297 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z2057 100),(R (R Z5762 u109 109) u114 114),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z3022 57),Z7258,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4700 u115 115) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1025 23),Z5330,(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨Z2138,(R Z5784 u124 124),Z2138,Z2138⟩,⟨(R u62 Z3190 62),Z7407,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4853 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1288,Z5457,Z1288,Z1288⟩,⟨Z2275,(R (R (R Z5861 u114 114) u120 120) u127 127),Z2275,Z2275⟩,Z3575⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z4977 u124 124),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R u126 Z1545 126),(R (R Z5580 u115 115) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2501,Z6416,Z2501,Z2501⟩,Z3828⟩,⟨⟨Z685,(R Z5229 u114 114),Z685,Z685⟩,⟨Z1903,Z5710,Z1903,Z1903⟩,⟨(R (R (R (R Z2873 u87 87) u115 115) u120 120) u127 127),Z6892,(R (R (R (R Z2873 u87 87) u115 115) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u115 115) u120 120) u127 127)⟩,(R (R Z4264 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4771 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1081,(R Z5365 u109 109),Z1081,Z1081⟩,⟨Z2180,(R (R Z5802 u114 114) u115 115),Z2180,Z2180⟩,⟨(R u126 Z3209 126),Z7535,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z387,(R (R Z4877 u109 109) u114 114),Z387,Z387⟩,⟨Z1339,(R Z5481 u109 109),Z1339,Z1339⟩,⟨(R u62 Z2354 62),Z5927,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3651⟩,⟨⟨(R u28 Z554 28),(R Z5006 u114 114),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u65 Z1695 65),(R (R (R Z5607 u32 32) u96 96) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2581 u52 52),Z6518,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3868⟩,⟨⟨Z795,(R (R (R Z5246 u32 32) u96 96) u127 127),Z795,Z795⟩,⟨Z1950,(R (R Z5731 u109 109) u127 127),Z1950,Z1950⟩,⟨(R u57 Z2945 57),Z6988,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4416 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R Z4796 u120 120),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1124,(R Z5388 u124 124),Z1124,Z1124⟩,⟨Z2222,(R (R Z5820 u109 109) u120 120),Z2222,Z2222⟩,⟨Z3355,Z7620,Z3355,Z3355⟩⟩,⟨⟨Z450,(R (R Z4901 u120 120) u124 124),Z450,Z450⟩,⟨(R Z1391 u92 92),(R (R Z5508 u124 124) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2401,Z6041,Z2401,Z2401⟩,Z3729⟩,⟨⟨Z579,(R (R Z5030 u109 109) u114 114),Z579,Z579⟩,⟨(R u100 Z1753 100),(R (R (R Z5623 u32 32) u96 96) u124 124),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2749,Z6630,Z2749,Z2749⟩,Z3986⟩,⟨⟨(R u65 Z849 65),(R Z5279 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2012 71),(R Z5748 u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2964 121),Z7142,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R (R Z4460 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z4820 u114 114),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R Z5413 u124 124),(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨Z2245,(R (R Z5841 u114 114) u124 124),Z2245,Z2245⟩,⟨Z3456,Z7772,Z3456,Z3456⟩⟩,⟨⟨Z479,(R Z4950 u124 124),Z479,Z479⟩,⟨Z1495,(R Z5541 u127 127),Z1495,Z1495⟩,⟨Z2465,Z6266,Z2465,Z2465⟩,Z3776⟩,⟨⟨(R Z650 u109 109),(R Z5051 u120 120),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R (R (R Z5639 u32 32) u96 96) u114 114),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u62 Z2786 62),Z6749,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z4058⟩,⟨⟨(R u84 Z904 84),(R (R Z5301 u114 114) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z2069 100),(R (R Z5766 u109 109) u124 124),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z3032 57),Z7264,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4572 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4724 u120 120) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1056,(R (R Z5342 u32 32) u96 96),Z1056,Z1056⟩,⟨Z2149,(R (R Z5788 u124 124) u127 127),Z2149,Z2149⟩,⟨(R (R u62 Z3194 62) u64 64),Z7456,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4861,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z1299 28),(R Z5462 u124 124),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u100 Z2283 100),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3591⟩,⟨⟨Z523,(R (R Z4982 u32 32) u96 96),Z523,Z523⟩,⟨(R u23 Z1568 23),(R (R Z5584 u120 120) u124 124),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2505,Z6438,Z2505,Z2505⟩,Z3835⟩,⟨⟨Z696,(R Z5233 u124 124),Z696,Z696⟩,⟨(R Z1922 u109 109),(R Z5714 u120 120),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2888,Z6912,Z2888,Z2888⟩,(R Z4284 u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4777,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1087,(R Z5371 u124 124),Z1087,Z1087⟩,⟨Z2187,(R Z5807 u115 115),Z2187,Z2187⟩,⟨(R Z3233 u64 64),Z7572,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4884 u115 115),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u28 Z1343 28),(R Z5492 u124 124),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u62 Z2362 62),Z5974,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3696⟩,⟨⟨(R u28 Z558 28),(R Z5011 u127 127),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u65 Z1703 65),(R (R (R Z5611 u32 32) u96 96) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2586 u52 52),Z6574,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3876⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R Z5262 u114 114),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1960,(R Z5735 u120 120),Z1960,Z1960⟩,⟨(R u121 Z2949 121),Z7038,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4432 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36),Z4802,(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36),(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36)⟩,⟨Z1128,(R (R Z5396 u109 109) u127 127),Z1128,Z1128⟩,⟨Z2230,(R (R (R Z5825 u109 109) u114 114) u120 120),Z2230,Z2230⟩,⟨Z3375,Z7654,Z3375,Z3375⟩⟩,⟨⟨Z459,(R (R Z4924 u32 32) u96 96),Z459,Z459⟩,⟨(R u28 Z1398 28),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2413,Z6065,Z2413,Z2413⟩,Z3738⟩,⟨⟨(R Z595 u92 92),(R (R Z5035 u109 109) u127 127),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R (R Z1787 u3 3) u36 36) u39 39),(R (R (R (R Z5627 u32 32) u96 96) u109 109) u115 115),(R (R (R Z1787 u3 3) u36 36) u39 39),(R (R (R Z1787 u3 3) u36 36) u39 39)⟩,⟨Z2764,Z6670,Z2764,Z2764⟩,Z3996⟩,⟨⟨(R u65 Z856 65),(R (R Z5286 u109 109) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2019 71),Z5754,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7193,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R (R Z4468 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨Z287,(R (R Z4828 u32 32) u96 96),Z287,Z287⟩,⟨(R u57 Z1248 57),(R (R Z5432 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2252,(R Z5847 u120 120),Z2252,Z2252⟩,⟨Z3472,Z7779,Z3472,Z3472⟩⟩,⟨⟨Z483,(R Z4960 u114 114),Z483,Z483⟩,⟨Z1499,(R Z5557 u124 124),Z1499,Z1499⟩,⟨(R Z2480 u64 64),Z6315,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3784⟩,⟨⟨Z654,(R (R Z5056 u124 124) u127 127),Z654,Z654⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R (R Z5643 u32 32) u96 96) u115 115),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u62 Z2792 62),Z6770,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4082⟩,⟨⟨(R u84 Z945 84),(R (R Z5306 u115 115) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2083,Z5770,Z2083,Z2083⟩,⟨(R (R (R Z3069 u115 115) u124 124) u127 127),Z7298,(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R (R Z3069 u115 115) u124 124) u127 127)⟩,(R Z4616 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4656 u115 115),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5312 u124 124) u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u121 Z2117 121),(R (R Z5777 u114 114) u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7337,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z292,(R (R (R Z4833 u32 32) u96 96) u115 115),Z292,Z292⟩,⟨(R u121 Z1271 121),(R (R (R Z5437 u32 32) u96 96) u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2264 u36 36),(R (R (R Z5854 u114 114) u115 115) u120 120),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3527,Z7788,Z3527,Z3527⟩⟩,⟨⟨Z488,Z4969,Z488,Z488⟩,⟨(R u62 Z1518 62),(R Z5570 u124 124),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2491,Z6366,Z2491,Z2491⟩,Z3803⟩,⟨⟨Z675,(R (R Z5209 u32 32) u96 96),Z675,Z675⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R (R Z5648 u32 32) u96 96) u124 124),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2825,Z6823,Z2825,Z2825⟩,(R Z4116 u124 124)⟩⟩,⟨⟨⟨Z35,Z4740,Z35,Z35⟩,⟨(R Z1073 u87 87),(R (R (R Z5347 u32 32) u96 96) u115 115),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z2160,(R (R Z5795 u109 109) u127 127),Z2160,Z2160⟩,⟨(R u126 Z3202 126),Z7475,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4868 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1319,(R Z5468 u115 115),Z1319,Z1319⟩,⟨Z2310,(R (R Z5871 u124 124) u127 127),Z2310,Z2310⟩,Z3613⟩,⟨⟨Z543,(R (R Z4987 u32 32) u96 96),Z543,Z543⟩,⟨Z1659,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z6490,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3858⟩,⟨⟨Z703,(R (R (R Z5239 u32 32) u96 96) u109 109),Z703,Z703⟩,⟨Z1931,(R Z5723 u124 124),Z1931,Z1931⟩,⟨(R u57 Z2938 57),Z6937,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4320 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4783 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R Z5379 u120 120),Z1105,Z1105⟩,⟨Z2194,(R Z5812 u124 124),Z2194,Z2194⟩,⟨Z3319,Z7600,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4891 u114 114) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1367,(R (R Z5500 u115 115) u120 120),Z1367,Z1367⟩,⟨(R u126 Z2386 126),Z5998,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3713⟩,⟨⟨Z564,Z5017,Z564,Z564⟩,⟨Z1729,(R (R (R Z5616 u32 32) u96 96) u127 127),Z1729,Z1729⟩,⟨Z2719,Z6597,Z2719,Z2719⟩,Z3881⟩,⟨⟨Z811,Z5270,Z811,Z811⟩,⟨Z1972,(R (R Z5741 u114 114) u124 124),Z1972,Z1972⟩,⟨(R u121 Z2956 121),Z7078,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4444 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4810 u120 120),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u23 (R u7 Z1143 7) 23),(R (R Z5403 u114 114) u115 115),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨Z2237,(R (R (R Z5831 u109 109) u115 115) u127 127),Z2237,Z2237⟩,⟨Z3427,Z7673,Z3427,Z3427⟩⟩,⟨⟨Z469,(R Z4935 u124 124),Z469,Z469⟩,⟨Z1447,(R (R (R Z5518 u32 32) u96 96) u120 120),Z1447,Z1447⟩,⟨(R (R Z2452 u79 79) u127 127),Z6074,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3757⟩,⟨⟨Z609,(R Z5040 u124 124),Z609,Z609⟩,⟨(R Z1817 u115 115),(R (R (R Z5632 u32 32) u96 96) u114 114),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2771,Z6708,Z2771,Z2771⟩,Z4024⟩,⟨⟨(R Z885 u20 20),Z5294,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2044,(R Z5759 u124 124),Z2044,Z2044⟩,⟨(R u57 Z3019 57),Z7226,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4536 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4688 u114 114) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5324 u120 120),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z2131 u109 109),(R (R Z5781 u115 115) u124 124),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u62 Z3181 62),Z7367,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z296,(R (R (R Z4837 u32 32) u96 96) u127 127),Z296,Z296⟩,⟨(R u121 Z1279 121),(R (R (R Z5441 u32 32) u96 96) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u100 Z2270 100),(R (R Z5858 u114 114) u124 124),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3568,Z7795,Z3568,Z3568⟩⟩,⟨⟨Z492,(R Z4974 u115 115),Z492,Z492⟩,⟨(R u126 Z1535 126),(R (R Z5576 u114 114) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2498,Z6386,Z2498,Z2498⟩,Z3823⟩,⟨⟨Z679,(R Z5219 u120 120),Z679,Z679⟩,⟨Z1879,(R (R (R (R Z5652 u32 32) u96 96) u124 124) u127 127),Z1879,Z1879⟩,⟨(R u23 Z2834 23),Z6857,(R u23 Z2834 23),(R u23 Z2834 23)⟩,(R Z4232 u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4749 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,(R (R (R Z5351 u32 32) u96 96) u127 127),Z1077,Z1077⟩,⟨Z2171,(R Z5799 u120 120),Z2171,Z2171⟩,⟨(R u126 Z3206 126),Z7506,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4874 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1336 u92 92),Z5474,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2320,Z5891,Z2320,Z2320⟩,Z3644⟩,⟨⟨(R u28 Z549 28),Z5002,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u65 Z1689 65),(R (R Z5604 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2566,Z6506,Z2566,Z2566⟩,Z3862⟩,⟨⟨(R (R (R Z779 u8 8) u15 15) u32 32),(R (R Z5243 u32 32) u96 96),(R (R (R Z779 u8 8) u15 15) u32 32),(R (R (R Z779 u8 8) u15 15) u32 32)⟩,⟨Z1937,(R (R Z5727 u109 109) u115 115),Z1937,Z1937⟩,⟨(R u57 Z2942 57),Z6967,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4392 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4792,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1116,Z5383,Z1116,Z1116⟩,⟨Z2212,(R (R Z5817 u109 109) u114 114),Z2212,Z2212⟩,⟨Z3351,Z7606,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4896 u115 115) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1388 u92 92),(R Z5504 u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2393 126),Z6014,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3722⟩,⟨⟨Z574,Z5022,Z574,Z574⟩,⟨Z1743,(R (R (R Z5620 u32 32) u96 96) u115 115),Z1743,Z1743⟩,⟨Z2741,Z6606,Z2741,Z2741⟩,Z3885⟩,⟨⟨(R u65 Z843 65),(R Z5275 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1976,(R (R Z5745 u115 115) u124 124),Z1976,Z1976⟩,⟨(R u121 Z2961 121),Z7112,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4452 u32 32) u96 96) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4816,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u23 (R u7 Z1149 7) 23),(R (R Z5409 u115 115) u120 120),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨Z2241,(R (R (R Z5836 u109 109) u120 120) u127 127),Z2241,Z2241⟩,⟨Z3447,Z7701,Z3447,Z3447⟩⟩,⟨⟨Z476,(R Z4944 u109 109),Z476,Z476⟩,⟨Z1472,Z5535,Z1472,Z1472⟩,⟨Z2459,Z6178,Z2459,Z2459⟩,Z3763⟩,⟨⟨Z631,(R (R Z5046 u114 114) u127 127),Z631,Z631⟩,⟨(R u100 Z1849 100),(R (R (R Z5636 u32 32) u96 96) u124 124),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u62 Z2780 62),Z6731,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4040 u120 120)⟩,⟨⟨Z895,(R (R Z5298 u114 114) u115 115),Z895,Z895⟩,⟨Z2058,(R (R Z5763 u109 109) u115 115),Z2058,Z2058⟩,⟨(R u57 Z3029 57),Z7259,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4560 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4704 u115 115) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,(R Z5332 u109 109),Z1032,Z1032⟩,⟨Z2140,(R Z5785 u127 127),Z2140,Z2140⟩,⟨(R u62 Z3191 62),Z7417,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4856 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z1289 28),(R Z5458 u114 114),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u100 Z2277 100),(R (R (R Z5862 u114 114) u124 124) u127 127),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3582⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z4978 u127 127),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R u126 Z1546 126),(R Z5581 u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2502,Z6425,Z2502,Z2502⟩,Z3829⟩,⟨⟨Z689,(R Z5230 u115 115),Z689,Z689⟩,⟨Z1909,(R Z5711 u114 114),Z1909,Z1909⟩,⟨(R (R (R Z2874 u87 87) u115 115) u120 120),Z6897,(R (R (R Z2874 u87 87) u115 115) u120 120),(R (R (R Z2874 u87 87) u115 115) u120 120)⟩,Z4274⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4774,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1082,Z5366,Z1082,Z1082⟩,⟨Z2183,(R (R Z5804 u114 114) u120 120),Z2183,Z2183⟩,⟨(R u126 Z3210 126),Z7538,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4881 u109 109) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1340 u92 92),(R (R Z5482 u109 109) u114 114),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u62 Z2356 62),Z5954,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3672⟩,⟨⟨Z555,(R Z5007 u115 115),Z555,Z555⟩,⟨(R u65 Z1698 65),(R (R Z5608 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2582 u52 52),Z6522,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3873⟩,⟨⟨Z797,Z5258,Z797,Z797⟩,⟨Z1953,(R Z5732 u114 114),Z1953,Z1953⟩,⟨(R u57 Z2946 57),Z7005,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u36 36),(R Z4797 u124 124),(R (R (R Z163 u3 3) u8 8) u36 36),(R (R (R Z163 u3 3) u8 8) u36 36)⟩,⟨Z1125,(R Z5389 u127 127),Z1125,Z1125⟩,⟨Z2224,(R (R Z5821 u109 109) u124 124),Z2224,Z2224⟩,⟨Z3359,Z7622,Z3359,Z3359⟩⟩,⟨⟨Z452,(R (R Z4902 u120 120) u127 127),Z452,Z452⟩,⟨(R Z1392 u92 92),(R (R Z5510 u32 32) u96 96),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2402,Z6043,Z2402,Z2402⟩,Z3733⟩,⟨⟨Z585,(R Z5032 u109 109),Z585,Z585⟩,⟨Z1756,(R (R (R Z5624 u32 32) u96 96) u127 127),Z1756,Z1756⟩,⟨Z2752,Z6634,Z2752,Z2752⟩,Z3988⟩,⟨⟨(R u65 Z851 65),Z5281,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2013 71),(R (R Z5750 u120 120) u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2965,Z7144,Z2965,Z2965⟩,(R (R (R Z4462 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z4824 u124 124),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1235,(R (R Z5415 u120 120) u124 124),Z1235,Z1235⟩,⟨Z2246,(R (R Z5842 u114 114) u127 127),Z2246,Z2246⟩,⟨Z3458,Z7773,Z3458,Z3458⟩⟩,⟨⟨Z480,(R (R Z4953 u32 32) u96 96),Z480,Z480⟩,⟨Z1496,(R Z5543 u109 109),Z1496,Z1496⟩,⟨Z2472,Z6274,Z2472,Z2472⟩,Z3778⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z5052 u124 124),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R (R (R Z5640 u32 32) u96 96) u114 114) u120 120),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u62 Z2787 62),Z6755,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z4060⟩,⟨⟨Z907,(R (R Z5302 u114 114) u127 127),Z907,Z907⟩,⟨Z2071,(R (R Z5767 u109 109) u127 127),Z2071,Z2071⟩,⟨(R u57 Z3033 57),Z7266,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4584 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4732 u124 124) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1058,(R (R Z5343 u32 32) u96 96),Z1058,Z1058⟩,⟨Z2151,(R (R Z5790 u109 109) u114 114),Z2151,Z2151⟩,⟨(R u126 Z3198 126),Z7457,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z4862 u114 114),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R u28 Z1300 28),Z5464,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u100 Z2286 100),(R (R (R Z5867 u115 115) u120 120) u127 127),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3593⟩,⟨⟨Z529,(R (R (R Z4983 u32 32) u96 96) u109 109),Z529,Z529⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R Z5585 u120 120) u127 127),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2506,Z6446,Z2506,Z2506⟩,Z3837⟩,⟨⟨Z699,(R Z5234 u127 127),Z699,Z699⟩,⟨(R Z1923 u109 109),(R Z5715 u124 124),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6913,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,Z4288⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4778 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,(R Z5372 u127 127),Z1088,Z1088⟩,⟨Z2188,(R (R Z5808 u115 115) u120 120),Z2188,Z2188⟩,⟨(R Z3234 u64 64),Z7582,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4886 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1344 28),(R (R Z5494 u114 114) u115 115),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u62 Z2364 62),Z5978,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3707⟩,⟨⟨(R u28 Z560 28),Z5012,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u65 Z1704 65),(R (R (R Z5612 u32 32) u96 96) u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,Z6578,Z2632,Z2632⟩,Z3877⟩,⟨⟨(R Z806 u79 79),Z5264,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1962,(R Z5736 u124 124),Z1962,Z1962⟩,⟨(R u121 Z2951 121),Z7044,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4434 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4803,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u23 (R u7 Z1132 7) 23),(R Z5398 u115 115),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨Z2233,(R (R (R Z5826 u109 109) u114 114) u124 124),Z2233,Z2233⟩,⟨Z3413,Z7656,Z3413,Z3413⟩⟩,⟨⟨Z460,(R Z4931 u114 114),Z460,Z460⟩,⟨(R u28 Z1404 28),(R (R Z5514 u32 32) u96 96),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R Z2423 u15 15) u39 39),Z6066,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3739⟩,⟨⟨(R Z596 u92 92),(R Z5036 u114 114),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R (R Z1790 u3 3) u36 36) u39 39),(R (R (R Z5628 u32 32) u96 96) u109 109),(R (R (R Z1790 u3 3) u36 36) u39 39),(R (R (R Z1790 u3 3) u36 36) u39 39)⟩,⟨Z2766,Z6674,Z2766,Z2766⟩,(R (R Z4000 u32 32) u96 96)⟩,⟨⟨Z859,(R (R Z5289 u109 109) u120 120),Z859,Z859⟩,⟨(R u71 Z2021 71),(R Z5755 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7198,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4516⟩⟩,⟨⟨⟨Z288,(R (R Z4829 u32 32) u96 96),Z288,Z288⟩,⟨Z1256,(R (R Z5433 u32 32) u96 96),Z1256,Z1256⟩,⟨Z2254,(R Z5848 u124 124),Z2254,Z2254⟩,⟨Z3475,Z7781,Z3475,Z3475⟩⟩,⟨⟨Z484,(R Z4963 u120 120),Z484,Z484⟩,⟨Z1500,(R Z5559 u109 109),Z1500,Z1500⟩,⟨Z2482,Z6334,Z2482,Z2482⟩,Z3786⟩,⟨⟨Z655,Z5193,Z655,Z655⟩,⟨(R u100 Z1859 100),(R (R (R (R Z5644 u32 32) u96 96) u115 115) u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 Z2806 126),Z6784,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4084⟩,⟨⟨(R (R Z969 u87 87) u115 115),(R Z5307 u120 120),(R (R Z969 u87 87) u115 115),(R (R Z969 u87 87) u115 115)⟩,⟨(R u57 Z2086 57),(R Z5771 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u28 Z3081 28),Z7303,(R u28 Z3081 28),(R u28 Z3081 28)⟩,(R Z4624 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4668 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1008 84),(R (R Z5314 u32 32) u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 Z2119 121),(R (R Z5778 u114 114) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7339,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z293,(R (R Z4834 u32 32) u96 96),Z293,Z293⟩,⟨(R u121 Z1274 121),(R (R (R Z5438 u32 32) u96 96) u115 115),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2267 u36 36),(R (R (R Z5855 u114 114) u115 115) u124 124),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3531,Z7790,Z3531,Z3531⟩⟩,⟨⟨Z489,(R Z4971 u109 109),Z489,Z489⟩,⟨(R u62 Z1519 62),(R Z5571 u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2493,Z6370,Z2493,Z2493⟩,Z3805⟩,⟨⟨Z676,Z5212,Z676,Z676⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R (R Z5649 u32 32) u96 96) u127 127),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2826,Z6852,Z2826,Z2826⟩,(R Z4120 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4741,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1074,(R (R Z5348 u32 32) u96 96),Z1074,Z1074⟩,⟨Z2161,(R Z5796 u114 114),Z2161,Z2161⟩,⟨(R u126 Z3203 126),Z7487,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4869,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1320,(R Z5470 u120 120),Z1320,Z1320⟩,⟨Z2316,(R (R (R Z5872 u120 120) u124 124) u127 127),Z2316,Z2316⟩,Z3620⟩,⟨⟨(R Z544 u79 79),(R (R (R Z4988 u32 32) u96 96) u120 120),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u1 Z1663 1),(R (R Z5601 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),Z6492,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3859⟩,⟨⟨Z704,(R (R Z5240 u32 32) u96 96),Z704,Z704⟩,⟨Z1934,(R Z5724 u127 127),Z1934,Z1934⟩,⟨(R u57 Z2939 57),Z6942,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4344⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4785,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R Z5380 u124 124),Z1108,Z1108⟩,⟨Z2196,(R (R Z5814 u120 120) u124 124),Z2196,Z2196⟩,⟨Z3323,Z7601,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4892 u114 114) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,(R (R Z5501 u115 115) u124 124),Z1379,Z1379⟩,⟨(R u126 Z2388 126),Z6002,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3715⟩,⟨⟨(R u28 Z565 28),(R Z5018 u120 120),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1734 u36 36),(R (R (R Z5617 u32 32) u96 96) u109 109),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2725,Z6598,Z2725,Z2725⟩,Z3882⟩,⟨⟨(R u1 Z814 1),(R Z5271 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1973,(R (R Z5742 u114 114) u127 127),Z1973,Z1973⟩,⟨(R u121 Z2957 121),Z7098,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4446 u32 32) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4811 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u23 (R u7 Z1145 7) 23),(R (R Z5406 u114 114) u124 124),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨Z2238,(R (R Z5832 u109 109) u120 120),Z2238,Z2238⟩,⟨Z3430,Z7674,Z3430,Z3430⟩⟩,⟨⟨Z470,Z4937,Z470,Z470⟩,⟨Z1461,(R (R (R Z5519 u32 32) u96 96) u124 124),Z1461,Z1461⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6082,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3759⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5041 u127 127),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u100 Z1845 100),(R (R (R Z5633 u32 32) u96 96) u115 115),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2772,Z6723,Z2772,Z2772⟩,(R Z4028 u114 114)⟩,⟨⟨(R Z888 u20 20),(R Z5295 u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R (R Z2052 u8 8) u36 36) u39 39),(R Z5760 u127 127),(R (R (R Z2052 u8 8) u36 36) u39 39),(R (R (R Z2052 u8 8) u36 36) u39 39)⟩,⟨(R u57 Z3020 57),Z7232,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4548 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4692 u114 114) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5325 u124 124),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2136,(R (R Z5782 u115 115) u127 127),Z2136,Z2136⟩,⟨(R u62 Z3182 62),Z7369,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z297,Z4849,Z297,Z297⟩,⟨(R u121 Z1280 121),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2272,(R (R Z5859 u114 114) u127 127),Z2272,Z2272⟩,Z3569⟩,⟨⟨Z493,Z4975,Z493,Z493⟩,⟨(R u126 Z1536 126),(R (R Z5578 u115 115) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2499,Z6398,Z2499,Z2499⟩,Z3826⟩,⟨⟨Z680,(R Z5220 u124 124),Z680,Z680⟩,⟨Z1898,Z5708,Z1898,Z1898⟩,⟨Z2836,Z6858,Z2836,Z2836⟩,(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4769,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1078,Z5363,Z1078,Z1078⟩,⟨Z2175,(R Z5800 u124 124),Z2175,Z2175⟩,⟨(R u126 Z3207 126),Z7508,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4875 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1337 u92 92),(R Z5475 u114 114),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2348,Z5911,Z2348,Z2348⟩,Z3645⟩,⟨⟨Z551,(R Z5004 u109 109),Z551,Z551⟩,⟨(R u65 Z1692 65),(R (R (R Z5605 u32 32) u96 96) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2570,Z6510,Z2570,Z2570⟩,Z3863⟩,⟨⟨(R (R Z780 u8 8) u15 15),(R (R (R Z5244 u32 32) u96 96) u120 120),(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨Z1948,(R (R Z5729 u109 109) u120 120),Z1948,Z1948⟩,⟨(R u57 Z2943 57),Z6976,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4396⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4793 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1119,(R Z5385 u115 115),Z1119,Z1119⟩,⟨Z2213,(R (R Z5818 u109 109) u115 115),Z2213,Z2213⟩,⟨Z3352,Z7618,Z3352,Z3352⟩⟩,⟨⟨Z436,(R (R Z4897 u115 115) u127 127),Z436,Z436⟩,⟨(R Z1389 u92 92),(R (R Z5506 u120 120) u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2394 126),Z6018,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3725⟩,⟨⟨Z576,Z5025,Z576,Z576⟩,⟨(R u100 Z1749 100),(R (R Z5621 u32 32) u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2743,Z6614,Z2743,Z2743⟩,Z3974⟩,⟨⟨(R u65 Z845 65),(R Z5276 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2007 71),(R (R Z5746 u115 115) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),Z7124,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4456 u32 32) u96 96)⟩⟩,⟨⟨⟨Z247,Z4817,Z247,Z247⟩,⟨Z1182,(R (R Z5410 u115 115) u124 124),Z1182,Z1182⟩,⟨Z2242,(R (R (R Z5837 u109 109) u124 124) u127 127),Z2242,Z2242⟩,⟨Z3451,Z7719,Z3451,Z3451⟩⟩,⟨⟨Z477,Z4945,Z477,Z477⟩,⟨Z1473,(R Z5539 u120 120),Z1473,Z1473⟩,⟨Z2461,Z6190,Z2461,Z2461⟩,Z3764⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R Z5049 u115 115) u124 124),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R (R Z5637 u32 32) u96 96) u127 127),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u62 Z2781 62),Z6733,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4044 u124 124)⟩,⟨⟨(R u84 Z901 84),(R Z5299 u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z2061 100),(R Z5764 u109 109),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z3030 57),Z7261,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4708 u115 115) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1048 u5 5),(R Z5338 u124 124),(R Z1048 u5 5),(R Z1048 u5 5)⟩,⟨Z2145,(R (R Z5786 u120 120) u124 124),Z2145,Z2145⟩,⟨(R u62 Z3192 62),Z7428,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4857 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1290 28),(R Z5459 u115 115),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u100 Z2279 100),(R (R Z5864 u115 115) u124 124),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3585⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R (R Z4980 u32 32) u96 96),(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1553,(R Z5582 u124 124),Z1553,Z1553⟩,⟨Z2503,Z6427,Z2503,Z2503⟩,Z3830⟩,⟨⟨Z691,Z5231,Z691,Z691⟩,⟨(R Z1919 u109 109),(R Z5712 u115 115),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R (R Z2875 u87 87) u120 120) u127 127),Z6909,(R (R (R Z2875 u87 87) u120 120) u127 127),(R (R (R Z2875 u87 87) u120 120) u127 127)⟩,Z4276⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4775,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1084,(R Z5368 u115 115),Z1084,Z1084⟩,⟨Z2185,(R (R Z5805 u114 114) u124 124),Z2185,Z2185⟩,⟨Z3231,Z7553,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4882 u109 109) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R Z5488 u114 114),Z1341,Z1341⟩,⟨(R u62 Z2358 62),Z5966,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3675⟩,⟨⟨(R u28 Z556 28),(R Z5009 u120 120),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u65 Z1700 65),(R (R (R Z5609 u32 32) u96 96) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2584 u52 52),Z6530,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3874⟩,⟨⟨Z799,Z5259,Z799,Z799⟩,⟨Z1954,(R Z5733 u115 115),Z1954,Z1954⟩,⟨(R u57 Z2947 57),Z7006,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4428 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36),(R Z4798 u127 127),(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36),(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36)⟩,⟨Z1126,(R Z5390 u109 109),Z1126,Z1126⟩,⟨Z2225,(R (R Z5822 u109 109) u127 127),Z2225,Z2225⟩,⟨Z3372,Z7637,Z3372,Z3372⟩⟩,⟨⟨Z453,(R (R Z4903 u124 124) u127 127),Z453,Z453⟩,⟨Z1393,(R (R Z5511 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2404,Z6047,Z2404,Z2404⟩,Z3735⟩,⟨⟨(R Z593 u92 92),(R (R Z5033 u109 109) u120 120),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1763 u114 114),(R (R (R Z5625 u32 32) u96 96) u109 109),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2757,Z6638,Z2757,Z2757⟩,Z3990⟩,⟨⟨(R u65 Z853 65),(R Z5283 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2016 71),(R (R Z5751 u120 120) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7160,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R (R Z4464 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z4825 u127 127),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u57 Z1239 57),(R (R Z5417 u124 124) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,(R (R Z5845 u115 115) u124 124),Z2248,Z2248⟩,⟨Z3470,Z7775,Z3470,Z3470⟩⟩,⟨⟨Z481,Z4955,Z481,Z481⟩,⟨Z1497,(R Z5545 u114 114),Z1497,Z1497⟩,⟨(R Z2475 u64 64),Z6306,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3780⟩,⟨⟨Z652,(R (R Z5054 u120 120) u124 124),Z652,Z652⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R (R (R Z5641 u32 32) u96 96) u114 114) u124 124),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u62 Z2789 62),Z6760,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4064⟩,⟨⟨(R Z915 u114 114),(R Z5303 u115 115),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u100 Z2074 100),(R Z5768 u114 114),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z3034 57),Z7267,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4734,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1067,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1067,Z1067⟩,⟨Z2154,(R (R Z5791 u109 109) u115 115),Z2154,Z2154⟩,⟨(R u126 Z3199 126),Z7458,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4863 u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1302 28),(R Z5465 u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2291 u124 124),(R (R (R Z5868 u115 115) u124 124) u127 127),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3594⟩,⟨⟨Z535,(R (R Z4984 u32 32) u96 96),Z535,Z535⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R Z5586 u124 124) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2507,Z6448,Z2507,Z2507⟩,Z3839⟩,⟨⟨Z700,(R (R Z5236 u32 32) u96 96),Z700,Z700⟩,⟨Z1924,(R Z5716 u127 127),Z1924,Z1924⟩,⟨(R (R Z2900 u52 52) u64 64),Z6920,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,(R Z4296 u115 115)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4780,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1098,Z5373,Z1098,Z1098⟩,⟨Z2189,(R (R Z5809 u115 115) u124 124),Z2189,Z2189⟩,⟨(R Z3235 u64 64),Z7597,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4887 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1346 28),(R Z5495 u114 114),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u62 Z2365 62),Z5982,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3708⟩,⟨⟨Z561,Z5014,Z561,Z561⟩,⟨Z1706,(R (R Z5613 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2633,Z6586,Z2633,Z2633⟩,Z3878⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R Z5266 u124 124),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1963,(R Z5737 u127 127),Z1963,Z1963⟩,⟨(R u121 Z2952 121),Z7059,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4436 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4804,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u23 (R u7 Z1135 7) 23),(R Z5400 u120 120),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨Z2234,(R (R (R Z5827 u109 109) u114 114) u127 127),Z2234,Z2234⟩,⟨Z3415,Z7659,Z3415,Z3415⟩⟩,⟨⟨Z461,(R Z4932 u115 115),Z461,Z461⟩,⟨(R u28 Z1410 28),(R (R (R Z5515 u32 32) u96 96) u114 114),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2432,Z6067,Z2432,Z2432⟩,Z3741⟩,⟨⟨(R Z597 u92 92),(R Z5037 u115 115),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u100 Z1792 100),(R (R (R (R Z5629 u32 32) u96 96) u109 109) u120 120),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2767,Z6698,Z2767,Z2767⟩,Z4010⟩,⟨⟨Z864,(R (R Z5290 u109 109) u124 124),Z864,Z864⟩,⟨(R u71 Z2022 71),(R Z5756 u115 115),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7199,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4524 u109 109)⟩⟩,⟨⟨⟨Z289,(R (R (R Z4830 u32 32) u96 96) u109 109),Z289,Z289⟩,⟨(R u121 Z1265 121),(R (R Z5434 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2255,(R (R Z5850 u120 120) u124 124),Z2255,Z2255⟩,⟨Z3488,Z7783,Z3488,Z3488⟩⟩,⟨⟨Z485,(R Z4964 u124 124),Z485,Z485⟩,⟨(R u62 Z1507 62),(R (R Z5560 u109 109) u114 114),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2487,Z6350,Z2487,Z2487⟩,Z3787⟩,⟨⟨Z657,(R (R Z5195 u32 32) u96 96),Z657,Z657⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R (R (R Z5645 u32 32) u96 96) u115 115) u124 124),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u126 Z2807 126),Z6789,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4086⟩,⟨⟨(R u84 Z999 84),(R Z5308 u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u57 Z2089 57),(R Z5772 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7323,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R (R Z4632 u109 109) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4676 u114 114) u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5318,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u121 Z2123 121),(R Z5779 u115 115),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7349,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z294,(R (R (R Z4835 u32 32) u96 96) u120 120),Z294,Z294⟩,⟨(R u121 Z1276 121),(R (R Z5439 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2268 u36 36),(R (R (R Z5856 u114 114) u115 115) u127 127),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3560,Z7791,Z3560,Z3560⟩⟩,⟨⟨Z490,Z4972,Z490,Z490⟩,⟨(R u62 Z1520 62),(R (R Z5574 u114 114) u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2495,Z6374,Z2495,Z2495⟩,Z3806⟩,⟨⟨Z677,(R Z5216 u114 114),Z677,Z677⟩,⟨(R u100 Z1866 100),(R (R (R (R Z5650 u32 32) u96 96) u120 120) u124 124),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2827,Z6853,Z2827,Z2827⟩,(R (R Z4204 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4744,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1075 u87 87),(R (R (R Z5349 u32 32) u96 96) u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2162,(R Z5797 u115 115),Z2162,Z2162⟩,⟨(R u126 Z3204 126),Z7495,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4870 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1322,(R Z5471 u124 124),Z1322,Z1322⟩,⟨Z2318,Z5875,Z2318,Z2318⟩,Z3633⟩,⟨⟨(R Z545 u79 79),(R (R (R Z4989 u32 32) u96 96) u124 124),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u1 Z1666 1),(R (R (R Z5602 u32 32) u96 96) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),Z6498,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3860⟩,⟨⟨Z758,(R (R (R Z5241 u32 32) u96 96) u114 114),Z758,Z758⟩,⟨Z1935,(R Z5725 u109 109),Z1935,Z1935⟩,⟨(R u57 Z2940 57),Z6955,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4370 u32 32) u96 96)⟩⟩,⟨⟨⟨Z87,(R (R Z4786 u32 32) u96 96),Z87,Z87⟩,⟨Z1110,(R Z5381 u127 127),Z1110,Z1110⟩,⟨Z2198,(R (R Z5815 u120 120) u127 127),Z2198,Z2198⟩,⟨Z3335,Z7602,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4893 u114 114) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,(R (R Z5502 u115 115) u127 127),Z1381,Z1381⟩,⟨(R u126 Z2390 126),Z6006,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3716⟩,⟨⟨(R u28 Z566 28),(R Z5019 u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u100 Z1739 100),(R (R Z5618 u32 32) u96 96),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2735,Z6600,Z2735,Z2735⟩,Z3883⟩,⟨⟨(R u1 Z817 1),Z5273,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1974,(R Z5743 u115 115),Z1974,Z1974⟩,⟨(R u121 Z2959 121),Z7101,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R (R Z4448 u32 32) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4812 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u23 (R u7 Z1146 7) 23),(R (R Z5407 u114 114) u127 127),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨Z2239,(R (R Z5833 u109 109) u124 124),Z2239,Z2239⟩,⟨Z3441,Z7675,Z3441,Z3441⟩⟩,⟨⟨Z472,(R (R Z4939 u32 32) u96 96),Z472,Z472⟩,⟨Z1469,(R (R (R Z5520 u32 32) u96 96) u127 127),Z1469,Z1469⟩,⟨Z2454,Z6086,Z2454,Z2454⟩,Z3760⟩,⟨⟨(R (R Z623 u5 5) u15 15),(R (R Z5044 u114 114) u120 120),(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5634 u32 32) u96 96),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u62 Z2774 62),Z6725,(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R Z4032 u115 115)⟩,⟨⟨(R u84 Z891 84),(R Z5296 u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z2053 u8 8) u36 36) u39 39),(R Z5761 u109 109),(R (R (R Z2053 u8 8) u36 36) u39 39),(R (R (R Z2053 u8 8) u36 36) u39 39)⟩,⟨(R u57 Z3021 57),Z7244,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4554⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4696 u115 115),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,(R (R Z5327 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2137,(R Z5783 u120 120),Z2137,Z2137⟩,⟨(R u62 Z3183 62),Z7384,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z298,(R Z4851 u109 109),Z298,Z298⟩,⟨Z1282,(R Z5456 u109 109),Z1282,Z1282⟩,⟨(R u100 Z2273 100),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3570⟩,⟨⟨Z503,(R Z4976 u120 120),Z503,Z503⟩,⟨(R u126 Z1544 126),(R (R Z5579 u115 115) u124 124),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2500,Z6406,Z2500,Z2500⟩,Z3827⟩,⟨⟨Z683,(R (R Z5222 u32 32) u96 96),Z683,Z683⟩,⟨Z1900,(R Z5709 u109 109),Z1900,Z1900⟩,⟨(R u23 Z2840 23),Z6869,(R u23 Z2840 23),(R u23 Z2840 23)⟩,(R (R Z4262 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4770,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,Z5364,Z1079,Z1079⟩,⟨Z2177,(R Z5801 u127 127),Z2177,Z2177⟩,⟨(R u126 Z3208 126),Z7518,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z386,(R Z4876 u109 109),Z386,Z386⟩,⟨(R Z1338 u92 92),(R Z5479 u124 124),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u62 Z2351 62),Z5923,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3647⟩,⟨⟨(R u28 Z552 28),Z5005,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u65 Z1694 65),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2579,Z6514,Z2579,Z2579⟩,Z3866⟩,⟨⟨(R (R (R Z783 u8 8) u15 15) u32 32),(R (R (R Z5245 u32 32) u96 96) u124 124),(R (R (R Z783 u8 8) u15 15) u32 32),(R (R (R Z783 u8 8) u15 15) u32 32)⟩,⟨Z1949,(R (R Z5730 u109 109) u124 124),Z1949,Z1949⟩,⟨(R u57 Z2944 57),Z6978,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4408⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4794 u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1123,(R Z5387 u120 120),Z1123,Z1123⟩,⟨Z2219,(R Z5819 u109 109),Z2219,Z2219⟩,⟨Z3353,Z7619,Z3353,Z3353⟩⟩,⟨⟨Z440,(R Z4899 u124 124),Z440,Z440⟩,⟨(R Z1390 u92 92),(R (R Z5507 u120 120) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2396 u109 109),Z6026,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3726⟩,⟨⟨Z577,(R Z5027 u124 124),Z577,Z577⟩,⟨(R u100 Z1751 100),(R (R (R Z5622 u32 32) u96 96) u120 120),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2744,Z6626,Z2744,Z2744⟩,Z3976⟩,⟨⟨(R u65 Z847 65),Z5278,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2010 71),(R Z5747 u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),Z7141,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4458 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨Z267,Z4819,Z267,Z267⟩,⟨(R u84 Z1220 84),(R Z5412 u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2243,(R (R Z5840 u114 114) u120 120),Z2243,Z2243⟩,⟨Z3454,Z7727,Z3454,Z3454⟩⟩,⟨⟨Z478,(R Z4949 u120 120),Z478,Z478⟩,⟨Z1487,(R Z5540 u124 124),Z1487,Z1487⟩,⟨Z2463,Z6250,Z2463,Z2463⟩,Z3775⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R (R Z5050 u115 115) u127 127),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u100 Z1851 100),(R (R (R (R Z5638 u32 32) u96 96) u114 114) u115 115),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u62 Z2783 62),Z6739,(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R Z4048 u127 127)⟩,⟨⟨(R u84 Z902 84),(R (R Z5300 u114 114) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z2067 100),(R (R Z5765 u109 109) u120 120),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z3031 57),Z7262,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4568 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4716 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1054,(R (R Z5341 u32 32) u96 96),Z1054,Z1054⟩,⟨Z2147,(R (R Z5787 u120 120) u127 127),Z2147,Z2147⟩,⟨(R u62 Z3193 62),Z7430,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4859,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 Z1291 28),(R Z5461 u120 120),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2281,(R (R Z5865 u115 115) u127 127),Z2281,Z2281⟩,Z3589⟩,⟨⟨Z522,(R (R Z4981 u32 32) u96 96),Z522,Z522⟩,⟨Z1566,(R Z5583 u127 127),Z1566,Z1566⟩,⟨Z2504,Z6434,Z2504,Z2504⟩,Z3833⟩,⟨⟨Z692,(R Z5232 u120 120),Z692,Z692⟩,⟨(R Z1921 u109 109),Z5713,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R (R (R (R Z2876 u87 87) u115 115) u120 120) u127 127),Z6911,(R (R (R (R Z2876 u87 87) u115 115) u120 120) u127 127),(R (R (R (R Z2876 u87 87) u115 115) u120 120) u127 127)⟩,Z4278⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4776 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1086,(R Z5370 u120 120),Z1086,Z1086⟩,⟨Z2186,(R (R Z5806 u114 114) u127 127),Z2186,Z2186⟩,⟨(R Z3232 u64 64),Z7563,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4883 u114 114),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u28 Z1342 28),(R Z5491 u120 120),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u62 Z2360 62),Z5970,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3677⟩,⟨⟨Z557,(R Z5010 u124 124),Z557,Z557⟩,⟨(R u65 Z1701 65),(R (R Z5610 u32 32) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2585,Z6570,Z2585,Z2585⟩,Z3875⟩,⟨⟨Z802,Z5261,Z802,Z802⟩,⟨Z1957,Z5734,Z1957,Z1957⟩,⟨(R u57 Z2948 57),Z7008,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4430 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),(R (R Z4800 u32 32) u96 96),(R (R (R Z165 u3 3) u20 20) u36 36),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,⟨Z1127,(R (R Z5395 u109 109) u124 124),Z1127,Z1127⟩,⟨Z2228,(R (R (R Z5823 u109 109) u114 114) u115 115),Z2228,Z2228⟩,⟨Z3373,Z7639,Z3373,Z3373⟩⟩,⟨⟨Z456,Z4922,Z456,Z456⟩,⟨(R u28 Z1397 28),(R (R Z5512 u32 32) u96 96),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2407,Z6058,Z2407,Z2407⟩,Z3737⟩,⟨⟨Z594,(R (R Z5034 u109 109) u124 124),Z594,Z594⟩,⟨Z1765,(R (R (R (R Z5626 u32 32) u96 96) u109 109) u114 114),Z1765,Z1765⟩,⟨Z2761,Z6650,Z2761,Z2761⟩,Z3992⟩,⟨⟨(R u65 Z854 65),(R Z5284 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2018 71),(R (R Z5752 u124 124) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7179,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R (R Z4466 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u8 8),(R (R Z4827 u32 32) u96 96),(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨(R u57 Z1242 57),(R (R Z5418 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2249,(R (R Z5846 u115 115) u127 127),Z2249,Z2249⟩,⟨Z3471,Z7778,Z3471,Z3471⟩⟩,⟨⟨Z482,(R Z4958 u109 109),Z482,Z482⟩,⟨Z1498,(R Z5549 u124 124),Z1498,Z1498⟩,⟨(R Z2477 u64 64),Z6313,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3782⟩,⟨⟨Z653,(R (R Z5055 u120 120) u127 127),Z653,Z653⟩,⟨(R u100 Z1857 100),(R (R (R (R Z5642 u32 32) u96 96) u114 114) u127 127),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u62 Z2790 62),Z6761,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4072 u32 32) u96 96)⟩,⟨⟨Z917,(R (R Z5305 u115 115) u124 124),Z917,Z917⟩,⟨(R Z2080 u120 120),(R Z5769 u115 115),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z3060 121),Z7278,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4612 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4737,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1070 u87 87),(R (R Z5345 u32 32) u96 96),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2157,(R (R Z5793 u109 109) u120 120),Z2157,Z2157⟩,⟨(R u126 Z3200 126),Z7460,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4865 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1305,Z5466,Z1305,Z1305⟩,⟨Z2297,(R (R Z5869 u120 120) u124 124),Z2297,Z2297⟩,Z3595⟩,⟨⟨(R Z540 u79 79),(R (R (R Z4985 u32 32) u96 96) u114 114),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R (R Z5598 u32 32) u96 96),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127)⟩,⟨(R u57 Z2509 57),Z6450,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3840⟩,⟨⟨Z701,(R (R Z5237 u32 32) u96 96),Z701,Z701⟩,⟨Z1925,(R Z5717 u109 109),Z1925,Z1925⟩,⟨(R (R Z2904 u52 52) u64 64),Z6923,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,(R Z4308 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4781 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1101,(R Z5374 u109 109),Z1101,Z1101⟩,⟨Z2190,(R (R Z5810 u115 115) u127 127),Z2190,Z2190⟩,⟨(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),Z7598,(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4888 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1347 28),(R (R Z5496 u114 114) u120 120),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u62 Z2367 62),Z5986,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3710⟩,⟨⟨(R u28 Z562 28),(R Z5015 u114 114),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1712,(R (R (R Z5614 u32 32) u96 96) u120 120),Z1712,Z1712⟩,⟨(R Z2634 u52 52),Z6589,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3879⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z5268,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1965,(R Z5739 u114 114),Z1965,Z1965⟩,⟨(R u121 Z2953 121),Z7064,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4440 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4807 u114 114),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u23 (R u7 Z1137 7) 23),(R Z5401 u124 124),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨Z2235,(R (R Z5828 u109 109) u115 115),Z2235,Z2235⟩,⟨Z3422,Z7661,Z3422,Z3422⟩⟩,⟨⟨Z464,Z4933,Z464,Z464⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R (R Z5516 u32 32) u96 96) u115 115),(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6070,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3750⟩,⟨⟨(R Z598 u92 92),Z5038,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u100 Z1793 100),(R (R (R (R Z5630 u32 32) u96 96) u109 109) u124 124),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2769,Z6705,Z2769,Z2769⟩,Z4012⟩,⟨⟨Z871,(R (R Z5291 u109 109) u127 127),Z871,Z871⟩,⟨(R u71 Z2023 71),Z5757,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7221,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4528⟩⟩,⟨⟨⟨Z290,(R (R Z4831 u32 32) u96 96),Z290,Z290⟩,⟨(R u121 Z1268 121),(R (R (R Z5435 u32 32) u96 96) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2258,(R (R Z5851 u120 120) u127 127),Z2258,Z2258⟩,⟨Z3489,Z7786,Z3489,Z3489⟩⟩,⟨⟨Z486,(R Z4965 u127 127),Z486,Z486⟩,⟨(R u62 Z1509 62),(R (R Z5565 u109 109) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2488,Z6354,Z2488,Z2488⟩,Z3789⟩,⟨⟨Z663,Z5201,Z663,Z663⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R (R (R Z5646 u32 32) u96 96) u115 115) u127 127),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u126 Z2818 126),Z6790,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4104 u115 115)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5310 u120 120) u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u57 Z2095 57),(R Z5773 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7326,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R Z4644 u109 109) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33231 ok33231)
