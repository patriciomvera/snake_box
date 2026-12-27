import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s25641 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033172022) (lf 57349) (lf 57349)) (node (lf 24741897609229) (lf 918844280247222330) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104419557713788998) (lf 8781316788803793485836) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3260743) (lf 891820483728162884) (lf 3260743) (lf 3260743))) (node (node (lf 352267) (lf 774704900767809564) (lf 352267) (lf 352267)) (node (lf 11437512781245968597014) (lf 7896161336625625464904) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1761487) (lf 6125039689778361270292) (lf 1761487) (lf 1761487)) (lf 3187075)) (node (node (lf 10182981046450943836164) (lf 125351036928040) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 125908377247941) (lf 9150612001129799385178) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906480301) (lf 7453232287984164061210) (lf 15906480301) (lf 15906480301)) (lf 128652189450280)) (node (node (lf 87046201075363972919820304) (lf 8265042159511796252716) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8634058124478226456714) (lf 6789140484234552836104) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3260687) (lf 972867685371740196) (lf 3260687) (lf 3260687)) (lf 1035945571099918422))) (node (node (node (lf 1138823) (lf 116561118134336) (lf 1138823) (lf 1138823)) (node (lf 1062944631225090188) (lf 1053958868151468090) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526963769417) (lf 6125039685380314759180) (lf 66526963769417) (lf 66526963769417)) (lf 3473749)) (node (node (lf 112711552966797) (lf 9150359765465805717532) (lf 112711552966797) (lf 112711552966797)) (node (lf 35738356244535) (lf 9150566955237920948296) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913024035) (lf 7305793440084505690132) (lf 6913024035) (lf 6913024035)) (lf 12885426183)) (node (node (lf 50031738724379) (lf 1053952271081603112) (lf 50031738724379) (lf 50031738724379)) (node (lf 98531217821735768159698950) (lf 6272523563778688778248) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958065) (lf 6125057710773940551712) (lf 1958065) (lf 1958065)) (lf 112159514787894)) (node (node (lf 2886000675) (lf 9150566939844758159404) (lf 2886000675) (lf 2886000675)) (node (lf 130305886822541) (lf 6789167505832317108232) (lf 130305886822541) (lf 130305886822541)) (node (lf 3522845) (lf 7231952430489609371686) (lf 3522845) (lf 3522845)) (lf 1117018061242564708))) (node (node (node (lf 11074084997) (lf 136352864600136) (lf 11074084997) (lf 11074084997)) (node (lf 16040468655) (lf 1117021358502264890) (lf 16040468655) (lf 16040468655)) (node (lf 1117012018962530504) (lf 6494019602851450667020) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3391845)) (node (node (lf 1695883) (lf 8265060165114212745244) (lf 1695883) (lf 1695883)) (node (lf 106115624272048) (lf 8486511192379956658252) (lf 106115624272048) (lf 106115624272048)) (node (lf 15503777959) (lf 7305649325995941199894) (lf 15503777959) (lf 15503777959)) (lf 16644137080)) (node (node (lf 86322065875085) (lf 1053959967663112232) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535120453641) (lf 7305577260705321746440) (lf 44535120453641) (lf 44535120453641)) (node (lf 16711876792) (lf 882793493264105504) (lf 16711876792) (lf 16711876792)) (lf 918844280247222279)) (node (node (lf 56628540203047) (lf 954873077803057206) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714443) (lf 828737103596027912) (lf 16040714443) (lf 16040714443)) (node (lf 3195179) (lf 7231916403891613597738) (lf 3195179) (lf 3195179)) (lf 136349911810076))) (node (node (node (lf 1630343) (lf 136353804124246) (lf 1630343) (lf 1630343)) (node (lf 106114751766673) (lf 9150548936441364922432) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101305045) (lf 882782498147827724) (lf 15101305045) (lf 15101305045)) (lf 3244399)) (node (node (lf 3288604689) (lf 918828887084204072) (lf 3288604689) (lf 3288604689)) (node (lf 1613893) (lf 8634103163766457532500) (lf 1613893) (lf 1613893)) (node (lf 1630361895557480490) (lf 891795194960723990) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 9328574504)) (node (node (lf 4228112407) (lf 1008900880973873196) (lf 4228112407) (lf 4228112407)) (node (lf 972888033719779464) (lf 5903651732698609958920) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 3383707) (lf 7969759141945038684196) (lf 3383707) (lf 3383707)) (lf 1026932874555457612)) (node (node (lf 31338833158153) (lf 1035945568885194806) (lf 31338833158153) (lf 31338833158153)) (node (lf 5839151171) (lf 972852292208951304) (lf 5839151171) (lf 5839151171)) (node (lf 3440955) (lf 7969885249331675054128) (lf 3440955) (lf 3440955)) (lf 105564659515436)))) (node (node (node (node (lf 548869) (lf 16643981366) (lf 548869) (lf 548869)) (node (lf 1351106279510409228) (lf 1008916274136809530) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14430036119) (lf 675616915288408076) (lf 14430036119) (lf 14430036119)) (node (lf 3195211) (lf 972885277557784644) (lf 3195211) (lf 3195211))) (node (node (lf 1400971) (lf 963856087935942684) (lf 1400971) (lf 1400971)) (node (lf 66524279136297) (lf 8486457146985404858440) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510288977) (lf 720657309608706068) (lf 6510288977) (lf 6510288977)) (lf 1105931)) (node (node (lf 14295408773) (lf 954868679756480552) (lf 14295408773) (lf 14295408773)) (node (lf 8412670172896167502018) (lf 9150612004428334268512) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1648378493358686254) (lf 6789167515727921758234) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 954857688062918700)) (node (node (lf 123705863954589) (lf 8043699245025388494892) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535388921925) (lf 738665111048454152) (lf 44535388921925) (lf 44535388921925)) (node (lf 3195157) (lf 7231889380094826070054) (lf 3195157) (lf 3195157)) (lf 1026940568519524363))) (node (node (node (lf 1089541) (lf 125357211287616) (lf 1089541) (lf 1089541)) (node (lf 3288719399) (lf 1117010363385823290) (lf 3288719399) (lf 3288719399)) (node (lf 119311441764553) (lf 720652911562194956) (lf 119311441764553) (lf 119311441764553)) (lf 3178841)) (node (node (lf 7527046286980976582794) (lf 1026906483658768412) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11732417495893667069982) (lf 9150593976835685220424) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1603336999258325028) (lf 7969885233938512265236) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 13691347020)) (node (node (lf 981871590655615114) (lf 1008918473160097832) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 127008023044291) (lf 7453115184498247565320) (lf 127008023044291) (lf 127008023044291)) (node (lf 811091) (lf 6272640670563140157472) (lf 811091) (lf 811091)) (lf 123154631229494)) (node (node (lf 55528357437477) (lf 9150593961442522431532) (lf 55528357437477) (lf 55528357437477)) (node (lf 1062970472097464460) (lf 7969759126551875895304) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 3277089) (lf 7969822193439333613606) (lf 3277089) (lf 3277089)) (lf 94568469331996))) (node (node (node (lf 13221601413) (lf 128656551526476) (lf 13221601413) (lf 13221601413)) (node (lf 12819226791) (lf 8043681241621995257920) (lf 12819226791) (lf 12819226791)) (node (lf 50033349713947) (lf 765688907835981836) (lf 50033349713947) (lf 50033349713947)) (lf 3539301)) (node (node (lf 1433759) (lf 9150539909450900865052) (lf 1433759) (lf 1433759)) (node (lf 106115221553312) (lf 8634112166567665778764) (lf 106115221553312) (lf 106115221553312)) (node (lf 2040039) (lf 7305658333195195957270) (lf 2040039) (lf 2040039)) (lf 900805696709787676)) (node (node (lf 121506572181645) (lf 1053962166686400552) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933166948361) (lf 8781316786604770230280) (lf 48933166948361) (lf 48933166948361)) (node (lf 1949886) (lf 6494001601647080685604) (lf 1949886) (lf 1949886)) (lf 981894679258415176)) (node (node (lf 11678310534) (lf 1026930672914726966) (lf 11678310534) (lf 11678310534)) (node (lf 44535523156041) (lf 7305766411889671651336) (lf 44535523156041) (lf 44535523156041)) (node (lf 3522861) (lf 7453340383171314171946) (lf 3522861) (lf 3522861)) (lf 12885426216))) (node (node (node (lf 9740205138888510980100) (lf 128657491050586) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 864788446912544912) (lf 9150593972437638709312) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832803997) (lf 972854491232206860) (lf 14832803997) (lf 14832803997)) (lf 3482023)) (node (node (lf 10805715085) (lf 1008900880973791272) (lf 10805715085) (lf 10805715085)) (node (lf 55531042086981) (lf 8412697199984778100822) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071986469458493610) (lf 6051252716781923729434) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 112159246352424)) (node (node (lf 1319071) (lf 1008900880973905964) (lf 1319071) (lf 1319071)) (node (lf 58829979623499) (lf 7305604282303086018568) (lf 58829979623499) (lf 58829979623499)) (node (lf 3260681) (lf 7305703376888051138596) (lf 3260681) (lf 3260681)) (lf 963886877818667092)) (node (node (lf 32438747504683) (lf 1117012562409111606) (lf 32438747504683) (lf 32438747504683)) (node (lf 1531272257522516036) (lf 5903624713299868942348) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3309887) (lf 7453367412465659838520) (lf 3309887) (lf 3309887)) (lf 117659287601196)))) (node (node (node (node (lf 548875) (lf 14227767354) (lf 548875) (lf 548875)) (node (lf 130303739125901) (lf 1117002666804314170) (lf 130303739125901) (lf 130303739125901)) (node (lf 48934106603593) (lf 6493947545257412608012) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211601) (lf 7969903275824812474438) (lf 3211601) (lf 3211601))) (node (node (lf 42334217674757) (lf 774704901438930972) (lf 42334217674757) (lf 42334217674757)) (node (lf 1405189058732695592) (lf 8265105225299742343240) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 15101304993) (lf 6789149498030877360148) (lf 15101304993) (lf 15101304993)) (lf 10470088732)) (node (node (lf 10256777031044682629126) (lf 1026926274868150312) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8412670172895966150788) (lf 9150621013826612281444) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1958119) (lf 7969759136447480545306) (lf 1958119) (lf 1958119)) (lf 981879286095626284)) (node (node (lf 864779649745649808) (lf 8043735273822407524396) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1495239061920104516) (lf 6789149491433807593480) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3211543) (lf 8781415882289246978086) (lf 3211543) (lf 3211543)) (lf 1026943869671735392))) (node (node (node (lf 4630585349) (lf 112163608428616) (lf 4630585349) (lf 4630585349)) (node (lf 4228243499) (lf 1026943867054456890) (lf 4228243499) (lf 4228243499)) (node (lf 136903762043081) (lf 7231862344203410636812) (lf 136903762043081) (lf 136903762043081)) (lf 3391835)) (node (node (lf 81605370723245044590002182) (lf 7379562406379015110684) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1581121) (lf 8634112164368642523208) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 5903651740395191353366) (lf 15369543845) (lf 15369543845)) (lf 14630871130)) (node (node (lf 18143888236565) (lf 963886874261880872) (lf 18143888236565) (lf 18143888236565)) (node (lf 8486466154191170060422) (lf 5682263782215928414216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121147447) (lf 747685504442744864) (lf 8121147447) (lf 8121147447)) (lf 109960491499578)) (node (node (lf 15369347237) (lf 9150638997438796218412) (lf 15369347237) (lf 15369347237)) (node (lf 5436465227) (lf 7453277314084833198088) (lf 5436465227) (lf 5436465227)) (node (lf 3326245) (lf 7453367402570055188518) (lf 3326245) (lf 3326245)) (lf 112160655638556))) (node (node (node (lf 1105927) (lf 125358553464916) (lf 1105927) (lf 1105927)) (node (lf 35737416605737) (lf 8633977051981774651456) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832853195) (lf 7305703363693911605260) (lf 14832853195) (lf 14832853195)) (lf 3539303)) (node (node (lf 1187857) (lf 8486511165991677591580) (lf 1187857) (lf 1187857)) (node (lf 6644342851) (lf 8412679184486756958292) (lf 6644342851) (lf 6644342851)) (node (lf 2040009) (lf 792716003158392854) (lf 2040009) (lf 2040009)) (lf 981870490002604060)) (node (node (lf 990878240020267148) (lf 1053965465221333032) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 110514274869385) (lf 6124994647185017716744) (lf 110514274869385) (lf 110514274869385)) (node (lf 3162371) (lf 7453232293481722200100) (lf 3162371) (lf 3162371)) (lf 1053952273296474184)) (node (node (lf 26940786663461) (lf 1008918473160097846) (lf 26940786663461) (lf 26940786663461)) (node (lf 101553310987325458780586000) (lf 882780299124572168) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3309873) (lf 828759093828583472) (lf 3309873) (lf 3309873)) (lf 14362001448))) (node (node (node (lf 900799099506311300) (lf 128657893703776) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12416491669) (lf 7822338331533634011208) (lf 12416491669) (lf 12416491669)) (node (lf 1843419) (lf 6125012668180596998164) (lf 1843419) (lf 1843419)) (lf 3473779)) (node (node (lf 11879587985) (lf 117653515976744) (lf 11879587985) (lf 11879587985)) (node (lf 97926681115943860034904068) (lf 9150593984532266614870) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15906726117) (lf 7231844337501482516506) (lf 15906726117) (lf 15906726117)) (lf 119855827861544)) (node (node (lf 12819095703) (lf 7379562415175108132908) (lf 12819095703) (lf 12819095703)) (node (lf 129206509478091) (lf 6493974564656153624584) (lf 129206509478091) (lf 129206509478091)) (node (lf 3195149) (lf 828752496758816804) (lf 3195149) (lf 3195149)) (lf 1026937272333533268)) (node (node (lf 129204361732267) (lf 1117015860944044086) (lf 129204361732267) (lf 129204361732267)) (node (lf 119311307415701) (lf 6493920523659648335884) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195205) (lf 7969885253729721565240) (lf 3195205) (lf 3195205)) (lf 128654404042796)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15435874362) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 1117004865827602490) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426882121) (lf 7453178237092054122508) (lf 66526426882121) (lf 66526426882121)) (lf 3342673)) (node (node (lf 81000834017446539126980612) (lf 7895981168451274506268) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 172627486793770) (lf 8265123239698251857992) (lf 172627486793770) (lf 172627486793770)) (node (lf 6913040483) (lf 7305739396888977145876) (lf 6913040483) (lf 6913040483)) (lf 11543863340)) (node (node (lf 10604437638) (lf 954873077803057192) (lf 10604437638) (lf 10604437638)) (node (lf 47834058006599) (lf 5534653800828964536328) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943847) (lf 7305793443383040573466) (lf 16040943847) (lf 16040943847)) (lf 1035922481624170540)) (node (node (lf 1008911880453079184) (lf 9150539918246993887276) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 112713566560397) (lf 747672310303211528) (lf 112713566560397) (lf 112713566560397)) (node (lf 3326231) (lf 7453277330577507614758) (lf 3326231) (lf 3326231)) (lf 1117015862219309152))) (node (node (node (lf 2483200005) (lf 123158724870216) (lf 2483200005) (lf 2483200005)) (node (lf 7449600047) (lf 1035953265466703930) (lf 7449600047) (lf 7449600047)) (node (lf 136904298930377) (lf 7231871351402665394188) (lf 136904298930377) (lf 136904298930377)) (lf 3539291)) (node (node (lf 1433745) (lf 8265042150715703230492) (lf 1433745) (lf 1433745)) (node (lf 106115691389105) (lf 9150539935839179931724) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400242012121219110) (lf 7305631311597431685142) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 15436144742)) (node (node (lf 1279038238836817932) (lf 1053958868151468072) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 44535120453701) (lf 6493920521460625080328) (lf 44535120453701) (lf 44535120453701)) (node (lf 2039929) (lf 7453313356075991760928) (lf 2039929) (lf 2039929)) (lf 900825483422728203)) (node (node (lf 30239321546787) (lf 900825483422728246) (lf 30239321546787) (lf 30239321546787)) (node (lf 7449731147) (lf 7010591485112017682440) (lf 7449731147) (lf 7449731147)) (node (lf 3260711) (lf 891803991053746214) (lf 3260711) (lf 3260711)) (lf 123155772080156))) (node (node (node (lf 581639) (lf 123159664394326) (lf 581639) (lf 581639)) (node (lf 11215908654132681342992) (lf 8043735284817523802176) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101305051) (lf 828739302619283468) (lf 15101305051) (lf 15101305051)) (lf 3457387)) (node (node (lf 5435957261) (lf 9150638988642703196188) (lf 5435957261) (lf 5435957261)) (node (lf 13356277955) (lf 9150566961834990714964) (lf 13356277955) (lf 13356277955)) (node (lf 61030076604459) (lf 7305793441184017317910) (lf 61030076604459) (lf 61030076604459)) (lf 1035913685531148316)) (node (node (lf 2214846487) (lf 1117019159478976552) (lf 2214846487) (lf 2214846487)) (node (lf 14564270277) (lf 7231799291609604079624) (lf 14564270277) (lf 14564270277)) (node (lf 3260675) (lf 7010528450110397169700) (lf 3260675) (lf 3260675)) (lf 963882479772155980)) (node (node (lf 26940786663433) (lf 1026937269984591926) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396644407632368042000) (lf 891787498379329544) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3522871) (lf 7305793455477668479024) (lf 3522871) (lf 3522871)) (lf 15435874344))) (node (node (node (lf 109960827576452) (lf 136354743648356) (lf 109960827576452) (lf 109960827576452)) (node (lf 31339772698647) (lf 8412634141893413404744) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794263) (lf 7305604288900155785236) (lf 1794263) (lf 1794263)) (lf 3375481)) (node (node (lf 1812127763) (lf 116553870164008) (lf 1812127763) (lf 1812127763)) (node (lf 125908377182403) (lf 8412724223781565628506) (lf 125908377182403) (lf 125908377182403)) (node (lf 1941709) (lf 6272631660065350516762) (lf 1941709) (lf 1941709)) (lf 125353654517800)) (node (node (lf 35736342749213) (lf 9150449846254446313516) (lf 35736342749213) (lf 35736342749213)) (node (lf 120410416439491) (lf 720650712538939400) (lf 120410416439491) (lf 120410416439491)) (node (lf 3326221) (lf 882795692287361060) (lf 3326221) (lf 3326221)) (lf 1117009265149542484)) (node (node (lf 128654538793098) (lf 1117019159478976566) (lf 128654538793098) (lf 128654538793098)) (node (lf 118761551593620) (lf 7305577262904345001996) (lf 118761551593620) (lf 118761551593620)) (node (lf 3342661) (lf 7969876249829001691198) (lf 3342661) (lf 3342661)) (lf 13422362678))))) (node (node (node (node (node (lf 90117) (lf 15301640246) (lf 90117) (lf 90117)) (node (lf 26941055082509) (lf 954873077803057210) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564384967) (lf 5682272791614206427148) (lf 14564384967) (lf 14564384967)) (node (lf 3293511) (lf 7969885260326791331908) (lf 3293511) (lf 3293511))) (node (node (lf 614411) (lf 85765531172892) (lf 614411) (lf 614411)) (node (lf 1515577) (lf 8043735289215570313288) (lf 1515577) (lf 1515577)) (node (lf 1761439) (lf 6272613642368306118676) (lf 1761439) (lf 1761439)) (lf 3219847)) (node (node (lf 1243039678052057092) (lf 136347495383080) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 117111747289221) (lf 9150621008329054142554) (lf 117111747289221) (lf 117111747289221)) (node (lf 1957999) (lf 747682205907861530) (lf 1957999) (lf 1957999)) (lf 136348770959400)) (node (node (lf 10625756967207516225552) (lf 8412616112101741101100) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8634058123378647646346) (lf 7231862342004387381256) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3293455) (lf 6494019617145101828134) (lf 3293455) (lf 3293455)) (lf 1053959969609433174))) (node (node (node (lf 1597575) (lf 117660629778496) (lf 1597575) (lf 1597575)) (node (lf 1062946280693858444) (lf 1117009263874179130) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12691792317210438565960) (lf 6272613637970259607564) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3490133)) (node (node (lf 6346382602072256233604) (lf 864776894657511452) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35738356211759) (lf 8412724213885960978504) (lf 35738356211759) (lf 35738356211759)) (node (lf 1876069) (lf 882786896194338836) (lf 1876069) (lf 1876069)) (lf 12886007872)) (node (node (lf 85231410240267290920763402) (lf 954875276826345512) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 118210990497987) (lf 6493884492663606050824) (lf 118210990497987) (lf 118210990497987)) (node (lf 1941681) (lf 6272631663363885400096) (lf 1941681) (lf 1941681)) (lf 116557292929078)) (node (node (lf 6644129827) (lf 8412724198492798189612) (lf 6644129827) (lf 6644129827)) (node (lf 1062970472097464516) (lf 7010528434717234380808) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 3178785) (lf 7305739406784581795878) (lf 3178785) (lf 3178785)) (lf 1117019160485757030))) (node (node (node (lf 13221568645) (lf 117661435084876) (lf 13221568645) (lf 13221568645)) (node (lf 11745452199) (lf 7527172407557188288576) (lf 11745452199) (lf 11745452199)) (node (lf 1117015867454570696) (lf 6789167508031340363788) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3424613)) (node (node (lf 1302663) (lf 9150503880653881835548) (lf 1302663) (lf 1302663)) (node (lf 106115624272032) (lf 9150593979034708475980) (lf 106115624272032) (lf 106115624272032)) (node (lf 131407143297191) (lf 738672807629848598) (lf 131407143297191) (lf 131407143297191)) (lf 85771235426332)) (node (node (lf 88521223348365) (lf 1117010363385823272) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933166964745) (lf 7453151213295266594824) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941725) (lf 7969876233336327274528) (lf 1941725) (lf 1941725)) (lf 918844284475113544)) (node (node (lf 88858040197222780681601030) (lf 963880277192015926) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695943) (lf 7969822176946659196936) (lf 1695943) (lf 1695943)) (node (lf 3244331) (lf 7969786166841337839658) (lf 3244331) (lf 3244331)) (lf 11543085096))) (node (node (node (lf 1122313) (lf 123159932829786) (lf 1122313) (lf 1122313)) (node (lf 12953460909) (lf 9150566950839874437184) (lf 12953460909) (lf 12953460909)) (node (lf 15101305037) (lf 7969876222341210996748) (lf 15101305037) (lf 15101305037)) (lf 3285391)) (node (node (lf 5436088337) (lf 954857684640038952) (lf 5436088337) (lf 5436088337)) (node (lf 46734412161093) (lf 9150611997831264501844) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407411765419) (lf 7969885235038023893014) (lf 131407411765419) (lf 131407411765419)) (lf 109960223064104)) (node (node (lf 10805829787) (lf 1116987273641377836) (lf 10805829787) (lf 10805829787)) (node (lf 1663051) (lf 6272586614173472079880) (lf 1663051) (lf 1663051)) (node (lf 3178761) (lf 8781415881189735350308) (lf 3178761) (lf 3178761)) (lf 1053954472319729740)) (node (node (lf 31339370061833) (lf 1117010363385823286) (lf 31339370061833) (lf 31339370061833)) (node (lf 5839151123) (lf 8781623031379431981064) (lf 5839151123) (lf 5839151123)) (node (lf 3473723) (lf 972874282441506864) (lf 3473723) (lf 3473723)) (lf 109962706092076)))) (node (node (node (node (lf 155655) (lf 12885426234) (lf 155655) (lf 155655)) (node (lf 97318390292645) (lf 1026930672914726970) (lf 97318390292645) (lf 97318390292645)) (node (lf 118761685827734) (lf 6051225687487578062860) (lf 118761685827734) (lf 118761685827734)) (node (lf 3244363) (lf 1071964470836330564) (lf 3244363) (lf 3244363))) (node (node (lf 1663115) (lf 1008892084880736284) (lf 1663115) (lf 1663115)) (node (lf 66524816023593) (lf 8634031099575349706824) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332287299617) (lf 7969714097152671875092) (lf 53332287299617) (lf 53332287299617)) (lf 85771235328007)) (node (node (lf 116558702747780) (lf 963875879145439272) (lf 116558702747780) (lf 116558702747780)) (node (lf 7822338331541218279556) (lf 8634112177562782056544) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040943847) (lf 7010528444612839030810) (lf 16040943847) (lf 16040943847)) (lf 954857688331354156)) (node (node (lf 106113677893777) (lf 8265060173910305767468) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535388921869) (lf 7969732104954111623176) (lf 44535388921869) (lf 44535388921869)) (node (lf 3227925) (lf 7453250308979743342630) (lf 3227925) (lf 3227925)) (lf 1026940571136852058))) (node (node (node (lf 872488965) (lf 126456722931776) (lf 872488965) (lf 872488965)) (node (lf 4228259887) (lf 1008926169741606970) (lf 4228259887) (lf 4228259887)) (node (lf 136903762043093) (lf 7969714092754625363980) (lf 136903762043093) (lf 136903762043093)) (lf 3227993)) (node (node (lf 7527046286980775231620) (lf 1116978477548355612) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953575599) (lf 8486529204579442917448) (lf 12953575599) (lf 12953575599)) (node (lf 1603336999258325028) (lf 909808493958610964) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 14228185172)) (node (node (lf 119857237680266) (lf 1026932871938015272) (lf 119857237680266) (lf 119857237680266)) (node (lf 127008023109831) (lf 630578719991365640) (lf 127008023109831) (lf 127008023109831)) (node (lf 203417570787410) (lf 6494001599448057430048) (lf 203417570787410) (lf 203417570787410)) (lf 125353386082358)) (node (node (lf 10773096719422698307588) (lf 9150611975841031946284) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8707854107422429315212) (lf 6789194527430081380360) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3326241) (lf 8781478932684030279718) (lf 3326241) (lf 3326241)) (lf 10469425180))) (node (node (node (lf 11074183301) (lf 136353133035596) (lf 11074183301) (lf 11074183301)) (node (lf 16040452263) (lf 8265042170506912530496) (lf 16040452263) (lf 16040452263)) (node (lf 190221619183690) (lf 7969759128750899150860) (lf 190221619183690) (lf 190221619183690)) (lf 3359079)) (node (node (lf 1695903) (lf 9150548916650155622428) (lf 1695903) (lf 1695903)) (node (lf 1597507) (lf 9150621000632472748108) (lf 1597507) (lf 1597507)) (node (lf 1892553) (lf 747680006884605974) (lf 1892553) (lf 1892553)) (lf 918820095219302428)) (node (node (lf 720662262378037388) (lf 1117012562409111592) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 48933703852041) (lf 5682272789415183171592) (lf 48933703852041) (lf 48933703852041)) (node (lf 991329) (lf 6789149506826970382372) (lf 991329) (lf 991329)) (lf 1008916277022687304)) (node (node (lf 126455515504774) (lf 1053952271081603126) (lf 126455515504774) (lf 126455515504774)) (node (lf 53331750412361) (lf 7969849198544423469064) (lf 53331750412361) (lf 53331750412361)) (node (lf 3178801) (lf 882798990822244394) (lf 3178801) (lf 3178801)) (lf 13422362664))) (node (node (node (lf 79791760605864921497911300) (lf 136354072559706) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1515685) (lf 9150611986836148224064) (lf 1515685) (lf 1515685)) (node (lf 14832738461) (lf 5682272796012252938260) (lf 14832738461) (lf 14832738461)) (lf 3359091)) (node (node (lf 11879456909) (lf 1035922479140667432) (lf 11879456909) (lf 11879456909)) (node (lf 97926090784102505085681668) (lf 9150566962934502342742) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 129758144315562) (lf 6125039693076896153626) (lf 129758144315562) (lf 129758144315562)) (lf 112159514787880)) (node (node (lf 10671579287) (lf 1026915279751823404) (lf 10671579287) (lf 10671579287)) (node (lf 99739700883462732043010058) (lf 6051252706886319079432) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3293449) (lf 7453277329477995986980) (lf 3293449) (lf 3293449)) (lf 981901276328181844)) (node (node (lf 32438613270563) (lf 1026943867054456886) (lf 32438613270563) (lf 32438613270563)) (node (lf 1531272257522515988) (lf 6051198665889813790732) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3350935) (lf 882806687403638840) (lf 3350935) (lf 3350935)) (lf 119858310889516)))) (node (node (node (node (lf 286739) (lf 14362001466) (lf 286739) (lf 286739)) (node (lf 97318390243469) (lf 1008918473160097850) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426882133) (lf 6789095450437302304780) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244369) (lf 972886377069412422) (lf 3244369) (lf 3244369))) (node (node (lf 42334217805837) (lf 7379472334386467536924) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711688377) (lf 8412679177889687191624) (lf 16711688377) (lf 16711688377)) (node (lf 15101272225) (lf 7305658332095684329492) (lf 15101272225) (lf 15101272225)) (lf 10470121500)) (node (node (lf 10256777044238822162438) (lf 1053947873035026472) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8412670172896167501956) (lf 9150639028225121796196) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16040911055) (lf 7453313352777456877594) (lf 16040911055) (lf 16040911055)) (lf 1008900883859898412)) (node (node (lf 1008894837821505680) (lf 8265096202707324796972) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1495237412451287052) (lf 7231871349203642138632) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3227927) (lf 6789194543922755797030) (lf 3227927) (lf 3227927)) (lf 1035951068658057312))) (node (node (node (lf 1409392645) (lf 116561655005256) (lf 1409392645) (lf 1409392645)) (node (lf 7449468971) (lf 1035951066443415610) (lf 7449468971) (lf 7449468971)) (node (lf 123709622493385) (lf 7969732107153134878732) (lf 123709622493385) (lf 123709622493385)) (lf 3440987)) (node (node (lf 1187979) (lf 9150449837458353291292) (lf 1187979) (lf 1187979)) (node (lf 35738356162593) (lf 9150620998433449492552) (lf 35738356162593) (lf 35738356162593)) (node (lf 129757741613220) (lf 6051225692985136201750) (lf 129757741613220) (lf 129757741613220)) (lf 15033491552)) (node (node (lf 18143888236557) (lf 981901273039798312) (lf 18143888236557) (lf 18143888236557)) (node (lf 8486466157489772093574) (lf 5903624711100845686792) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7986798679) (lf 7969741125347505913888) (lf 7986798679) (lf 7986798679)) (lf 117656804573242)) (node (node (lf 125905692565637) (lf 109955995090998) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465223) (lf 792708306576998408) (lf 5436465223) (lf 5436465223)) (node (lf 3162407) (lf 882796791798988838) (lf 3162407) (lf 3162407)) (lf 116558702215196))) (node (node (node (lf 73735) (lf 126458065109076) (lf 73735) (lf 73735)) (node (lf 26941055115281) (lf 9150485886046581620800) (lf 26941055115281) (lf 26941055115281)) (node (lf 14832853147) (lf 7969786150348663422988) (lf 14832853147) (lf 14832853147)) (lf 3359083)) (node (node (lf 1140957193) (lf 9150593952646429409308) (lf 1140957193) (lf 1140957193)) (node (lf 5033746499) (lf 8634040113371674230868) (lf 5033746499) (lf 5033746499)) (node (lf 136354878750920) (lf 7305739397988488773654) (lf 136354878750920) (lf 136354878750920)) (lf 1008892087498440732)) (node (node (lf 990879889489035404) (lf 1117015860944044072) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14564270279) (lf 6272568599774962565128) (lf 14564270279) (lf 14564270279)) (node (lf 3187075) (lf 7969741127546529169444) (lf 3187075) (lf 3187075)) (lf 1117002668079775816)) (node (node (lf 31338833174565) (lf 1026932871938015286) (lf 31338833174565) (lf 31338833174565)) (node (lf 12396576851988690042896) (lf 7969876220142187741192) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3359031) (lf 7969822198936891752496) (lf 3359031) (lf 3359031)) (lf 14630469672))) (node (node (node (lf 900799099506311300) (lf 136354475212896) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12349374612) (lf 7896125307828606435400) (lf 12349374612) (lf 12349374612)) (node (lf 1843415) (lf 6272586620770541846548) (lf 1843415) (lf 1843415)) (lf 3506547)) (node (node (lf 792721505079361672) (lf 136347495350312) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 117111478853827) (lf 9150611998930776129622) (lf 117111478853827) (lf 117111478853827)) (node (lf 15906726093) (lf 7305631313796454940698) (lf 15906726093) (lf 15906726093)) (lf 119856096297000)) (node (node (lf 1302679) (lf 7527136367765052981292) (lf 1302679) (lf 1302679)) (node (lf 120410282221763) (lf 6789122469836043321352) (lf 120410282221763) (lf 120410282221763)) (node (lf 3244301) (lf 7969822192339821985828) (lf 3244301) (lf 3244301)) (lf 1026937272601968724)) (node (node (lf 95669055742090) (lf 1035953265466703926) (lf 95669055742090) (lf 95669055742090)) (node (lf 121510330671253) (lf 6789068428839538032652) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227973) (lf 909828285167910968) (lf 3227973) (lf 3227973)) (lf 136350985551916)))) (node (node (node (node (lf 1106053) (lf 16643981370) (lf 1106053) (lf 1106053)) (node (lf 792728653582860428) (lf 1008922871206674490) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53332287332425) (lf 693631313797922828) (lf 53332287332425) (lf 53332287332425)) (lf 3375445)) (node (node (lf 95118293082253) (lf 8264916049926136627228) (lf 95118293082253) (lf 95118293082253)) (node (lf 172627486793754) (lf 8412697192288196706376) (lf 172627486793754) (lf 172627486793754)) (node (lf 7181475939) (lf 828743700665794580) (lf 7181475939) (lf 7181475939)) (lf 1105974)) (node (node (lf 117658348609670) (lf 981894675969933352) (lf 117658348609670) (lf 117658348609670)) (node (lf 56630687899719) (lf 5682227753418909384712) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911055) (lf 882790194729222170) (lf 16040911055) (lf 16040911055)) (lf 1053936880133685292)) (node (node (lf 1008911880453062800) (lf 9150548925446248644652) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 121509793849485) (lf 7969741112153366380552) (lf 121509793849485) (lf 121509793849485)) (node (lf 3162395) (lf 7969786164642314584102) (lf 3162395) (lf 3162395)) (lf 1035953267949748324))) (node (node (node (lf 4630683653) (lf 125357748158536) (lf 4630683653) (lf 4630683653)) (node (lf 11879702699) (lf 1053967664244621370) (lf 11879702699) (lf 11879702699)) (node (lf 9150593986187843240136) (lf 7305658327697637818380) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3318163)) (node (node (lf 1695889) (lf 8412616103305648078876) (lf 1695889) (lf 1695889)) (node (lf 106115691389089) (lf 9150548943038434689100) (lf 106115691389089) (lf 106115691389089)) (node (lf 13208400238163494748198) (lf 720658409120333846) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 15704580202)) (node (node (lf 88521223397525) (lf 1117009263874179112) (lf 88521223397525) (lf 88521223397525)) (node (lf 48933166964805) (lf 6789068426640514777096) (lf 48933166964805) (lf 48933166964805)) (node (lf 8120901689) (lf 7969822190140798730272) (lf 8120901689) (lf 8120901689)) (lf 918839882200645639)) (node (node (lf 30239724216359) (lf 963875879145439286) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449731143) (lf 7231952413996934955016) (lf 7449731143) (lf 7449731143)) (node (lf 3309863) (lf 7969885243834116915238) (lf 3309863) (lf 3309863)) (lf 125354795368476))) (node (node (node (lf 1122439) (lf 125358687682646) (lf 1122439) (lf 1122439)) (node (lf 11215908654132681310224) (lf 8265096213702441074752) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14832853205) (lf 7969822179145682452492) (lf 14832853205) (lf 14832853205)) (lf 3506539)) (node (node (lf 2214731785) (lf 94561892663336) (lf 2214731785) (lf 2214731785)) (node (lf 13624713411) (lf 8412724220483030745172) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545429098570) (lf 882787995705966614) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1053928084040663068)) (node (node (lf 4228128799) (lf 1117021358502264872) (lf 4228128799) (lf 4228128799)) (node (lf 119310502109321) (lf 7305586267904576503816) (lf 119310502109321) (lf 119310502109321)) (node (lf 3318163) (lf 7231889378995314442276) (lf 3318163) (lf 3318163)) (lf 981896878281670732)) (node (node (lf 31338833174537) (lf 1117009263874179126) (lf 31338833174537) (lf 31338833174537)) (node (lf 5839167571) (lf 7969885227341442498568) (lf 5839167571) (lf 5839167571)) (node (lf 3277113) (lf 882802289357127728) (lf 3277113) (lf 3277113)) (lf 15704342568))) (node (node (node (lf 1138699) (lf 128658296356966) (lf 1138699) (lf 1138699)) (node (lf 34638307581975) (lf 8486421118188385828936) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698602655) (lf 693635711844433940) (lf 14698602655) (lf 14698602655)) (lf 3408249)) (node (node (lf 1220629) (lf 117653516009512) (lf 1220629) (lf 1220629)) (node (lf 117111747322053) (lf 8486511200076538052698) (lf 117111747322053) (lf 117111747322053)) (node (lf 1941677) (lf 6493992588950267789338) (lf 1941677) (lf 1941677)) (lf 126452897726504)) (node (node (lf 53330676293661) (lf 7527172396562072010796) (lf 53330676293661) (lf 53330676293661)) (node (lf 129207314768067) (lf 6125057697579801018376) (lf 129207314768067) (lf 129207314768067)) (node (lf 3162383) (lf 7969876235535350530084) (lf 3162383) (lf 3162383)) (lf 981902375571374166)) (node (node (lf 1417261) (lf 1117021358502264886) (lf 1417261) (lf 1417261)) (node (lf 120960574849172) (lf 7453151215494289850380) (lf 120960574849172) (lf 120960574849172)) (node (lf 3162439) (lf 891817185193279550) (lf 3162439) (lf 3162439)) (lf 13690830902))))) (node (node (node (node (node (lf 155653) (lf 15435874358) (lf 155653) (lf 155653)) (node (lf 1351106279510458404) (lf 963880277192015930) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14564384919) (lf 7231799293808627335180) (lf 14564384919) (lf 14564384919)) (node (lf 3342663) (lf 909834882237677636) (lf 3342663) (lf 3342663))) (node (node (lf 1155211) (lf 864776894657396764) (lf 1155211) (lf 1155211)) (node (lf 35737953558569) (lf 8265096218100487585864) (lf 35737953558569) (lf 35737953558569)) (node (lf 1008926177661403294) (lf 7231844334202947633172) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 3416479)) (node (node (lf 10537312389) (lf 900825483422728232) (lf 10537312389) (lf 10537312389)) (node (lf 125907840311429) (lf 9150639022727563657306) (lf 125907840311429) (lf 125907840311429)) (node (lf 13503516619794991923246) (lf 7969741122048971030554) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 900814492802809900)) (node (node (lf 10625756967207516209168) (lf 8633977040986658373676) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 8634058124478159274122) (lf 7305649318299359805448) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3326223) (lf 6789167522324991524902) (lf 3326223) (lf 3326223)) (lf 1008926172627337306))) (node (node (node (lf 1597579) (lf 119859653066816) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 981902372551442490) (lf 1433647) (lf 1433647)) (node (lf 12691900407449987498056) (lf 7231844329804901122060) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3359063)) (node (node (lf 7526974222789667537028) (lf 900805692213346332) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 34638576148527) (lf 8486511190180933402696) (lf 34638576148527) (lf 34638576148527)) (node (lf 195719848542276) (lf 7969876226739257507860) (lf 195719848542276) (lf 195719848542276)) (lf 13422878792)) (node (node (lf 85232590831888008332066826) (lf 963882476215304232) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 127007486189767) (lf 7231754255613330292744) (lf 127007486189767) (lf 127007486189767)) (node (lf 15973843120) (lf 6493992592248802672672) (lf 15973843120) (lf 15973843120)) (lf 119856096297014)) (node (node (lf 1351717) (lf 8486511174787770613804) (lf 1351717) (lf 1351717)) (node (lf 990904631520952460) (lf 7231889363602151653384) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3211553) (lf 7453313359374526644262) (lf 3211553) (lf 3211553)) (lf 1117021359777448042))) (node (node (node (lf 10000375941) (lf 123158993305676) (lf 10000375941) (lf 10000375941)) (node (lf 12819226795) (lf 7822320312737077985344) (lf 12819226795) (lf 12819226795)) (node (lf 1117015867454554312) (lf 7231889365801174908940) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3457381)) (node (node (lf 1433735) (lf 8265096193911231774748) (lf 1433735) (lf 1433735)) (node (lf 106115624206496) (lf 8486529206778466173004) (lf 106115624206496) (lf 106115624206496)) (node (lf 130857387475110) (lf 6272640665065582018582) (lf 130857387475110) (lf 130857387475110)) (lf 774704907143184412)) (node (node (lf 121506840682645) (lf 1008926169741606952) (lf 121506840682645) (lf 121506840682645)) (node (lf 48933703852101) (lf 666607517010395144) (lf 48933703852101) (lf 48933703852101)) (node (lf 1933532) (lf 891800692518862880) (lf 1933532) (lf 1933532)) (lf 954873081494143048)) (node (node (lf 88859811084653856798556166) (lf 981894675969933366) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040714439) (lf 8781478916191355863048) (lf 16040714439) (lf 16040714439)) (node (lf 3309867) (lf 7453313361573549899818) (lf 3309867) (lf 3309867)) (lf 442408))) (node (node (node (lf 40134926016521) (lf 125358956118106) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686289) (lf 8412724209487914467392) (lf 11879686289) (lf 11879686289)) (node (lf 15101304989) (lf 891789697402585100) (lf 15101304989) (lf 15101304989)) (lf 3309935)) (node (node (lf 5436219409) (lf 963864884028997672) (lf 5436219409) (lf 5436219409)) (node (lf 55530505183301) (lf 9150621005030519259220) (lf 55530505183301) (lf 55530505183301)) (node (lf 130857723322570) (lf 909809593470238742) (lf 130857723322570) (lf 130857723322570)) (lf 109955994943499)) (node (node (lf 10805829783) (lf 954857684640153644) (lf 10805829783) (lf 10805829783)) (node (lf 58829174317131) (lf 6789095448238279049224) (lf 58829174317131) (lf 58829174317131)) (node (lf 3211529) (lf 6789194542823244169252) (lf 3211529) (lf 3211529)) (lf 1117004867103031372)) (node (node (lf 10920724719606218145828) (lf 1008926169741606966) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1744981) (lf 5534689831825006821388) (lf 1744981) (lf 1744981)) (node (lf 3506491) (lf 7305766438277950718008) (lf 3506491) (lf 3506491)) (lf 112161729380396)))) (node (node (node (node (lf 155659) (lf 13422362682) (lf 155659) (lf 155659)) (node (lf 97318390292621) (lf 1035937872303685690) (lf 97318390292621) (lf 97318390292621)) (node (lf 1777753) (lf 6125012663782550487052) (lf 1777753) (lf 1777753)) (node (lf 3490125) (lf 8781623064364780814404) (lf 3490125) (lf 3490125))) (node (node (lf 1155085) (lf 1053928081825529884) (lf 1155085) (lf 1155085)) (node (lf 1405158271937331240) (lf 9150539933640156676168) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 6510223393) (lf 7305649324896429572116) (lf 6510223393) (lf 6510223393)) (lf 9060024331)) (node (node (lf 47832447049751) (lf 981890277923356712) (lf 47832447049751) (lf 47832447049751)) (node (lf 8412634141899923931268) (lf 9150621011627589025888) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958123) (lf 7453250302382673575962) (lf 1958123) (lf 1958123)) (lf 963864887317676076)) (node (node (lf 123708011454621) (lf 9150503889449974857772) (lf 123708011454621) (lf 123708011454621)) (node (lf 42336231399437) (lf 6272640657369000624136) (lf 42336231399437) (lf 42336231399437)) (node (lf 3277077) (lf 765703201487142950) (lf 3277077) (lf 3277077)) (lf 1053962168901124186))) (node (node (node (lf 1409359877) (lf 128655746220096) (lf 1409359877) (lf 1409359877)) (node (lf 7449485359) (lf 1026940568519524410) (lf 7449485359) (lf 7449485359)) (node (lf 123709622509769) (lf 6272631652368769122316) (lf 123709622509769) (lf 123709622509769)) (lf 3277145)) (node (node (lf 253969) (lf 1008892084880883740) (lf 253969) (lf 253969)) (node (lf 12953575583) (lf 8634103157169387765832) (lf 12953575583) (lf 12953575583)) (node (lf 195719848296484) (lf 972858889278717972) (lf 195719848296484) (lf 195719848296484)) (lf 14362402902)) (node (node (lf 119857371897994) (lf 1053954470104891432) (lf 119857371897994) (lf 119857371897994)) (node (lf 7896134315035445444742) (lf 7969624018563054534664) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121147495) (lf 6789149504627947126816) (lf 8121147495) (lf 8121147495)) (lf 125353654517814)) (node (node (lf 88255274378863047984037892) (lf 8634112148975479734316) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1062970472097415308) (lf 7231916385199915925512) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 3195173) (lf 7305766428382346068006) (lf 3195173) (lf 3195173)) (lf 105563585773596))) (node (node (node (lf 13221666949) (lf 117661971955796) (lf 13221666949) (lf 13221666949)) (node (lf 16040583343) (lf 8412616123096857378880) (lf 16040583343) (lf 16040583343)) (node (lf 190221619183642) (lf 6789194529629104635916) (lf 190221619183642) (lf 190221619183642)) (lf 3408231)) (node (node (lf 1695919) (lf 9150566931048665137180) (lf 1695919) (lf 1695919)) (node (lf 4765294659) (lf 9150639015030982262860) (lf 4765294659) (lf 4765294659)) (node (lf 2040037) (lf 7453250300183650320406) (lf 2040037) (lf 2040037)) (lf 954848892238331932)) (node (node (lf 990879889489084564) (lf 1026943867054456872) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 119310502125765) (lf 5903633718300100444168) (lf 119310502125765) (lf 119310502125765)) (node (lf 991297) (lf 7231871364596804927524) (lf 991297) (lf 991297)) (lf 1026930675532202056)) (node (node (lf 15436406918) (lf 1117002666804314166) (lf 15436406918) (lf 15436406918)) (node (lf 53331750395977) (lf 7305793433487435923464) (lf 53331750395977) (lf 53331750395977)) (node (lf 3211569) (lf 7305739412282139934768) (lf 3211569) (lf 3211569)) (lf 13690830888))) (node (node (node (lf 9740205152083120300038) (lf 125359358771296) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1515669) (lf 9150620994035402981440) (lf 1515669) (lf 1515669)) (node (lf 8265136760400524181660) (lf 675621313334919188) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3391859)) (node (node (lf 10805715081) (lf 1053936877918584872) (lf 10805715081) (lf 10805715081)) (node (lf 97926681079912863791333380) (lf 8412724221582542372950) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130857655943338) (lf 6272613645666841002010) (lf 130857655943338) (lf 130857655943338)) (lf 116557292929064)) (node (node (lf 12819095707) (lf 1053936877918699564) (lf 12819095707) (lf 12819095707)) (node (lf 99740291179273090748661770) (lf 6125039683181291503624) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3326217) (lf 7969786163542802956324) (lf 3326217) (lf 3326217)) (lf 1008922873824018516)) (node (node (lf 58827831877675) (lf 1035951066443415606) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510599237829) (lf 6124985642184786214924) (lf 121510599237829) (lf 121510599237829)) (node (lf 3547567) (lf 7969876246530466807864) (lf 3547567) (lf 3547567)) (lf 123156845821996)))) (node (node (node (node (lf 548883) (lf 15033172026) (lf 548883) (lf 548883)) (node (lf 130304007577765) (lf 1026932871938015290) (lf 130304007577765) (lf 130304007577765)) (node (lf 53332287348809) (lf 7231817308207136849932) (lf 53332287348809) (lf 53332287348809)) (lf 3260753)) (node (node (lf 80999653353768227677749252) (lf 7527046286976412385308) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16644571321) (lf 8634040106774604464200) (lf 16644571321) (lf 16644571321)) (node (lf 123709890961569) (lf 747678907372978196) (lf 123709890961569) (lf 123709890961569)) (lf 1105960)) (node (node (lf 10256777044239291965446) (lf 1116998268757737512) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1630279) (lf 9150639029324633423974) (lf 1630279) (lf 1630279)) (node (lf 1958095) (lf 828746999200677914) (lf 1958095) (lf 1958095)) (lf 1026915282369413164)) (node (node (lf 1008911880453079196) (lf 8412670155297269645356) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 121509793849541) (lf 7305658325498614562824) (lf 121509793849541) (lf 121509793849541)) (node (lf 3277079) (lf 7231916401692590342182) (lf 3277079) (lf 3277079)) (lf 1053965467436007520))) (node (node (node (lf 2483134469) (lf 117661166649416) (lf 2483134469) (lf 2483134469)) (node (lf 4228243495) (lf 1053965465221333050) (lf 4228243495) (lf 4228243495)) (node (lf 136904298930389) (lf 6272640659568023879692) (lf 136904298930389) (lf 136904298930389)) (lf 3473755)) (node (node (lf 1187975) (lf 7527172387765978988572) (lf 1187975) (lf 1187975)) (node (lf 35737953509409) (lf 9150639012831959007304) (lf 35737953509409) (lf 35737953509409)) (node (lf 1892455) (lf 6272586621870053474326) (lf 1892455) (lf 1892455)) (lf 15033524320)) (node (node (lf 15944730714125) (lf 1008922871206674472) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466157489704943750) (lf 6051198663690790535176) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986798647) (lf 7305703374689027883040) (lf 7986798647) (lf 7986798647)) (lf 128652189450298)) (node (node (lf 15369281669) (lf 123151745237046) (lf 15369281669) (lf 15369281669)) (node (lf 7449747535) (lf 7969786148149640167432) (lf 7449747535) (lf 7449747535)) (node (lf 3211559) (lf 7969876236634862157862) (lf 3211559) (lf 3211559)) (lf 117658213859356))) (node (node (node (lf 188423) (lf 128657088397396) (lf 188423) (lf 188423)) (node (lf 91880723694654925561987088) (lf 9150503900445091135552) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698504347) (lf 7231952416195958210572) (lf 14698504347) (lf 14698504347)) (lf 3391851)) (node (node (lf 2214731789) (lf 9150611967044938924060) (lf 2214731789) (lf 2214731789)) (node (lf 5570617411) (lf 9150548947436481200212) (lf 5570617411) (lf 5570617411)) (node (lf 1925227) (lf 828744800177422358) (lf 1925227) (lf 1925227)) (lf 1008892087766876188)) (node (node (lf 1302559) (lf 1035953265466703912) (lf 1302559) (lf 1302559)) (node (lf 119310502125705) (lf 6493929528659879837704) (lf 119310502125705) (lf 119310502125705)) (node (lf 3195139) (lf 6494019616045590200356) (lf 3195139) (lf 3195139)) (lf 954875280517398604)) (node (node (lf 22542605918217) (lf 1117004865827602486) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396644407632502292496) (lf 8781532959386884407304) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3408183) (lf 8781478938181588418608) (lf 3408183) (lf 3408183)) (lf 15033172008))) (node (node (node (lf 109960357789828) (lf 126459138850916) (lf 109960357789828) (lf 109960357789828)) (node (lf 34638441930791) (lf 8043699260418551283784) (lf 34638441930791) (lf 34638441930791)) (node (lf 1843407) (lf 6789095454835348815892) (lf 1843407) (lf 1843407)) (lf 3539315)) (node (node (lf 1543675923) (lf 109955995090984) (lf 1543675923) (lf 1543675923)) (node (lf 117111747289283) (lf 9150621006130030886998) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906726061) (lf 720660608143589402) (lf 15906726061) (lf 15906726061)) (lf 123154362794024)) (node (node (lf 1564831) (lf 7822284272944942678060) (lf 1564831) (lf 1564831)) (node (lf 129206375243971) (lf 7231844327605877866504) (lf 129206375243971) (lf 129206375243971)) (node (lf 3260685) (lf 7305766427282834440228) (lf 3260685) (lf 3260685)) (lf 1035944471588290644)) (node (node (lf 1053937981860438154) (lf 1053967664244621366) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 120960776315076) (lf 7010429357724455305228) (lf 120960776315076) (lf 120960776315076)) (node (lf 3260741) (lf 7969903268128231079992) (lf 3260741) (lf 3260741)) (lf 475190)))) (node (node (node (node (lf 1138821) (lf 109964048269376) (lf 1138821) (lf 1138821)) (node (lf 1062946280693907620) (lf 1026937269984591930) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526963769429) (lf 7969687071156861091852) (lf 66526963769429) (lf 66526963769429)) (lf 3391829)) (node (node (lf 112710479126669) (lf 8412490002516081475612) (lf 112710479126669) (lf 112710479126669)) (node (lf 172627285327898) (lf 8486484168583169130568) (lf 172627285327898) (lf 172627285327898)) (node (lf 7181492323) (lf 7969822183543728963604) (lf 7181492323) (lf 7181492323)) (lf 1138742)) (node (node (lf 14362534022) (lf 1008916274136809512) (lf 14362534022) (lf 14362534022)) (node (lf 98530627489893313900199942) (lf 5903588682303826657288) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911023) (lf 7969876230037792391194) (lf 16040911023) (lf 16040911023)) (lf 1116987274916986924)) (node (node (lf 2617548835) (lf 8265123224305089069100) (lf 2617548835) (lf 2617548835)) (node (lf 130305886871693) (lf 8781397851398063046664) (lf 130305886871693) (lf 130305886871693)) (node (lf 3195163) (lf 8781442903887011250214) (lf 3195163) (lf 3195163)) (lf 1053967666190827620))) (node (node (node (lf 9463472261) (lf 126457259802696) (lf 9463472261) (lf 9463472261)) (node (lf 11879702695) (lf 1117018059967332410) (lf 11879702695) (lf 11879702695)) (node (lf 1008925627905638600) (lf 7453232280287582666764) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3514795)) (node (node (lf 1302667) (lf 8633977032190565351452) (lf 1302667) (lf 1302667)) (node (lf 106115691323553) (lf 9150566957436944203852) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040911047) (lf 6272631657866327261206) (lf 16040911047) (lf 16040911047)) (lf 15704612970)) (node (node (lf 88521223397517) (lf 981902372551442472) (lf 88521223397517) (lf 88521223397517)) (node (lf 40136939708425) (lf 7010429355525432049672) (lf 40136939708425) (lf 40136939708425)) (node (lf 1693419988264353848) (lf 7305766425083811184672) (lf 1693419988264353848) (lf 1693419988264353848)) (lf 1008911878707740736)) (node (node (lf 56628003282983) (lf 1116998268757737526) (lf 56628003282983) (lf 56628003282983)) (node (lf 13893198023) (lf 7305739390291907379208) (lf 13893198023) (lf 13893198023)) (node (lf 3326247) (lf 972868784883367974) (lf 3326247) (lf 3326247)) (lf 126454307012636))) (node (node (node (lf 1237127) (lf 126458199326806) (lf 1237127) (lf 1237127)) (node (lf 11879702701) (lf 9150539929242110165056) (lf 11879702701) (lf 11879702701)) (node (lf 14832853197) (lf 7305766414088694906892) (lf 14832853197) (lf 14832853197)) (lf 3539307)) (node (node (lf 3288473609) (lf 864785690750451752) (lf 3288473609) (lf 3288473609)) (node (lf 13624729795) (lf 8486511196778003169364) (lf 13624729795) (lf 13624729795)) (node (lf 1630363545429098538) (lf 7969876227838769135638) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1116978478823964700)) (node (node (lf 2080595991) (lf 900814488306368556) (lf 2080595991) (lf 2080595991)) (node (lf 13490495625) (lf 675614716265152520) (lf 13490495625) (lf 13490495625)) (node (lf 3350935) (lf 7305676355290286866468) (lf 3350935) (lf 3350935)) (lf 1008918476045942860)) (node (node (lf 31339370061861) (lf 1008923970718318646) (lf 31339370061861) (lf 31339370061861)) (node (lf 6107603027) (lf 909801896888844296) (lf 6107603027) (lf 6107603027)) (node (lf 3359035) (lf 7969876242132420296752) (lf 3359035) (lf 3359035)) (lf 16643981352))) (node (node (node (lf 106507) (lf 136354877866086) (lf 106507) (lf 106507)) (node (lf 65424633159703) (lf 8633995070778330677320) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794255) (lf 7969687075554907602964) (lf 1794255) (lf 1794255)) (lf 3449251)) (node (node (lf 46731190509587) (lf 119852807700520) (lf 46731190509587) (lf 46731190509587)) (node (lf 125908377215173) (lf 9150593986731289870426) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676941) (lf 6272640667264605274138) (lf 15906676941) (lf 15906676941)) (lf 126453166161960)) (node (node (lf 10625612834976808796176) (lf 7822320301741961707564) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8043708269824413548682) (lf 6272631650169745866760) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3211535) (lf 891802891542118436) (lf 3211535) (lf 3211535)) (lf 981902375839809622)) (node (node (lf 26941055131685) (lf 900825483422728250) (lf 26941055131685) (lf 26941055131685)) (node (lf 1761367) (lf 666609716033650700) (lf 1761367) (lf 1761367)) (node (lf 3211591) (lf 7969885257028256448574) (lf 3211591) (lf 3211591)) (lf 14227767350))))) (node (node (node (node (node (lf 286725) (lf 15704342582) (lf 286725) (lf 286725)) (node (lf 1351104630041640972) (lf 981894675969933370) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 119311441649815) (lf 7305586270103599759372) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162443) (lf 7969903274725300846660) (lf 3162443) (lf 3162443))) (node (node (lf 1269899) (lf 900805692213231644) (lf 1269899) (lf 1269899)) (node (lf 66524816023607) (lf 8412670170690432434248) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843297) (lf 7305631310497920057364) (lf 1843297) (lf 1843297)) (lf 3383707)) (node (node (lf 14295474325) (lf 918839882200645672) (lf 14295474325) (lf 14295474325)) (node (lf 125908377182341) (lf 8634103170363527299168) (lf 125908377182341) (lf 125908377182341)) (node (lf 1648378493627121710) (lf 6494019610548032061466) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 918828891312324652)) (node (node (lf 106113677910173) (lf 9150485875051465343020) (lf 106113677910173) (lf 106113677910173)) (node (lf 1679437) (lf 7453223270889304653832) (lf 1679437) (lf 1679437)) (node (lf 3178773) (lf 7010528451209908797478) (lf 3178773) (lf 3178773)) (lf 1026940570868416602))) (node (node (node (lf 106661890015364) (lf 123158187999296) (lf 106661890015364) (lf 106661890015364)) (node (lf 3288719403) (lf 1026938369496236090) (lf 3288719403) (lf 3288719403)) (node (lf 123709622509781) (lf 7305631306099873546252) (lf 123709622509781) (lf 123709622509781)) (lf 3490135)) (node (node (lf 7527046280383705464964) (lf 1008892084880850972) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 96111964126363120197550110) (lf 8634085142770878251080) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 195719848542244) (lf 891794095449096212) (lf 195719848542244) (lf 195719848542244)) (lf 13691314252)) (node (node (lf 86871888846986) (lf 981896874993221672) (lf 86871888846986) (lf 86871888846986)) (node (lf 127008023060679) (lf 7305541231908302716936) (lf 127008023060679) (lf 127008023060679)) (node (lf 974947) (lf 7305649331493499338784) (lf 974947) (lf 974947)) (lf 123154362794038)) (node (node (lf 24741763391493) (lf 8634085127377715462188) (lf 24741763391493) (lf 24741763391493)) (node (lf 1062962225558880396) (lf 7305676339897124077576) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3244321) (lf 828753596270444582) (lf 3244321) (lf 3244321)) (lf 10469310492))) (node (node (node (lf 11074117765) (lf 125358016593996) (lf 11074117765) (lf 11074117765)) (node (lf 16040452267) (lf 7896107289032050409536) (lf 16040452267) (lf 16040452267)) (node (lf 1794139) (lf 7453250294686092181516) (lf 1794139) (lf 1794139)) (lf 3506533)) (node (node (lf 1695879) (lf 8412670146501176623132) (lf 1695879) (lf 1695879)) (node (lf 869299194036617376) (lf 9150611993433217990732) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892581) (lf 6789149499130388987926) (lf 1892581) (lf 1892581)) (lf 85771235541020)) (node (node (lf 121506840682637) (lf 1026940568519524392) (lf 121506840682637) (lf 121506840682637)) (node (lf 44535120437257) (lf 7969660047360073564168) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958079) (lf 6272640672762163413028) (lf 1958079) (lf 1958079)) (lf 963880280748900424)) (node (node (lf 88859811120685952352403462) (lf 1008916274136809526) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1958095) (lf 7231979435594699227144) (lf 1958095) (lf 1958095)) (node (lf 3326251) (lf 7969822195638356869162) (lf 3326251) (lf 3326251)) (lf 475176))) (node (node (node (lf 9740061023700435124228) (lf 126458467762266) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12953460881) (lf 8634085138372831739968) (lf 12953460881) (lf 12953460881)) (node (lf 14832804045) (lf 7969885229540465754124) (lf 14832804045) (lf 14832804045)) (lf 3342703)) (node (node (lf 9731940489) (lf 981879282806915112) (lf 9731940489) (lf 9731940489)) (node (lf 55531042054213) (lf 9150639019429028773972) (lf 55531042054213) (lf 55531042054213)) (node (lf 130857723322538) (lf 972859988790345750) (lf 130857723322538) (lf 130857723322538)) (lf 109960491499560)) (node (node (lf 12819112095) (lf 981879282807029804) (lf 12819112095) (lf 12819112095)) (node (lf 58829040083011) (lf 7231817306008113594376) (lf 58829040083011) (lf 58829040083011)) (node (lf 3227913) (lf 7010555471708161441828) (lf 3227913) (lf 3227913)) (lf 963886877550231636)) (node (node (lf 1400875) (lf 1026940568519524406) (lf 1400875) (lf 1400875)) (node (lf 48933972254741) (lf 5682263784414951669772) (lf 48933972254741) (lf 48933972254741)) (node (lf 3522875) (lf 7305793459875714990136) (lf 3522875) (lf 3522875)) (lf 116559775957036)))) (node (node (node (node (lf 286731) (lf 13690830906) (lf 286731) (lf 286731)) (node (lf 95119232770189) (lf 1053952271081603130) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287348821) (lf 6272586616372495335436) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178833) (lf 909835981749305414) (lf 3178833) (lf 3178833))) (node (node (lf 42334217707533) (lf 1116978477548240924) (lf 42334217707533) (lf 42334217707533)) (node (lf 11511308769138242404392) (lf 8043744296414825070664) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 15101305049) (lf 738671708118220820) (lf 15101305049) (lf 15101305049)) (lf 123154362793995)) (node (node (lf 10256632915856606773254) (lf 1008911876090232872) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8412670170696942895236) (lf 9150639026026098540640) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040943791) (lf 765696604417376282) (lf 16040943791) (lf 16040943791)) (lf 963864887586111532)) (node (node (lf 123708011454609) (lf 7896161321232462676012) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535388872717) (lf 6494001586253917896712) (lf 44535388872717) (lf 44535388872717)) (node (lf 3162391) (lf 7969759143044550311974) (lf 3162391) (lf 3162391)) (lf 1117012563684425818))) (node (node (node (lf 2483101701) (lf 136352327729216) (lf 2483101701) (lf 2483101701)) (node (lf 3154468903) (lf 1117012562409111610) (lf 3154468903) (lf 3154468903)) (node (lf 136904298930391) (lf 7010501415318493364236) (lf 136904298930391) (lf 136904298930391)) (lf 3359067)) (node (node (lf 647199) (lf 1116978477548388380) (lf 647199) (lf 647199)) (node (lf 105565935485086) (lf 9150611991234194735176) (lf 105565935485086) (lf 105565935485086)) (node (lf 15906676933) (lf 1071938082557263892) (lf 15906676933) (lf 15906676933)) (lf 14630838362)) (node (node (lf 1286173) (lf 1117004865827602472) (lf 1286173) (lf 1286173)) (node (lf 8486430125394151096454) (lf 5534689829625983565832) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121147479) (lf 7305658338692754096160) (lf 8121147479) (lf 8121147479)) (lf 128652189450294)) (node (node (lf 10773348921001831055364) (lf 9150620983040286703660) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1695823) (lf 7305703361494888349704) (lf 1695823) (lf 1695823)) (node (lf 3260709) (lf 7305793449980110340134) (lf 3260709) (lf 3260709)) (lf 109961632350236))) (node (node (node (lf 13221798021) (lf 123159530176596) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 8486403099391829803072) (lf 1450033) (lf 1450033)) (node (lf 1558295504352788506) (lf 7010555458514021908492) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3457383)) (node (node (lf 7600842271574581133446) (lf 8412724189696705167388) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 5033730115) (lf 8265105231896812109908) (lf 5033730115) (lf 5033730115)) (node (lf 1876169) (lf 7305703369191469744150) (lf 1876169) (lf 1876169)) (lf 963856091493089308)) (node (node (lf 990879889489084556) (lf 1035951066443415592) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13490512069) (lf 6051207670890045292552) (lf 13490512069) (lf 13490512069)) (node (lf 794689) (lf 7305658340891777351716) (lf 794689) (lf 794689)) (lf 1035937874518523976)) (node (node (lf 126455515504774) (lf 981896874993221686) (lf 126455515504774) (lf 126455515504774)) (node (lf 53331750363153) (lf 7453367386077380771848) (lf 53331750363153) (lf 53331750363153)) (node (lf 3244337) (lf 7453313364872084783152) (lf 3244337) (lf 3244337)) (lf 14227767336))) (node (node (node (lf 79174032212100) (lf 126458870415456) (lf 79174032212100) (lf 79174032212100)) (node (lf 1351829) (lf 9150639008433912496192) (lf 1351829) (lf 1351829)) (node (lf 15101288663) (lf 6051225691885624573972) (lf 15101288663) (lf 15101288663)) (lf 3424627)) (node (node (lf 11879456905) (lf 1116987273641295912) (lf 11879456905) (lf 11879456905)) (node (lf 97926681115943859833552900) (lf 8486511197877514797142) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1941739) (lf 6789122479731647971354) (lf 1941739) (lf 1941739)) (lf 116557561364520)) (node (node (lf 1302683) (lf 1116987273641410604) (lf 1302683) (lf 1302683)) (node (lf 113813212455107) (lf 6272613635771236352008) (lf 113813212455107) (lf 113813212455107)) (node (lf 3178765) (lf 7231952429390097743908) (lf 3178765) (lf 3178765)) (lf 1008922874092453972)) (node (node (lf 90068884478223274941366282) (lf 1053965465221333046) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510599237781) (lf 6272559594774731063308) (lf 121510599237781) (lf 121510599237781)) (node (lf 3178821) (lf 891813886658396216) (lf 3178821) (lf 3178821)) (lf 126455380754476)))) (node (node (node (node (lf 548899) (lf 15301640250) (lf 548899) (lf 548899)) (node (lf 130304007577741) (lf 1053954470104891450) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526963769431) (lf 7305604284502109274124) (lf 66526963769431) (lf 66526963769431)) (lf 3293521)) (node (node (lf 81000833945388945089052676) (lf 7822194192156302082076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638576050203) (lf 9150548940839411433544) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709823844512) (lf 6494019607249497178132) (lf 123709823844512) (lf 123709823844512)) (lf 1138728)) (node (node (lf 84023517546408279781031942) (lf 918844280247222312) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 47833655337027) (lf 5460866824533992112136) (lf 47833655337027) (lf 47833655337027)) (node (lf 1958063) (lf 7969822186842263846938) (lf 1958063) (lf 1958063)) (lf 1035922481355735084)) (node (node (lf 8265006124671624773776) (lf 8486457131592242069548) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 130305886871749) (lf 7453232278088559411208) (lf 130305886871749) (lf 130305886871749)) (node (lf 3293463) (lf 7305703377987562766374) (lf 3293463) (lf 3293463)) (lf 1117015861950873696))) (node (node (node (lf 4630618117) (lf 119860189937736) (lf 4630618117) (lf 4630618117)) (node (lf 7449468967) (lf 1117015860944044090) (lf 7449468967) (lf 7449468967)) (node (lf 136903762026697) (lf 6789149493632830849036) (lf 136903762026697) (lf 136903762026697)) (lf 3490139)) (node (node (lf 1302673) (lf 7896107269240841109532) (lf 1302673) (lf 1302673)) (node (lf 4362477601) (lf 8412670172889455689804) (lf 4362477601) (lf 4362477601)) (node (lf 61029808136231) (lf 693636811356061718) (lf 61029808136231) (lf 61029808136231)) (lf 15301927012)) (node (node (lf 18143888187405) (lf 1026937269984591912) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646665) (lf 6124985639985762959368) (lf 1646665) (lf 1646665)) (node (lf 7986667575) (lf 7305739403486046912544) (lf 7986667575) (lf 7986667575)) (lf 136348770959418)) (node (node (lf 125355869642884) (lf 136347495383094) (lf 125355869642884) (lf 125355869642884)) (node (lf 5302214727) (lf 8781442887394336833544) (lf 5302214727) (lf 5302214727)) (node (lf 3227943) (lf 7453376409769309945894) (lf 3227943) (lf 3227943)) (lf 119857237147676))) (node (node (node (lf 319495) (lf 136353669906516) (lf 319495) (lf 319495)) (node (lf 11215841098488869093392) (lf 7896161332227578953792) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 120960977551514) (lf 7453313345080875483148) (lf 120960977551514) (lf 120960977551514)) (lf 3441003)) (node (node (lf 3288473613) (lf 9150620974244193681436) (lf 3288473613) (lf 3288473613)) (node (lf 6644359235) (lf 8412697198885266473044) (lf 6644359235) (lf 6644359235)) (node (lf 61030076801099) (lf 7969822184643240591382) (lf 61030076801099) (lf 61030076801099)) (lf 1026906486276390940)) (node (node (lf 2214846491) (lf 1117018059967332392) (lf 2214846491) (lf 2214846491)) (node (lf 13490512009) (lf 6789077433839769534472) (lf 13490512009) (lf 13490512009)) (node (lf 3227907) (lf 6789167521225479897124) (lf 3227907) (lf 3227907)) (lf 963882479503720524)) (node (node (lf 31339370061863) (lf 1008922871206674486) (lf 31339370061863) (lf 31339370061863)) (node (lf 12396644407632502259728) (lf 7453376393276635529224) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3424567) (lf 7305766433879904206896) (lf 3424567) (lf 3424567)) (lf 15301640232))) (node (node (node (lf 109960827576454) (lf 128658162139236) (lf 109960827576454) (lf 109960827576454)) (node (lf 34638441930775) (lf 8265060189303468556360) (lf 34638441930775) (lf 34638441930775)) (node (lf 1843359) (lf 7231817312605183361044) (lf 1843359) (lf 1843359)) (lf 3252619)) (node (node (lf 1812111379) (lf 112155286781992) (lf 1812111379) (lf 1812111379)) (node (lf 125907840311491) (lf 9150639020528540401750) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941733) (lf 7969714100451206758426) (lf 1941733) (lf 1941733)) (lf 123154631229480)) (node (node (lf 1318945) (lf 8265006130714777223212) (lf 1318945) (lf 1318945)) (node (lf 129207314784459) (lf 7305631303900850290696) (lf 129207314784459) (lf 129207314784459)) (node (lf 3293453) (lf 7305793448880598712356) (lf 3293453) (lf 3293453)) (lf 1117009264881107028)) (node (node (lf 128654404575370) (lf 1117018059967332406) (lf 128654404575370) (lf 128654404575370)) (node (lf 120960776315028) (lf 7231790286609372577804) (lf 120960776315028) (lf 120960776315028)) (node (lf 3293509) (lf 972878680488017976) (lf 3293509) (lf 3293509)) (lf 12885426230)))) (node (node (node (node (lf 1597573) (lf 112163071557696) (lf 1597573) (lf 1597573)) (node (lf 1062946280693907596) (lf 1035944469373550650) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526426865737) (lf 6051252709085342334988) (lf 66526426865737) (lf 66526426865737)) (lf 3424597)) (node (node (lf 112711552868493) (lf 8486276978811053899804) (lf 112711552868493) (lf 112711552868493)) (node (lf 1564735) (lf 8634058121173113978952) (lf 1564735) (lf 1564735)) (node (lf 6913024067) (lf 855765298430066708) (lf 6913024067) (lf 6913024067)) (lf 1138746)) (node (node (lf 1269787) (lf 1026930672914726952) (lf 1269787) (lf 1269787)) (node (lf 98531217785703672605851654) (lf 6051162634893771505672) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958125) (lf 891797393983979546) (lf 1958125) (lf 1958125)) (lf 109960223064118)) (node (node (lf 2885984291) (lf 8486484153190006341676) (lf 2885984291) (lf 2885984291)) (node (lf 121509793800333) (lf 6494019600652427411464) (lf 121509793800333) (lf 121509793800333)) (node (lf 3490077) (lf 7010591501604692099110) (lf 3490077) (lf 3490077)) (lf 1053967666459263076))) (node (node (node (lf 10000343173) (lf 128656283091016) (lf 10000343173) (lf 10000343173)) (node (lf 12819243183) (lf 1117019159478976570) (lf 12819243183) (lf 12819243183)) (node (lf 1117015867454570708) (lf 7969741114352389636108) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3375461)) (node (node (lf 1433739) (lf 9150485866255372320796) (lf 1433739) (lf 1433739)) (node (lf 106115288670369) (lf 8412724216084984234060) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040911015) (lf 7231862349700968775702) (lf 16040911015) (lf 16040911015)) (lf 16644104312)) (node (node (lf 121506840682651) (lf 1008923970718318632) (lf 121506840682651) (lf 121506840682651)) (node (lf 48933703852103) (lf 7231790284410349322248) (lf 48933703852103) (lf 48933703852103)) (node (lf 16711884985) (lf 7305793446681575456800) (lf 16711884985) (lf 16711884985)) (lf 1116998270033264704)) (node (node (lf 56628540153895) (lf 918844280247222326) (lf 56628540153895) (lf 56628540153895)) (node (lf 1695947) (lf 7453313342881852227592) (lf 1695947) (lf 1695947)) (node (lf 3408169) (lf 6789194546121779052586) (lf 3408169) (lf 3408169)) (lf 128653330300956))) (node (node (node (lf 1368199) (lf 128657222615126) (lf 1368199) (lf 1368199)) (node (lf 12953460911) (lf 8043744292016778559552) (lf 12953460911) (lf 12953460911)) (node (lf 14832853149) (lf 7305793435686459179020) (lf 14832853149) (lf 14832853149)) (lf 3162479)) (node (node (lf 5435957257) (lf 900814488306286632) (lf 5435957257) (lf 5435957257)) (node (lf 111063963566275) (lf 9150593983432754987092) (lf 111063963566275) (lf 111063963566275)) (node (lf 1630363545428901930) (lf 7453376400973216923670) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 94567328481320)) (node (node (lf 4228112411) (lf 981879282806997036) (lf 4228112411) (lf 4228112411)) (node (lf 14564270217) (lf 7969669054559328321544) (lf 14564270217) (lf 14564270217)) (node (lf 3547567) (lf 7453250307880231714852) (lf 3547567) (lf 3547567)) (lf 1026932874287022156)) (node (node (lf 26940786647049) (lf 1026938369496236086) (lf 26940786647049) (lf 26940786647049)) (node (lf 6107619411) (lf 7969903241739952013320) (lf 6107619411) (lf 6107619411)) (node (lf 3391803) (lf 891809488611885104) (lf 3391803) (lf 3391803)) (lf 11543167020))) (node (node (node (lf 221195) (lf 136355146301546) (lf 221195) (lf 221195)) (node (lf 11437512784544570728486) (lf 9150503904843137646664) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1794207) (lf 6051252713483388846100) (lf 1794207) (lf 1794207)) (lf 3473785)) (node (node (lf 1243008891726479364) (lf 123151745237032) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 117111478853765) (lf 8486529214475047567450) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676909) (lf 6789149501329412243482) (lf 15906676909) (lf 15906676909)) (lf 128651921014824)) (node (node (lf 10625756950164884652048) (lf 7896107278036934131756) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8634004080183119200394) (lf 6493992579054663139336) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3244303) (lf 7969885242734605287460) (lf 3244303) (lf 3244303)) (lf 1026938371845161046)) (node (node (lf 26941055131661) (lf 1116998268757737530) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106488855) (lf 7969660049559096819724) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227975) (lf 972881979022901310) (lf 3227975) (lf 3227975)) (lf 14362001462))))))
set_option maxRecDepth 524288 in
private def p25641 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14aa335c6710a551566335852a8033156400c45578aae00622aac555003115462a88018854f0a5c0af8231054d3b9e029815701ba076401681311dcd3cee1228f398a1a07e2745c0571d153ace07c80551d65396e0448e5a86fb022c1be40ab810a02aa053c085014d0dfe045837e8707022c1c141cd80be07320e7c05f039d07e604481f883eb02240fa41f3811207ca0fbc08903ed0cbe030832e80ef016c03b40a5810a0292051c085014502a604280a8823b017408e407380b601ca093c087024d04ae043812a86630184198433380c20cca196c061065938fe16e8e3e9c5b010c7164e8180ba3a02773cee700cd046602e81188acf159c33b85cf04b53b4606e8ed09e6f01740b281189d0300f47404f358a020e8a799c60f07a903fe09780fe9e6312542a24f2f82d2124c0c94f2d8456096219ac061066916ee0ec85ba9e5714fc22145e98c7617a22ddc0dd0b753c9e0eb8f269e5309e42dd4f2783b62ec22cdc6810b353c9607a810e8397017c0e54f2380b601040394581899601ca058c58101613a8e01e805b1d453c860208e309cab010472a4f1f8716036475d4f1d86ae01ca08dc05d023501e602180788b1b198c2c64f1b856605f20e5c4bf03953abe2fd85628af702c4757857a8ab7014c041855b1df93c66336864c9e2f0afc0cc4e8b845e3a2a78ac5fd0c131a0c3044f13811208ec067438181160e02788c265019d3b060588ec102210e1604583849e1f017c11e80ce9e1b0d1c1e84f0b9dae060a783c15f00fe3c1a784c27b0b753c1e07c827b1da5160e25b85829e0b0e1c1e94f03805602622c1c0b10b063c0631d86650a113bf61d8805305a63bf277fc0531dfb0d0418f457f8afe02c274ace95016115fe2bf8ed500d516162c280b09df7014c0884ef99daa184a77bc57b01613a460fd82569c9b3a440e246859c9a096a336c6850cda14aa77ac05303aa00bc0334ef384c60b12778ced50b9d3b16743806c9d430acc12d45bb80a63b1431d85bb0386004c0038ea09d8b014c2b585971d893a9e0588ea703053bbe0fd82689d5700640588eab0aa9171631d85c49ddb01740b98405023517ce33b85f28c0b17ac30245b38b6602c22bec57d01613ab614b80b11d5a048a775c02d00a6036c09880691dd3162407f4ee79dae05f2772c05301a602540348ee39daa15ca770c3df0899072602f81c88bbf1a142ef4edf80a6036c0ac817d021e164c2d34edd80b600fc7404edb8c3217ac2bc4ecf810a03ac1098ece839308f40e446318d0a18c276cc58301611876342861c9d0b03a474245898b121a0c2b2455d81ce1572729c0411ca516de33b85b69daf169c76ac6770acd3b4602b81d91da13b4e02a80b11d82045a2eec6870bb93b4601680668ae31a0c2b845cb8b96095a733c52b1cce18fa767c0470145170634185c09d9b06341644ec780ae3b1a75dc157026602c404b85b38af61a042b7455d810a00f4051455b8c0a02c42ae85848aa716cc2dd85530ab6158c3018eba9d9715fc0584ebb9d7601aa2ffc6770bfd3b262dd863b0c053b1e0d081c49d8b019c002810e8b9b025412a85710d061732037c03f00dd3b0e01f80709d7f3afc05845938cee164a760c5930cee15fa75fc5811c86043a75ec0b10b0609642e8c55b0ba13aee004831e9d0b02140a18e848b1f1a042c74eb980aa00bc06d8eb780ce3a1e0588e870ac53ad602f81c89d3b3a742d94eb382ba043a758c6810b651676341859c9d5f154c30783d28bf71a042fd4ead8b3a3aae341857c9d53168c0bf4e959d2a160a753ce870b4504a604381289d4b02dc1344ea381ce01ba2cac5950cc616e2750c10f00ce3a7e2c78e9d8d02158a74dc0ff1d33169474bc6830b11399e343866a9c33386473386569d1f02247474e3d811638f274ac1c31d27156c2dd46558d0a1952748c5bb0162156c2c14e8f848a07d2746c35b00e93a2e0d081c29d1309542e5c0b10b963a1e340857a9d0b01140514e8380be09240e4407580b601d2740c0ed00dd04b6043812c9cff14442a44e7d85f6176623383f48abf157c2ec4e7b8856150272ec46b1cb90eb604e83ac9cf314cc18d84009cef041c1fb45d38d0e174a73ac3dd07d539ce22e85448cdf19bc295461f8cfa187a317c5150a9115862b0862f089539c6226829b0c6f18dc31e85e49cdf186c736c6870c5d39ae0c684969cd3113429586331ccf19f43374e658c36189634386249cc70b14730c26704be033a72fc51f0a8939760c5809d029d396e12281f29cb3104472bc3db07d1395602d80ef00dd39462308e509ca7016c1af80749ca306540c981670581389616e8e249c9f022c1de82dd070939362d986810b95392e1e1817308121212724c0bb0196064a723c40b1c6901c602d80ed00e10006004800500020ecc19f83ff063a0444722c6011c87198c2ca4e418182031c0134e3f80c20ef41964e3d877e0e1271dc53f088938e61e380ce9c6f118c1d44e3582d21212719c0ed02ca064a718c0ed1c5f016c0374e2d81da016c1ad80708337118c1d64195833602dc0ca4e2b8a021512714c05b06ba01ca713c3d10bf61a043074e2581160ef41be449182d2064c24885449c4706d40134e2188d6151226fc36909bd190634286409c3f140470ec4630a89386e1b4844e9c33126c2954e1785420a6270ac3df0895) (q (ReplayFast.packedGroup 6 0x11940c6814ea0cb152c35a50639ab232f413d8d46a0c30da4225505f8116021c22d8456a0bb00740854dc983da0da46e48ccd04f6362a82dc4f709f213bc3d087650f4a416624d81ed06d2138282bc2031a0d33ee0428089010e302c67c81ff19f541562a1814ea0a707b4828c3691a19413e5b181d519f932ce1ef8e1a969709ec5a581d51965413605e8118a09702140438ceb18e204dc606504989f6087a823c645094933b60d48fee98e702140448087181e33b409b8c72a08b126c253504382421e32688c1ed1a213dee04580891ef541062a587949c0b0b8c702503f8bbe175263ac085010e33bc609813718e940f614486f6a0770a2436150398a961b5281bc02b00d23b8c331473f8e7e153c3cc4c1b826e04c460d4c2b826a30aa81acc9d1a2e04d462d50338486073a818c23d039d24de02480a68a5324dc49182e51231149e2938529080140be04082271db140b602b819d0aa13e4e16c8f92a05703c415f8268a0530ee416984b70641409e07c8260a04b03ac10680a6a04705b4093502181e2059c067501f81e240760b480cea03737b41a38df6a0330f141995017847607d480ac4ef09c9404e15f82bb1bad404624d84aaa01f0e2c1c48bf69c0b0da4702500d893212744fa4fb79f6e0c72805c0e917f9401615d9004a01300ac1c58096a00f0d2c1a38cdc98330da460c500582ce0abc23980b90331048e0ae80f90245400e11f82ae9e8700ec7a1500189b2141a7ffc089048a033a2c4c34907ce16240344ffd88f204b2760c0f501f22f9a2c4c589020115562aa856484c30154760409f84c2140404f821e9ff7089c0cf81fd03dd3fe62018ff787860cca7f1c3bd1fc53fd60b68245055d10b6213842d06153fce10b80eb014d3fc616181450a89028623580a102a53fbe24c84a69fdb0f6c20783ea9fd7192c31f4fe988c215127f3c46107e93f9621a8fa69fc70b741974fe1894a3f7e3218656862713d42a243098612007c1894fdd80920e6416d830a9fb7187432084a50a520fa217ec2fd07f1187e30f85e09fb318cc30f83ea9e2309747884fd78a2e033a7eac2630a493f4e73085249fa3126c2704fcf89f615127e6c3dd089d3f2e765800f03893f2604183b90c793f1e04280e9019d39762358e5d019e02140a74fc588ba115a7e1c2d9069a0cb278ccf1909713f0602480a4870b0e041c282db03353efe2b885fc9f7b0c7c757806a9f7711940a94fb980620cf418f8fb79d5e01a27dac45902513ece01e80a49f6311c40944faf82d6049a71cc0951c7205fa7d6c0ef1c53010c7144fab82d604627d4c16104f6043a7d3c45b07ed3e960b1813b024d3e8e16c84091ec13e8606c8037071e02627cfc08502a13e7623485449d5b02041188eac8747118c1d14e9d9d3a07127cdc65f0c66112a7ccc19d1dea3a740e14f9786aa01ca7cac3c306693e4e1a7832e9f2300ac1a3838f00d23e3e77180969f1b0d2c034856d0c320f5a7c5c1451f13148c2a24f8782e604627c2c4f309d53e0e1c783d29f0313bc2a24f7f803a38ba7bec4ef1ef714342744f798192064210ac2150a893dde0ba82ae9eeb0a5c0af81229ee713e47104f7182ea093273ec4291cf93dbe24583d09edb0b3418e4f6b89f215127b4c5bd1ecf17ac2824f65896a0cba71cc5710b4909361268e389e4b162c2b94e0f9c0a3c947074f639dae05fa7b0c3c3065916e62dc8e8a9ebf166c0924f5d8056019a7adc38f012d3d6623383f69eaf14fc14a4f55861e13f471b4f53891605fa7a8c34f065900660888e4300313d3e07481909e9318f42c285630c0a3d227a6c34b00d93d2e29f84409e9301ac004831c9e8f04442c785869d5318f47544f458bce14aa7a1c3e702013d061fe84849e7f07ec0534f3d88ce1512799ced500d53c9616c832e9e3b11942a24ee99da200b47744f0d8c7a3cca783c2cd063d16e62dc85db05193c0e258830e8c4f189c3384eff85620aba77dc55f0a553bde16c830e9dd715cc76a80669dcb051c2a24ec988c6065a10cc04704320e840534ebb8742151275cc03f1c5d173611481d101ae00d410185cc9d433b2418f45cd80fa1732726c0571c99394606a8eba8ab70edc2ad455380b2154a343c1591d711a0e06f8f0c8d0308ac750467d846a3c1a33bc0f71dd519d603e8ee48ce711a4728466f82b23c922c0c05b0b0119a60308f1c8ccf056477d466587663bfa331c07d1e0501ae029806a80cf014c033406980a601a2036c05300d9048e03f81228387015c0e1409980fa02620f7c08103dd049603f8124863f016418f409580fa02521b6c08306d90c7602c831c8643016419041c780ae071a0e2c0570389045e02a811682230154088411380aa044a08ac0550229043e02a810e86d7020c1b5409780fa025a037c05d00dd197e33e866e8baf19f42eb46438cfa190a2abc6770aad18ae33b862a8b1719dc2c5463d8d023bda2a8c6810aa1181e340865e8bdb1a0430345e78bda179a2e4c5ed0b9116862f685a08c4f18f431346238c7a188a306c63d0c19167e31e859e8cb319a432c464f8cd2193a322c6690c89156634385588ca71a1c329464b8d0e192a2f5c5eb0ccd18662f586188bf317ac2fc463b8c761992316c6630c59176e33185da8b53198c2d445558d0615522f8c6830be116b634185ac8a5719d429546718ce6) (ReplayFast.packedGroup 6 0xd9e82681a70d32152c1b3878b0da21b5423086968da3417c3c586d10a8a119c37946d1a0be13bc27c86da8baf3dec3b14367a09a069c34c854b0f160d9c368876b0bae2d4c3ca81ed0a8a0214012801d011213dc27c879106221d7417480931889175e0d3904d08e2175c379cb530db72d2c36d904303da1bca5a5c089010e415c5a5876303da342236dc0bf010a021c04986da8ed702fc04280870ede175c23887550ed6024c09086db9d6a1e6a368c1a70daa1a5e2eb84710d961b4434b86db16a713bc7bd4697811602240f68b6286cf069c34c854b0f16022c044836708b2118c34b81ed16a61b443658b6386d240ec6e24b5383da022404386f320ae34245a5c2890dd51bce04580850112024c6238c4306d20a2437946978d32152c3c5836708c611642a186968f37304c601827918191a5e34b8f7b20851a5e0d38f7b0ec61a5c144870086cf150c0d386d506ce11743c281210f363dec3ca479b8112021c0f6903d1a110d9e0d3903d0daa1d74049808b010a02240438c43182607b47be83668f17135c35a472d85d21be633886f78c460fa2370c6230ce11b6627b85448d7b02140438469020e054234bc08b010a021c6098d1307163452345c4630bad069e0d384df0d31175e27c8c828b3f10cc1fa44df810a02241319048834f069c34f44d7810a021c833436588c2109c1fb42978c763b620dccc7f02662faa0d3c2930d8241340428089010e41940dc829709ae069c36183651846417482f84670de61bac0908093181d0d96361801d057e0aec718836502421af437941a7811602247be80bf1d6a02f40598085034e09c43458d67057e0aec0c9836508b2118c1b3905709be024c2cf8b2103b230d226fc08b01121b1c6e486d0834f069c05f8eb503f602cc00e80891a8e175c6aa81d909be2df22ebc087011233e405f8eb5057240ac83841a7817e3ad40fd808b010a01ec04481a70bae1a2c34b8cc5171a362c61a805503be360c29082b9205636446c38d291b1a0ee411c8f1e8d2f02fc042808903aa30b45a98b21057240ac5d18b6f04f604cc363468b81663dfa2ebc0b3003a02240438cfd03aa2d8c26fc4cf00e5135e14b81b9209a0a4c3609065017e3ad40fd80b3003a022404381b709be135c37c86d70e5a175c71786bd0f16048482744d783f600740db84d70d2d175e044808719f241a415d906289af0224045854309d2021c0d48cf91abe358c1b384d7094e19242e48205049e149226fc2970372413414986c120ca140c26f868b03f600740db80bf1d6a0a0c04480870bae06a467c8d591a8e0aec83486c70a2206fc36c45d78e5a14c414c85e10bae09fc0df85110f351a2e0fd801d036e02fc75a80b30112021c14f868b03521b5c3968e2f0d7a1e2c0908b4b19f91af605e80b308b6116482e819318451a2e05f8eb5003a02240438cf920c61b1c29090691c621a2a26fc1fb003a06dc05f8eb501121b8437c84df05320a7c836906289bf150c2f186590a961bdc22c84631ef61bcc37584df0e01179609b8cb0852f0a5c0dc4367a0861164820429783da150c7bd86bc837341340fd801d03720afc15d8e31052e0d94608836719f50d9605f8eb50112021c65a8cfd1a0e342c5b1827b0bc90a5e00e8e3105760afc05f8eb501120a5c1b2868b0d2e30b45c681df1b0530b60ea81d1173d1a2e05f8eb50112351c6aa906316fa17960ec86e086cb151400e81fb06c9167e0428089188204d464b429785760afc0fd8085052e167c1b38c2e8b3f08040fe8c4e86cf151400e836589ee06da0dcd04d05261b0483285e520d606e41388c23207106e68398d0f1f0241ac05f8eb50116021403d80890a8a13e427b90410b3e41b46aa90691abe30b46a38d23197a08a4363868b0d861b2c1b28367011e02440ac80f903723aaa839cd0f20d602fc75a80890572151427b859f20da41c683190690d8d41b60d486968b3f02fc75a872d0dae167c611506b9f0207b482050578d9604843ad4d0f9a1e07b40fd8085003a021c2a284f909de13dc3b186db0e0206dc82b879e9a1f02fc75a808b010a02240438c0f196a33f4686906b19f2080c68382b90a8a342c27c8d0f04f60e2c390506b84e2359e611869298230214043820103fa3042617cc2f03fe359a641c08b010a0ea22f2d04d05261b0483281fb003a15142f28c83088e41b461181ed09de13dc27c81b70f3e41ac3b1506d817e3ad4363906d09de1b6a836c6c303da41b414f82990bc2190c27b86d720df06a4822506d811602246e484f90d95320e82682930d8241942a285e51f0211c4639c6d10f1a07b4611c08918e6308c09981351905308e639808501122fbc0988c22a0d302140448c2d0266348a2f2d05d20be02cc75c8271017e3ad4042808720d21b1c3708725024213e439080930bca302a834d05d20be02cc75c827109f2167c29184ef0116022404390690d861bcc375870120a70484829506b810a021c36d87012086415e04981a91815167e13880b31d72417482f84f901f6022c044859f057213dc27787610f1637243cf459f89f20b1414f84ef010a021c2cf81ed0db61c043b19043012633ec2f2cc0d03aa2c6a2cfc2990bca167c27b86d70f16022404381210272415c67d5069811206a467d904303da35545be81d91a8d410e82186daa0cb0214043906520cf))) (q (ReplayFast.packedGroup 6 0xc3a3acc61907a51cae27f85448e431c8426886a48e431cac371805f00b61d643908b9a8eb3018402f83410e4236ea3aacef50ac6070431e475385261502395c4d10e551d3e1668fb88e97018402f805b172a1d1e6a781df1b2d1d0e030805f00b60cfc1a58b948e5f07440ea8bb48e27018402d8be3096e2f6a371c6e30e251cae39187248dc70a4c37147298a6a399a392c6b30d4a1054356472380c20174205472189921c6a38fc5f105d51c6e34a871b0d3516560e38595022d1c4e38986b28e3706fc35c471988d211ac185471588be1512389c54f0d451c4673283e88dc713443718e7b0d2a1a6c264806100be1ae438281bf1b711c1635c86a506361ab2371c7050dc51c3e0ec81d51ac91b8e011801b09921334187806100be016c6f78da7178237ac19e86e30e3e06fc3a7470b83b21a52382c4cd0e091c1e27f81b109651c16011801b061e017c38286950d6e1a9435581db05ce36ca382c02300360c3c02f805d00b62d745cc8bd104f21c7c39182e70e55189e29986271cf11c0e1af80768de715a43008341063a002403446ef84523932375c55303891b9e0b586df880e046a36dc2cd06760c7236bc19d0dab08dc0e246d19e66184a34fc03d0d3d1b3e0218e8c8d9b390419746cb878a0cba364c4c1039d1b161cc86c385b60df2358c4551c491aa611781c68d3f039c039425380b212dc04184d90342094c7b481c484a7094c2e3c1ef1ece171a129c253052f0a5c282469d8cb218d234cc1211cd1179624d849d1589178e28f85488baf00fc03a44e985ce10e624d84a488630b9425243a982ce3ffa0a7c543029e053402280a68723126425283910c1a191a1b3c49b1fc2136a18bc049015509de5c88da1067a368a0f5cd851b4a13646d541e9810a022427f81b10441024626f801c80f73a74035402189b2367200ec69f0d3a008403d869909ae1a4c0d3809109ae41340f481210a82021c042879b0126007421a84390216179424a86a901160214012801d1eaa0e920f4c4710d6101ee01084d70d3a0d9c0d3871d0dba1a2c82680bf0116021404480870eca024c03d81ed0f4a11c43c781210f36073c28c84ec80f702140448087181e0484238878e80431a741b381a7209a022c042808900421c7403d905f0f1e023c3b28b530f4a07b41b48ccd188e371413b809305321b742f184690a8a196482d408f88ce3daa03dc36700421de403d808f0e3a1a740d3904d0116021427c83a908ba11ac3c786dd024207a45a987a483d3022404381ed1a1232d413b8e70811f022c04383dd1f8a1e3a03dd04d034e0d9c34e802100f6024426787030eca1de438e8025003a1e8418881b705d206a4218407b8eca1de43cc80bf004a00743a9830b1d6a175a010c69d034e41340428025003a024403d86bd011e150423c8317081a07ac18580210ede1d2c3c2875d07ba0b8c1f486db0c3639b4225838b03d213a46d945d7879a0b8c6d98cdb09d309e46f54021834e023c18b807b0d7a009400e854103d60c2c010870b0e8a1d541e684cd0ee606dc37782e50d9500860d3808f062e413434e809100f61af4012801d0a8207ac18580210d32175c3a184cd09d20ba43a645d7899a13a417182e70ec113a604286db003a022426681b70862080c1008dc11f1609ca218cd6f197e09e46a64021834e023c2a0840d062e11e403d86bd018202fc05e802101160214012801d0112021c0a5814f1cba0b0c07d854306160a7c27484310e221c6c3828707079a3812274c54709d110c621883dd07d6188430d86450bba0a640f685d70ea21334171879f0e0206a4256443181121d243ad878d079a0b8c0f68dca811f069c03d86bd0da101ee0d3807b20be39ec36f407b80f6069c04786d50d9e0c5c21886c90d9a1b14012801d099a1b5c18781b70d860b9c365c1a91af110c6364808b010a009400e83cd0d96133427c830f074d023e03d81a701221a7482680bd016600740478193021617940908b5308611b7e06080bd0909023e0d38091209a0214012801d08f21c3c3b4854109a21d1c047875901260b8c18586da811f117404746db980a315413c8c388bcb021c042879b209631d413c85e518d510c605e80b3003a1c443be8e7b0326042c6394317886215020f4c1e918120e2460241e987160e3466d407b80f60ff406080bd03d212120f5c46b011d07a6045808708be115a03dc3fd018202f403d8484812302fc75a407b8116021c03d8456811f022c042808f06b20e92047c08b010a009400e84cd061e0e9203dd05f010a009400e80890a861174268830b00f61d2c38986d50ede1d7417180931ef631140f6879480f7117482f8025003a134418585430d3a413404286df00f61b343aa8745012613341e6877305ca318203dc025003a0c2c044807b0e8613342eb8761036e1bac0f686da80f70ff4060808500f6009400e8089010e0cb4185808f0d92024c266874d036e1b9c17481a91861023e17183cd1a36336c6e58e0118c2057407c805503d207ac18b83190122023c75546df87fa030405f8025003a1c2c38384cd0992134438a83111d6a1b7c38c83350e0a0ba40df831b1b5d1b6e17381a91ab51b462a084d108791b1e21a85408d2f10bc2a043678d32152c3c583670d8e1ca434b84710e491a5e09080850112021c5a9872f03da303c049868b0e41) (q (ReplayFast.packedGroup 6 0x37c41a58dee84a70cdc13e83e104a62ccc1388341067a0d0c37786251c111bbe599827104a61bba59dc1a11c991bbe1a1833d06820cdc3c58e0884e309f41f082531666018425486ef069637bc1388b6f1af91bbe03083371c260d1c3778e02967308bc7634b3783aa3e62331cb3501ba018402f8d4f187600bc1018eeb0cc52cd612781d90e952cce12983e104fa0cdc030805b16662f6c5ec83450dde2f32599c05b066e2ccc5f083390dde2f4a599c05b066e0cfc19d8bd10ddf1e2c312c02300360fcc200c46306150c3e030805b177a2f0c19f8bc085af0744377425384fa0f8416b8401066e124c24786250672094c02f805b0046006c1878b9284a715141d9805d00b62ccc5ac8b7502b22cd45d2822f0a3e1da42918bd5179e094c5d64b35818a13ec27781f496670fc43ad468f97ba0e34595462585ae016c13e826d17811006599868f05ae016c0308bbd0a7e103435f852f0a7a19e4312840107be1aba599c3e10ec311cc356468f88e20f8216bc40d07c209f45e382d7067a1a3c21384350d7e1ab4297853d0cf2189420083df08e21aba347c33d068e0b84030805f00ba006c59f8db919c2124c0858d4504e204bc06d81590d1e35f216bc27d066e0184011801b05ae0c3c3b78dea85af09f41f08bc709261d84247840d1666109c21a83f10d5a0b5c2a245278a9a1a8a16bc6bf0d12036c030805f00ba01442938e0119b636cc18c82d7046e147c70545278a5e0d0429e867b0cf219043128527094a13dc35b4b3381b60cdc030805f00ba006c0858271025e15143ad8b35068233646d78b331aed2cd606d805f00ba336c6d98d79166705643474761866e0184011801b061e1d0e69f83411a810c3e1f8830e8d1f3d8c77a45838a221312187c30f061613f45d1455584f637ea254c06100be36ec3a18db887c735fc1a58d7c84fb09f41f0cbc70d6509f613e806100b62d04653834b068e037c3b083370b06016c0308b411952326429f805f19261afc1f0847308810f86344805106ca0c0435686b70a5e14f433d86790c821894293840109520f841f1802f033a155477a458380c2016c5a0876100be324c19b802300360c342588b6f191909f613e8bc70b061a3a598c1d90de91a3e19b833d06860d046518cad0046006c3478c8f165f2c6c25881b707da38ac186468f80be32540ea86f48b070cdc13e833d06860d045e38583193632b429f84931912036c02f8c951936017463680510d5a1a2418c82d7046e08d46578547193d160e1b283fd00be0174011801b08de31b464a8ca3195a2c6c3ad830b0926323c3cd8c8918f6036c07c8ef51d3e199a13ec05b166209f4371842f182509f65988bc700b630441fe805b066e2d1c13e8365091e2d143b082d58eb6151213ec05b00be2cdc02e8b2f16760cdc028868f0f2e2d143b083b30b062ccc16a8b4904fa12d42908b3900b6017c59b86f509a607442588b3484fb1a3c13e4b33818602d402d80e301ca2ccc78b8b388b07017402d8b2f018602d40b08159167a160c599427d80b630bc02f8b3700ba2cbc028827c9663016c5e3833716621b8c3928443168d2cc602d805d165e2cec0638051182e2ccc6118b47168a1d841d980e30a7e30bc16b807d010601fc58b8b43166211543624c2f80b6017c59b823704522d242908b3885af056405885a902b20a54158818285ab12dc11b827d9d9617fc190801505ae0b54769827d185b14f42ac867898470ffc3564c178926304e5a38c11867e2d12601c6010bfe390c765800d02212f1e24387a09747006c710810a96df075434a4b6780fe39425b1c2351e112d860618b4b816a066259fcdef163b0cf46f54b1b8046006c781477d826e1df2562cac519e604d46134ac5826e04c460b47a3895e15121bbc37709c91e8637187138a961afa2c1c2bb03310f3e19c8341067e0f2c1e683cf066e1b8c06380c300b61c4c5e987a10f4612141fe858316ce04a433ec469020e0fea2c1c05b00ba2d6402f8b9300a201fc0ae867d178e151c5ea82370b051e8e371845b08860ff43d184570a8a1da606380230ed11e8e223805b00be2e4c22a8bcf05a60dac30585ff2052397c5ea47a180b60ce41a0833f17a60cdc222478d85a60daa389c3370dc61e3422287128f3f0574813479b8186388409447138046006c19b878d061e12c42638341067e0f2c1e786e300b62e2c02d805f17361e6c2a387130a961e8a3cdc05f00b62e6c0ce805d16be01445e5854902c209ec11a8521176a07443468e948f1b0cdc3c280c701861e3439184850f33116c2a2478d866e1e323cac79116662c5c0998b308f231e4458e813516c11e4609b813116351e361f6878b8a8a1e16011801b09f212bc186477d812e3c94080476989f213bc1bf476387da1512390c76f17791c461ed87111cf1005e00b80071f791b8e390853f0e421b8c3b484370d661a941e687631e7a1a9a3bcc03100d20bb42f885648ee71264252476b84c60b223b4c76b0ed11dbe1a083471bcd1dae37184d10d2a018402f802300361a941a08347099a0c3c6d781db1bcd1da626886a500c2017c02d802300361aac26484cd0d2a1ae418786b705ce2eec5e68b9303ae12dc5d6852117a91d8e35983cd09f21a9a3b0c0610ec20d041a38ca08ec3018402d8b4106722cfa3aec30b1c421d6e011801b095e) (ReplayFast.packedGroup 6 0x158c2b2858f0ae23a5c2d6810307c60264632834b18cd02660ce8023003602641018387035a128c186409980c202645a081fb03fe1ba472d8d5c82072c6c1f281028de3018402e8ce3069633821e5c3a106190f261018094856f045c12980a1018e0cdc03082170cc60f2c016805d056e037c03385630b1e0f243858ccf01ea3ea480986f087930cdc0308663018e00b402f83c91b2d198e011801b165d0f2602e806100be332406f868900a20f2c03385630dfe36b411581610c7a0f241d886a70cc60e646db46ff85761bc62498b608dd3018402e8cc11aea03d47d442b784a6045c0508061018e017c6dc870b1bbd085e050811704a603ec19b80c3016a018410b82b71c76064c293c46907f50ade08b80610142124c10b41798a4e1afa063c52301f605e415f8521018e2d8424a8f88818f0cdc06380610046006c254821705c20c2c1868fa70962131c1be83e309ca075437f86e90de20da4707834b1c21085e10b834b0692380210bce03068e384a0bcc2bf02f215120c2c16116c505e606180b508d63b22050c11704a6018402f80a11a6e34bc0bc8d35030a1c6410b82b70426349c0ea80b50036029403085450dd2119437a83cd1a890ade38c821700c215141cf82b68e3302d400d80a3014e11ac7c4418580c200b461380d3030a1c642b9809503f6018402e8cb900be34bc06280b504d20ae434d827b1a791c660c28061184e034c02e8cb901ea017c697802d066e3b542c58ef50202349c1f28b1b056f34fc1a38d44830b0184061812f056d05e612980610142045c0618179025e061415bc127158906161298117014201840bc812f00be34bc768856b0ba208a40ec80dd016a006c74880a282f3018402e8cb901ea017c7748d2e8143094c08b806100be017406d817901421c640ac8cc9199e2f1c76885690b520adc0c24719822e094c06d802d066e018402f805d0e3236e46708ddf01ea3b440ec85631686163c243866716f21c947094719822e094c06d802d066e018402f805d068e2f1c0bf85a71daa162c03383cb0eb63b4466487191b5d1d6e030805d1bb2333c38ccb1b01ea15561f28100814302845e38117068e1d6c0bc825301b600b419b855501ea056474d817e8aab018402e80230036336438c8f8881431d6c0bc811704a6018402f805d1bde36e467080f501420ac415c85551dbd028607d80a1066e031405a826909f614fc2a2846508d21112050c061066e031405a80230036384c291834904d2151470080a108d20c2a3adc1790d211c960ac80f501b600b42b185650ad2163c74b85a90cce04040bf83fd07ca121c392417984a6030c030812f026205e40938d1e82f3094c09b812f022e036c03080b500be0174028801b068e1d6c3b38cc9180e336405280a3073e0e640fd8f8919be333c3ae808307623b440ec85630ad618f42e8817904a91d9e09780c304a6045c1a3875b025204dc0308337016a017c00d8767095230ec6d780a507421ddc2a2476782b2094c061812f022e0d1c3ad8129069604dc06d8061066e1d9c62f8c670eee3e24628875d03b23c248118c5c8eef008c00d845d0edb0fb41854767816a006c05280a30a02030c73981288ebb018411482352046375a3adc131025e018405a801b158a346459980a48da71e84369474b9dc63b42392c6e308750f2e59a80610e960b560ea8d68822f018402d8253177a1c9408b8b7705aa2f64243805b00c201745ad815901ea04442c985a7018602d400d80e302fe04bc09b8131164e2da405280a31f6a38aa16ac05b00c201745ad8253177a1c9408b8b7702b203d408885930b4e2f6407187a102fe04bc09b8b2700b6018402e8b5b02b203d408885970ba20f2c16a8ba68797038c02d806100ba2d6c0ac80f50222164c2d3805f172a030c040822f04c20f2c0bf812702622da216ac0b50036028c0fd805f00c2016c5ca82d5041a2e145d781d10452038412b42a9826e0aa216ac0b50036083c05142a981aa025a08bc06100b601745ad80f505aa2d84158805b00c201745ad82bb1792058402f8b95057e2ebc114827b022e165c2f482a885ab016c03082d509262f6a16ac05b00c20cdc06180b50046006c3ad83e508360f9c5e6830b0eba1d9c16a846303251d9e02d806101861ddc35686b316d211bc094475d866e1d6c1f280230036018402d83e70eba2f323adc05b00c203ec3ad8767164e02d400d876d014a028c280854500c2016c1cf8bd9068a2f323bbc05b00c22ddc09886908edb103407d86ab0ed311a41fb476780b6018402e8b5b01ea1d9c5b4815d1e8e2e8a3b3c0c302591d6e2068fa70ece11bc371876d08421dda392c25300b6018419b872517b21da45ed83450eb62f325d1c033026a04023adc75b0803008c00d846108011d6e07d854507ee1d6a3b4c05b00c21c941fe8bbd1746118402d806117b20cdc2a284f90d4e1e143b48bcd07122f5a5d1c3371e951df601980d50ef91c9602d80610e4a2ef25bcc41508321b8c3cb472587fa016c03083370e4a3cac5ed4b7596ea2de419c8b7696df408c5b24b4980ba016c5ac8b4786722d725a2cb9517260ce45cc4b439ec6019a5a0c20301312cf618684af0ec60c2a599c39f1d751bbe0f68e168c4b03740ec82290c7a09842b1800500cd0c3e19b872484fb0184187827184e20d0c1a08df684e3)))) (q (q (ReplayFast.packedGroup 6 0x2aa5a0c4c909a22aaa59fc413083a2bb259ec093040d2c6e267830a8f0b2c6c2a58784966b234c2a788b2879b29542a78ac287230f341c84b3385d2395a598c2dd077a0dfa597c3dd07b62ba23dfc17b10d91e2e0bd87be8c6f18dc14e47678ece1e2a58dca6f0a9e2c3a58ccf110a49299e3118646922f05ac09447a187ba3f3473783e88f37406c5e143c1878214923cbc49d1e891e4e32f865709c11e461738e5883670c140d984b28f172b7c2a68a5a8f0b153453347778bce0a723b6c4e11fbe129a3b3c54f0a9629723b0c41b081e291a3aec54f10411d6e20d841d081e2a5a3a5c41b081e20d23a3c41710991cf60b181928e4f035471c472582be3ab21f0c0df07c11bce06f86f28e4703b403b471983b63ca21c8c2e50721096e072825a8e27036c0bf470f82ea3ff22ddc2290b75156e06f855a849b0214126470b806a2d02381c1db0e1d1bfe06c8f5a8deb08fc81046f181b23e42340c0e10d0119d601586748b3f11842cf43c9809e0f2213ec3b104f91bae0b78270855300cc154416582ca046a334c0ef0cd11ba627884e48dab090c0f946d3896e1732354c3c7048e033a348c691170e07646b5469183a207545d846898786100c7e1466f8866125a331c42907e916fe32085be8b9b005c37545b583421aa208bc117185633da2aac46107ed12a617482e7122d125657282e91595093602d80e704990f861a5848b07ad0f2e0738fb28793082c16ac4b1036d0ade0b7812684fb0b3c1c4836a84a712f436542178e8e076416a421581da1c0a0d6c4f306ea1392081c0f10322066413480c788ca3f3a061c19d038606bc2d685b4816301fc07c815d1d5502860778702813301dc03a80bb003e0cb2032c4b70da9014602e806500a2026405083430682339a050c05d00b60cdc5af833b16b21e14050821480cb017402d805100ca026419b80c3016a017c011801b0206031c0d68b51169a2d840c980b105620afc0978b551c76198c1f68b4f0a8a173425783cb163106b619b8023003606b459e80b0835b0d0412982170359094e06180b500ba11ac0c98cba835b0cdc1a0805d018602d402f80b1199632ec604866316c2064c7c48cc3056204bc2e68cd0818f0174028809904a6017c15b802d068206b41c380c704fa332c6048f8905521d2c668427d8a8611743cd8467070e0cdc02f805d0162332c6048cb7072a2c6c03e82a901ee339413e8cc2818f06b419b8217018e02c210bcebb016106b619b80db068200b402e80b500be008c00d80b119960c2c18683ed094612c47c48cc319a207540ce8ef50aca15c42d68217035a3cfc60442b782ee040c028809904a603ec19b805d00b6008c00d82b7163204dc1e480b106161b4c1f681528793094c028805d00b60adc58c813702ee040c07d86d3072f11ac0a942b780b6014402e810301320cdc05880c7178e3e245aa8ebb00b6017402f8b51066e008c00d830d09622d3c0e886f4842f04dc1e4410380a2026419b80b10f0a026402882b7016301745a4833d0682336a028c09900c2040c05883e1067a0e5c02884930e8501461cb810301320f8419e83410162017c6d9825300a2085c6ed8523091e1512200c46707f50f8e09e80a487c302c4081806504a60cdc1f08e3b01f6030c05a805b00360fec234846708b6064c3488129014a1e421f0c10300ca0f8429f86be87c302c4081825301f60cdc29c847308820f3e23083fa8163040c032853f01620c3a1cbc065020614fc187431987ba0fa2187c7130d650b5e0ce82d6856f0cdc050427d8ade0b4c816427188aa04a210bc15901b603d476881d90452158c76a858f1d62199c18d83191f95040e19b83e10132040c1a08343067a382420082171f12378a10bc05f0e1636f208bc13702623072081c103022e0856391830e822f026408183ff0ec1040e081805b01320cdc5f08339178e2f4c3598401092d040e34d805b0132017c5cd827b1796040c19b84730a8e018426287048207030c02d825300ca03d404c8be107662d2c02f805b1736014415f82bb176a2f2c11480e504f605843448ebe81630cdc200878a80cb02c4032805b01322f0413e8493079e1c9c02d805d16ae017c5c8806104f62ee42a38bc5096e13143c940b180ca016c5e080990766094c02e8b57018601445b9868902b2038c5e386b30206164c3378117016216a40bf812f02623ec45b2411780b6017c5c881bb0d29040e02d805d16ae056402f8b9100a2169c765817f046a04bc0988b6f17710286200854480cb02840328694818f008c00d839f0ed9028604c834104a60cdc030805f0036028413e8b3f1b4e3bd47688d711ba22c6c25883ed042a06da050c0a1018e09f419b802300362cf41cb83950a89031e12980990682017466a80f500be369c2b28e970ac600b419b8df301060b4c81681031ae1028604c833d068237aa04cc061022e0264050876f1bdd028619b80a1018e085c24a878a842f026403080a100ba334c02f8da30dc61e843cb821704e209ec393427180c237346f282bd0a9a1cf210bc11700c202643d0805f1662368a063c11700c209c404cc0a1022e094c03080c7056e02646f0834b1bbd026615b8337042e094c08b802d0de203d404c84a91da2159474b8b33016a008c00d80a5061604bc2aa40998de203d406e802d066e018425481d91da2) (q (ReplayFast.packedGroup 6 0x18fc2ee8d0b853e342c40a4e0f899221cc2888b791c1715344134e0781da064a691c3c71a4538161e383bf09c9377e0df827e84ab377c0ef8254974f03d40ac8ba69abf150c10f4d19807a34622b0c3dd09360ba425283690ac133c61ef90609917142c2724c0d826e04c460646d387761b4a643c15b01c61612642c24703f1309629a81bf1abd305660a81350262309260acc15026e33c263ccc7917f131c66388bec9903007c0394c7d97fe31f40998c8a98ef31dc0998c8498f3321c0998c7898e331c40998c809aab2fdc5f68bf907760674166833b1aa91d4626c87509bbf00bc6ef4dfb805e01a26f8c02b0129379e07c81108d870efc22a86c29bcb0efc36142559de209526efc1df00cd376e01580689baf14c429789c29ba7020411381fd1d1137460ce81c49b9b17e42bc4dcb81c63d4a6e2c8a7111606fc4684dc3877a0b7419a4dc1867e3dba6dbc2db181136b627884e68503015402b82809b3b13ec10e4d9787620f4a6c8c4791b1b0efc1be4d878fda10743f34cbb99761fca6adc49b0c8a19646ad84a69afb013c6254d7981ca0f4a2bfc0530afd35de2608f929a2b00b407b813101b6049468a80689aeb0ecc1ff86da9ae3022412180ce9adf0edc169831c9ad703dc0ab81248b1300b42c44d69859a0cec1f382ea9acf04847704d6581b605f476b80689ac73fac25d4d5f854209fa6aec6410caa3fbc6adc4dd034a079c10e46e98a1a1ba2379c3b30de5096e116825a8b7709e42dd4c5389de314a0d9c501036509360ba824c8e17035c3854d5988b60fd23aac0570ea9300e02a8ebe874f015460143a5874e150c1d24d55896e3a840324d4f82b233926a6c347006201a2333c6f30682390c3338015000a3eda3cfc07f0f3d350e02080269a8301340854d3f807e01ca28ec51d0a9134f6026830a9a6b063c68f4d298a2a3f5a693cd1f0a920b0c1608d238482407a68fc2ad0556033a68ec18f0589346e043808b08ad346607380a69a2b16742b24d13831a3eea666c307199932de0b1812c84430884111825d03f108160f68204883f32dc209841f148d2f561c08b5717a933e617c83fa98a7142c2734c4b811633e2619cc331b86314c1008d6c986730cc0fe8203189530ce61981ff1ac1343e11d81f29a1707b414c4d09808601d2683c16b023533f60648ea48dff00dc37f4cfb82da04b267cc2db004d0f0616d83c106f933de1c182db096533ce088800d0c79339607a811099c7098c1114ca59a8636d45e98ddd194a3b9c68e4cdf848a07e266dc4d903dd33665e18dd303b236a266ac3c3065d334e0f6820697672ecc6ed833d1bbd2bae64c8aeb15b12f561e08380979300b40344bab85b2009a5c0cbab17021c0c6a5450f97aa2f22275c4eb0a1e07ca666c2f9004d2eae6668baa99a320cc20e88388c4b015c3124ccf852a09ca666c1df03a22e42665c10704e532fe290821c982f32fc4174a5b94b6294c52e841b14d1296e52d841f083a292a3a5c74b182d2eae6c98703175533264178cc590120a143ee4cc3850e0a2c3e24a2587b62892660c50d09cd32fe4108413104532f600d802300b601841888360996b2154209885e996332d442a43859962215a1b7ce37070a0dbc71e484d883e213265dc7e708261fa2569cad3083e104c54a4ad3951610645694cb7948a106452b4cb590be104441f4cb1908210444304b5999b62d641a08cd8995f3e1c2054cad893610c2654c2d90661329e24d84da99470f6c49e4c9f8cf614f252fc3dd07b6297a620c2e9193d0826620820899430f6c5b04c9f85ce29fa64dc2e905ce29d24c7c3dd131d32661ee83df15a9325e34e8e1a992b105c42d4c93882e2b42647ce610591323617a83fa9907013c0db4c7586d22382639c04f07f52d465a8863e98db3b6c1e84bdd97ba18fa635c54f12f1317e072822d0b953176209885898a30ba41738a768ac3158431f4c4f8a6e309a317c62f0909310e08f814c89bb126c26e4c418b92192261dc0ed02a512e60df84b898730efc2424c358d3a136a618c1a9185d26b624c89ac985f0ba418c8a67095930ae1718e091c0e0e2c6314c2787b61be260bcc171065307660e88389847091c2a44c1d8822216260bc41510992f767368bdc9827301c02481509823117c36c4c09877e0dfa2a8c5510bde0bb2603c14d02a203a405347a186d21e825eec3dd1c352bc617b84b295bf107420f883894b7296c2108a44959f21cc420841b10ad014602886a48eb72b3c3ad8bd510ad2b3e5678bdd15e12b3e5678adf08322a125eec413083e2a42578caa908222bc25ebc3bf07012f5620b842110692f2641c841910b12f1e05d8484977b021c7cf4bb98a5e14c44ee4bb1819a12125d3c1011d3205fa5d2c18b05892e8e16d8382970f0114051465d922a196e2a789528c1b2bf42d0c54f14c504e632e865b0b42183409c43938a9e234a09cc093072604e417080fb07f516fe22d804f00960fea0f2c5bf03c9263e1ef898e96f313ec7ea46f78a9e2b7a274c2e709d21bdc3234b7787ba2bae1ed8aea96e72c242a78a6a875b11ac1d64a658a9615345324b6f9d6a13125b4c3dd16c12d961748fda96c30ba45a4cb490c420fa25abc0bb019a09a25aac0e901450b5e16b8bec96a30f6c2ac4b4f85d210e25a6c2e909492d2e29a85589693191421c4b43808e) (ReplayFast.packedGroup 6 0x1c8c5f6805702aa00c46a6816d0ac606fc2c7863d00fe00345f3810f02d62f92718ce311ecf05cc5f24f6386723db2718cbfd07661c8c5f6815502d22fa4071817502de2fd45f38ec1046a09ec7184f55816e01da74fce9f00d905b63918bed00ae055475b807f17ce05ac0b6860717e93cfe07080dd1e032fa40818b1682e305c40b68f3f17c93ba60e48bf09da705d45fa43bb87763002718c07f180537460b78be68e47032475a4335878a0cd236dc1710235044e0818be901c60d7c1ae8bff17ee3b241d986130bfe35d471886da82071c8c5fc8103180237447aa81131e6e2f92391c3570e4537462908bf08b2b30041da80e5096a089406683fd064e37445f2805502c216545f6824317de3c04817459582c2015413d85951d963b4c2db8013038d1656006800f0b2937461948ee8817f031405f840b0652009a46fc4b517fe0894021804f162e2fac06f834b1bf6158c75888df17de090c5f681d51ba1237e5f584b503ce3d8c5f6823d17e2086c0fe81df11bd3d8e0cf822f03aa07127adc0b9039d3d062a38c009dff04645f24255844e07f477f82549e4b0ed45fe4cf38c26183c2c98cf29e43016c07780ce9d27056c115863c9aab02041188eca8b5b16b46aa4e5582aa05645f284050235355607180590762020c72a8bf1039635543098ecb02b22f947648eed17fd39567d6900f17ee038c1d880a117fe370430985ff1ade35d4718c3fd023a2f926aac5ff1ade0ff46aa815902ae2f946838be69aab072c02c80830762038c2be86090c7a183c2ff8d5501c60ec45ff8dc1201e0d746844d558762020c1af8e5317d60b5c5fc8d55090e1b3c03b8bf7016e02ec19c827d1ade111c7a042d79ff212d426082d69aab0ec430786cf17ee403c19c83d083970894114822d17da072c60045ad86722fdc0218f248357046c5f241139aaa2fb411480ed00b208547148bff17ee0b340898bf31e4238c45f58029033a07445fe83b301ca35d405885fd0c062f9c2d68e93038609ec5fa81ab05763fd45f741138452075c13c8bfd1aea18043018e431d26044c00981c29aab040c6008cd18496072a081cf3717ca040c6688bf082073eb45fb83bb1eaa08545ff86db0c063a4c0768e5500ee2fac081823d0996073a081c31517da355411b84b7033a074c0e38bf304f60afc5fa823f02ce040a668c0ed1c5e03b47148bf71eaa0eec02d801f00822fac6688bed042a01dc5ff83370db62ff42fe85ff01ca170430983d3070e32ac0b483bf181235c426a8ffb17dd33460e88cd1096e180c74986d69eab0ff47aa816517c93d561fe80ed07fe2ffc716835f09263cbc293843c9ea7037c0354f4b86820cfc19c8b1717fe38b45fb4f4783fa074412b4661872e2fb433085ff0a0e161625a81cc8a0f0d043328efd0a0e16145fd45c78466171a79fceb317cd3cce1a880789677020459d4f2b97de3fd45f34f2983a22fac5fe8397846e12dc1dd80e51e3e2c5c7298f2117fe2fa4764833f0c26185c2ff863b063e141416582d30a0e13545fd83bf072e0dfa792c33700e93c7e072823703b21b4e1a086d29e2f0ecc5fe4f098a0a0e1c26a837e9e0718ec30b4ef597d203cc0ad8f7117e901ee001800f00f53bae1a880728c0f3c245f2439782ee055c5f383970dd516161d98eeb0cc2181c2ff860f063e35e416683870b0a2fda775c22d076614222c2cde508aa2f9c0ae857b9dd62f92283c011045a03941d980590b0a15ec2f58507070e0b4c5fd82cb09aa3022778c2b317e93bae7758f3717d13bae0ab8fab17cd3ba6204832c99a312dc16683bb064106ae0cf81fd03552f861a78252829f13e40a74adf95be2f4c1a08e0895bf0ce419e8be0959f2b3c6688adf0842213a773c7b30f7210743e04ee190e6153c4174e0b8a96382a532ca6516e531ae63589a89dbf126425d417d81b605f26c3cd870fe532ae76f8cab071a2ff276fc38f07122fea76dc7b90a961f02368c0df0da2365a76bc3b31f053b4626284d2892b12545884ec98766122c19f83d69d8f007c1974ebf876a3a7275dc54b12993abe02783109d5b034c81b4eab859e3a961c48d9709b23a86308860906d9365e1c48d969d3b037c7c64e9b949a15345574e959db60f4a674c261074e005418e4c7f87ba3f642254c7d8faa1f240bd87a698f30f9c19d8832988f0e542288de4981f0f6c20983ea8e6b07b404580850112021c0498c47181e0da40908734822f045c63e4c6f8866155261ac369186a112a610c08b011213b260fc085011241220dcc1b918dd2c8e60f8ce9026a31fa590c13518412b165628c78963f2c8474a8b1f03fa2c8a74ac1ff04022dfa5cec0bf017a00741574b8d971a13645ce4e8d826605fa5bec5ff063d2c865908b7d04062e7a744c2b71f8939e607580a49cdf153c4f84e698a961f52732c4551c6919462af86509cbf15344114e5d9d5e35ba252ce6709490aa62b882a89ca317ec2f74e278766389c6b74e4d82c2339271dc0df1a9938e620e886e9c6f153c5864e1793e238462a789bc9ad300ec6b444b98a6a12e2707ce83098938162018e3e9a1701140554431886213244394431898e21b470284ef10e2126c27c88451c1e1fb473f8d0b0bc2190c21884cb1071381670787ed1cfe05d428884c710da1ad435987d51c2221c4702854d1fa6209a708c1a9208a))) (q (q (ReplayFast.packedGroup 6 0x8bc2e681db17e60ae45fa8b7d04f635542db85b480cb2fe45fe85230a8a004458b83b302da0094623874f17ed005e5fc8025075e3e2400b80650a4230045fe820b17da40c426584c71ae2004458b834102da032c77e85ff0c260f5c6cb83d3090e2fdc1c3830907da11a45ff81971d922fa2105c1fb075e004458b823704be07545f5820b17de068412d425f80222c5c0b686d280cb098c00bc025075e004458b852118022ff40b6834104be154c00b806505ad097e5fe8b5704be0b5e0e48bec84bf004458b823703b62fcc15f82b917d22fd40ad855b1ae1096e2e384d91ae1094e1a08f52804b2ff42908c0104a62fb425b8bf900c2032c012825787863c4a012c16d0a4230041298bed096e2fe425a80251fc62fec0088b1717de015c5fb82d919a9015e1dc83471d55009619b825317da00942908c01046e0d4c1a78bf70786032c0308f1317de004458b803117fa05b45ff825317da0ed402b808b019e08fc62f806880af2ff40658669090e122c72a402584a62fb425a8011162e032c290825f18022ff411b84b717f20184012833706a60d3c5ff8bf700620f0c78980cf17de015c0458669057a122c5f4402581960f0c012405797de2fd40088b17066e2ff40b683b518be015c2e58bf3057e2fa2012c061019e00941974253896a40c20fec40917c9072e0fe8256820708b4765401184b630040088bf906ae094c00f80748023096c60085ad17e2072c5fe816d02062fa42de8be502b201541d9801117fe0d7c6848e5317ee2fac19c82d71d9617fc1d3839685af02043728bef03a2336a008c3b302b20cfc1ff8335002233a212dc5ad17e2072c5fe816d02062fa42de8be502b201541da82d717f2096c5ff8ec907fe33ca12dcbf917fa0c7c5f68f2904b50cd619f833485af0d5c16b45ad81de01dc7d68bfd02062fa41ab8bf90b5a1d045fd45eb88aa04b22e7cbf901961c8a2dec0cb02310cd60ac83ff066901060208074872f0ecc19c8f06863f0d7c0818be90b5a2fec1d980a100ee1b3c03a831f17e202e405d8bf7003e180c2ff822d0672073c31d86131af212d4784425b97f208b40818be9076605b412d8bed072e12dc5f586d70b7a16dc2f585cf0a0a095c3408f4709aa07ec5fa8e8f17dd096e1af825b0b9e17fc18fc3b300ee1b3c05c8bf706720b340e784b5063d096e0818be904b60ac415a8f5717e5044e5fc80bb17da0f1c6008f1f162e044c03b45bb83b23cfc76a806c878b2fdc018834b03b21b445fd856d0c320d2c0ec82291e7e0ef47f18dc31f262fdc1e28be908122f943038bf51d8216ec8028bf29d8302bc0ae8e9f17cd181e5f281610c0d3afe8118be697c30b645f04e65877e3992750c48707a13a7e018816d0da20f4c5fd83870d6139560cc8be89c63151c5fa4dd187862fe26b8c3bf17f532ae5f6823517ea08dc7a0411b8196046a334c3b517f632ac33484d9059e3a8266dcbed097e40ca13ac3b504723b2a02bc05702da076c13a8e8b0b6e35540b08be51dda32067a68bfe98bf015c5f780810ac618f45becbf50f3f05842bd474197ee2fe416683b300b2022c19b816d01960efc2908c010e822fa43cf805b01de3c847878f13047e2fb45f78bf5096e056c5be8d548f3f14846008bf917ee2c5c3cf84b5096e40c45f6479f876605b43a7474197f20ecc19b816d0196040c0788b1706c23c3c2498bed096e08dc2e681db03320afc5f943c582da0f147648bf8878b2fdc2458357078a2c5c60080311d7d0f1619b848b02ee05b41e28061049e0d5c25e8f93162e03cc5fb8d4d0ad215b42d486190cd2022c77a8f711de2060a334c16d17f632ac1d883d0874f0d7c1d345cb81b601a223dc23319b50e9e0818be90b5a2fec1df808b01960e9c5f880ef1e1e14845f684b718010e9e25a83a71ca62fac0e88bed1eb601da1d3c10317d2395423d81cb049e12d40818be90b5a2fec1d9816d00b2016c0d285cb074e2fbc3348c01096e40cc5f646698172147c271822303e9172e1df808b076605b402c80cb019e172c5f684b718023dc41238bf517de0acc6e945cb819635c41258bef180202040fe8c5e874f02040fe85ca866b0e9c18e42d7866a007c3348bf10396040c5f480e105ba2fec04182d917ee032c5fe83a519560ec416b8bff09160d141e887410c1e18f40ac8be50e47102408d42d782062fa40708e5505ae11ee7298bea866b335419a84c117d90cd61e1832d08122f941fe8cd501962ff419a816d097a300411b879f1ffa2f9a19acbfd076a094c60040cb866a2c5c06583371ea90cd60658bfd1c622fe40e0c34b068e2ffc3448bf681972ff40b68e3117f21c8c5f680cb076a0ec46008bfb02e605d40b782dd17ca2fd45f3827b03822c5c7598e430ad22f846a68bf683832ff406583b117f638c45fc81c117fe0d5470241c18e462fb45fe80cb02ea2fd40b98be502d22fa40b78ec11c622fe41d88bfb05ba0ed4600816d09163ea42cc861907b20e1c5988e250a1611ec19a40cb9da62ff40b680cb1ece1c8c5f6805717fa05b40e08155046a3b2c2db827b038e004c60141c180fe37420dec61907a105c62908c0082db037c0718f00819712d47188bf902da2c5c1ab8e3117f2032c05b8c81065d05b60b6872317da08d40e081bd17ea3a7c0b8416d896a38c45fc80cb02da3e4c5fb416d97fa) (ReplayFast.packedGroup 6 0xac42b3800780ae003c0688011162e019c05f8003000d043603d8bf100ae00342de8be5001e004458b805d000e05645f4900b017e15b430c810d17f23c7c7a0410d801e16f45f2815917d2402c0ae8be700ae02d40598011162e04340878e9f17ed043e0278baa821b003c2de8be502b22fa4805801103822c5a05fc00f0b7a2f940ac8be9201603440088b171a9a01b45fb8f4b06962fe43448bfe800f01ec5f880570b7a2f9400780d10176004458b80530c7a3b2c75b86250ac616dc00383fd00da071419b831b096a0ccc5fc407b80ae00342de8be5001e03440088b1701e22fa40ac871917e60ae402e85bd17ca003c0788be902b22ff406880bb00222c5c029863d1d6e158c002803100da3d341308bf706822ffc1fe8fc317f1015e00685bd17ca003c06880bb00222c5c02981d903b62fc45f980f105722ff45f4815900ba18f476585630bfe353402b8bf7001200146018261037e0ff43328bf900d70b647a8405d810201fc7954057801e03440088b1700d20d2c7ab8bfe801b16f45f2800f01a202ec0088b1700a62fd40b0805717e22ff402e8bed04f62cdc0068bea80bb3ba402bc057001e03440088b170b7a2f945fa8161002e2d8c5f64017802e003a02bc00f0172004458b81d91d6a2fb2012c4931cc90036006863d1d96300c2b185b7000a004c6a68069038e2fdc1a084b51f262fe2006c00f17fa16f45f280d100222c5c040800d17de043c1e48e4317ee15a46a6401781723ad2007c05717f20f0c02b8bf900222c5c00b802517da0764007807b17ca05845fa80cb00c23ffc5f7805d00d6158c7588e8b021a1f4203dc05d023501ae02e8bfd00ae2fe40088b17002e00945f681d91e7e01ac0368bf7066e0b64196405d97fa015c5fc806100222c5c00b802517da076479f80cb00ba2fd47ff8bef00f612d459c8eb10ac602fc2038c80817f004458b8017004a2fb40ec8bfd0196015c5fc806100ba2fd47ff8bef00f612d459c8eb10ac601ac5fb8327001e2f940ae8be7010e100c06788df017d01ee5fe805717f2004458b8017004a2fb40ec8f3f08062ffc1a5806d1f260f1202ec00f00ae2fe40b081fc801f2ff402e805717f2018400b802517da08a40088b1703b23cfc065813f17de01ec5fb8031068e01ac2bf85630106003c7588bfb03860ef47ff825e80f704fc5f7808917fa017402b8bf900c2005c0128bed0452004458b81d91e7e014c06582d902263b2c0418bfb077a3ffc0678bf5048e05b425a859500f60cdc71f416d80ae2fe40418bfb077a3e4a089c13f17de02245fe805717f2018400b80cb022605b41978fff019e0cb45fa82470b2905b602b8dd0827f2ff402e805717f2005c0128bed0452004458b81d91e7e014c0408b3b205e3b2c25a863b1daa01ac5fb82d902263f8c3658bfb20023002089c011162e005c0128bed066e16ea035c031068e3d4a02ecbfd002e00945f682291e7e004458b81d900ba181c5fa805717f201841da83b118022fec0458f7080cb12f480c405d8b9e015e5fe8315002e00945f6822900222c5c0ec8f3f01963c7c08983410766300402b8bef0112091c067805d17ca01ac346806480af00945f68011162e005c78f8c0100ae38c2035c0cb02ba05645f38be90a3e151409f8453025101960298ec480af00945f681a101020ecc0088b170682005c11481d91e7e014c065879f1d963d242db83fd0356070a012c0171e7e004458b81cb044a092c1218c0117de2ff41da805717f20d040128beb0cc2073425a850880af01945fe81cb04862fbc1258c01019a005c79f8011162e35dc2608bf71fc6015c5fd40658396092c600801717fa0894105806500d62fe2032c58500ca05b2105c011162e005c79f81cb04862fbc19b802517d6078c1358bf280d713040e64025805e077c035856b0ba200920e5cbfd002e004458b86c917f20ecc0e784b5097e3004116806502da077c5f586610a1105b679f8011162e094c0148009006200bc3328bf717d6180c25885d11d2206da032c011162e158c2fd8506804b089c0e5401797e2005c0128bed047a1b22012cbfd17e2005c03080cb00ca00941da83b118022fec120808b019d00965f8817117e2009412b8bef045e2ff40b68011162e014c10580811d9616dc2da8065002e0184065825b17f6022c067823f04bf2fd413d8efe84b72fc4012825717de08bc5fe816d00222c5c029825b0417019412b8bef0342004458b820b03b62fcc5f8801700c2009406580af16fa08fc15c80cf0a4209a40458c0103f62fec26c85c684b71364040829684af2fc400b80610196095a105cbf1002e0184065825717fa2fc400b8061004a032c5f78b390b6e096c10583c3019d082e5f7808b0dfa082c5fd425b97de02040b68011162e014c120823f18022fd45be8274841712f42768c0109b21c02032cbf10786005e00b8bf9004a004458b80cb17fa05b41a083b300ca2fec77e85ff0c26082c5f780891e1e2fb429083d31802403c11b825f079207545f5420b97f200940088b1717fa01945fd825b03922fb4117820b0af6156a12dc1e700ca2fec5fc8011162e2ff41a080170196096c5f6823d039e334478784ed09961d44600425b804a004458b8efd0bfa17040d0822f0ab614846008b7d08f608fc77741ab84f606aa105c3b300222c5c1a0816d00a6)) (q (ReplayFast.packedGroup 6 0x134435f805105121a6a011c33d1a89006e00d86e3061e006e35280510d36006c35f82890d29006e141806100be008c00d869702da133418686b70d4e0b9426487050e3636ba028c05b00a102d615c8e7e80b724ac48f86bf0a961acc265805b110611c406286ad0a5e133c29e867b0c82187431886af016a1dc437687751fde06940bc8ced0e1105e60bc85b716f23cec77940b5818a395c17080b5018a1adc59986a6816b0e8c1b18e1480b7132c48f86bf0a961acc495806100b6133c05a840d06c20b84062846105f611c418887810efe1dec3ab85450ee613ec277863f0e1a1e0c32990590e650c4648f86bf0a961acc49580c508c21ae435b86a70d5e15143b984ef0c7e1aec7368cf0818b1ab420986aa816b247c35f854b018a1acc0bc818d016a018402d83111e5e0d82188c4cf0d66006c011835906221a8c70e40c582f2247c35f854b0d660634265892b018a02d4030805b0036118421984cf06c211c417082fb014a12b42a284fb09de148c38681b703ea30ca256c01b02f2247c35f854b0d66063405a80a50a5e14f433d86410c6212b43af87870a8a33c4277879c895b05e43b984ad0df606940d485950e2d24ae48f86bf0a9611cc359491f89a20142351c4f90d45242e22c8f8091e3116c1fd48df87660c72451c4ff1f391a8e2678cbc82f305e426886a30d361a541428050910b075c5bf44a185d20f4a24fc49f0941077e0ef8b9a9107118433744eb89d61392426c121134e06fc1b48d0084eb09d468f85488eab2c1c0f68a3083731d540dc479f8f3e04d40998c888f3f001c0988c288f1b0f2c2ae84631e691e2e26c8dce8eab2c8c09b8131181508162e482048a13107c530841114b90a2e3a08f03076a08b4284428785160a1c530828912150a1e143828512850a2e47889e3051626ea3a8c3df14b11d3e3a7875111460a244594751850a0a2c455474f9106223c14388848e970acc75e47478826107449f4741876a0f5a390c169092d1c661cf8fc08e030c6c56246a98b7e3efc7d0408981121aa237ec04306211b96474854b11dd1b563fe880908261ffa113c14b02a6117c67d40818102089c76546d38a1e2102368c5c71e2a35ba0bec251035205f21cbc3df02420e5a313c41507be189a365c12104691b2611a868da07e173a343c54f146d1a062a78a98875702341d54669893a12e2333c2a10ccb04841ee8e708cc7034c7ae423585420a6a118c2350462361226dc4db10e11986076807a8ca30adc22b455b82ae156a312c1571a29181e0718ec886e70dcc74446038a5a3b7a2e7c285184917361da8d788b8f0edc3c645bf87663d8a2dec5011ce5119e2338c8c874713e41d145bb81a6376a2dbc2631b3916d60988d6a8b5b13bc66042fd88520bf22cac4fb19c5072e0a181ca8b1304ec0b1458589de322a0b5c16b025915fe02d8d428af713bc275456b89f60882058c05501610ee61558c22870b0ee41c24567998633122afc0e91f810f8e07483e282071154081404b8096009a2adc0d51d19154e0ae8de68aa3118c24b452983fe37c2283c04905b60e641864247848e138c0fa407b80f62b7c1a1833f06762f4203dc07b0a0e0d241a28bd88a0f38041a58bcc80f701ec70144ed8e4237ba1e9c49908260f4a26dc78b10590dc62158370898713ec7ce44a1893212842a844bf8a6a377a25bc4690cc50f4e1e98e5689531194735444d87ba39d422680fb1885129e24c84b888a70ba459983d3a08e188203dc07b1c250f262df81b6878b146427284ed09ea1b521ddc1b1199d0ee61dc841910990ee6419841310690ebe3a58c1d109d09ee2af827a874f25c42a78980872f0da464b84da86ef1434272437187ee0fd4026830d05b232ba19ac4f109650c9e1d983d2863f00dc1758dcd012d0c0e2078b3285af0ecc333429782b205fa13dc4990a6614aa13ac4831a5109a616182c104c3348c2a4425f80c22eaa125cbd107162f3a121c243049624aa12dc02b006a00dc5c1425784923dda12ac0b91ef1092e294824305c6247a121c4a90a5108f607480a88417372c74c8f42841303dc2c441fd9bbe194425c41d189f61e620b1c1630251072e07481c7808a02920e2c1b10387150c66684b2838313cc1bb41ad83e607dc12381ac835706ac0e08b7103aa34aa0e0c1df03a22db20d5cd2516d60764690414f89f6053a0bec209094d05c60ba8e7e82db13e470e413f8a1a152208dc3030801044e71c8852821f022c1df901c821b058c70340cb819621cc42b840f10c1040e0b78c388197032c62e884e819710743a340bf84c60b0203dcadf068e2f6a02ec58b0201015e0708102802f00fc7cb40118092312a007c371001b13cc2724007800e005c65540078b7a003c0688011162e001c006807b20160ed402b8c0117da181c718400d80ba2fc40088b1703b200345f6407b80220174079800e801b0034003405d800e3c940b840579e2e2fe41da8c0109860732006c00f0172073c36484bf07762fe2003c007002e2fb2003c00d0b7a2f940088b1700ae02fc5f5819d000e158c2b48eb10b52070c13c8bf300ba0ac415d8be902b205f4343812f00fe3afa02ec011162e032c05f8beb033a003c06880b9001a015c00385631d62070c03d8bf104aa2fbc0e285bd17ca01747fa875502ba2f9a05fc057001e034403d8bf1021a) (ReplayFast.packedGroup 6 0x9a600d8268838b006c0e2410f8036043a0e1c01b03851bee00d8e6284eb006c13a40118036004237ac01b1af91aee00d8d1e8d73006c69a46af803634a2352c01b1a451a0600d8c4a8caf006c666464d8036323a1d4c01b0751187e00d8f128bb3006c80f44e180363ffa25cc01b0de911fe00d8f1088a3006c7e3441f80363dc21d5c01b1cc10e9e00d8e22819f006c06740278036009a166c503053e152214dc64d0971079e40e854d108107060f384790381081e14982c88383079c16686570382291435281e68383079c23c81e70382116441d829b059a081c1d386af03ce0a6c166883b0382116422e8207083e0e9a103c01b0a8611f42868b53027e11fc2288f7d1632396a0e0c1e708f220ec14d81e7059a070423883a70bb21324357840f07b613e42a78a51120a293c24d8b4905c216f44b881ed035233b431f86490ca61724270820706c60eaa2ecc1e705360b3441d81c108e217641d3441f881e0f6c2a7868114850e9e5258aa7074e1324552891d0b0a187a1d3c4c9083d070641d81e7059a11c40e084c9083e0e9c357c54f148d0e9e7e783a70a9e290c4828a4f0606299c676441f9522314455283db083e271a352c4710d4919c61ed840f16c1195e23886ae8bb3153c5218a4714a21d8465042cd859a13e473981e6838314340e044ad848a04fa166c1e7059a2a3423885d8859b079c23c86b9059a1d6c33884ac859b1aec32b830903ce1434277847908e21d6c21d84ad0dda1bec384854b14fe0b344c38705117d1c2653b8c5111722604382c09318c51bee05480eb0a491bb62868b788dc338fc26246bb83ce11e40f386bf08e21d6c37086718dda2a5c55a86bb139a0f6c24d86230a6e19c2376c54b18a22a445538bb907b6126c37c46e388be3f3a370c47109591afe22f8f808d7729fc54b830315511ae623881e68caf079c23886568d5f10f43a9468196c2294230fc5bd13010c3e5b28c9e8537079c14d82ab88ba3daa14dc29b0556079c23e8a0314160c2450082e9003623d439882930a8209a469384c913660ab41338a0d037e323c7418d95042a36840f18b928557079c4fe84710d750a6e0f38a1108e20c3a0f3c833101a079c35c82ab1076006c149809104d20a7c41b84c9107a0f7424c861f02420a6c3fc461f89f238843d7429b8a6a0a6a155c8330d5e187c35c86bf09921a041ee82ab0dc2293c4dc88b1093214d434c46e18dc2153c55246e187ba126437181210dc214d411acf4504691b8e44388a50a6a3bec2e746c982421b22340c68114911b862a789c68d7f27f435dc54f14111a5634a85248d73187c35bc6ab10811ace09f8e5b0b591abe7b981e68d5b151c29246ab8a9620e2351c49d0dc11a5628884d28cb307e464282450a91195e32b8a530a9e2aa232bc54d0a96292a30fc16d03cd112e00f8e3c8537197c2f0829a87a7187c14d4205840a4112155c3d31499079e15581e70c861a8c53e8a75140229c453c89bf07ba112c24d86590a6a195c2818549053e1a52351c8330556079c3218bd706121aac00d86a3153e126c48d874905d227142648a9d083e06fc3b983db0c7e0734547864b1b62120413a84b9017213640fc8d888d572a6c55683dd06d22d044e48659893a1ab2321c50d027e16b45bc8e5a83cf079c418458599da06a41288205840a1922225c4c914f5079e155858515062a1c18c8a8b148a1aac0f384c91511079e00d849b06d21d1448c844b0a9e18cc31a8a850c86196423a847719da4114270897d034a079c27d8f1104391ab629a8f9a8d570f7c54084730d4b153c54245858556161418c86a30d4a132454e46a586321a8c35283db151e292423986808d4b0ba420f89c48d470ba42b086a309922ac2351c3dd083e272a2c2c4c90036282c5268a9b07ba1d345558319155a0da424e85850a9205d4225854f0c6a2a8c32c847509c207b44c184fb163116162818c3487a7153c5514319827e05d415782450b590aae1558a7514fe28045388a7907ba0f4c52185851cfe0c6414f8a7d137e126c2988f9b0d2b126c32f85e10d2a195a2c2c3dd14f229fc53d84990a5a161453e865f0cae17842818549053e3e6c34ac4d90531195e32f85590cae18fc26e904503ce07b40d285b712f5161653f8a7b0a5a29e424c83dd09de1a6445a8f1d0a9629da1e9c54d14fd0c6673f851107a61612155c3191076134c2888e7f05561a8c34a8a9f15062a8464d89c5093614c42a584a515320f6c2398a8e8d2b1a545458a8d13820da424d85311f360f7c54084730bb11a5635286948d4f14c432f46a58a2215842a58aa708e62b4c5bc8c2f130a06a449046a38b0a38945b746958ac22ad22ecc54b1509107e24c853509490c6618c8aa10a9a292218cce9b063217641ee82e90d2a294c5288b4914b611cc20f469b89360f7439646958ac2153455a431986321766546854d14890c6628683190b0a39fc1e9ce251c1d0c6674d82e90632294c52783d3148e152c2398a4a86330ba42a7854d15522acc23987730c8e188c1c28318895b2abc188c54b15450c3e2a58a0885eb1ca45a642e58a6612647a242cd951a3104557427f82f620e2125ccb702a5066e27c819a83770bd42ec410580360414013417984962c92062c33d1b65018616682ea80bf06c4111405b89fa3872028c1bb054a09fa00dc6950036))))) (q (q (q (ReplayFast.packedGroup 6 0x319419e8c60916f0d1c19e8ce08f47013402782728edf11843d144ed89da1dbc58e8bc0916b21cc20a88609107152415688829163175c0208272910738fc1e1869d090920b62eb8d0907f120ae4978369129520960f689988fc7235451e866516011dbe3b7833917751a8e7f683db0a6e1a8a3cec475092e1c8415d87e28e0f11d413486b9092d154638381b1080335041394301860210021b7c4630aa20dbc3908f4e843b0874052856a8a03152c4da41b38362140457881e90366009a3a8c53d083a19ea23fc47f0a49095667c825507f5167e5df8bc509b22e8229dc0df00d1107624d866c8833297c3a84307893612920e2c1c503d21c1c67c8255860e009a0e0c59f0a9a09540e08539083909562a68e0b08e6095429d81c084ab070420c881d1c161e743f0840d0a721c5c3d6888308ee11d4238825502da11441c08825103e0da4049829518ad1e7641581c11c1611cc3ce482b8d56382a35ec25f195d10764108c17083a11cc41341c18382167e2a6882c85f31d1c383426585f209920e0c1c10a9a1fda17cc67d0d7a0be442044bb8f9e0c3c3e641c18a9a167c0e08531116214f433f864f1c161f2440e84c7105612740df84bb063611cc41148b18a72159c45b4829829215aa2cfc4cf0381112e0df8da4838307042a68828874711647e742659996320c33e41c18a9a099445a8531116e14f433d86410caa411421c82e10a9622ec0e088b909f2066c1d18363194e140c29280eb014611c422541c18a6222dc29e867b0c82411429c82950a9622ec21c82e10382167c04488b103360e8c7518e3f09da0ce419e8bc0916302244588cad035225ca45dc9770352243a132c54d116a14c429c88b70a7a19ec3209045034a333c2b58045021608743a680a4843b13ec05c826503f2087245ac54d0a6214e414a88b70a7a22d433d8641208a06946658f73117322e40d48975061e25ca45cc909061e241a45bc2890f9122d629c85310a7a19ec3209045034a333c2b581491f9d22c64838cad1209229651d830f142d0c8e6578323004d224e0718ba68f7f1eec3df88288d4f13e4353474181ca1d02294c0d30a512176071885c85af036c16b483d907a19f20fec53503f922361d88ea4910f0384749470d8e1a21f242ec3b31b8107160f481c490830e9c082483d8d7a195a370c8110826204a233c26d08cd0dfe34e86e106fd146e28d8704906b20d42cf44198832208a41dc3db1859119e233811b8756046c0134421884210c241bc40d092e032a3a8c75114ad20d617983ab18dd1aee2a484810d75203673a8ae88ff3325443647e3831e0dc23d0c801083a1ff23cec5390a9a305a227c755089d1e1e05b818702de053a3c1c48104ea02dc0c5864c8f03024c0908c188eff2234476809312591dee6388c0d164233aa3bbc49d06d21cc231bcb3f0c6d1abe2a386ae8eeb0ab435c864c8a5f14b4297452787ba149a17fc2ff05e6009a3b8ca15144e33c45164105820a09ca3b0c1210f410a2e072828a8a5f14bc29889e08ebf152c585475785f2009a3a6c5011e791d1e17c83aa89ff152c4f5405f89fe017a213c747084d1d2624e83968e8b0eac1fd47339866220210ac21510b51c36429841310b91c0e00f81b68dc30efc34ec45b0ca119ce0c5814c8c6f324c56d44279262105c49a43ab8212009a10ac41310a107062138fe682a31b84272413983da113a044c673011202440a8813903820a4c2a08269011e0ab474186b31d1e18dc23e83c90756193410a823d0fc62c7c41d87cb170206a438181e31a9118de33981390382022404782930d6605442648e7b0f5e20ec34e870d107a20dc31b88348e1b28045028a0f140e0da429b849b07be3e6a34ec69d12b919ce0448139038213ec7e7826305261dac33980e916f2087c2868c8482a3070404481391ee6054234ec9b3138a270c4df89cb20b21a746784151820e0542044c08902720704047870d086a132438b87af0fc6207441d883d106205f43e5470d83823f3c23080898112207222bc4571cfd1aae2308fce8d4f099c2924637893214d4295c3df0d3104e642081390d550c460f68d0c82730c44386880d03821184239816d1f0204e4238883682733f3c6eb86a70a5622dc5398a95024241641b481388a570f7c31b8121107e126c0f6852a8c6f22d431b88bc8e6307b43c9462f82420f7c31746a7912625fc4bd898512ba04841ef8e1b09361a9c319470d83821a3c0f346379c324162188c1e70622282c0e0846108e605b47c08fcf152629e4556898303da1a3c45d844f08e22a6a227c36907be048431b844e8d1f11847e7816d020e1c32317cc9720b114ae3bb852a8a4f048470d451d83da3f4222bc17517620aba1b8c51d019d098615e826082a7054c1b8838b071231521b8cde9071e315a0bcc1790d1e0e241c78b2882a731646f9838d1bd5054623485450a4e05440a980491fe6081a0a8c5270ed210d42348bbd06e2062c22b8151196e11f4149870488af061c0c585450a0e086409e84570c5e0aec1394729973a1aea38dc4770259092e12581508e1b344c293893708e202dc386471788d239da386c46907ee124c096814c8d5f11dc3868d1d0d5d09d624082748e1b11d41d5470981d602a20bec499012605f2044c54f1071006e00d80888e0b006c693404b8036012a130c01b04c1) (q (ReplayFast.packedGroup 6 0x150c2594067828a03040d2804f08d211941d7846b08be0ac4495811d0a82134c044806710d21e6c03d828d1c7e12f45bc81b703ee011c3c588ba828b09ac060c753009e150c0e48273012205147f882c904ce134c060870483931d4c2a184d3011201ec25e82b90a4902d60ef80c91d69013e027826b016a013c14981c9081a076c13685548393096c05a804f05260724221876f04020a3c23a8fc2851f147c2698e0f1cfd072612d80b5011e07242db85951f8202e479c8b788393096c05a804f034e195c05a804f039209b41fb41c9809e0a4c26980b5011e096c18b854308c2116c1f9812b051e07242c1832d1c9225da147c2d90b0607260e48cd10a49096e0278293016a096c221826d07f1096e02780b508c209b41fd421f89ee12ca0dcc1b903aa1dea100c7630169013e458804e82a30d2c1a08c6680cf13bc2858150809f190c0278273016a080400e821f0e8e0fc43a9806708c21514084802705b224ac11ec51f1da1087e05a80671fce087c24982c8843f02d403384611f1106be11e8b90809f080400e80b5035e013c3ab8c82835f019c05a846104de0fea0cec27902f32d6445b821e80cf080405a817904e6047400e8109004e019c1f882db05b20fcc34e85450a460b247248e4680cf05e410081f700ce1d4c05a83f50a8612cc044807b09a612f44414067816a09cc084808f0156007401382cb023a0f94158844307de14e426484cd0a8a07342918ff705be02241b184ed03ae06740338b1f11c223a41c888ea833b0314033890f117a074c0ce825b035e16bc2d885db0bf20a3c13c8b5916ba0e3c177421f968e2d6a0bcc1790886087c25884c712fd087e05a808f04021c0c10f804f0619087e0bc8201016a110c1fc8109036d05e62648201099a1c0c1988201099a02d404484cd07921c0c641808f070613b42648539034a0ac40db8047023a07340fb806702f2081c7248e3482f305e4127880f1091019e06288f500cd076e0ed86d283af03140eb88f5175e2ecc19c8bac840302d435580bf84c613ec3b580bf02ce03247248451043e3cec29241db8a1e22d2033c2910bb615a40ed80670cc60802161cdbb1b6a0ce46de40b5816a100416180b509de098c29089810ea6139a161c0b50a1a02d416180b509220a4c131852109cf343c15f449189de1dac16485211a1e139a200c50d058713bc29242bf98a636b4269426189da0314423890f02f2074c3e6423d9b460d046d34201806209e460240b5892202d434f85951162175c03b8293016e099c0768441070a049c0fb8400816b02d44bd849103ee0b0c3a9838504c20a0c15f851503b208f427b84c70db2080461980e90e3212ca11ec38501121f0c61980e9047a028c0b6801f0092392448e4515839a3ad426084c7019202240b6851484c312441618753070a25ec0fb80b504e63a141308c3305823a0c4b887c284c3024413042c3930602d20efc1c91d060b1205ac2c3052611041c28491016a13dc26381cd0fde1494482883b0f9607660ef872f171607646b641df9b36077c6a9483b839a01ec4ae851305c21cbc3ee87d90fa21f3c3ed852f093a309a3f7c2c30e53148415cc2b90a9103ce4ae851301e6189e3ec87d10fb61f543e9849d0c4d080641d88ed093a23aa079c0f30401144e5c58d81068235fa100c7ef037e1f7a079c0f303aa2cb41008ba881e7354c61f82011b1d02d6161829312f6134c04480b5058a3a0c471830909f21514292839f0a2603cc39448e3852611041c282b100f612f429284f907860cb400f82b704da02ac48f40b585860a4c05a84d2907723bc47288e30a5e20ea200c11718661ea2161c49105920b0c139840104ce148c29081c9021612cc2a2801f130a1d4c26984c501820cb24c2c48f087925ee24885b7190a2de2248c041092124162639018892309ac2484515861201ea248c97b130a24143a9838509220b0428a84f709f2147c269823d0612383c74180891c7e25c43e78c2b0f9914564c28753070a1244292892b12e2145428887cb0666134c258807a920b261424881b11366134c1358904937301ec0444905920a0b024d9c753130b25ec4c1c493087912464bd82670a4612424c0cf31087924160448cdf120a01ec25e8b7892f709ac4bd497f8d6e25f67fb807a92f709bc04882c320460b24767897b02ea11d4326497b887a0ebc2a08977822e3b6a4bac49b072d1e2e0ed8279200e339a146c28d173516e661986e4851b36d41a38dbc83b7076c2dc828d0bb615a43318c45068e31222cfc0d51d4d136626c81d703b2167a26cc4d91b7e1e2c6ea44d983b613624b9c97317320cfc5ca497386860d2c6dc497199b225c40eb81db176925c65cd81e31b3525765cd8dbb068236f2062c0c5168921a642a887710d230bc424492d91b22b9c5208665160924ae0e48e830581248600f810a923f045c65287af0f660b8c3d840c9817203240c9491d865a01ea48dc4bd00f524660f181e103b63522487cb8517120ce45c1484791ea019a407c80f108e08143f244d99e4e2edc26c8b9e920b0c24715851b873e357a060c0c10a360f0c70748f583b603160628347068236ba062c0c51b7122fe016802b000d22f65928b2b06722c9a010cd830042366245dcba917c613645ef48b9975a0ce45d7433d971a2e5a033c2910bb615a4033866301be) (ReplayFast.packedGroup 6 0x26f452a8a6114c629bc60b8a5d0a6e1a6a033c067018a1fda033c06700460ad427640679766019c45c432b8f7621d4380885a861b1bdc52e428f94d62c4457189f7051e2c4c5bb85350f2d0aee15d8a6a8573235c57a8d671605013e53582bb009d09864b1896f114225e44c38999133626841508e5902420f4a12fc1f7095a04fa0d3c26104be2ddc1f586210c3619142ee828f0572069a177c465180e11c438d4291852228fa09fcf77027d0b9657a8ae515960c0c58642c9947e235c58186cb13f10aee51e82a113ed06e60dc8b1285730ba412a428f851e27da149cac7162628f446a8b01135604e4579429191ae2bd45818acb027226ba147cb13147a1bbc4d5428d95ea2b942078b0c84ff1e9436e87370e3a1d9439a878e800f305463b800684e726dc4fb896313d241644fd425f95b22b545728ae304be3264172426192f226f45368a5513fe10645318a6f0a6a1dda12fc9db15ce26643778a2284b70f34174876684ab12ac80884991629094e404884b10fa218442b8535048712641ed872c847b25e44598a5514c227fc531813914dd08de71b8a6c844f23c47d38359088500be0178252843f13ac2388de48437303c406416782ce0eaa103c9e70403359c4ef41e3893219b20efc4f31c39076e2a5886c83af10cc230819080472dd43a183470045072617f83fa8387150c1fb40c181822cb20c8c7210322125a0dcca3d03da26aa0d3c1a7143106b643d899703da287a0d3ca5513aa26343778acc833b2b9c4128a22818b13b40ce80c4831f37fc5e583411bf9061e13f881c8083009c0d6804082f321fc3e0886110d6206c43c884b0c5e1fca0b3c37b0d39017e469866515f9013e3f18ae28083009c1ba8f848053013c2398029009e017c14980411a1201dc34f85d700ea02e405b80ed01de007c75a81db024e03740f9821f0112134c28884c50d4e364420183f9159e30cc08b88951856225a06ec21b044613d40fc405f916200a6014805f009e037426f8782828b2c2c4a881bf13dd037600e802900be1e0c02740298052017c027818701ba0b240c7827481bb307c00e402189b200840f581e3067900a6014805f009e02440c382c10a8e1a9c35d40bf83ae13b2014c04f0052098c13381448053017c02780dd1cf6133418484c9040e0b0472480c902ce073c08c802904e602240bc832f017e1c0a0bcc0c509da05e413c81d70f8900a602f80dd0992013c10380c9039e0b040b38e4908a2133473d853900523b1c085402980be0c2402782b104de042c200847917ae00a4130808883171e8c12f40dd81ba061e133804f04c6051600e827481bb017c1608e83009e017c16080dd080605120a8c8450a96212a0a2c5470a4a13dc11e40dd80be0b041648167032602cc02780dd0f461af206ec05f05820b240b38119028a2b3c74180dc828b0fd42a186ac81bb25c43e587c503920a3413c879a81830544634405f81823dcc02f40c18e52017c06e80c1028a12bc78e41458182037402f8293009e20f42228caf05b23354027829300be037441e8445034e03041368caf04be01240ed818b0576061c19583708183037436c826b0181037602f80dd028a0c240278107034e3f3c0dc8ba504e906e63878c1281bb017c06e8293009e19f4239844481bb0a4c269805f0e2e12a456782b1137212f4044826b01b9052e096814a80bf1ca402f41b79056256a02fc26b00bd06163eb84bb0fb902d60df87bc80cf0d1c1a08dd880bf013c239805f00ce13f40d384b305ee0c140134067809e0a4c02f81a708ce1114657806709f22f8429240678526019c222805f09f2134c044891b0a49019e047805f834e0a4c027826d00be11140c280b5036e0fb40338544836f0fec2a18694830b070c12a4067880608f202fc26d0526019c5678185036e032472480b503b205a4228805f03e616e20dbc29300ce2b3c1628e8303b206da0c2cacf061206e405a82c503b23cdc1218bd31c1237e466e8db501be06120dcc30905620aec8118e83194a07641214067809e09b465781a705263e9c1fb83f9025638942a181c304be0b6405a80890092088c27581f700ce0b147248e7f065d019e15d8cd500ce076421081b9163e1fca0dcc1b90f81019e03384210fb9019e08b8732809f019c02785d700ee1a7c0c580ef03b7089c16241c999ce401c5af41b79cd21f72079cbb51bc60d046f0406780ce03cc0db84cd00ce013c07981b703923dcc18441c9828a0a4c6658fcf190506de0278441088611a40838d130db20124047830d05b211a436c818d03be08f47f440f380ce1d4c07982d91ec10516234846b061103ce02780f30e2e1b640338f6b061103ce033804f0a8611a422f846b061203cc0d882630b6e0f041dc86e903f103ce027846900ce11ac18484b1009e11a4033846b0612131c0e6838508ca117c2a1814504ce148449b8c4709ca405c07986b6828b150c234845f08ca0e142358309098e07341e0852503b215ec313814480cf06dc033804f03920a4c33e843d1f123b320e4c04f0cfa11020dbc1c900ce06dc7e786d90e063d820e4c0670db226e20dbc067009e0ac433e8753070a1b642a285230a3e13e404480dd80f6134c25a84c103b20a341218d7b17a638346ee86d7046e03743424067809e11a4232843d009e019c26684c712fa051623286b68183))) (q (q (ReplayFast.packedGroup 6 0xf0430e8b2f07d200ec31880fd040e0144140861d0bbe0fa433682d105da17dc2e2829102420a740d181ee85232bfc3c4849e84ff2b5c4638d6715a109ee2a588ac84d30f7451242538a9628c2127c3eb14b908f602086ed008204fc0f885ac80b705f4306823d03b6016a0bec1db02fa252a124cb0112ae235458889f70d9229aa0bcc179146d087e05581791c22076c306817d043e08f645988cb11ae0f7c13d85ce843f076c0bc860d00b7153c536805b14c106160bd882e82fb25644a1805b111d05e65348afd12a611ac46940ab8d0e27fa02dc4990a550106020805b003a02ac0bc86b3011e0aac0be818483b7076c4f1853313f1076e29a853715e906160fb81cd087e032c43c887f0fba1fcc0d4818504d61c0c2bf8971049e081440d41859aa635840f68a3f037e26da0bec041015605e4359852f011e073421f80cb02fa39a40ed81b5030a14bc6d4853d072219ec4c7866d083a26b20bec0cb0a5e0a0c29e867b0c8239a420b81da82f302ac020817d02f208560658252839326644c68963135e266c4d882e90a6a0f6c183417982f21acc020817d08b6148c32840bd817a26820bcc17902fb02ac0e6804100b614bc0be86b30392032c2bd852f09ca147c0ed41c9803a00a41e4845b05fe0fec3288d5904da0dfc1b18379081a09a438282ad04ce193476e81c90af62e020e4c57b0a29059e22d8167039105f635980ab008205f41ba84ae830b0a243ef417d808202ac359817d030a12ac29781b58af614720c2c54b157e2bb446789a315f228c42278b0682fb14bc2bd8248815705b423880ab02f31acc0208178817b26644c68561136102ae238805b003a01040e686b308ea0e04055877504d102ae0fb852f003a00a441a812b050609ac05580bd196a085437086d50e1a32ec0f684ea817b14f433d86790c8202f40be850f131e156424d89ac82fb06a48228868817b04e405e8994827321941ee855910ee127443a40bd95ae2adc4638ad1143a04e457040ab817a103465d84131a320c5c0558361003e3e5205ec52f0309016e020805b0d66070405e817d08ba0dcc68d811b095905f6020805b017a023c24a40bd82da016e02d86b303823b8202dc04108e21acc0e08293047a119c20c842104a206a4102817c80830eac10f80bd04d609bc0da805b00820c0436c845d02561242020cb53008102f627e84b3060a0bdc34080271c82021c05e868b1f8a121210fc1cd043e0a445a186b3038209fc137826b099e1d6c21d8cc907a509fe27b8799099e09fc5ea83a70cae3fdc16f4291843e1acc1488ccf01f609b41c984d28523070427b84b30cae417c13f421f88e204ac10f826b04de2d0c35981c104fe119c11e83a707ea0a442b384cf05c60e1422090348523118467c421f88e2087c0e0827f08ce08f426784f707ea12cc32b829105c5087e278821f0669160e4ac8903128624ec447895b129612741ed8698833b26640ce8b3d157109ce1398fdf19d915ee2a584f38faa0a2440044e794d624542738a5c89a7070453489bd14da298452e86a314dd0e4e0e084d309e6070468584d3072615ec12883cd0a9e024c4f88b0d189a06fc8188c368af707046354421838227ec537842111b10fae1f588c887eb0fd44bc455583da21fa291c3630fba21e43f981a910fe126c40d81ed0ed9105e20b84aa8a3f12ac28ec53d0cf619040d48ced208a1d7a28ac53d0cf619543728ebb0a96254428e88fe882f06a4676904510f50dd61ba87f903521fb420b87e884930924257c7d5082e1f42255c54b0fd90dc62a58370849314f433d86550dca3aec2a58951125223fc82c8944819340c40e782490191125625584ae82fb28fc4578a1902fa27fa12ac1a9092a0952275c1a9037e351a209c4eb08261f3a287c989061e2642285c8cd01262af227acfdf20b113ae49e8889128224943c088fa892b33b424a44af83821d9c2698a65095e139e27389788923133c3ad843b03ee073427584910e9e07042798a6312f227fc53781211a2113ce1428e6e892307042488da9137a06fc53644eb8d6607044ad891512b2250c47988ef120624ec24e85330dde2ddc7a2446788ce23ba1dcc3b9122912b63b38c6b14ca134c25684e7937a29b4530853509322d4467644278a9e109c4d444ad8a9e28dc213c4ad161d103e21389531286103c49d44e58a96137e4a68929061e24d226cc50d2029134e0e0865c8983103c55d44bb8ba612fa257c1c1092112b65868585161112ae27c850d0a4a2d5c67e848489230ee41c986870a9e2bf4235c9f10d922c32233c94b12b6223c4a18903027224ba210c46714810ee64a5893b111e23cc3338902852313dc67b81cd05210b8e46688c3119622bc46b88d919320da429983b88523106412883eb08420b8c23386ef0d1a0a42171c9cd13aa278c4f489fb05c610443b04467960a1b2458a4421947e26dc5178a19148206fc1b480931b321c2461e441991de0fd64b189af12de228436489a087d72b644ed8ae512761b2451143d3832a316c6d48c9d1a7631f409b80b5816a1eaa1e0c54b119d032606482c48773127439843ab899e00a21c8c95f037e267a129c25310f10dee0908d0086eb1fe42a58871208a18fc32988150fda211482c886286e32afc5768b0715f228c4467812119650cf61b48d38866328a462789b6856b) (ReplayFast.packedGroup 6 0x76c18a812b09e606cc0d182010a6204e42068cae82731474287898b134e15844c940938126152c09c88ac8243007418c81c108e605e440d81098382332414a812b0211023e50c8a3f120626dc5178a41037e0da46d24041803a023c23c8040811f2d4c04881c10d81010600e80411cfe14442418e8300a20a54157823f0a4a150c262818b06521d12020c01d025611cc0e6808f0052010473e84290c862f5c32c817d195e0c540a280930242223c46b88ab11b2228446a849d040904860b38185024227e44ea89f704e6258a090c167036e04844c689b1135e075c4d041218372126c0f6820515962c0c0909050840b14d40df8d6319d906e658a8b05037e048468284891a0506de5638b1116022c4c0dc81bf06d2362a0c2c9f1161a2b0c57e8b0f135206fc1b481ed1b15059e0db894b12b606144774093943228fc48189b7115e28bc5208a3d012625ba0a2cbd708e6059c0ed854b1116226c0a288ce83b704ac2a581a30366076c100c9d113ca27bc829896083b705144d2898b109a26720ebc1bf06d20dea0a2c1a9028a07b4822863f0bba194c14c82cd09b905160a28b0b0c063fac67641b3957e2be44d18b0706d204843aa8d0c834724a44a2895120a623a20c2c121062105f613a82671f9e2de46af80e90a8e0b120b3c27b17ae152c09cca3311fe284c5158a31136a25a451a809381260da40df81a9187a2d0c6a8408f811e00742398195052a04ac18c81c117ae33240bc810913fe28644578a2f148205ec19e4109966a06540c28cef0242168207ec96d12ce25ac4b283dd0ea1016e3fa82890f8d013e4ac88f31206256c49d894b036e23bc29a849d07ba1cc2020c02908520bf40848322803b010400e8e7f0a2205d40278b79055d013e27d825d0a49007602080510039012e4b8826b03b1007600e804104be314c263804b0ece132c0e08a650eb6022417387850872126c274863f07b6177419889e313361bbc530404b9cfe097c62981c1098e0a7c238804f077224b42658aeb0112012c02d81a904a2411410286471452288c311879080b7266417382608097297428484e8803b0104028801d008239fc263817504ae0abc066823f009612141e4829519921f745c082270996175a025c04108c239fc0ba82af047e02e412b8b9d098e007414a8cc903ae01dc3ee8b810e06012c6398026803b010400e81c100a3132c014401d8082007428c8c2100a200a42a482ad02ce121419283bf078a1312028c04104be314a00ec46100a20704014801d08661e7438340518a32152423b8051055e132c12282be80a31464610854908c211d401486b90cdd0106020823d02fa016c27d826307562de428180510486032c09c887901fa0aac124880881fb076c07e89db13c627ec65089d481fb03f46ad82870c420b9207ecae715ee2c541ed80fc8273076c4ab85830b7a086a07ec1bf09323c62028c05b0082098c5bc8503075613ec014833702fa08f429782430346032c07e82070cf619fc31881b3055601440e88d5b13ce0804454405183660e1c29782070cf219fc327867b0c6207ec0288d5b027209fa028c28900a2129c43d41b38a5e081c33f81b303a2356c27f42078af614f20e8c54b13dd06ce29782890a7a19fc32781b31ab619a443a41b38a5e0a2429e867f0c9e215411b887681fb14bc1318b790a060eac27d81b301fa0744155825304d21d4414487f483a3074428041b38a9628d20d1c243047a14bc020805b0756098c27d817d049e08d40d18207055606cc5bc8503043d081e1038eba849f152c4a842438082016c04886af16f108de253830f159108d624d849d12a9087e3358d5b0fad0746144853d0cfe193c0e28d5b0cd228e20e2c8a5144106ce1ee8ca280b705f411e804103a2016c0e08e1680b7010411e817d03a207040e285bd02f206cc43c805b015506ce020823d02fa07440d981c5838207140f4823705420aec52e8a5514d229843388a6e83d328a45208a3d146e288c3388a1883a307040ed8e1f0746093c57581d1084207140f4821f136e22ac4ea89e902422f745a7421f8936076c10f8243046a197c53685e10591090e2b08a2e846b1274336865f0baa18cc2e78a630a4e22ca10fca1911862b2c52a86c9157907460e0895b12b223cc481888f122a252c24e81210469071614a855082fb08f402081c503a23f3c27d808f08b6087c1318b7910f2140c0be82430492278c4fc88ab13f627544f4900d072d0926121887f050e356c31a82b8848728fc4db8287148105f60be8902843f01047e7845b09f63fa40e881c5043e07a61248a3c83a301040e2823d038214bc3a686ab09f607441318b790a0607a4121825b0502152c4f289ef13ba229c4ba89d08503152c1408871093619ac1438afb07be2bba143c49b1aba0a6a140c64f1ab6129c585425b8a5e096c4fa89e713a622a44f9874913bd096e3fc82890a7a19ec318837084871f5c2a5894512a2222c4948975127d07a62a58814838b07a417c81c4846f076c532821b061a08dc12d82e9051a12643b9863f0ba612fc12184a484b71304561423783b6086c18683cd04b62d942ea8237093212fc37c824387b60a1a10dc959128624ec2078243125d081e2a58929127e12844a741a38a9624d207ec54b1435014631b852f0a7a3aec33d86790c3a18c42e9827f0436)) (q (ReplayFast.packedGroup 6 0x16e09081131f9e13ec02d8139087a052c7fb807b073e0e541bb856a829710f40a2c30912f904e601482950226387c184812d8a7e25f202dc4fb00b50486089808881e7175c751807701e602dc076845f0295047e44e8899113e024c44b405b9d46016c03b41138052133414a40c383b2030a084c49703223fdc33040f39d4630ec03b40c392ba03cc28980c1031e08a410180350186237415088da820f10543da41058f961f443ec87010f4d03f63e4854f0fa903263ca80c906822b1207dc4cd00390146199901900a1032e3d88831000f001c562833901931e7c67a879f183631ea063c007022e0cec56240bd8a9e2422058c41b104102ae2a787c8813f027c48c888516f5027e0ee81d303c22e3a049c2e70e2102467288060811f0b3c446405b81de088a028cb570a49013e29c801c808302dc5e3401d803a3dcc00e80410dc6010423c804f0082024c048805b08e210fc0658051052a0704664830d16e60f34635865d05d206a46f68d730e063aba02dc041003a099404f868f0529013e00e8041009e023c02d8479013e0852048c01d0d7e0102047c01d0082013c02d86bf08f214bc05580cb040e19ec32080b1011e024414481d120de1f7a047c52f040e19ec320854b011d02c6065852f021102ae00e804108f2013c04fc107044d023e29787ed10da33b4082405b8756013c00e804108be0a54132805b01263e0423c865d011e139a049c01d1822010202dc01d0082117c7c081c0809f11c4020c01d1ee6010401484cb003a010402d804f013e0eac261809309f6098c42b80ab159627545638acd050e140c5bc40ab90d621e42b0887e813f0104376804e812723cc497893b1296255c04f8958809f016c0588041003a02f435980ab009e26344cc89a11362361c5b489aa809f02ac359801d008202f402d80290996013c049887f018e2b2c4ea8abd15722b1c2f28ced0a6a0f7473340c790fe07b44358369018e27dc5888ae3093a14d41ee8792818f13d412a40bd820e11a412580bd016e04b433940bd926e19f2058c0b1018e0072058c041003a1a3c2398465031a016c05889b713aa276c4f4896313c61b5405e89fb03da0da46788c7f0c7203ec2f3814d023e0a7205ec05b12c627a400e80410d1e276c4798f1d09e230c44fb40b1803a0104014847708ea016c26b84730d1e3c74232818d0fba1b6437d864d09de21e441b829f0506132c0e4885704aa18fc3238e6d0ba6188c22680c880b700747b980410052132c02d409190060a243eb405b80b602ac020801d012202c405e87830506044c3d084ff0a9603f2089c54b003a010404880bd04ea099c5d2829f0f060a0c05581210162016c43681390226126425f81fd0baa140c3208b7919da361a09cc531040e041425d8678817b02ac09080b100b614bc06582070cf6187405e828909e61ffc40187fd06061fea05ec52f0a9602f4436412180b639a2084c54b09e6137a07ec9ed0a5a03f2082cadd061e2b0207ec9d7061e274205ec84f061e2112058c041003a041c2348f9d09f61e1c0968c130cf9016e020802909960074063801d008202ac347805b09ae11cc29784651e3a06343c38f81106e11d432686fb05060a7c29e867b0cf2190430e86310ba602c405e844d0192201c4f38b4f139d032625f8866817b177c32080bd0192201c83789d8819312fc0d68298816302c42268949124e2d3c4a3405b88e614bc2328f8100b61b840e2853d0cf6190431880c90ee241bc07e40c9920223e447b856111f902f64ca8991132e263c0f140b1926224e44918cf1126502ae1d58040813f12641ee82f4812728645118a2f147a15845204041803a01040498e7f08ae120c15780b9047e066404f812d029d027e288852481270c6400e81c11ee6024c020829500be33240e6882f042a12041c0865b0f0a0f34306854f06d227c42258b0c811f109c0f44041803a0a5402f8319038211cc3ee80411cfe11dc1578257047e132c4588385088225c2020c3190382023c3608040811f0c6400e81c1052a017c7b98093018e0a3c02781cd19921c0c0fb81c908ea06a41c08d570aaa023a020c319003a070414a805f1ee6024c02080c7051e013c0e68cc9020a0e0c0d2808f013e03ec0d38cbb0e1a161443f409f88ca0bbc023824a8127007414a805f1ee60c640e084f70db23c7439f84c71082073400f82cb099e2b3c22288b101260eec0d888288127332414a8bc31b522f5402781f71bea25c40ea8dc719fa35cc6fb81a1045e04b408c82d501be0ec468b8cd71bda00c4058405f89860992020c2b514d5007600e84790126014400e809308e6010473f8483055e091462981c1053e02ac3b3810900bd024e0908091024200a4020801d04ea11cc267826708021964049809f0d4e140c05e887d10f21f743f98ced0c7e192c2538808817b39a42a5886d017a1e844f689610a5a06d205ec86d0fda14c40da81a902263fbc7f584a68127048400e827504ce00a42008041099e11cc0648481070211b47e780930272013c43e8879093202f412a81a90c7e192432985c9028a059c461905911b1059e0ce880907ba2d2a0a2cb050a16334a09cc121003a00a4267804108e604e4773854b09e6231446088d1119e14b418741398a9600740908473019200a413a84cf04ce10042408381008219642368fcf0126) (ReplayFast.packedGroup 6 0x1ac6d38dcb0b56186405d803505b20b6c6d18da50716217205dcda701da34b4001806b091600445c880e7186e03bc6c980710e4d01ae0ad81591b3e015e36d8cc6806b039c61b80b3006a15fc6a5401181da34b40018da70176058466380111b5200bc0358da2805f0ffc16b401181da34b403186891b4605f4017808300223692017c06301da34b43448da302fa03ac6c9805302c2331c0ac8da7076600bc76a816d00ad00be03180651b4e0344034802f005a04520b6c06301da34b43448da302fa03ac6c98da70766014c03288870ac6066c017416180060472076c16d1b4202cc05d80b90bb2364c05b8451186e03b45c880651b4e05841c3838b1b4a0b6c0838cff00e219d409a8c91009a009a0b6c0b7017202ec2288c371b4e0e3c05985d91b2603b45c8816180ca01c475640e9888e0682038c0b903f607fc07440039b4e0ff40018da100e22e4471d85630ad215b42fd858f0bda16a430c85bf1b46100c2048da9198e06cc2a98d9f19fe39340b08c9102da34b42c4844708aa068613e8da482db122c3898099025e1bac6d24071800636841fe8da701a202dc07380ed00e230dc6968da3080610246d48cc7091605b42b985750b2616a42a9829719fe04bc093416d9b4e1bfc0978133056e33fa038c0031b42039c61b80371b4e0e3c1fe85bf0bfa18242b880708007369c00183b5076605b46d540e983e63612001c3fd1b4e02dc0018da9080610146d18cc70d9e2e443798e4301d1000e00181a1081a01946d380ef01da364c696848b036a102c16c835119aa12d42a3828b1b5506d62048cae8343000c5c881a11f0e331a0d0cda7034234b40d985990c320f820d9c3fd0aa61c3c67f41a187fa019405d80b70172114461b85bb0ac6163c7c38cc701d3154c7fe8cfe80070ff40328da7017602e40598d9f000630dc0748d2d01da17645c88d93045606cc0af816119fe331c2048da30b76158c2fd88df1ade0b2c6d281070dea0e1c0d041b39722014c03e806501a218f42b185ba822b09bc64840e99b3e05dc0748b9101de0b1c08a81218d9e36a208ac0e9172203bc6c982b30456056c0018c371b4e122c03e86a10b3d03a60ad8003186e01f41fe80651b4e0344029802b033236a424581b30b96158c2b4858f0c7a16a4151855b0e26045467f812f1f5e331a001c0651b4e034407380eb01d22e446c98d2d0566056c0cc8da90366000c0904199880606646d141b389163c2c2e5412180a6221c09041b1856606920d6c3b11b4901c60738c3701da34b406880b7012e01c40978133088e069e0948cfe834b151c6cf41a38eb215b20d0cd931a9600bc771870a83370d64258808882fb30dc5c88da707660194068817d0b4e184c76b8da103360f442ad83870716067667f86c31b49066e2468da680e3034405b80970b8e01c20ccc3fd080a0b5c6634191853e0acc44382c70e71063e0738b911b460194068803100d2158c2b68ed50c32369c2fd85bf07fa03a469680eb1b260ecc02c806501a2365c1eb8da5090e040c67f807f02ae221c02bc0571b3e062e2a38daa82fb019476a85ba805f2e4404f802f1a9501966d380651b520d2c5c880ef1b260cfc6d183451b422f846d5822d076a0cdc0768d2d0916039c61b807d01a202dc7d18cc700aa05647868ea9071601c60b38da480cb061419b807108060192038cdab1b4e0ed40c2833701a202ec05b86891c0a100c6d08da5065a0d1c0418389003e2e4403880ef01ce1b7c6968d93186e331c0be822d00aa05642d94185866e369c0d78da3067234246d0417d8e16394c6a5417986920d0c6d0816d97c2368a0b3c12f026609c467f414b9d5a07ec0ff82471b0905162028cc68273213c0bd87b2825b3ddc2a441218c1e0f8208fc1e519d9045e0b4819882271ffc3e882850052208a084c0db1d51041e22a8d8c820b03ec04440f189460222065c341019322fc03440c380b2020c1db8eca80f7186403d409f813e2e02060c0b9016e0aba05ac4cd011102661d883890d0501ee19c832680b700c40348e3b01b634c2003c029052a132400340519212244448389130ac22432003c26b00520a5400380510a7e1c5a028c00700520a5402885d71a1214fc1fc405180520a5429f8051000e04841368f5907f232a47d381c30052065409581cd00b601ec18b80b503b2041203dc07b0446088412e813e80b707341fc819512e6016c064831707f201ee0248e790802087202dc1071b8901460148295000e11847e78435023a3fdc090807b0e42064424b82e1017203a407881cf04da3f940e182af0a4a097c200850306de014406081d9018630cc3bf836718ea239a028c07b174625cc02887c30f8e1f143e687d31b921f6a028c69100a22c7c1a1821680a31fac3f283690fe1001e089800700520a547b9830901e604b409040078242044c014826d00b6014475180770132342405c80b701de03b40e781f3024e001c06583af087a30cc1618891110206fc44f40cb80ee03b404c8ea31a1201d405b8127017207cc00f80ef052a14fc0cd8007021211646c684d9019630cc08f40cb800e32c419580cb0f6615843db405180b609b409081130272014205accfd0a42400c2a44051887a0ebc0148195039a052c27c8f6b00a21174095807b073e045c08280b512b904e601482950a7e0484089816d0289)))) (q (q (ReplayFast.packedGroup 6 0x151205ccda900c2150456740b78172018405b83af1b5102e605b8061087902de03080b7024e02e418484cd088902e65c88da7016e02e40cc8d2c817302e46d183fd01be0d041d9804d00c2054c0858605028615b42dd8c36816f0ff405c8da3000636a40748b91068602dc1c38da70766054406f8d2d02a618142b685bb186e050c0b48029032d054e1c380b91b4601340308d6f063a36940048fdd00d230dc2b28571012e04bc085415187660d0c42e86130bfe3b5418e80090b9502de05c8da3068601840018d3d05b6369405b8d6f186e18040e58fc1028216a4696812f19fe055c099cdcb1b4d03a6026800300e502e6030804d05b23bdc26386cc812307ac41f40619b4e01846d4809102a620e405c8da301d20b646d38161172201846d4809102a2331c0a98003091634b41e18169065a0ff47d28cff0aa6390c2b485bb186e050c0c940e982c22e446d380611b52024405c8da302a2331c0a983e51b42356471d85630b1e045424581331a5a0ff407441159c7615b430c85690c5a108c04c83fd0229058604880031a7d054e0018345069636845c8804d00e5054603080910172368c7d18d591c950466379802f1c8634b4074c5530b1233fa05cc0611b52369c19f8105012301846d48da707ca0cdc05c80e91b4235640a88da301a2024408c8c3682a30d5c5c88e3b0ada186409980991b4a370c71284bd070e36ac1da8682823301840748d591b4202e419b8da91b4e0f9408c8da306ae2e4471d85690c5a108c099c48b1a5a0f0c71a411981d2368419b80611b52369c1f283150b7e0d84300862d0846122c69681690286381a074c0b9066e01846d48da707ca0bec179835d069e2e446d180b3186e072c696848b01a22162059c5bb0ad215b42d4861901660ffc66381651a5a122c2ad885d19fe0e2c0838da4816716ec2b4862d0ac6163c05b84231b4a122c6968165020e02cc66340b9866e01846d48da707ca000c1fe80b91b4603a425b8e2917221bcc721862d0846122c6968169027633fc2a98119198d03a603080b91b4639f41fe83371b52369c1f28003038e30dc0488da106ba2e44379862d0846122c6968169032502462df8037071e024205cce7d066e369c1f2800306ae0d3c5c88da11ab212dc0188e3b1c4a071c2b28da502a617c405c40d187fe047466340619b4e0f9400183f11b420344074838700c203be75c8b9080c303b40188e3b0aca17c403080eb86a6368a068cda701de0e1c068842b01d5045671f8da481df369c1f88da101da0f940018d3f172200c471d85650be203c417840ed80060ce41a38da3002e2e42075c3f11b42000c1c78c370396011434f80a717221dac1a381e681d303a41f88da11b4e000c2148437108621841c78c3703960114053876b1cbd03a66d383fd01a210dc0a883f11b42000c1c78c37039601140e38d2d025e050467f80e91c5e2e42074c15701c638ec2b485a9091a05fa068c3f11b42369c1f2800301a2368c00b8e3f172236941a3803101cf38ec1c482cf01cd03461f88da107de369c19c80d081cf1c7c2b240d1800620c41c78c37008a3f3c05340bb839630da05cc2cf05d502de1a180a08167154c67f40a19cba16ea04ecedd1a59026e1e58e2b0ab902561588b9101be1514024800304320e846a589371fe608446c9809f1ba63612040c03d00ad01c61cd854480d73bac5c8406581b23a5404b405b876a1a946d54057800638ba020c38f063d00d60018e291b42341c1fe86e706be394c0508da30d3e352c6c98c3704061aa2013c35f000601da008c38f18da1bfa001c0651b4e034400180ed1a5a01ac0088da1006a2e4402d80310ac615942b4859b0ae216a40388cff004e1bfc6b2817f186e121c07580411b26111c15981251b3e03e402b40278022368403280ed006a2e4402d856d0c3215a42d480031a5a01ac6d380d1010230dc0758d93004e01042438741030606c46d54027810230dc0768d2d00e233fc0988c91008a00446d08035031e01945c8805b0ac617b46d380b3088e09f46d282dd004d01c60088da100ca03b401a8b9100b6158c2f680711b4e02dc09486eb01d102060088da100ca03b401a8b9100b6158c2f680711a5a369c05b813302ce33fc6d28129088e09f201ac07101da34b405b80e7186e02ec01a40718022368400180ed1a5a01ac0328da701a204bc0388cff010203bc0738d93186e415401b838f0dfe0eb42ba85790b5218642e68dab0a8e367c16382b304561cec0c08a4316ce122c1d98da906aa368a040c07119fe04bc0088da1000603b4696806b00ca369c0688b9100b600c437885630ad2359461b859b0b5203ac0bf8d93090e0acc0208d9f088e1b6c09280f9198d01c609780111b42000c0768d2d00d601946d380d1017201c45c8805300b61bc476a8c3701d6063c04d809d1b2607cc3588d851b4a0ec40404071825e00d60088da101da34b40328da701a203bc0738d93186e0e3c37f80710aee15e42e886190b9a36ac2a38d9f05663cb2008c00301da34b403580651b4e03440088b9101de039c6c98c3700fa00d46d4868906b6368c02c83b3022a049c648803300e202542b781910c7a367c116818a824f0d6c2eb4115816e045201ac0111722039c61b80ed1a5a02dc01a8115825e02ee099812719fd00d60088b9101ce30dc00180ed1a5a) (q (ReplayFast.packedGroup 6 0x172a004c009009a368c035803f188e3692035c04d1b4600ac02dcda9067e369a026c0050012118c1f982d9069e34f201fc00301de0edc008800300121c6461b85bb0ada18640358da68013369c0048da3005636a40088003067e00fc3098ed500b636940268c370b7603ba026c399038d00fe0048da3009a01b40158da9067e0ecc0028487007e2e4406f807d00d60f4461b8da5070e16ec2b485a90c5a013c21283fd07fe331c083816519fe156c696406d80222482035c005090e037c03e816d07a1016e0158da9067e17fc0688d6e809b00ac0088003009a0b6c0dd8da51f8230dc1c5802100b62e42026c3e51b4600ac6d4833f00220014001804d00b62e4403586131daa16ec031c063186d01ae06f802b1b520cfc1d98005090e01f41e88c37070e02ca02dcda3005636a419f835d020901361f28da3005636a419f83b3000a121c1fe84230c5218ac2fd86131ade369423783bf1b1a1b141c38c3701b20f42004c04d000601ac6d38009186e0b640028021070e0e2c6d283bd1c4a0d3c237832c804300ac6d4834b0b7615b430c85690b52034c0088005090e0f441da83b11b563694375808b029633fc6c9855b00b634b2004c02b1b5200440018b87038e0e641c38da71b4a0ec405b8b9101be0d2c03e86130c223b543048dfb00d201b46a580091d9e083c1b68be1004102de015800506a23b0c24b40a180f22e4203ec0111b4e000c0e3802b1b52001424380df069600ba02bc34b1b4d00ae008802b1b420fc46a0402b9b4e01f402b80031d722e4401583b11c0a369203ec35300ad018e0e384631c562e1a02bc003000a3ae45c884871b46015c6d381af0766037c0158da107e2018c1c383d10c263b542dd8c3707423872031c02b1b42037c0088005090e000c7e08d3d186e0b6c2dd8da50ada0e2c0de40579b46369c0018eb917220ecc0a7802b8022001424381531c763be43414011800a121c0978011186e01140a181411a5a33fc0ab802b1b42369c071817f0b4e3b5471d8057172100ae0088c3702860014232802b1722049c24b402b802230dc0a18d2d028233fc0ab8005090e04bc6d380e302fe169c76a8003005637ec6a582191e3900be1c38399035a0f42015c063002230dc0a1807d00090046002812f090e00446d0802f172200ac6968da700fa054204ecd850a52364a03ec465092e01be34481ae805700bc5c8802b00223684026812f000a04ec0c4818d19fe01bc663816508de369c03e8061070e0e2c6f28da480fb369c5c8834b035e101c6d4406f81f205745c880d300a601f46d3806f0b1e00dc08883b307620ff46d18da5069e38fa037cda7172200ac069856f0ac6402404b85bb1b4a0e1c19b834b035e0b6c6d4842d1c7d00de0ae858f0b3618f47598123044a0a941578d9e805f027400280111b42049c2328177092d005e0ac829707fe00bc2d140118022034c06a809d172100460978005090e000c01b8da900de005c69f8da71b460cdc1d9801080df04bc0508b90806f04bc0018037198e01bc050c6f11b4d01be0378b90806f103401b812f000a121c05083ff1b4602dc09d8d2d052e16942b88097070e0e343588da4816f00dc170808d025e001467f815d01f202dc1c380970ade166c092844703be393c1d240b7800a12a405b85411096153440f40b7871e369a050c037025e02dc30085750142025c6d18387071a36945988e251216001205bc12f000a121c72185a90aa60a5c67f813b1a5902866ba8da680c316ec0698f8e800b369c0758da9000a122c6968f37198e369c0758da9000a122c69680b91b4202dc19b81671b460ffc1ae8b9102321bcc2238e430aa633fc22a8da50da202841c380ba800b02e46d08da7016e001479b8cc700c20ecc0764061817236840758da900c20ff41ff81611b45018600281671b4601840ae8fa519fd05b61c58c3682cf02e46d0834f016d01860758da91b4e02dc19b8001005e158c030853b1721018676e80058172368405b835d000900be2fd858f063a005408840058172368402680611722369c69680b91b4203ac6d480b7066e04bc0a88c37028233fc0ab8dcb0b4e164c0028cc7005e154c6d183fd02c310c416c8f9482a3038c01585bb0aca15a42b885a9012e40242ad8387033900160978b9101d636a46d380b7066e050467f81571b96169c2d285a91daa16742e58005024a111c7258da30de603461fe80d081db0d3c6d1406180c2042a05cc0ed1a5a3b7400180ed1a5a05a46d38b910172064a076c2e101d602dc00180ed198e05cc037872306c103b60768149972200fe01f805681db369c0758da90916038c05b83371c7615a42b685a90c320a5c097815307b103ae6d3800301da03bc0a88d2d029203aa0a9c003070e0e3c0e38c3681d7368471d856d0c32038c05b8337000603ac61b81c7091a0e1c1ec40eb9c7615b430c80e3066e3b5c075414982a23684001812f0de2052461b415186b202da076cda7016e03b40a7c3591b4103b60768edd172103b60018f2f017304bc0a18150816f018400180b71b4202e469f8b9101da34b421e83fd1b4e38ec2b185fb0b1e16fc6d18407198e154c67f813b0e7903b605c80b71b42053c0768da6829f053c01481870f5d053e0018d3f172202dc6d0812f1b4e053c0a8c6f1186d053e0bb8003029305040a480e9829e) (ReplayFast.packedGroup 6 0x30dc01e83cb1a3204bc0fd804d1e86364c009902508f63612018c0530692036c7438030805700246d480051922369c245802b172200b474e402b80c230dc0048da91b4e122c07180211b4a00146488025008e368c0158da1071201cc02e402b86ba00aa02ec3891ad100ae030802a808f000c042841f1b5605d40108da50786017406784e1044a08fc6c28d930e82185c047863b1b42141416c83511ec9009619b869e80130024012804700c200ac0d7405d8042000c126817509c207aa023c025020900ae34f8c36804b0d646d080211b4a00246d18da701c60e241af8b911c7601ec2b6400986a600142018689004a0f3c00440259ff2132420184428043001464880211a5a009402e8c36804b01ac1df8da7004234b40318da1008e0014648802507fa100c2028da3198e0ecc19c8f6d1c8a353a012cda7004234b40238005192200940158da31c4a38fc358844706aa33fc3128b9080570084023800500562e441e58d1900de123c0a6831308aa2f5a037c02b172234640fd83cb025e00f46d383b300b2008469680e3000a32440818cff029a01fc07b815708be12141c081751b3e1c946c284e3204a36ac6c982390e9500ae6d38025004234b40028c910056121c081867719fd00ae6d380631b4238ec2b485a9076601640108d2d01c6022c0028c91000600fc0678225005617ac67f402b80fe055c0988108804b018c6d08337067238fc6d14021808e369c0158021005600940b28cc6804b0ecc023802b00c636840128b911c763b5406f80530006124c081810f19fe089403f815d1d9500ae0318da10056158c71d8025172100ae1fe80631b42011c2fd85bf0806368a012c025010230da012c0631b420014648802507fa01bc0158da31b4e005406c838f0b7e0ecc19c812f026a17fc67f86131d420432015c06f000600ac023406f804a02340238b9101a6100c5c883fd00c6368402380051922368c13b80c90ac617ec2c78f6d015e33940a24025800a32440378025008d00860108da280c7011c0028c9100c630dc03b8015026e04d4696802519fd018e02383590092000c1cc80a5126e0b6c18588a30a0d011e0238063186e01ae1ce8070808f0efc0028c9100d633fc07b8063186e36a400180791b42011c05480a71a3204bc00f8b911e8608241be8587015a111c7af4047800a324403c8da1077e01ac67f8063186e36a400181fb00fa007c01e804706fa30245c88d4b088e13541a486251a5a043c11281f11b0a067c0f785c31daa38ec6d3407d80f236841df8005192201ac67f80f700c630dc6d48003014a04bc7a185870b3601f4696814706260e04223812502ba3cdc663407d800a32446d4806b19fe03dc0ab820b1b4d01e60318c37000624dc62383131b6d01ae22a816f00d6369c6d48063186e0efc22a86c51b42001464883e7007601e4663812b027a34b4245889280f311540b540738be6184c42e406f99fe04d400a406b825e04a2032c0031e65010e6d480051922000c03980431b420fe463c4063800a324400a812f026a1bac67f4061800a324402ec1370029010672e8068802b369c06c8005192200cc0378da900c236841a283e70dfe01042b9801500b901860378da91b4e00146488033000601e416c80611b4a0e2c1d88065066e0d2c5c880430b023352030c07900d601bc6d48da700060184696848b02a2018a030c07900d60b64001806100c73ccc5c840618116001464880330b7601841c38e25020e111c0318cfe80f301bc6d48da701b200146488033011a368c19f83b300ca0e1c1c58da501160b6c03c8d2d188e041c6f28cff07ee111c03e8b9100c6032a03ec2db00862c6c37e4079876600146488033067e01941c58da5070e122c30386150b52156c0838cfe80df369c0028c91006601bc03c84031b4601f43678da080fb0ecc03e407980de369c06c8005192200cc03c8da306aa38fc6d2838b0762025c2b785790bda18641ea8689090e0d5471f8da51b4e368413e84471ff20f0c0b8848480f3369c0028c9100660ecc03c8da100fb0e3c19c806480f301bc001835b00f101be6d380d9000a32440198b910de2368403785bb00c2158c2b683870716166c30c8da5011601dc03e8da307660f5c24381031bca33fc22385b500c634b203ec34d1c7d01be6d38b910de201bc6d0407786b238146d3807700fa2e4203bc0d900ee368c0028c9100660b6c1fe80690ada18640a286f31c860ecc2a98cff1e0a041a03ec00300f101de6d1833f024206ba035c337000601ac050406d898e0d94184406b866e381402b8da880c70014648813501ee158c2b2859b0ae204940028c91026a000c0af8d9f077e0ea425c809c809b038478d400980120b641a78f60808b0e1c1c5830b009230da01fc005192205cc0b4816f198e34b467f8131052d00ae1aa8076801300246d084871b4e009c5c880111b4a00861a98e3e802338ec77c8098801300146488da11b4e36a41a283e7090e00245c88e3b022a15b430c80991b4a132c6e140099b42369c6d48345000a32441f38357106500160048da1005636a40018005066e0d2469f8b90800b00fc67f8021029234b40048da1005600440028487000600c42b485a90ab630dc0428045038e042c0dd811a804300246d08011000a000c6d381531dba2e440108062807f004415b40318062))) (q (q (ReplayFast.packedGroup 6 0x4c3f681bf096a073400084fb002b00442818521050d00460088fce802709440d4811e8023150c2a4817509a2001c240847e801b13ec240850d090611fa005c00b001a004423284d101f61f5c7c087db0936004c7b587cc8027004c2398006802703ec3eb85410d2e103421a87d108a61f3a008c7d5000a02aa006c00d0992002a006c00b0fb2134408280290f9200343e780fb0fae153c3ea84730fa2003e2088092801b013c3ee87c5001e003401481051cf613243e887d906361b1c0e6811d1fee065463e8cb91a6e09e4697400f801a001c014847301f90036268800b809e1f72004c4d1016900162688028800713240e6400180060004002834f1b4100160048da900060cdc0028c9100162e4401680211b4a0f9c0738da68013000c1a980008007369c0108da500063684167800b1722037c1a3838901e21de2001c00105b2000c1fe832d07860002001c0010d12369c0058b911b520d2c006800f00020b640048d2d00423694002800302d220c40c98769008900360058b911b4e037c010800117c236ac0028c91005a00246968003070e00446d4834b00d215b430c85cd1b2605a41e1861f001a0242008c6890001003e0008be105b200840088013065a003c066885f03f207aa009c0091a5a0014648846f002630dc00a812f026a058c67f4013800a0d94008846300020024696804907423bdc77280091a5a1cac5aa401180020f0c00082d9000a0cb40368f9280170004032800106ae00146488da1004236946d38389004e36a41f38345001629c434f83a48017009c00283f88003061400880091a5a04bc00a8c371b4e000400580df0025002e0108da50016368c6b786050ada00440048d2d025e005461b8001000a32445e480139d022e42008c00b0002368c0048d2d004236940028c911b4e00447198b91035e00b406f80408023369c00580011b4600846d280051922121c0088013186e005406c838b1c4e04d419b8cff006a010a009c3cb01360e7c3c640119b4e00846d28da3076e2e440d780091a5a00846d28005192200b406f801100d236842b6861907a20e1c1c5855f186d002e1fe80091a5a0594000cda3001234b40018cc7001600041ff8da91e5e04bc7518015186d00066d180211b4a0b4c1db8cc70002005c19080130b2218241b6849d0b8e111c2cb85e90ae216746b780091a5a000c0b480250036361401580190a8e367c0d382b10a0600846d28449054e14d478c402b825e00bc0158cfe805f04bc0048d2d000a3244043813d0d4a30dc6c9803301ae025a015c0091a5a05a4001801b1b0a001464880f51eea0692012cda30042369416983b7198e000400b80130b2218241b684d51d2e35bc19b800b000a324407a800303d63c8c6a58039004a03fc00c4025804a09145bc81f4804b07e411d82c08033002469681690006065c249805a802700846d28da3198e000400b8d6f066e0b4c1db800b000a324407a8059001234b4041800319ca154c726815519fe367c7918d4b0072004c1b6860b0aae067c6c28ff50752091472d82bd08fa04a406e82111dc9004e0018087083e008426a8012802f001464880211b4a0b4c1db80030bfa18043048e4306da154c72684d519fe367c043841f002719640f5400b972200040d78005192200b40108da51b460edc6d380df034601a2000ccc71b4e0e1c0028c9101ea00846d28da305a601640048d2d0106000c1c58389186e3684024855f126e0f8c097814719fe057400580df01ca2e446c98e2d041a084c6d48d851a960ffc000819f0031002e0ae8da3001234b40108da50016164c061822502d211441e38dab045a08cc6c9820d1b09002e0ae8005192200846d28da3076e01640048d2d010633941ff8da902d238b45c881af005a01a404a80370ac500260108da500120ec46d34009801236a40098dab001605e45c88061004a30da005c0131b5600ac6cf815b001236a40108da501060014648800300162e4401680db0b9600bc2b482310b52006c01f848b1b4d002e0028c91002636ac001802b1b3e011c005803d0462006c0b78cff026203dc0b98cc702b600246d48da700c2122c1058c37002e36840188da2801700246d480211b4a00146488055001601646638da31b4e018461b80311b420f9c1c4803a807b004c6d583c70056367c0ad80091b5200846d28083000a32440018ed90ba2018461b8085007a01340978131014633fc0fd816f019e09046c982b304b101360ad80211b4a020c31e85a30265004e0098061186d00be029802e802700246d4801300ae00945c840138056367c11c815b0042369404180051922004c5c88053005a036c017ce870b95004e0098da10056367c11c80091b5200c46d180591b4e056c0108da50106000c071848b190e3aa430c812f005e3f02018c3510d3d004e0158d9f0472056c0048da900423694041800519220f9c0188b91002601540058cc7009a30dc012803b0712369a01dc0211b4a0b3c0028c9100760bac2f785f50bda16341b58101088e04bc098891719fd01361c6877c802700846d28083001236a40158d9f02b608e40188b91000a32440098025186e03541c682a90af9004e0048da90056367c009804781c6369a009c0211b4a020c0ad823900622e44167800519220f9c01d8ecb0afa3f242c585f30b82168c1758387071a) (ReplayFast.packedGroup 4 0x11cc2f180c10e1e045c074400380323dcc00e8009000a3c742a287150992000c234831909a214fc01180f301120084025800f0002106c058885510a21f9c2c288528033007400b84fb0032001409f812d0cb232fa010c0510042153c4278945129a15844a84001800221ba010c54f1251006e09c8820802f09ac004c01d09a222c400e84c9039a00740028023002e3dcc00e84d1099a017c18484c9001200742a08ff90035005e00e84c9000a009c0e6802300421b1c01280168043007426680270a820014011802107da3f3c0058c83013d008600e8027004200144278025013e02f2013c01d099215040048005004e07340118eed00ce124c2a08eed032a019a013c021003a13242a084d1000a3fdc217842b0eba213a010c01d0a8213242688ff907ca007426480050042008c01281cd002d009600e800509a2133401184010612320c7e786590a35008e2908549047e04b2010c01d0992002427681cd07ca13342a0840d09a2008434b811d018a044c40280931005008600e84c9001207342a084d1000a065421e802318fa02fc29085490906400a00dc0bf0015006627d825d0a2e149200bc09f0015003e00e80fb102e0014405854f102a13440828473000e13244098819001e1b1c4084001904e200414281bf038221cc43886b510da)) (q (ReplayFast.packedGroup 3 0x140018195001a00440ec800f09a2001c24080fb0112004c7c9826d07f2100400d841b0001004e29f8caf000d003e00e80050006065400680110992073400b800f0355004600e800909a2001c24080fb011214fc26480030d3e175c03a8d09003e11e4095832f018d003e00e800500450036006801d0012001400181950992073407d84d1011214fc00b82830d261eec3d587ad0f721ef40df8d330026106c3d487b3105a004429081aa801b007400484d1000e132407d8003050600143df87bd0d261eac3d681bf0026003c27d800d002a136a007c7a90fc205ec3f64003803a13340018543003a002400284d1000e) (ReplayFast.packedGroup 0 0xe800909a2001c239800b003a0014011801d001213240e680170a7e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25641 : (runProg 6 (evenMask 217) (s25641,get4 s25641 0) p25641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h89 h90 h94 h104 h111 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u26 := (R u90 Z1288 90)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have good : Claims4 f s25641 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4806 u12 12) u76 76) u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1082,(R Z5521 u93 93),Z1082,Z1082⟩,⟨(R Z2210 u47 47),Z6900,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3647,(R Z7798 u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4904 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1365 u25 25),Z5663,(R Z1365 u25 25),(R Z1365 u25 25)⟩,⟨(R u127 (R u111 Z2444 111) 127),Z7069,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩,Z3866⟩,⟨⟨(R Z462 u12 12),(R (R Z5109 u84 84) u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1755,Z5826,Z1755,Z1755⟩,⟨(R u126 Z2818 126),Z7326,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4176 u84 84)⟩,⟨⟨Z782,Z5251,Z782,Z782⟩,⟨Z1921,Z6796,Z1921,Z1921⟩,⟨Z3386,(R Z7557 u104 104),Z3386,Z3386⟩,Z4602⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4828 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1127 u94 94),(R Z5547 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2259,Z6933,Z2259,Z2259⟩,Z3712⟩,⟨⟨Z293,Z4935,Z293,Z293⟩,⟨Z1554,Z5685,Z1554,Z1554⟩,⟨(R u57 Z2522 57),Z7145,(R u57 Z2522 57),(R u57 Z2522 57)⟩,(R (R Z3997 u12 12) u76 76)⟩,⟨⟨Z609,(R Z5134 u84 84),Z609,Z609⟩,⟨Z1791,Z6719,Z1791,Z1791⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7398,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R Z4328 u91 91)⟩,⟨⟨(R u1 Z823 1),Z5290,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1969,Z6819,Z1969,Z1969⟩,⟨Z3458,Z7589,Z3458,Z3458⟩,Z4688⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4847 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1165 71),(R Z5582 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2292 u76 76),Z6971,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3776⟩,⟨⟨(R u71 Z326 71),Z5005,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5733,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2649 116),Z7208,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R (R Z4044 u12 12) u76 76)⟩,⟨⟨Z683,(R Z5161 u84 84),Z683,Z683⟩,⟨Z1825,Z6741,Z1825,Z1825⟩,⟨(R (R (R Z3120 u122 122) u123 123) u128 128),(R Z7463 u104 104),(R (R (R Z3120 u122 122) u123 123) u128 128),(R (R (R Z3120 u122 122) u123 123) u128 128)⟩,Z4469⟩,⟨⟨Z935,(R Z5444 u91 91),Z935,Z935⟩,⟨(R u71 Z2019 71),(R Z6843 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3519,Z7635,Z3519,Z3519⟩,(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4874 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1222,Z5623,Z1222,Z1222⟩,⟨(R u126 Z2386 126),(R Z7011 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3821⟩,⟨⟨(R u7 Z342 7),(R Z5062 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1712,Z5775,Z1712,Z1712⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7273 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4132 u84 84) u91 91)⟩,⟨⟨(R u7 Z722 7),(R Z5215 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1866 u104 104),Z6764,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z3341,Z7508,Z3341,Z3341⟩,Z4532⟩,⟨⟨Z984,(R Z5476 u91 91),Z984,Z984⟩,⟨(R u57 Z2097 57),(R Z6874 u104 104),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3593,Z7714,Z3593,Z3593⟩,(R (R Z4771 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4811 u12 12) u76 76) u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5525 u93 93),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u111 Z2233 111),(R Z6912 u104 104),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3663,(R Z7808 u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4912 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1403,Z5667,Z1403,Z1403⟩,⟨(R u64 Z2471 64),(R Z7077 u104 104),(R u64 Z2471 64),(R u64 Z2471 64)⟩,(R (R Z3895 u12 12) u76 76)⟩,⟨⟨(R u90 Z486 90),(R Z5117 u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1759,Z5841,Z1759,Z1759⟩,⟨(R (R Z2850 u56 56) u63 63),Z7333,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,Z4214⟩,⟨⟨Z788,Z5260,Z788,Z788⟩,⟨Z1925,(R Z6801 u104 104),Z1925,Z1925⟩,⟨Z3413,Z7570,Z3413,Z3413⟩,Z4627⟩⟩,⟨⟨⟨Z35,(R (R Z4832 u12 12) u76 76),Z35,Z35⟩,⟨(R u7 Z1135 7),(R Z5557 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2270,(R Z6941 u104 104),Z2270,Z2270⟩,Z3725⟩,⟨⟨Z297,(R Z4960 u91 91),Z297,Z297⟩,⟨(R Z1578 u63 63),Z5691,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7154,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R (R Z4008 u12 12) u76 76)⟩,⟨⟨(R Z649 u93 93),(R Z5141 u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1805,Z6725,Z1805,Z1805⟩,⟨(R u57 Z2945 57),Z7411,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4344 u91 91)⟩,⟨⟨Z877,Z5296,Z877,Z877⟩,⟨(R Z1974 u104 104),Z6825,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3472,Z7593,Z3472,Z3472⟩,(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4855 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1172 71),Z5590,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2313,(R Z6977 u104 104),Z2313,Z2313⟩,Z3783⟩,⟨⟨(R u71 Z330 71),Z5019,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5743,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7220,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z4076⟩,⟨⟨Z696,(R Z5168 u84 84),Z696,Z696⟩,⟨Z1833,Z6747,Z1833,Z1833⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z7490,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,Z4484⟩,⟨⟨(R (R (R Z964 u81 81) u84 84) u91 91),(R Z5448 u91 91),(R (R (R Z964 u81 81) u84 84) u91 91),(R (R (R Z964 u81 81) u84 84) u91 91)⟩,⟨Z2031,Z6849,Z2031,Z2031⟩,⟨Z3534,Z7654,Z3534,Z3534⟩,(R (R (R Z4755 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4879 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1229 u84 84),Z5636,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2393 126),(R Z7027 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3830⟩,⟨⟨(R u71 Z362 71),(R Z5066 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1729,Z5790,Z1729,Z1729⟩,⟨(R Z2769 u125 125),Z7293,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4146 u84 84)⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z5228 u93 93),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1879,Z6772,Z1879,Z1879⟩,⟨Z3355,Z7515,Z3355,Z3355⟩,Z4556⟩,⟨⟨Z1025,(R Z5486 u91 91),Z1025,Z1025⟩,⟨(R (R Z2157 u46 46) u58 58),Z6886,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3611,Z7742,Z3611,Z3611⟩,(R (R Z4775 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4816 u12 12) u76 76) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1112,(R Z5530 u93 93),Z1112,Z1112⟩,⟨Z2244,Z6921,Z2244,Z2244⟩,⟨Z3690,Z7819,Z3690,Z3690⟩⟩,⟨⟨Z266,(R Z4922 u91 91),Z266,Z266⟩,⟨(R (R Z1420 u12 12) u26 26),Z5673,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u111 Z2484 111),Z7097,(R u111 Z2484 111),(R u111 Z2484 111)⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R Z515 u12 12),(R Z5121 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1763,Z5855,Z1763,Z1763⟩,⟨(R u127 (R u120 Z2856 120) 127),Z7339,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩,Z4224⟩,⟨⟨(R Z805 u76 76),Z5269,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6808,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3424,Z7577,Z3424,Z3424⟩,Z4652⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4838 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1143 7),(R Z5566 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2276,Z6951,Z2276,Z2276⟩,Z3735⟩,⟨⟨(R u7 Z317 7),Z4979,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1606,Z5698,Z1606,Z1606⟩,⟨(R u116 Z2602 116),Z7173,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨Z653,(R Z5148 u84 84),Z653,Z653⟩,⟨Z1815,Z6732,Z1815,Z1815⟩,⟨(R u57 Z3022 57),(R Z7418 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4376 u93 93)⟩,⟨⟨(R u90 Z908 90),Z5308,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1981 7),Z6833,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3496,Z7606,Z3496,Z3496⟩,(R (R Z4740 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z4862 u12 12) u76 76),Z88,Z88⟩,⟨Z1193,Z5594,Z1193,Z1193⟩,⟨(R u111 Z2323 111),Z6985,(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3792⟩,⟨⟨Z334,Z5037,Z334,Z334⟩,⟨(R u1 Z1669 1),Z5755,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7243 u104 104),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z4092⟩,⟨⟨(R Z703 u94 94),(R Z5174 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1848,Z6751,Z1848,Z1848⟩,⟨Z3317,Z7495,Z3317,Z3317⟩,Z4500⟩,⟨⟨Z971,(R Z5457 u91 91),Z971,Z971⟩,⟨Z2052,(R Z6858 u104 104),Z2052,Z2052⟩,⟨Z3550,(R Z7692 u104 104),Z3550,Z3550⟩,(R (R (R Z4759 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4885 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u90 Z1328 90),Z5653,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u127 (R u111 Z2430 111) 127),Z7055,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,Z3839⟩,⟨⟨(R u71 Z368 71),(R (R Z5093 u84 84) u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1738,Z5800,Z1738,Z1738⟩,⟨(R u126 Z2803 126),Z7299,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4158 u84 84)⟩,⟨⟨(R u71 Z748 71),Z5235,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1900,Z6782,Z1900,Z1900⟩,⟨Z3373,(R Z7526 u104 104),Z3373,Z3373⟩,Z4566⟩,⟨⟨Z1053,(R Z5492 u91 91),Z1053,Z1053⟩,⟨Z2177,Z6890,Z2177,Z2177⟩,⟨Z3633,Z7750,Z3633,Z3633⟩,(R (R Z4780 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4821 u12 12) u76 76) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1121,(R Z5540 u93 93),Z1121,Z1121⟩,⟨Z2250,Z6926,Z2250,Z2250⟩,Z3696⟩,⟨⟨Z270,Z4928,Z270,Z270⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z5680,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z7130,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨(R (R (R Z540 u73 73) u76 76) u91 91),(R Z5128 u84 84),(R (R (R Z540 u73 73) u76 76) u91 91),(R (R (R Z540 u73 73) u76 76) u91 91)⟩,⟨Z1770,Z6714,Z1770,Z1770⟩,⟨(R u127 Z2862 127),Z7370,(R u127 Z2862 127),(R u127 Z2862 127)⟩,Z4236⟩,⟨⟨(R Z809 u76 76),Z5275,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1957,(R Z6813 u104 104),Z1957,Z1957⟩,⟨Z3430,Z7582,Z3430,Z3430⟩,Z4668⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4842 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1149 7),(R Z5572 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2285,Z6963,Z2285,Z2285⟩,Z3741⟩,⟨⟨(R u71 Z321 71),Z4995,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1637,Z5715,Z1637,Z1637⟩,⟨(R Z2635 u52 52),Z7195,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5153 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1819,Z6737,Z1819,Z1819⟩,⟨Z3071,Z7447,Z3071,Z3071⟩,Z4423⟩,⟨⟨Z919,(R Z5431 u91 91),Z919,Z919⟩,⟨(R u7 Z1993 7),Z6839,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3503,(R Z7613 u104 104),Z3503,Z3503⟩,(R (R Z4744 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4869 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1206 u56 56),Z5609,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u126 Z2377 126),(R Z6996 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3806⟩,⟨⟨(R u7 Z338 7),Z5052,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u65 Z1689 65),Z5766,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2735,Z7265,Z2735,Z2735⟩,Z4104⟩,⟨⟨(R u7 Z710 7),(R Z5185 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u116 Z1858 116),Z6756,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z3323,Z7503,Z3323,Z3323⟩,Z4520⟩,⟨⟨Z976,(R Z5467 u91 91),Z976,Z976⟩,⟨(R Z2056 u56 56),(R Z6864 u104 104),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3579,Z7705,Z3579,Z3579⟩,(R (R (R Z4763 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4892 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1349,Z5657,Z1349,Z1349⟩,⟨(R u127 (R u111 Z2439 111) 127),Z7061,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,Z3858⟩,⟨⟨(R u1 Z398 1),(R (R Z5105 u84 84) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1746,Z5817,Z1746,Z1746⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7308,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,(R Z4168 u84 84)⟩,⟨⟨Z761,Z5245,Z761,Z761⟩,⟨Z1908,(R Z6788 u104 104),Z1908,Z1908⟩,⟨Z3380,(R Z7541 u104 104),Z3380,Z3380⟩,Z4584⟩,⟨⟨(R (R Z1075 u81 81) u93 93),(R Z5501 u91 91),(R (R Z1075 u81 81) u93 93),(R (R Z1075 u81 81) u93 93)⟩,⟨(R (R Z2186 u105 105) u122 122),Z6894,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,⟨Z3641,Z7772,Z3641,Z3641⟩,(R (R (R Z4801 u12 12) u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4807 u12 12) u76 76) u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1088,(R Z5522 u93 93),Z1088,Z1088⟩,⟨(R u111 Z2220 111),Z6901,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3649,Z7799,Z3649,Z3649⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4906 u84 84) u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1394,Z5664,Z1394,Z1394⟩,⟨(R u127 (R u111 Z2446 111) 127),Z7070,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,Z3868⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z5113 u84 84) u93 93),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1756,Z5830,Z1756,Z1756⟩,⟨Z2825,(R Z7327 u104 104),Z2825,Z2825⟩,(R Z4184 u84 84)⟩,⟨⟨(R Z783 u12 12),Z5252,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1922,Z6798,Z1922,Z1922⟩,⟨Z3388,Z7567,Z3388,Z3388⟩,Z4606⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4829 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1128 u94 94),(R Z5549 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2264 u12 12),Z6934,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3713⟩,⟨⟨Z294,(R Z4953 u91 91),Z294,Z294⟩,⟨Z1558,Z5687,Z1558,Z1558⟩,⟨Z2560,(R Z7147 u104 104),Z2560,Z2560⟩,(R (R Z3998 u12 12) u76 76)⟩,⟨⟨Z620,(R Z5138 u84 84),Z620,Z620⟩,⟨Z1793,Z6720,Z1793,Z1793⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7399,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R Z4330 u91 91)⟩,⟨⟨(R u1 Z830 1),Z5292,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1971 u104 104),Z6820,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3469,Z7590,Z3469,Z3469⟩,Z4702⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4850 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1167 71),Z5587,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2293 u76 76),Z6972,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3778⟩,⟨⟨(R u71 Z327 71),Z5010,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5736,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2658,(R Z7210 u104 104),Z2658,Z2658⟩,(R Z4052 u84 84)⟩,⟨⟨Z689,(R Z5163 u84 84),Z689,Z689⟩,⟨Z1827,Z6742,Z1827,Z1827⟩,⟨(R u126 Z3207 126),Z7464,(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4472⟩,⟨⟨Z938,(R Z5445 u91 91),Z938,Z938⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6844,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z3521,Z7639,Z3521,Z3521⟩,(R (R (R Z4751 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z4876 u12 12) u76 76),Z141,Z141⟩,⟨(R u120 Z1223 120),Z5630,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u126 Z2388 126),Z7012,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3823⟩,⟨⟨(R u7 Z343 7),(R Z5063 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1723,Z5777,Z1723,Z1723⟩,⟨Z2761,Z7274,Z2761,Z2761⟩,(R Z4142 u84 84)⟩,⟨⟨(R u71 Z733 71),(R Z5220 u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1871,Z6767,Z1871,Z1871⟩,⟨Z3351,Z7511,Z3351,Z3351⟩,Z4540⟩,⟨⟨Z987,(R Z5479 u91 91),Z987,Z987⟩,⟨(R u57 Z2099 57),Z6880,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3594,(R Z7723 u104 104),Z3594,Z3594⟩,(R (R Z4772 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1103,(R Z5526 u93 93),Z1103,Z1103⟩,⟨(R (R Z2239 u105 105) u123 123),Z6918,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,⟨Z3665,(R Z7811 u104 104),Z3665,Z3665⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4914 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1412,Z5668,Z1412,Z1412⟩,⟨Z2472,Z7078,Z2472,Z2472⟩,Z3898⟩,⟨⟨(R (R Z488 u73 73) u76 76),(R Z5118 u84 84),(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,⟨Z1760,Z5843,Z1760,Z1760⟩,⟨(R u120 Z2852 120),Z7334,(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z4216⟩,⟨⟨Z798,Z5261,Z798,Z798⟩,⟨Z1928,Z6802,Z1928,Z1928⟩,⟨Z3415,Z7572,Z3415,Z3415⟩,Z4628⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4833 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1137 7),(R Z5559 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2271,Z6942,Z2271,Z2271⟩,Z3727⟩,⟨⟨Z298,(R Z4964 u91 91),Z298,Z298⟩,⟨(R u127 Z1588 127),Z5693,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7158 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨(R (R Z650 u73 73) u93 93),(R Z5142 u84 84),(R (R Z650 u73 73) u93 93),(R (R Z650 u73 73) u93 93)⟩,⟨Z1808,(R Z6726 u104 104),Z1808,Z1808⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z7412,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,(R Z4346 u91 91)⟩,⟨⟨(R Z885 u26 26),Z5301,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1975,Z6829,Z1975,Z1975⟩,⟨Z3475,Z7596,Z3475,Z3475⟩,(R (R (R Z4736 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4857 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1174 71),Z5591,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6978,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3784⟩,⟨⟨(R u71 Z331 71),Z5027,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1659,Z5745,Z1659,Z1659⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7222 u104 104),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z4080⟩,⟨⟨(R Z699 u94 94),(R Z5170 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1836,Z6748,Z1836,Z1836⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7491,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩,Z4488⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z5450 u91 91),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2035,Z6852,Z2035,Z2035⟩,⟨Z3545,(R Z7662 u104 104),Z3545,Z3545⟩,(R (R (R Z4756 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z4881 u12 12) u76 76),Z164,Z164⟩,⟨(R u90 (R u89 Z1316 89) 90),Z5641,(R u90 (R u89 Z1316 89) 90),(R u90 (R u89 Z1316 89) 90)⟩,⟨(R u126 Z2394 126),Z7037,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3833⟩,⟨⟨(R u71 Z363 71),(R Z5068 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1734,Z5794,Z1734,Z1734⟩,⟨(R (R Z2770 u113 113) u125 125),Z7294,(R (R Z2770 u113 113) u125 125),(R (R Z2770 u113 113) u125 125)⟩,(R Z4148 u84 84)⟩,⟨⟨(R u71 Z742 71),(R Z5229 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1893,Z6779,Z1893,Z1893⟩,⟨Z3357,Z7516,Z3357,Z3357⟩,Z4560⟩,⟨⟨Z1028,(R Z5488 u91 91),Z1028,Z1028⟩,⟨(R (R Z2159 u46 46) u58 58),Z6887,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3613,(R Z7743 u104 104),Z3613,Z3613⟩,(R (R Z4776 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4817 u12 12) u76 76) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,(R Z5535 u93 93),Z1114,Z1114⟩,⟨Z2245,Z6922,Z2245,Z2245⟩,⟨Z3691,(R Z7823 u104 104),Z3691,Z3691⟩⟩,⟨⟨Z267,Z4925,Z267,Z267⟩,⟨(R u90 Z1433 90),Z5674,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u111 Z2487 111),Z7100,(R u111 Z2487 111),(R u111 Z2487 111)⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R Z517 u12 12),(R Z5123 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1764,Z5858,Z1764,Z1764⟩,⟨(R u120 Z2857 120),Z7356,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4228⟩,⟨⟨(R Z806 u76 76),Z5270,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6810,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3425,Z7578,Z3425,Z3425⟩,Z4654⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4839 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1145 7),(R Z5567 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2279,Z6955,Z2279,Z2279⟩,Z3737⟩,⟨⟨(R u71 Z318 71),Z4989,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1614,Z5700,Z1614,Z1614⟩,⟨(R (R Z2611 u113 113) u122 122),Z7174,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨Z654,(R Z5149 u84 84),Z654,Z654⟩,⟨Z1816,Z6733,Z1816,Z1816⟩,⟨(R u57 Z3032 57),Z7419,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4386 u93 93)⟩,⟨⟨Z909,(R (R Z5419 u91 91) u93 93),Z909,Z909⟩,⟨(R u7 Z1984 7),(R Z6834 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3498,(R Z7607 u104 104),Z3498,Z3498⟩,(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4863 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1194,Z5596,Z1194,Z1194⟩,⟨(R u111 Z2325 111),Z6988,(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3801⟩,⟨⟨(R u7 Z335 7),Z5040,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u1 Z1672 1),Z5757,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7250,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z4094⟩,⟨⟨(R Z704 u94 94),(R Z5176 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u116 Z1852 116),Z6752,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z3318,Z7497,Z3318,Z3318⟩,Z4508⟩,⟨⟨Z972,(R Z5458 u91 91),Z972,Z972⟩,⟨(R Z2053 u56 56),Z6859,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3572,Z7693,Z3572,Z3572⟩,(R (R (R Z4760 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4887 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5654,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u127 (R u111 Z2433 111) 127),Z7056,(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,Z3840⟩,⟨⟨(R Z386 u104 104),(R (R Z5100 u84 84) u91 91),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1740,Z5805,Z1740,Z1740⟩,⟨(R u126 Z2806 126),Z7300,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4160 u84 84)⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z5236,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1902,Z6783,Z1902,Z1902⟩,⟨Z3375,Z7527,Z3375,Z3375⟩,Z4568⟩,⟨⟨(R (R Z1070 u81 81) u93 93),(R Z5494 u91 91),(R (R Z1070 u81 81) u93 93),(R (R Z1070 u81 81) u93 93)⟩,⟨Z2180,Z6891,Z2180,Z2180⟩,⟨Z3635,(R Z7754 u104 104),Z3635,Z3635⟩,(R (R Z4782 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1123 u94 94),(R Z5544 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2253,(R Z6927 u104 104),Z2253,Z2253⟩,Z3707⟩,⟨⟨Z287,Z4930,Z287,Z287⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z5681,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨(R u57 Z2512 57),(R Z7132 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R (R Z3990 u12 12) u76 76) u91 91)⟩,⟨⟨(R (R Z541 u73 73) u76 76),(R Z5130 u84 84),(R (R Z541 u73 73) u76 76),(R (R Z541 u73 73) u76 76)⟩,⟨Z1773,Z6715,Z1773,Z1773⟩,⟨(R u127 Z2868 127),(R Z7372 u104 104),(R u127 Z2868 127),(R u127 Z2868 127)⟩,Z4240⟩,⟨⟨(R Z810 u76 76),Z5283,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1959,Z6814,Z1959,Z1959⟩,⟨Z3441,Z7584,Z3441,Z3441⟩,Z4676⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4843 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1158 71),(R Z5573 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2289,Z6964,Z2289,Z2289⟩,Z3756⟩,⟨⟨(R u71 Z322 71),Z4996,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1638,Z5723,Z1638,Z1638⟩,⟨(R Z2637 u52 52),(R Z7197 u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R (R Z4034 u12 12) u76 76)⟩,⟨⟨Z679,(R Z5155 u84 84),Z679,Z679⟩,⟨Z1820,Z6738,Z1820,Z1820⟩,⟨(R u64 Z3090 64),Z7449,(R u64 Z3090 64),(R u64 Z3090 64)⟩,Z4425⟩,⟨⟨Z922,(R Z5434 u91 91),Z922,Z922⟩,⟨(R u7 Z1996 7),Z6840,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3505,Z7614,Z3505,Z3505⟩,(R (R Z4745 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4870 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1207 u56 56),Z5610,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u126 Z2380 126),Z6997,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3808⟩,⟨⟨(R u7 Z339 7),(R (R Z5059 u84 84) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1692 65),Z5768,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7267 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4108⟩,⟨⟨(R u7 Z713 7),(R Z5188 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1859,Z6757,Z1859,Z1859⟩,⟨Z3326,Z7504,Z3326,Z3326⟩,Z4524⟩,⟨⟨Z978,(R Z5471 u91 91),Z978,Z978⟩,⟨(R u57 Z2086 57),Z6865,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3585,(R Z7707 u104 104),Z3585,Z3585⟩,(R (R (R Z4764 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z194,(R (R Z4894 u12 12) u76 76),Z194,Z194⟩,⟨Z1358,Z5658,Z1358,Z1358⟩,⟨(R u111 Z2440 111),(R Z7063 u104 104),(R u111 Z2440 111),(R u111 Z2440 111)⟩,Z3859⟩,⟨⟨Z440,(R (R Z5106 u84 84) u93 93),Z440,Z440⟩,⟨Z1749,Z5818,Z1749,Z1749⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7309,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4170 u84 84)⟩,⟨⟨Z774,Z5247,Z774,Z774⟩,⟨Z1914,Z6793,Z1914,Z1914⟩,⟨Z3382,Z7542,Z3382,Z3382⟩,Z4590⟩,⟨⟨Z1076,(R Z5504 u91 91),Z1076,Z1076⟩,⟨(R (R Z2187 u105 105) u122 122),Z6895,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,⟨Z3642,(R Z7777 u104 104),Z3642,Z3642⟩,(R (R (R Z4802 u12 12) u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4808 u12 12) u76 76) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5523 u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u111 Z2222 111),Z6909,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3651,(R Z7803 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4908 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1399,Z5665,Z1399,Z1399⟩,⟨(R u111 Z2449 111),Z7074,(R u111 Z2449 111),(R u111 Z2449 111)⟩,Z3875⟩,⟨⟨(R u90 Z483 90),(R Z5115 u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1757,Z5833,Z1757,Z1757⟩,⟨(R Z2848 u56 56),Z7328,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4208⟩,⟨⟨(R Z784 u12 12),Z5254,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1923,Z6799,Z1923,Z1923⟩,⟨Z3390,Z7568,Z3390,Z3390⟩,Z4624⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4830 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,(R Z5551 u93 93),Z1129,Z1129⟩,⟨(R Z2267 u12 12),Z6938,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3716⟩,⟨⟨Z295,(R Z4954 u91 91),Z295,Z295⟩,⟨Z1564,Z5688,Z1564,Z1564⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7148,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R (R Z4002 u12 12) u76 76)⟩,⟨⟨Z621,(R Z5139 u84 84),Z621,Z621⟩,⟨Z1797,Z6723,Z1797,Z1797⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z7400,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,(R Z4340 u91 91)⟩,⟨⟨Z864,Z5293,Z864,Z864⟩,⟨(R Z1972 u104 104),Z6821,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3470,Z7591,Z3470,Z3470⟩,Z4716⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4852 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1169 71),Z5588,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2294 u76 76),Z6974,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3780⟩,⟨⟨(R u71 Z328 71),Z5014,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5738,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2665 u113 113) u123 123),Z7215,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩,Z4056⟩,⟨⟨Z691,(R Z5165 u84 84),Z691,Z691⟩,⟨Z1829,(R Z6743 u104 104),Z1829,Z1829⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7469 u104 104),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,Z4476⟩,⟨⟨Z940,(R Z5446 u91 91),Z940,Z940⟩,⟨(R u71 Z2022 71),Z6847,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3524,Z7646,Z3524,Z3524⟩,(R (R (R (R Z4753 u12 12) u76 76) u84 84) u91 91)⟩⟩,⟨⟨⟨Z160,(R (R Z4877 u12 12) u76 76),Z160,Z160⟩,⟨(R u120 Z1224 120),Z5632,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u126 Z2390 126),(R Z7017 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3824⟩,⟨⟨(R u7 Z344 7),(R Z5064 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1724,Z5781,Z1724,Z1724⟩,⟨(R (R Z2766 u113 113) u125 125),(R Z7278 u104 104),(R (R Z2766 u113 113) u125 125),(R (R Z2766 u113 113) u125 125)⟩,(R Z4143 u84 84)⟩,⟨⟨(R u71 Z736 71),(R Z5225 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1874,Z6769,Z1874,Z1874⟩,⟨Z3352,Z7512,Z3352,Z3352⟩,Z4548⟩,⟨⟨(R Z992 u52 52),(R Z5481 u91 91),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z2136,Z6884,Z2136,Z2136⟩,⟨Z3595,Z7734,Z3595,Z3595⟩,(R (R Z4773 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4814 u12 12) u76 76) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1105,(R Z5527 u93 93),Z1105,Z1105⟩,⟨Z2242,Z6919,Z2242,Z2242⟩,⟨Z3677,Z7814,Z3677,Z3677⟩⟩,⟨⟨Z247,(R Z4917 u84 84),Z247,Z247⟩,⟨(R (R Z1415 u12 12) u26 26),Z5670,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R u64 Z2474 64),Z7088,(R u64 Z2474 64),(R u64 Z2474 64)⟩,(R Z3903 u84 84)⟩,⟨⟨Z512,(R Z5119 u84 84),Z512,Z512⟩,⟨Z1761,Z5845,Z1761,Z1761⟩,⟨(R u127 (R u120 Z2853 120) 127),Z7337,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩,Z4218⟩,⟨⟨Z800,Z5266,Z800,Z800⟩,⟨Z1931,Z6806,Z1931,Z1931⟩,⟨Z3417,(R Z7573 u104 104),Z3417,Z3417⟩,Z4636⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4834 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1139 7),(R Z5560 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2273,Z6947,Z2273,Z2273⟩,Z3729⟩,⟨⟨(R u7 Z304 7),(R Z4972 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u127 Z1589 127),Z5694,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7163 u104 104),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R (R Z4014 u12 12) u76 76)⟩,⟨⟨(R (R Z651 u73 73) u93 93),(R Z5144 u84 84),(R (R Z651 u73 73) u93 93),(R (R Z651 u73 73) u93 93)⟩,⟨Z1813,Z6727,Z1813,Z1813⟩,⟨(R u57 Z3020 57),Z7413,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4348 u91 91)⟩,⟨⟨Z887,Z5303,Z887,Z887⟩,⟨(R Z1976 u104 104),Z6831,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3489,Z7598,Z3489,Z3489⟩,(R (R Z4738 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4859 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1175 71),Z5592,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6982,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3786⟩,⟨⟨(R u71 Z332 71),Z5034,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u1 Z1663 1),Z5748,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7232,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z4084⟩,⟨⟨(R Z701 u94 94),(R Z5172 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1846,Z6749,Z1846,Z1846⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7493,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩,Z4492⟩,⟨⟨(R (R (R Z967 u81 81) u84 84) u91 91),(R Z5452 u91 91),(R (R (R Z967 u81 81) u84 84) u91 91),(R (R (R Z967 u81 81) u84 84) u91 91)⟩,⟨Z2041,Z6856,Z2041,Z2041⟩,⟨Z3546,Z7690,Z3546,Z3546⟩,(R (R (R Z4757 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4883 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u90 (R u89 Z1317 89) 90),Z5645,(R u90 (R u89 Z1317 89) 90),(R u90 (R u89 Z1317 89) 90)⟩,⟨Z2396,(R Z7048 u104 104),Z2396,Z2396⟩,Z3835⟩,⟨⟨(R u71 Z365 71),(R Z5069 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1735,Z5796,Z1735,Z1735⟩,⟨(R (R Z2771 u113 113) u125 125),Z7295,(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩,(R Z4150 u84 84)⟩,⟨⟨(R u71 Z745 71),(R Z5231 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1894,Z6780,Z1894,Z1894⟩,⟨Z3359,Z7518,Z3359,Z3359⟩,Z4562⟩,⟨⟨Z1032,(R Z5489 u91 91),Z1032,Z1032⟩,⟨Z2173,Z6888,Z2173,Z2173⟩,⟨Z3620,Z7744,Z3620,Z3620⟩,(R (R Z4777 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1115,(R Z5536 u93 93),Z1115,Z1115⟩,⟨Z2247,Z6924,Z2247,Z2247⟩,Z3692⟩,⟨⟨Z268,Z4926,Z268,Z268⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z5676,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2493,(R Z7102 u104 104),Z2493,Z2493⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z518 u12 12),(R Z5125 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1765,Z5864,Z1765,Z1765⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z7357 u104 104),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩,Z4232⟩,⟨⟨(R Z807 u76 76),Z5271,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1955,Z6811,Z1955,Z1955⟩,⟨Z3427,Z7580,Z3427,Z3427⟩,Z4660⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4840 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1146 7),(R Z5568 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2280,Z6959,Z2280,Z2280⟩,Z3738⟩,⟨⟨(R u71 Z319 71),Z4991,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1623,Z5703,Z1623,Z1623⟩,⟨Z2613,Z7176,Z2613,Z2613⟩,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨Z657,(R Z5150 u84 84),Z657,Z657⟩,⟨Z1817,Z6734,Z1817,Z1817⟩,⟨(R u57 Z3033 57),Z7437,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4408 u93 93)⟩,⟨⟨(R u90 Z910 90),(R (R Z5424 u91 91) u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1987 7),Z6835,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3500,Z7608,Z3500,Z3500⟩,(R (R Z4742 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4864 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1203,Z5606,Z1203,Z1203⟩,⟨(R u111 Z2336 111),Z6993,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3803⟩,⟨⟨(R u7 Z336 7),Z5045,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u1 Z1674 1),Z5759,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2719,(R Z7252 u104 104),Z2719,Z2719⟩,Z4096⟩,⟨⟨Z705,(R Z5178 u84 84),Z705,Z705⟩,⟨Z1853,Z6753,Z1853,Z1853⟩,⟨Z3319,Z7501,Z3319,Z3319⟩,Z4516⟩,⟨⟨Z973,(R Z5462 u91 91),Z973,Z973⟩,⟨(R Z2054 u56 56),Z6862,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3574,Z7696,Z3574,Z3574⟩,(R (R (R Z4761 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4889 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1346,Z5655,Z1346,Z1346⟩,⟨(R u127 (R u111 Z2435 111) 127),Z7058,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,Z3841⟩,⟨⟨(R u1 Z389 1),(R (R Z5103 u84 84) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1743,Z5809,Z1743,Z1743⟩,⟨(R u126 Z2807 126),(R Z7302 u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4162 u84 84)⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z5237,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1903,Z6785,Z1903,Z1903⟩,⟨Z3376,Z7532,Z3376,Z3376⟩,Z4570⟩,⟨⟨(R Z1073 u93 93),(R Z5495 u91 91),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R (R Z2183 u105 105) u122 122),Z6892,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨Z3637,Z7755,Z3637,Z3637⟩,(R (R (R (R Z4799 u12 12) u76 76) u91 91) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4826 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1124 u94 94),(R Z5545 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2254,Z6928,Z2254,Z2254⟩,Z3708⟩,⟨⟨Z288,Z4931,Z288,Z288⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),Z5682,(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨(R u57 Z2518 57),Z7133,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R (R Z3992 u12 12) u76 76) u91 91)⟩,⟨⟨(R (R (R Z543 u73 73) u76 76) u91 91),(R Z5131 u84 84),(R (R (R Z543 u73 73) u76 76) u91 91),(R (R (R Z543 u73 73) u76 76) u91 91)⟩,⟨Z1787,Z6716,Z1787,Z1787⟩,⟨(R u127 Z2869 127),Z7373,(R u127 Z2869 127),(R u127 Z2869 127)⟩,Z4248⟩,⟨⟨(R u1 Z814 1),Z5285,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1960,Z6817,Z1960,Z1960⟩,⟨Z3443,Z7587,Z3443,Z3443⟩,Z4678⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4844 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1161 71),(R Z5575 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2290 u76 76),Z6965,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3763⟩,⟨⟨(R u71 Z324 71),Z4998,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1640,Z5730,Z1640,Z1640⟩,⟨(R u116 Z2645 116),Z7203,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R (R Z4036 u12 12) u76 76)⟩,⟨⟨Z680,(R Z5157 u84 84),Z680,Z680⟩,⟨Z1822,Z6739,Z1822,Z1822⟩,⟨(R (R Z3095 u52 52) u58 58),Z7454,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩,Z4442⟩,⟨⟨Z924,(R Z5441 u91 91),Z924,Z924⟩,⟨(R u71 Z2016 71),Z6841,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3506,(R Z7623 u104 104),Z3506,Z3506⟩,(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4871 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u120 Z1212 120),Z5615,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u126 Z2382 126),Z7002,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3809⟩,⟨⟨(R u7 Z340 7),(R Z5060 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1698 65),Z5769,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7268,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4116⟩,⟨⟨(R u7 Z716 7),(R Z5210 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u116 Z1860 116),(R Z6759 u104 104),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z3328,Z7505,Z3328,Z3328⟩,Z4528⟩,⟨⟨Z981,(R Z5474 u91 91),Z981,Z981⟩,⟨(R u57 Z2089 57),(R Z6869 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3589,Z7708,Z3589,Z3589⟩,(R (R (R Z4766 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4896 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1361,Z5659,Z1361,Z1361⟩,⟨(R u127 (R u111 Z2441 111) 127),Z7064,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,Z3861⟩,⟨⟨Z447,(R (R Z5107 u84 84) u93 93),Z447,Z447⟩,⟨Z1752,Z5821,Z1752,Z1752⟩,⟨(R u126 Z2815 126),Z7320,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4172 u84 84)⟩,⟨⟨(R Z779 u12 12),Z5248,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1919,Z6794,Z1919,Z1919⟩,⟨Z3384,(R Z7547 u104 104),Z3384,Z3384⟩,Z4592⟩,⟨⟨Z1077,(R Z5509 u93 93),Z1077,Z1077⟩,⟨Z2189,(R Z6896 u104 104),Z2189,Z2189⟩,⟨Z3644,Z7778,Z3644,Z3644⟩,(R (R (R Z4803 u12 12) u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4809 u12 12) u76 76) u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5524 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2224,Z6910,Z2224,Z2224⟩,⟨Z3661,Z7804,Z3661,Z3661⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4909 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1401,Z5666,Z1401,Z1401⟩,⟨Z2454,Z7075,Z2454,Z2454⟩,Z3881⟩,⟨⟨(R u90 Z485 90),(R Z5116 u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1758,Z5839,Z1758,Z1758⟩,⟨(R (R Z2849 u56 56) u63 63),Z7332,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,Z4212⟩,⟨⟨Z787,Z5256,Z787,Z787⟩,⟨Z1924,Z6800,Z1924,Z1924⟩,⟨Z3412,Z7569,Z3412,Z3412⟩,Z4626⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),(R (R Z4831 u12 12) u76 76),(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u7 Z1132 7),(R Z5553 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2269,Z6939,Z2269,Z2269⟩,Z3722⟩,⟨⟨Z296,(R Z4959 u91 91),Z296,Z296⟩,⟨Z1574,Z5689,Z1574,Z1574⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7153 u104 104),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R (R Z4006 u12 12) u76 76)⟩,⟨⟨(R (R Z646 u73 73) u93 93),(R Z5140 u84 84),(R (R Z646 u73 73) u93 93),(R (R Z646 u73 73) u93 93)⟩,⟨Z1799,Z6724,Z1799,Z1799⟩,⟨(R u57 Z2939 57),Z7404,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4342 u91 91)⟩,⟨⟨Z876,Z5294,Z876,Z876⟩,⟨(R Z1973 u104 104),Z6822,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3471,(R Z7592 u104 104),Z3471,Z3471⟩,(R (R (R Z4733 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4853 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1171 71),Z5589,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2295,Z6976,Z2295,Z2295⟩,Z3782⟩,⟨⟨(R u71 Z329 71),Z5015,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1657 u128 128),Z5741,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7217,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,(R Z4064 u91 91)⟩,⟨⟨Z693,(R Z5166 u84 84),Z693,Z693⟩,⟨Z1831,Z6744,Z1831,Z1831⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7489,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩,Z4480⟩,⟨⟨Z943,(R Z5447 u91 91),Z943,Z943⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6848,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨Z3525,Z7648,Z3525,Z3525⟩,(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4878 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u120 Z1228 120),Z5634,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u126 Z2391 126),Z7018,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3825⟩,⟨⟨(R u71 Z361 71),(R Z5065 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1726,Z5784,Z1726,Z1726⟩,⟨(R (R Z2767 u113 113) u125 125),(R Z7283 u104 104),(R (R Z2767 u113 113) u125 125),(R (R Z2767 u113 113) u125 125)⟩,(R Z4144 u84 84)⟩,⟨⟨(R u71 Z739 71),(R Z5227 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1877,Z6771,Z1877,Z1877⟩,⟨Z3353,Z7513,Z3353,Z3353⟩,Z4554⟩,⟨⟨Z1023,(R Z5482 u91 91),Z1023,Z1023⟩,⟨Z2151,Z6885,Z2151,Z2151⟩,⟨Z3596,Z7741,Z3596,Z3596⟩,(R (R Z4774 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4815 u12 12) u76 76) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1108,(R Z5528 u93 93),Z1108,Z1108⟩,⟨Z2243,Z6920,Z2243,Z2243⟩,⟨Z3689,(R Z7818 u104 104),Z3689,Z3689⟩⟩,⟨⟨Z263,(R Z4919 u84 84),Z263,Z263⟩,⟨(R Z1416 u26 26),Z5672,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u111 Z2481 111),(R Z7090 u104 104),(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3947⟩,⟨⟨(R Z514 u12 12),(R Z5120 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1762,Z5848,Z1762,Z1762⟩,⟨(R u120 Z2855 120),(R Z7338 u104 104),(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z4220⟩,⟨⟨Z804,Z5268,Z804,Z804⟩,⟨Z1937,Z6807,Z1937,Z1937⟩,⟨Z3422,Z7574,Z3422,Z3422⟩,Z4644⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4836 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1141 7),(R Z5564 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2274,Z6950,Z2274,Z2274⟩,Z3733⟩,⟨⟨(R u7 Z315 7),(R Z4977 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1600 u91 91) u93 93),Z5696,(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨(R u116 Z2598 116),(R Z7166 u104 104),(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R (R Z4018 u12 12) u76 76)⟩,⟨⟨Z652,(R Z5146 u84 84),Z652,Z652⟩,⟨Z1814,Z6731,Z1814,Z1814⟩,⟨(R u57 Z3021 57),Z7416,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4356 u91 91)⟩,⟨⟨(R Z888 u26 26),Z5305,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1977,Z6832,Z1977,Z1977⟩,⟨Z3493,Z7605,Z3493,Z3493⟩,(R (R Z4739 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4861 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,Z5593,Z1182,Z1182⟩,⟨(R (R Z2320 u46 46) u61 61),Z6983,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3789⟩,⟨⟨(R u71 Z333 71),Z5036,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u1 Z1666 1),Z5754,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7241,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z4088⟩,⟨⟨(R Z702 u94 94),(R Z5173 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u116 Z1847 116),Z6750,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7494,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩,Z4494⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z5456 u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2048,Z6857,Z2048,Z2048⟩,⟨Z3547,Z7691,Z3547,Z3547⟩,(R (R (R Z4758 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4884 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u90 (R u89 Z1322 89) 90),Z5648,(R u90 (R u89 Z1322 89) 90),(R u90 (R u89 Z1322 89) 90)⟩,⟨(R u111 Z2428 111),Z7054,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3837⟩,⟨⟨(R u71 Z366 71),(R Z5071 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1737,Z5797,Z1737,Z1737⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7297,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,(R Z4152 u84 84)⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z5233 u93 93),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1898,Z6781,Z1898,Z1898⟩,⟨Z3372,Z7523,Z3372,Z3372⟩,Z4564⟩,⟨⟨Z1046,(R Z5490 u91 91),Z1046,Z1046⟩,⟨Z2175,Z6889,Z2175,Z2175⟩,⟨Z3632,(R Z7749 u104 104),Z3632,Z3632⟩,(R (R Z4779 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4820 u12 12) u76 76) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1118,(R Z5538 u93 93),Z1118,Z1118⟩,⟨Z2248,Z6925,Z2248,Z2248⟩,Z3694⟩,⟨⟨Z269,Z4927,Z269,Z269⟩,⟨Z1461,Z5678,Z1461,Z1461⟩,⟨(R (R Z2506 u104 104) u128 128),Z7107,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩,⟨⟨Z519,(R Z5127 u84 84),Z519,Z519⟩,⟨Z1767,Z6713,Z1767,Z1767⟩,⟨(R u127 (R u120 Z2860 120) 127),Z7358,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩,Z4234⟩,⟨⟨Z808,Z5272,Z808,Z808⟩,⟨Z1956,Z6812,Z1956,Z1956⟩,⟨Z3428,Z7581,Z3428,Z3428⟩,Z4666⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4841 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1148 7),(R Z5570 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2282,Z6961,Z2282,Z2282⟩,Z3739⟩,⟨⟨(R u71 Z320 71),Z4993,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u64 Z1626 64),Z5711,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2632,(R Z7183 u104 104),Z2632,Z2632⟩,(R (R Z4026 u12 12) u76 76)⟩,⟨⟨Z663,(R Z5151 u84 84),Z663,Z663⟩,⟨Z1818,Z6735,Z1818,Z1818⟩,⟨(R u57 Z3034 57),Z7446,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4416 u93 93)⟩,⟨⟨(R (R Z913 u81 81) u84 84),(R (R Z5429 u91 91) u93 93),(R (R Z913 u81 81) u84 84),(R (R Z913 u81 81) u84 84)⟩,⟨(R u7 Z1990 7),Z6838,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3501,Z7612,Z3501,Z3501⟩,(R (R Z4743 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4866 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1205 u56 56),Z5608,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2346 u105 105) u125 125),Z6995,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3805⟩,⟨⟨(R u7 Z337 7),Z5049,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u1 Z1675 1),Z5762,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2731,Z7253,Z2731,Z2731⟩,Z4100⟩,⟨⟨(R u7 Z707 7),(R Z5181 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u116 Z1854 116),Z6754,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z3321,Z7502,Z3321,Z3321⟩,Z4518⟩,⟨⟨Z975,(R Z5466 u91 91),Z975,Z975⟩,⟨(R Z2055 u56 56),Z6863,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3575,Z7698,Z3575,Z3575⟩,(R (R (R Z4762 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4890 u12 12) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1347,Z5656,Z1347,Z1347⟩,⟨(R u127 (R u111 Z2437 111) 127),Z7060,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,Z3854⟩,⟨⟨(R u1 Z392 1),(R (R Z5104 u84 84) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1744,Z5812,Z1744,Z1744⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7303,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R Z4164 u84 84)⟩,⟨⟨Z758,Z5240,Z758,Z758⟩,⟨Z1905,Z6786,Z1905,Z1905⟩,⟨Z3378,Z7539,Z3378,Z3378⟩,Z4582⟩,⟨⟨(R (R Z1074 u81 81) u93 93),(R Z5497 u91 91),(R (R Z1074 u81 81) u93 93),(R (R Z1074 u81 81) u93 93)⟩,⟨(R (R Z2185 u105 105) u122 122),Z6893,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,⟨Z3639,(R Z7759 u104 104),Z3639,Z3639⟩,(R (R (R Z4800 u12 12) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4827 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1126 u94 94),(R Z5546 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2256,Z6932,Z2256,Z2256⟩,Z3710⟩,⟨⟨Z289,Z4932,Z289,Z289⟩,⟨Z1553,Z5683,Z1553,Z1553⟩,⟨(R u57 Z2521 57),(R Z7140 u104 104),(R u57 Z2521 57),(R u57 Z2521 57)⟩,(R (R (R Z3996 u12 12) u76 76) u93 93)⟩,⟨⟨Z599,(R Z5132 u84 84),Z599,Z599⟩,⟨Z1788,Z6717,Z1788,Z1788⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7378 u104 104),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R Z4322 u91 91)⟩,⟨⟨(R u1 Z817 1),Z5287,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1968,Z6818,Z1968,Z1968⟩,⟨Z3456,Z7588,Z3456,Z3456⟩,Z4680⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4845 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1163 71),(R Z5579 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2291 u76 76),Z6967,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3775⟩,⟨⟨(R u71 Z325 71),Z5000,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1649,Z5732,Z1649,Z1649⟩,⟨(R u116 Z2646 116),Z7207,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R (R Z4042 u12 12) u76 76)⟩,⟨⟨Z682,(R Z5158 u84 84),Z682,Z682⟩,⟨Z1823,Z6740,Z1823,Z1823⟩,⟨(R u116 Z3117 116),Z7461,(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4464⟩,⟨⟨Z926,(R Z5443 u91 91),Z926,Z926⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6842,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z3509,Z7633,Z3509,Z3509⟩,(R (R Z4747 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4872 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u120 Z1217 120),Z5617,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u126 Z2384 126),Z7009,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3818⟩,⟨⟨(R u7 Z341 7),(R Z5061 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1706 u105 105) u113 113),Z5772,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7272,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4124 u84 84)⟩,⟨⟨(R u7 Z719 7),(R Z5214 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u116 Z1864 116),Z6760,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z3339,Z7506,Z3339,Z3339⟩,Z4530⟩,⟨⟨Z982,(R Z5475 u91 91),Z982,Z982⟩,⟨(R u57 Z2095 57),Z6870,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3591,(R Z7713 u104 104),Z3591,Z3591⟩,(R (R (R Z4769 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4899 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1363 u25 25),Z5661,(R Z1363 u25 25),(R Z1363 u25 25)⟩,⟨(R u127 (R u111 Z2443 111) 127),Z7068,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,Z3862⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z5108 u84 84) u93 93),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1753,Z5823,Z1753,Z1753⟩,⟨(R u126 Z2816 126),Z7322,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4174 u84 84)⟩,⟨⟨(R Z780 u12 12),Z5249,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1920,Z6795,Z1920,Z1920⟩,⟨Z3385,Z7548,Z3385,Z3385⟩,Z4598⟩,⟨⟨Z1079,(R Z5519 u93 93),Z1079,Z1079⟩,⟨Z2198,Z6897,Z2198,Z2198⟩,⟨Z3645,(R Z7787 u104 104),Z3645,Z3645⟩,(R (R (R Z4804 u12 12) u76 76) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25641 ok25641)
