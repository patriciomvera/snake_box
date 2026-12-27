import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s27883 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15436177510) (lf 57349) (lf 57349)) (node (lf 7046750217) (lf 8634031075386093895708) (lf 7046750217) (lf 7046750217)) (node (lf 57730333810761) (lf 5460866824533992112136) (lf 57730333810761) (lf 57730333810761)) (node (lf 132507191877809) (lf 7305658338692754096160) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 109960827576452) (lf 918844284475113544) (lf 109960827576452) (lf 109960827576452)) (node (lf 12819243183) (lf 900822184887795764) (lf 12819243183) (lf 12819243183)) (node (lf 62127843418185) (lf 7969786148149640167432) (lf 62127843418185) (lf 62127843418185)) (node (lf 3195139) (lf 7969885249331675054128) (lf 3195139) (lf 3195139))) (node (node (lf 3422724115) (lf 109961632350236) (lf 3422724115) (lf 3422724115)) (node (lf 16711622839) (lf 7527172404258653405242) (lf 16711622839) (lf 16711622839)) (node (lf 1558295504352788506) (lf 747674510937079820) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375413)) (node (node (lf 2214846487) (lf 126458065109076) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 9150611993433217990732) (lf 14161600707) (lf 14161600707)) (node (lf 1071983720075411622) (lf 7674755343157132083220) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3375461))) (node (node (node (lf 1335429) (lf 1053928084040663068) (lf 1335429) (lf 1335429)) (node (lf 90068884532267570048622602) (lf 94563771777068) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7969930299079227113608) (lf 7969660047360073564168) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2007219) (lf 7305703376888051138596) (lf 2007219) (lf 2007219))) (node (node (lf 81000834017453136398098442) (lf 1080976070084001868) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 132503030833297) (lf 954875276826345524) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080978823225868432) (lf 891787499989942280) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3293453) (lf 936849884542795832) (lf 3293453) (lf 3293453))) (node (node (lf 10182981046450943836164) (lf 128654404042796) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 855787295844221082) (lf 1026922976333479994) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832771233) (lf 5682272796012252938260) (lf 14832771233) (lf 14832771233)) (lf 3309887)) (node (node (lf 2885984291) (lf 128658296356966) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 126450683035734) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584161893) (lf 828744801788035094) (lf 7584161893) (lf 7584161893)) (lf 3285391))) (node (node (node (lf 4630585349) (lf 9328869428) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 8855274919476792344620) (lf 24741897609229) (lf 24741897609229)) (node (lf 128656485138570) (lf 7010456377123196321800) (lf 128656485138570) (lf 128656485138570)) (node (lf 7986798647) (lf 6789167522324991524902) (lf 7986798647) (lf 7986798647))) (node (node (lf 81605370723245044590002182) (lf 125353654517846) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11363446580124630417428) (lf 136347495645236) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1531270608053633044) (lf 7010429357724455305228) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3277079) (lf 972885278631592004) (lf 3277079) (lf 3277079))) (node (node (lf 10134634630) (lf 109963377180726) (lf 10134634630) (lf 10134634630)) (node (lf 12819325103) (lf 8412670170690432434248) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 6272613642368306118676) (lf 1876069) (lf 1876069)) (lf 3195211)) (node (node (lf 6778363941) (lf 819740897712701468) (lf 6778363941) (lf 6778363941)) (node (lf 8412670172896167501956) (lf 9150666049822886068324) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407411765419) (lf 738675008263716890) (lf 131407411765419) (lf 131407411765419)) (lf 3187075))) (node (node (node (lf 73735) (lf 1116992771199516683) (lf 73735) (lf 73735)) (node (lf 846773498580123788) (lf 1026915279752052780) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121510062301381) (lf 738665112659066888) (lf 121510062301381) (lf 121510062301381)) (node (lf 136905708437688) (lf 7969885243834116915238) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5436088337) (lf 1080989264223535204) (lf 5436088337) (lf 5436088337)) (node (lf 105015642841239) (lf 7822338321638029361206) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 7453178237092054122508) (lf 1777753) (lf 1777753)) (lf 3293473)) (node (node (lf 1279039888305635340) (lf 116561655005256) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12685025441) (lf 8634103157169387765832) (lf 12685025441) (lf 12685025441)) (node (lf 57731273252903) (lf 7305676346494193844244) (lf 57731273252903) (lf 57731273252903)) (lf 3539285)) (node (node (lf 88859811120685952352403462) (lf 8412553052910864777244) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 1103472078994309146) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194287) (lf 7453313352777456877594) (lf 16175194287) (lf 16175194287)) (lf 13422878792)))) (node (node (node (node (lf 548869) (lf 16107266160) (lf 548869) (lf 548869)) (node (lf 7046897701) (lf 1080949679992782876) (lf 7046897701) (lf 7046897701)) (node (lf 99135754527527676485877828) (lf 6124949611188743929864) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132507124760752) (lf 891800694129475616) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 352267) (lf 109960491647048) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 102260621656116) (lf 16040452267) (lf 16040452267)) (node (lf 12396716465226540187664) (lf 7674674271766769500168) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3350935) (lf 1071953475720249392) (lf 3350935) (lf 3350935))) (node (node (lf 10403094675) (lf 10469720092) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 8412616119798322495546) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810589) (lf 765688909446594572) (lf 1810589) (lf 1810589)) (lf 3506485)) (node (node (lf 4228112407) (lf 737366) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 9150666036628746534988) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 5903651740395191353366) (lf 62129454243941) (lf 62129454243941)) (lf 3506533))) (node (node (node (lf 1335431) (lf 1116978478823964700) (lf 1335431) (lf 1335431)) (node (lf 102815948431523) (lf 1116987273641361452) (lf 102815948431523) (lf 102815948431523)) (node (lf 972891882211803272) (lf 6124994647185017716744) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1859795) (lf 8781442902787499622436) (lf 1859795) (lf 1859795))) (node (node (lf 112711552868493) (lf 116557292978260) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691421747) (lf 1080976068271767604) (lf 3691421747) (lf 3691421747)) (node (lf 5704933395) (lf 7969930263337716285448) (lf 5704933395) (lf 5704933395)) (node (lf 3244303) (lf 882809987549134910) (lf 3244303) (lf 3244303))) (node (node (lf 117108525670533) (lf 12482723892) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548475) (lf 8855473085556978401338) (lf 1548475) (lf 1548475)) (node (lf 6913040483) (lf 6125012668180596998164) (lf 6913040483) (lf 6913040483)) (lf 3195205)) (node (node (lf 12013838499) (lf 136355146301546) (lf 12013838499) (lf 12013838499)) (node (lf 112713432342661) (lf 1053967664244621398) (lf 112713432342661) (lf 112713432342661)) (node (lf 66528037642313) (lf 936831192845123606) (lf 66528037642313) (lf 66528037642313)) (lf 3391859))) (node (node (node (lf 4630683653) (lf 128652189450292) (lf 4630683653) (lf 4630683653)) (node (lf 1351104630041640972) (lf 900814489514475564) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 42336231399437) (lf 6051252706886319079432) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130743) (lf 792724800862027814) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433739) (lf 136347495612427) (lf 1433739) (lf 1433739)) (node (lf 34638441930791) (lf 1117024657037197364) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311307415701) (lf 7674512144379207122956) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244315) (lf 972886378143219782) (lf 3244315) (lf 3244315))) (node (node (lf 85231410240267290920763402) (lf 131953610063926) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564847) (lf 9150539933640156676168) (lf 1564847) (lf 1564847)) (node (lf 1603338648727339044) (lf 7305631310497920057364) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3457357)) (node (node (lf 125905692565667) (lf 954848888547082268) (lf 125905692565667) (lf 125905692565667)) (node (lf 98530627489893313900199942) (lf 1103489669972656136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130857655943338) (lf 7305658335394219212826) (lf 130857655943338) (lf 130857655943338)) (lf 1105931))) (node (node (node (lf 1122439) (lf 954865381221548043) (lf 1122439) (lf 1122439)) (node (lf 3288719403) (lf 1080958476085837868) (lf 3288719403) (lf 3288719403)) (node (lf 8117504253868195217548) (lf 6789149491433807593480) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007261) (lf 792726999885283370) (lf 2007261) (lf 2007261))) (node (node (lf 11879456909) (lf 1080990363735162982) (lf 11879456909) (lf 11879456909)) (node (lf 135801968320663) (lf 8486457137089800208438) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426865737) (lf 6272613637970259607564) (lf 66526426865737) (lf 66526426865737)) (lf 3309863)) (node (node (lf 121506840682651) (lf 126457259802696) (lf 121506840682651) (lf 121506840682651)) (node (lf 104466222547104) (lf 8855473093253559795784) (lf 104466222547104) (lf 104466222547104)) (node (lf 108203214782563847118798918) (lf 792714905257377812) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178841)) (node (node (lf 1035927981061849222) (lf 900805693153017884) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852103) (lf 1103490771363348516) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911023) (lf 7305766421785276301338) (lf 16040911023) (lf 16040911023)) (lf 14228185172)))) (node (node (node (node (lf 548875) (lf 85771235524636) (lf 548875) (lf 548875)) (node (lf 7046832137) (lf 8855464061865049227292) (lf 7046832137) (lf 7046832137)) (node (lf 119311039013063) (lf 7969624018563054534664) (lf 119311039013063) (lf 119311039013063)) (node (lf 974899) (lf 7305658340891777351716) (lf 974899) (lf 974899))) (node (node (lf 1400971) (lf 1080973871060746312) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 918844280247222324) (lf 1450033) (lf 1450033)) (node (lf 114912724066449) (lf 7969849198544423469064) (lf 114912724066449) (lf 114912724066449)) (node (lf 3211529) (lf 882806689014251576) (lf 3211529) (lf 3211529))) (node (node (lf 12013723795) (lf 131951865233436) (lf 12013723795) (lf 12013723795)) (node (lf 1414162721943142426) (lf 9150485882748046737466) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1810649) (lf 828739304229896204) (lf 1810649) (lf 1810649)) (lf 3391803)) (node (node (lf 1297054836638056464) (lf 16107044950) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 55531042086981) (lf 1080980466318360660) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642343) (lf 7010456384819777716246) (lf 66528037642343) (lf 66528037642343)) (lf 3457383))) (node (node (node (lf 1597579) (lf 1080958477897957420) (lf 1597579) (lf 1597579)) (node (lf 6862972516324592599178) (lf 819749695953223724) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 50032947060803) (lf 7969669054559328321544) (lf 50032947060803) (lf 50032947060803)) (node (lf 2040053) (lf 7305793448880598712356) (lf 2040053) (lf 2040053))) (node (node (lf 7527046280383705464964) (lf 1035944471856726100) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550856883) (lf 1035944469373550644) (lf 12550856883) (lf 12550856883)) (node (lf 14295916739) (lf 5534689831825006821388) (lf 14295916739) (lf 14295916739)) (node (lf 3178773) (lf 7674737355146901635140) (lf 3178773) (lf 3178773))) (node (node (lf 116558232961156) (lf 704564) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548445) (lf 918844281186779208) (lf 1548445) (lf 1548445)) (node (lf 15772459235) (lf 7010456383720266088468) (lf 15772459235) (lf 15772459235)) (lf 3162439)) (node (node (lf 15235080355) (lf 7379472334386467536924) (lf 15235080355) (lf 15235080355)) (node (lf 125908377247941) (lf 1080992560946430038) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925227) (lf 6789122479731647971354) (lf 1925227) (lf 1925227)) (lf 3539315))) (node (node (node (lf 13221568645) (lf 136347495333899) (lf 13221568645) (lf 13221568645)) (node (lf 103915460059301) (lf 8855337969871575646252) (lf 103915460059301) (lf 103915460059301)) (node (lf 1495237412451287052) (lf 720650714149552136) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2039929) (lf 7453313359374526644262) (lf 2039929) (lf 2039929))) (node (node (lf 1140957193) (lf 128652189450330) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855654) (lf 7527172402059630149686) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9002984002601856041108) (lf 5682272791614206427148) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3391773)) (node (node (lf 837755303000948874) (lf 12482953274) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12819292335) (lf 1053952271081717832) (lf 12819292335) (lf 12819292335)) (node (lf 134155788370116) (lf 720657311219318804) (lf 134155788370116) (lf 134155788370116)) (lf 3244369)) (node (node (lf 1026915284114751620) (lf 1116978477548339228) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821735768159698950) (lf 1103463281961631756) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856929895) (lf 6789167515727921758234) (lf 62129856929895) (lf 62129856929895)) (lf 10469212171))) (node (node (node (lf 1122313) (lf 102263910252602) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 8855491092258906521644) (lf 3154468903) (lf 3154468903)) (node (lf 990906280989720716) (lf 7674593206973476683784) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2023663) (lf 1071950177185366058) (lf 2023663) (lf 2023663))) (node (node (lf 14026940553) (lf 1117021358502264843) (lf 14026940553) (lf 14026940553)) (node (lf 9076626847213796245654) (lf 1026920777310191670) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368585) (lf 7305631306099873546252) (lf 14564368585) (lf 14564368585)) (lf 3309867)) (node (node (lf 103914654638221) (lf 116561923440716) (lf 103914654638221) (lf 103914654638221)) (node (lf 4765294659) (lf 9150666034429723279432) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526567) (lf 855765300040679444) (lf 131407143526567) (lf 131407143526567)) (lf 3359067)) (node (node (lf 3825524773) (lf 8633977032190565351452) (lf 3825524773) (lf 3825524773)) (node (lf 48933166964745) (lf 1103490772705525816) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856913489) (lf 882790196339834906) (lf 62129856913489) (lf 62129856913489)) (lf 1138774)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848892238331932) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 25841543503907) (lf 837764092583641132) (lf 25841543503907) (lf 25841543503907)) (node (lf 114912455598217) (lf 6051198663690790535176) (lf 114912455598217) (lf 114912455598217)) (node (lf 1666396739890462770) (lf 7453250307880231714852) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 42334217805837) (lf 112159514902604) (lf 42334217805837) (lf 42334217805837)) (node (lf 132503030849709) (lf 1026930672914726964) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948553) (lf 882780300735184904) (lf 16174948553) (lf 16174948553)) (node (lf 3178765) (lf 8781541992974418231352) (lf 3178765) (lf 3178765))) (node (node (lf 7748434236364146507923) (lf 109962706092076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276699) (lf 8412670162993851039802) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777825) (lf 7674737324360576057356) (lf 1777825) (lf 1777825)) (lf 3522875)) (node (node (lf 10805813393) (lf 16643981402) (lf 10805813393) (lf 10805813393)) (node (lf 97926681115943860034904068) (lf 8855464092651374805076) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 8121032807) (lf 693636812966674454) (lf 8121032807) (lf 8121032807)) (lf 3457387))) (node (node (node (lf 7158066364012550996100) (lf 112159514787892) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 7379535393577343860780) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129206375243971) (lf 6125012661583527231496) (lf 129206375243971) (lf 129206375243971)) (node (lf 8121147495) (lf 891802893152731172) (lf 8121147495) (lf 8121147495))) (node (node (lf 385041) (lf 1080980468130512980) (lf 385041) (lf 385041)) (node (lf 12550824083) (lf 126450683002932) (lf 12550824083) (lf 12550824083)) (node (lf 46734814781461) (lf 6124985642184786214924) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326229) (lf 909834883848290372) (lf 3326229) (lf 3326229))) (node (node (lf 10256777031044682629126) (lf 15704342580) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1432179320012783646) (lf 8855355999663247949896) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 15504007363) (lf 7674539170375017906196) (lf 15504007363) (lf 15504007363)) (lf 3293511)) (node (node (lf 1351717) (lf 774704903854850076) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 8855473108646722584676) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1630363545428901930) (lf 7453205266386399789082) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3449251))) (node (node (node (lf 11074183301) (lf 1026920777309929483) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511117) (lf 8412670155297269645356) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 6789140484234552836104) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500640313) (lf 8781478932684030279718) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214731785) (lf 136348770959450) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957927) (lf 8486403093894271664182) (lf 101717107957927) (lf 101717107957927)) (node (lf 47834326425623) (lf 6789095450437302304780) (lf 47834326425623) (lf 47834326425623)) (lf 3178785)) (node (node (lf 18143888236557) (lf 128655343566906) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819308705) (lf 1053952271081750600) (lf 12819308705) (lf 12819308705)) (node (lf 1892455) (lf 7969732111551181389844) (lf 1892455) (lf 1892455)) (lf 3391829)) (node (node (lf 3154436131) (lf 819740899860201500) (lf 3154436131) (lf 3154436131)) (node (lf 1035937878814244998) (lf 1103472078591655956) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507192090855) (lf 7969786158045244817434) (lf 132507192090855) (lf 132507192090855)) (lf 1138740))) (node (node (node (lf 900799099506311300) (lf 1080966172666970123) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468967) (lf 100061329932340) (lf 7449468967) (lf 7449468967)) (node (lf 5302214727) (lf 7305676339897124077576) (lf 5302214727) (lf 5302214727)) (node (lf 16510730430) (lf 7674728336952530599984) (lf 16510730430) (lf 16510730430))) (node (node (lf 7674638256168252833928) (lf 94568469331996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825655861) (lf 8486529194683838267446) (lf 3825655861) (lf 3825655861)) (node (lf 136354006204616) (lf 7969732107153134878732) (lf 136354006204616) (lf 136354006204616)) (lf 3506477)) (node (node (lf 8117414157133615939732) (lf 136353133035596) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13624713411) (lf 1080976068271849548) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 7453376399873705295892) (lf 131407143297191) (lf 131407143297191)) (lf 3490139)) (node (node (lf 3288653833) (lf 8855355975473992138780) (lf 3288653833) (lf 3288653833)) (node (lf 44535120437257) (lf 134703462809670) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584161873) (lf 936833391868379162) (lf 7584161873) (lf 7584161873)) (lf 15301927012))))) (node (node (node (node (node (lf 90117) (lf 15704612970) (lf 90117) (lf 90117)) (node (lf 3288637449) (lf 8855392004271011168284) (lf 3288637449) (lf 3288637449)) (node (lf 48933703852041) (lf 5682227753418909384712) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175186128) (lf 7674593220167616217120) (lf 16175186128) (lf 16175186128))) (node (node (lf 1138699) (lf 954873077803057159) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 918836583665713204) (lf 16040468655) (lf 16040468655)) (node (lf 44535388905489) (lf 792708308187611144) (lf 44535388905489) (lf 44535388905489)) (node (lf 3227907) (lf 891809490222497840) (lf 3227907) (lf 3227907))) (node (node (lf 5570207763) (lf 112160655638556) (lf 5570207763) (lf 5570207763)) (node (lf 16644513974) (lf 7822320309438543102010) (lf 16644513974) (lf 16644513974)) (node (lf 1558295504352788506) (lf 6789167508031340363788) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3391797)) (node (node (lf 4228128799) (lf 128657088397396) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 8855473095452583051340) (lf 15235342531) (lf 15235342531)) (node (lf 1108012517094375590) (lf 909808495569223700) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391845))) (node (node (node (lf 1597573) (lf 1080949679992307723) (lf 1597573) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 94564040212524) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 936859236700815496) (lf 666607518621007880) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023651) (lf 7453277329477995986980) (lf 2023651) (lf 2023651))) (node (node (lf 112709673787525) (lf 1117004865827602443) (lf 112709673787525) (lf 112709673787525)) (node (lf 16174686353) (lf 112155958018100) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 8781541966586139164680) (lf 1728595) (lf 1728595)) (node (lf 3326221) (lf 972878681561825336) (lf 3326221) (lf 3326221))) (node (node (lf 10182981059645083369476) (lf 131952938975276) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 855787295844155546) (lf 8486529196882861523002) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564335777) (lf 5903633724897170210836) (lf 14564335777) (lf 14564335777)) (lf 3350935)) (node (node (lf 2886000675) (lf 131956831289446) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 131948912263254) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500738633) (lf 855766399552307222) (lf 66527500738633) (lf 66527500738633)) (lf 3309935))) (node (node (node (lf 1409392645) (lf 125351036878859) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 7527172396562072010796) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 7305604282303086018568) (lf 1679437) (lf 1679437)) (node (lf 7986667575) (lf 6789194543922755797030) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187979) (lf 126452897726550) (lf 1187979) (lf 1187979)) (node (lf 1387137825643986964) (lf 1080989262411497524) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522401300) (lf 7231790286609372577804) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293463) (lf 1071964470836527172) (lf 3293463) (lf 3293463))) (node (node (lf 12215050374) (lf 116560447045686) (lf 12215050374) (lf 12215050374)) (node (lf 1564859) (lf 8486457146985404858440) (lf 1564859) (lf 1564859)) (node (lf 57731139264581) (lf 6789122476433113088020) (lf 57731139264581) (lf 57731139264581)) (lf 3244363)) (node (node (lf 6778429477) (lf 837755296490618908) (lf 6778429477) (lf 6778429477)) (node (lf 1630279) (lf 8855491124144743727206) (lf 1630279) (lf 1630279)) (node (lf 129207851638955) (lf 6272640667264605274138) (lf 129207851638955) (lf 129207851638955)) (lf 3219847))) (node (node (node (lf 188423) (lf 1116992772475125814) (lf 188423) (lf 188423)) (node (lf 846771849111306380) (lf 1035922479141011500) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724033677) (lf 8781388844198808289288) (lf 114912724033677) (lf 114912724033677)) (node (lf 1121531563521802424) (lf 891803992664358950) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5436219409) (lf 1117018059967332363) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 8855355989767643299894) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603593) (lf 7674539165976971395084) (lf 48934106603593) (lf 48934106603593)) (lf 3326241)) (node (node (lf 1279038238836817932) (lf 13422477384) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12416589985) (lf 8855464086054305038408) (lf 12416589985) (lf 12416589985)) (node (lf 61029808365639) (lf 7453250299084138692628) (lf 61029808365639) (lf 61029808365639)) (lf 3359063)) (node (node (lf 127005875298467) (lf 8855274910680699322396) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964805) (lf 1103490770692259866) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943847) (lf 7674674281662374150170) (lf 16040943847) (lf 16040943847)) (lf 13422911560)))) (node (node (node (node (lf 155655) (lf 16643981319) (lf 155655) (lf 155655)) (node (lf 7046733833) (lf 1026906483659063324) (lf 7046733833) (lf 7046733833)) (node (lf 114912455614661) (lf 6272523563778688778248) (lf 114912455614661) (lf 114912455614661)) (node (lf 16174940336) (lf 972865487422292000) (lf 16174940336) (lf 16174940336))) (node (node (lf 614411) (lf 1026930675532202056) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 1026922976333217844) (lf 12819226791) (lf 12819226791)) (node (lf 12396716465226405969936) (lf 7969822176946659196936) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 3514795) (lf 7969849224932702535736) (lf 3514795) (lf 3514795))) (node (node (lf 12013707411) (lf 125354795368476) (lf 12013707411) (lf 12013707411)) (node (lf 32439015923739) (lf 8486403096093294919738) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832804045) (lf 7969786150348663422988) (lf 14832804045) (lf 14832804045)) (lf 3522869)) (node (node (lf 1318945) (lf 15301640278) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 1026937269984608340) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755045) (lf 6125012669280108625942) (lf 66527500755045) (lf 66527500755045)) (lf 3539301))) (node (node (node (lf 1597575) (lf 900814492802809900) (lf 1597575) (lf 1597575)) (node (lf 129205167038635) (lf 6863008545114027376684) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 6789077433839769534472) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 7453313358275015016484) (lf 1859763) (lf 1859763))) (node (node (lf 112711552966797) (lf 1026937272333533268) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959857203) (lf 116554004594740) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 936823496263729160) (lf 6107619411) (lf 6107619411)) (node (lf 3260687) (lf 7674737351848366751806) (lf 3260687) (lf 3260687))) (node (node (lf 85771907383428) (lf 13422362676) (lf 85771907383428) (lf 85771907383428)) (node (lf 12685107373) (lf 8855491099955487916090) (lf 12685107373) (lf 12685107373)) (node (lf 7181475939) (lf 6272586620770541846548) (lf 7181475939) (lf 7181475939)) (lf 3227973)) (node (node (lf 15235063971) (lf 136355548954736) (lf 15235063971) (lf 15235063971)) (node (lf 125908377215173) (lf 1080989262411497558) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121098345) (lf 972859989864153110) (lf 8121098345) (lf 8121098345)) (lf 3424627))) (node (node (node (lf 9463472261) (lf 131948911951879) (lf 9463472261) (lf 9463472261)) (node (lf 1351106279510409228) (lf 8412616112101741101100) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 44535388872717) (lf 6125039683181291503624) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023655) (lf 7010591501604692099110) (lf 2023655) (lf 2023655))) (node (node (lf 1433735) (lf 136348770959446) (lf 1433735) (lf 1433735)) (node (lf 34638441930775) (lf 7379535399074901999670) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510330671253) (lf 7969660049559096819724) (lf 121510330671253) (lf 121510330671253)) (node (lf 3277083) (lf 972891875701358672) (lf 3277083) (lf 3277083))) (node (node (lf 102814874558611) (lf 136351656640566) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911309487) (lf 109957203279944) (lf 105015911309487) (lf 105015911309487)) (node (lf 1603336999258325028) (lf 7453205263087864905748) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3490125)) (node (node (lf 125905692565637) (lf 85767678754844) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 1103490769484300296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129207784521898) (lf 7453232287984164061210) (lf 129207784521898) (lf 129207784521898)) (lf 85771235328007))) (node (node (node (lf 1237127) (lf 954865384912748602) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 8855464070661142249516) (lf 3288719399) (lf 3288719399)) (node (lf 936861435992506508) (lf 7010510420318724866056) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007229) (lf 7453313361573549899818) (lf 2007229) (lf 2007229))) (node (node (lf 14026940557) (lf 1117019160754192486) (lf 14026940557) (lf 14026940557)) (node (lf 7010591510958326464662) (lf 8634031089679745056822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549287205854937160) (lf 6789122472035066576908) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3457321)) (node (node (lf 103914386186389) (lf 128656283091016) (lf 103914386186389) (lf 103914386186389)) (node (lf 104465954111648) (lf 9150620998433449492552) (lf 104465954111648) (lf 104465954111648)) (node (lf 108203214782563847118798886) (lf 7305739396888977145876) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227993)) (node (node (lf 1035927981531652230) (lf 900805693421453340) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729796874311) (lf 134701181108260) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080995317913796782) (lf 7453340374375221149722) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 14227767307)))) (node (node (node (node (lf 286739) (lf 819740903416971292) (lf 286739) (lf 286739)) (node (lf 7046897673) (lf 8855473069064303984668) (lf 7046897673) (lf 7046897673)) (node (lf 114912455614601) (lf 630578721601978376) (lf 114912455614601) (lf 114912455614601)) (node (lf 811091) (lf 7969741127546529169444) (lf 811091) (lf 811091))) (node (node (lf 1663115) (lf 1117002666804314123) (lf 1663115) (lf 1663115)) (node (lf 7583703085) (lf 954873077803057204) (lf 7583703085) (lf 7583703085)) (node (lf 16174948557) (lf 7305793433487435923464) (lf 16174948557) (lf 16174948557)) (node (lf 3227913) (lf 7674737348549831868472) (lf 3227913) (lf 3227913))) (node (node (lf 14161207443) (lf 136349911810076) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559963) (lf 7822338323837052616762) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810641) (lf 7305793435686459179020) (lf 1810641) (lf 1810641)) (lf 3440955)) (node (node (lf 158331889238032) (lf 16643981398) (lf 158331889238032) (lf 158331889238032)) (node (lf 97926090784102505085681668) (lf 1117009263874195540) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243913) (lf 7305604289999667413014) (lf 62129454243913) (lf 62129454243913)) (lf 3359083))) (node (node (node (lf 1335443) (lf 1116987273641295883) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 819749696221659180) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 58829979623499) (lf 675614717875765256) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007269) (lf 7674728330355460833316) (lf 2007269) (lf 2007269))) (node (node (lf 7527046286980976582794) (lf 1053958870097805396) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282388643) (lf 1080980466318344244) (lf 12282388643) (lf 12282388643)) (node (lf 14295916691) (lf 5682263784414951669772) (lf 14295916691) (lf 14295916691)) (node (lf 3195157) (lf 7969885260326791331908) (lf 3195157) (lf 3195157))) (node (node (lf 954848892909928580) (lf 737332) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12684992669) (lf 8412634141893413404744) (lf 12684992669) (lf 12684992669)) (node (lf 15369789635) (lf 7231817312605183361044) (lf 15369789635) (lf 15369789635)) (lf 3211591)) (node (node (lf 12013887651) (lf 7527046286976412385308) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311429) (lf 1080989262411497562) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076604459) (lf 7010483408616565243930) (lf 61030076604459) (lf 61030076604459)) (lf 3252619))) (node (node (node (lf 10000375941) (lf 136348770959412) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 9150485875051465343020) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495239061920055308) (lf 6125057697579801018376) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8121032793) (lf 7674674288259443916838) (lf 8121032793) (lf 8121032793))) (node (node (lf 2214731789) (lf 131948912263179) (lf 2214731789) (lf 2214731789)) (node (lf 93696104730989123407855638) (lf 7822320307239519846454) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 6051225687487578062860) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3440925)) (node (node (lf 102264984453258) (lf 12482986042) (lf 102264984453258) (lf 102264984453258)) (node (lf 12819341497) (lf 1080973869248593992) (lf 12819341497) (lf 12819341497)) (node (lf 134155788370084) (lf 6493992585651732906004) (lf 134155788370084) (lf 134155788370084)) (lf 3293521)) (node (node (lf 125355399856260) (lf 6863008536317934354460) (lf 125355399856260) (lf 125355399856260)) (node (lf 127007083520195) (lf 1103492968776024076) (lf 127007083520195) (lf 127007083520195)) (node (lf 110620845065368920025317422) (lf 7453250302382673575962) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 10470121500))) (node (node (node (lf 4899086345) (lf 1026922976333217803) (lf 4899086345) (lf 4899086345)) (node (lf 4228243499) (lf 837769590141796404) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 7969741112153366380552) (lf 5436465227) (lf 5436465227)) (node (lf 16577847487) (lf 828759095439196208) (lf 16577847487) (lf 16577847487))) (node (node (lf 11879587985) (lf 1117021359777448042) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651826838) (lf 1080963973643943990) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885013) (lf 7453205258689818394636) (lf 16711885013) (lf 16711885013)) (lf 3375405)) (node (node (lf 121506840682637) (lf 13690912844) (lf 121506840682637) (lf 121506840682637)) (node (lf 5033730115) (lf 954875277229064268) (lf 5033730115) (lf 5033730115)) (node (lf 127008828350631) (lf 7453367392674450538516) (lf 127008828350631) (lf 127008828350631)) (lf 3391835)) (node (node (lf 2617548809) (lf 8855337961075482624028) (lf 2617548809) (lf 2617548809)) (node (lf 57729259986953) (lf 134702523285560) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856913457) (lf 7674737332057157451802) (lf 62129856913457) (lf 62129856913457)) (lf 1106010)))) (node (node (node (node (lf 1106053) (lf 85771235835932) (lf 1106053) (lf 1106053)) (node (lf 58827831877675) (lf 900814488306352172) (lf 58827831877675) (lf 58827831877675)) (node (lf 119310502109321) (lf 7231790284410349322248) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023669) (lf 7969759141945038684196) (lf 2023669) (lf 2023669))) (node (node (lf 80999653353768227677749252) (lf 1026932871938015243) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174686383) (lf 1035937872303685684) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 7453376393276635529224) (lf 14027399313) (lf 14027399313)) (node (lf 3195149) (lf 7969903268128231079992) (lf 3195149) (lf 3195149))) (node (node (lf 1220629) (lf 116559775957036) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 8855392020763685584954) (lf 105015911211163) (lf 105015911211163)) (node (lf 1712289) (lf 891789699013197836) (lf 1712289) (lf 1712289)) (lf 3211583)) (node (node (lf 1319069) (lf 128658162139236) (lf 1319069) (lf 1319069)) (node (lf 117111478853827) (lf 8855473099850629562452) (lf 117111478853827) (lf 117111478853827)) (node (lf 7047274569) (lf 6789149499130388987926) (lf 7047274569) (lf 7047274569)) (lf 3506539))) (node (node (node (lf 872488965) (lf 116553870114827) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 7527109346167288709164) (lf 1417261) (lf 1417261)) (node (lf 112163810721930) (lf 6272586614173472079880) (lf 112163810721930) (lf 112163810721930)) (node (lf 8121147479) (lf 936838889426518052) (lf 8121147479) (lf 8121147479))) (node (node (lf 385055) (lf 1117009263874179083) (lf 385055) (lf 385055)) (node (lf 837769598262853778) (lf 131948912230452) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48933972254741) (lf 6272559594774731063308) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162391) (lf 8781560013969997512772) (lf 3162391) (lf 3162391))) (node (node (lf 10256777044238822162438) (lf 16107044916) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1432179319744348190) (lf 9150503904843137646664) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15504007331) (lf 7969687075554907602964) (lf 15504007331) (lf 15504007331)) (lf 3342663)) (node (node (lf 55528357404707) (lf 8412490002516081475612) (lf 55528357404707) (lf 55528357404707)) (node (lf 8412634141899923931268) (lf 9150621013826612281444) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1630361895557480490) (lf 7674566195271317061658) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3473785))) (node (node (node (lf 13221666949) (lf 1053942377691824182) (lf 13221666949) (lf 13221666949)) (node (lf 103915460010125) (lf 8486457131592242069548) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849541) (lf 7305649318299359805448) (lf 121509793849541) (lf 121509793849541)) (node (lf 13872496543862660726840) (lf 855775195645329446) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 3288473609) (lf 1035953267949748324) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091751) (lf 8633977046484216512566) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104419557713788998) (lf 7010456379322219577356) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3211553)) (node (node (lf 15944730714125) (lf 131953878499386) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819243169) (lf 1080973869248626760) (lf 12819243169) (lf 12819243169)) (node (lf 65428391796839) (lf 738671709728833556) (lf 65428391796839) (lf 65428391796839)) (lf 3424597)) (node (node (lf 3691307043) (lf 8486322014807327686684) (lf 3691307043) (lf 3691307043)) (node (lf 126457260597382) (lf 1103483073708097556) (lf 126457260597382) (lf 126457260597382)) (node (lf 16175194347) (lf 7010591495007622332442) (lf 16175194347) (lf 16175194347)) (lf 12214919222))) (node (node (node (lf 900799099506311300) (lf 1080966174479351866) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449600047) (lf 1026920777309929524) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 765686710423339016) (lf 7449731147) (lf 7449731147)) (node (lf 991345) (lf 7969876242132420296752) (lf 991345) (lf 991345))) (node (node (lf 1204243) (lf 10469408796) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 8855464076158700388406) (lf 66524279136309) (lf 66524279136309)) (node (lf 190221619183690) (lf 738667311682322444) (lf 190221619183690) (lf 190221619183690)) (lf 3522861)) (node (node (lf 8117414157133615939724) (lf 14227783764) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14161584323) (lf 1080976068271882316) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 7674737328758622568468) (lf 135805189808295) (lf 135805189808295)) (lf 3539291)) (node (node (lf 7046832167) (lf 954848888681562140) (lf 7046832167) (lf 7046832167)) (node (lf 57730333745221) (lf 134703731245130) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584161841) (lf 972862188887408666) (lf 7584161841) (lf 7584161841)) (lf 15301959780))))) (node (node (node (node (node (lf 155653) (lf 16107044871) (lf 155653) (lf 155653)) (node (lf 7046832165) (lf 85767947468828) (lf 7046832165) (lf 7046832165)) (node (lf 57729796874249) (lf 5903588682303826657288) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175186096) (lf 7969822190140798730272) (lf 16175186096) (lf 16175186096))) (node (node (lf 106507) (lf 954873081494143048) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 954865381221548084) (lf 11745452199) (lf 11745452199)) (node (lf 12396576851988690042896) (lf 8781442887394336833544) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3260675) (lf 936845486496284720) (lf 3260675) (lf 3260675))) (node (node (lf 1812127763) (lf 116558702215196) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 900822185827434554) (lf 1531963) (lf 1531963)) (node (lf 1810645) (lf 7453250294686092181516) (lf 1810645) (lf 1810645)) (lf 3424565)) (node (node (lf 2080595991) (lf 131955623329876) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 9150621000632472748108) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720617126) (lf 936830093333495828) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3424613))) (node (node (node (lf 1138823) (lf 1080949681804935196) (lf 1138823) (lf 1138823)) (node (lf 102816082665643) (lf 1026915279751774252) (lf 102816082665643) (lf 102816082665643)) (node (lf 972888033719779464) (lf 5682272789415183171592) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023635) (lf 7969786163542802956324) (lf 2023635) (lf 2023635))) (node (node (lf 95118293082253) (lf 1117004867103031372) (lf 95118293082253) (lf 95118293082253)) (node (lf 1080961229026328720) (lf 1026932871938015284) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5839167571) (lf 7969903241739952013320) (lf 5839167571) (lf 5839167571)) (node (lf 3162383) (lf 8781623057767711047736) (lf 3162383) (lf 3162383))) (node (node (lf 10182981059645553156100) (lf 136350985551916) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 846779546229620890) (lf 8634103149472806371386) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 120960776274080) (lf 7305586274501646270484) (lf 120960776274080) (lf 120960776274080)) (lf 3547567)) (node (node (lf 11208532131) (lf 136354877866086) (lf 11208532131) (lf 11208532131)) (node (lf 117111747322053) (lf 136347495645270) (lf 117111747322053) (lf 117111747322053)) (node (lf 8121032805) (lf 7674737329858134196246) (lf 8121032805) (lf 8121032805)) (lf 3482023))) (node (node (node (lf 2483134469) (lf 125353654517812) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510458404) (lf 7822320301741961707564) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535388921925) (lf 7969687068957837836296) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040055) (lf 7305703377987562766374) (lf 2040055) (lf 2040055))) (node (node (lf 1187975) (lf 131950455947350) (lf 1187975) (lf 1187975)) (node (lf 1387139475112755220) (lf 1117018059967332404) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 119311307530437) (lf 7305577262904345001996) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326231) (lf 7969930297422576746566) (lf 3326231) (lf 3326231))) (node (node (lf 1269787) (lf 12214517814) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 8634031099575349706824) (lf 12819292335) (lf 12819292335)) (node (lf 57731139018789) (lf 7010483405318030360596) (lf 57731139018789) (lf 57731139018789)) (lf 3375437)) (node (node (lf 55528894341157) (lf 900805692213329948) (lf 55528894341157) (lf 55528894341157)) (node (lf 47834058006599) (lf 9150666050922397696102) (lf 47834058006599) (lf 47834058006599)) (node (lf 130857656139978) (lf 6789149501329412243482) (lf 130857656139978) (lf 130857656139978)) (lf 3416479))) (node (node (node (lf 319495) (lf 900822189384204346) (lf 319495) (lf 319495)) (node (lf 846773498580074636) (lf 1053936877918928940) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793800333) (lf 6272640657369000624136) (lf 121509793800333) (lf 121509793800333)) (node (lf 1121531563521802424) (lf 972868785957175334) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 9731940489) (lf 1117018061242564708) (lf 9731940489) (lf 9731940489)) (node (lf 135802505322663) (lf 954863182332723254) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426882133) (lf 7969687071156861091852) (lf 66526426882133) (lf 66526426882133)) (lf 3227943)) (node (node (lf 1279039888305586188) (lf 13422510152) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 104466222612656) (lf 9150611991234194735176) (lf 104466222612656) (lf 104466222612656)) (node (lf 65428391780423) (lf 7453277320681902964756) (lf 65428391780423) (lf 65428391780423)) (lf 3424599)) (node (node (lf 819750800901554310) (lf 7527172387765978988572) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259987013) (lf 1103475378200330276) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407411994799) (lf 7969822186842263846938) (lf 131407411994799) (lf 131407411994799)) (lf 13691314252)))) (node (node (node (node (lf 155659) (lf 16644104312) (lf 155659) (lf 155659)) (node (lf 3825606665) (lf 1080949679992815644) (lf 3825606665) (lf 3825606665)) (node (lf 119310502125765) (lf 7231754255613330292744) (lf 119310502125765) (lf 119310502125765)) (node (lf 974947) (lf 6494001601647080685604) (lf 974947) (lf 974947))) (node (node (lf 1155211) (lf 1035937874786959432) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 1080966172666970164) (lf 16040452263) (lf 16040452263)) (node (lf 14027432137) (lf 828737105206640648) (lf 14027432137) (lf 14027432137)) (node (lf 3383707) (lf 855785091249979448) (lf 3383707) (lf 3383707))) (node (node (lf 14161191059) (lf 126454307012636) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814629418) (lf 8633977048683239768122) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832803997) (lf 792710507210866700) (lf 14832803997) (lf 14832803997)) (lf 3359031)) (node (node (lf 1297054836638056464) (lf 15435874390) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 55530505183301) (lf 1035944469373567060) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273498697) (lf 6272586621870053474326) (lf 57731273498697) (lf 57731273498697)) (lf 3359079))) (node (node (node (lf 1204363) (lf 1053936877918584843) (lf 1204363) (lf 1204363)) (node (lf 129205167055019) (lf 7379517379178834346028) (lf 129205167055019) (lf 129205167055019)) (node (lf 50033081294923) (lf 7305586267904576503816) (lf 50033081294923) (lf 50033081294923)) (node (lf 1728691) (lf 828752498369429540) (lf 1728691) (lf 1728691))) (node (node (lf 6346382602072256233604) (lf 1026937269984591883) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3557187619) (lf 116554273030196) (lf 3557187619) (lf 3557187619)) (node (lf 5839151171) (lf 972852293282758664) (lf 5839151171) (lf 5839151171)) (node (lf 3293455) (lf 891817186803892286) (lf 3293455) (lf 3293455))) (node (node (lf 954848892909928580) (lf 13690830900) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12685107357) (lf 7822338331533634011208) (lf 12685107357) (lf 12685107357)) (node (lf 7181492323) (lf 6493947549655459119124) (lf 7181492323) (lf 7181492323)) (lf 3260741)) (node (node (lf 11476983971) (lf 774704901304713244) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853765) (lf 1053968763756265558) (lf 117111478853765) (lf 117111478853765)) (node (lf 7584161865) (lf 6125039693076896153626) (lf 7584161865) (lf 7584161865)) (lf 3473779))) (node (node (node (lf 10000343173) (lf 131948911951883) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 8486403088396713525292) (lf 97318390292645) (lf 97318390292645)) (node (lf 1495239061920104516) (lf 7305631303900850290696) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023607) (lf 7231952430489609371686) (lf 2023607) (lf 2023607))) (node (node (lf 95667176423558) (lf 125351037190155) (lf 95667176423558) (lf 95667176423558)) (node (lf 31339772698647) (lf 7822257256844736544822) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406084) (lf 666609717644263436) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293467)) (node (node (lf 85772310036618) (lf 109963645616186) (lf 85772310036618) (lf 85772310036618)) (node (lf 12819325111) (lf 1026930672914841672) (lf 12819325111) (lf 12819325111)) (node (lf 1603338648727093284) (lf 7674566191972782178324) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3178833)) (node (node (lf 94569074278532) (lf 1026906483658752028) (lf 94569074278532) (lf 94569074278532)) (node (lf 98531217821732469624815622) (lf 1103500665089097736) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1071985919098699946) (lf 7969741122048971030554) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 94567060045835))) (node (node (node (lf 1368199) (lf 102263910219834) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 8634112148975479734316) (lf 4228259887) (lf 4228259887)) (node (lf 990906280989769868) (lf 7305658325498614562824) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1810621) (lf 882798992432857130) (lf 1810621) (lf 1810621))) (node (node (lf 10805715081) (lf 1080992560946429963) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651925158) (lf 8855392018564662329398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900403601495457864) (lf 7010483400919983849484) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3162411)) (node (node (lf 103914386186381) (lf 131954818023496) (lf 103914386186381) (lf 103914386186381)) (node (lf 103366442483872) (lf 8855491107652069310536) (lf 103366442483872) (lf 103366442483872)) (node (lf 108203214755541699262988326) (lf 7969822183543728963604) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3277145)) (node (node (lf 8486322024707295297670) (lf 8412616103305648078876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 1103483074916057126) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974385) (lf 7969849208440028119066) (lf 1974385) (lf 1974385)) (lf 14228217940)))) (node (node (node (node (lf 548883) (lf 900805696709787676) (lf 548883) (lf 548883)) (node (lf 10920940896786848202788) (lf 8855491083462813499420) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 119310502125705) (lf 5534689829625983565832) (lf 119310502125705) (lf 119310502125705)) (node (lf 811059) (lf 747687705076613156) (lf 811059) (lf 811059))) (node (node (lf 1155085) (lf 1117002668079775816) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795126800) (lf 109956934729780) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027432081) (lf 7674728314962298044424) (lf 14027432081) (lf 14027432081)) (node (lf 3260681) (lf 7969885253729721565240) (lf 3260681) (lf 3260681))) (node (node (lf 12013756563) (lf 11543150636) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 8412634134196832010298) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810593) (lf 7674728317161321299980) (lf 1810593) (lf 1810593)) (lf 3473723)) (node (node (lf 158331889221648) (lf 15301640282) (lf 158331889221648) (lf 158331889221648)) (node (lf 97926681079912863791333380) (lf 1026937269984641108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584161895) (lf 7453178242589612261398) (lf 7584161895) (lf 7584161895)) (lf 3391851))) (node (node (node (lf 1597587) (lf 1116987274916986924) (lf 1597587) (lf 1597587)) (node (lf 8633913991695816810634) (lf 8412535047308448284716) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99739700883462732043010058) (lf 5903651732698609958920) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007253) (lf 882795693897973796) (lf 2007253) (lf 2007253))) (node (node (lf 7527046286980775231620) (lf 1053958868151468043) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282388627) (lf 6040502324) (lf 12282388627) (lf 12282388627)) (node (lf 116562394103954) (lf 5903624713299868942348) (lf 116562394103954) (lf 116562394103954)) (node (lf 3227925) (lf 891820485338775620) (lf 3227925) (lf 3227925))) (node (node (lf 116558702747780) (lf 15301640244) (lf 116558702747780) (lf 116558702747780)) (node (lf 1564735) (lf 8486421118188385828936) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 7305604288900155785236) (lf 15369789603) (lf 15369789603)) (lf 3227975)) (node (node (lf 15235113123) (lf 7822194192156302082076) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182341) (lf 1080990361923141722) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545429098570) (lf 7231844337501482516506) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3375481))) (node (node (node (lf 11074117765) (lf 918834388870463542) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511141) (lf 8855355984270085161004) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082885) (lf 6272631650169745866760) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121032761) (lf 7969822193439333613606) (lf 8121032761) (lf 8121032761))) (node (node (lf 3288473613) (lf 131950724382810) (lf 3288473613) (lf 3288473613)) (node (lf 93696104703966975552176150) (lf 900819986804178998) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834291348) (lf 6125012663782550487052) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3490077)) (node (node (lf 1286173) (lf 125356808634426) (lf 1286173) (lf 1286173)) (node (lf 12819341489) (lf 1026930672914874440) (lf 12819341489) (lf 12819341489)) (node (lf 1099004218327990436) (lf 7453223277486374420500) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342673)) (node (node (lf 1026915284114751620) (lf 7379517370382741323804) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 109964519030918) (lf 134699570495500) (lf 109964519030918) (lf 109964519030918)) (node (lf 13503521126143398363182) (lf 765696606027989018) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 11543830572))) (node (node (node (lf 9740205138888510980100) (lf 1053944574500093963) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468971) (lf 900819985864507444) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 747672311913824264) (lf 5436465223) (lf 5436465223)) (node (lf 2023615) (lf 7305793455477668479024) (lf 2023615) (lf 2023615))) (node (node (lf 14027071633) (lf 1117024657037197323) (lf 14027071633) (lf 14027071633)) (node (lf 9076653868811560468630) (lf 1026920777310224438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762026697) (lf 7674566187574735667212) (lf 136903762026697) (lf 136903762026697)) (lf 3440941)) (node (node (lf 103914386137229) (lf 125358016593996) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033746499) (lf 8855392030659290234956) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941383) (lf 7674728321559367811092) (lf 135805726941383) (lf 135805726941383)) (lf 3440987)) (node (node (lf 7046750245) (lf 9150485866255372320796) (lf 7046750245) (lf 7046750245)) (node (lf 48933703852101) (lf 1103500669115629636) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584211025) (lf 891797395594592282) (lf 7584211025) (lf 7584211025)) (lf 1138778)))) (node (node (node (node (lf 1138821) (lf 1026906486276390940) (lf 1138821) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 918828887084269612) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311039013001) (lf 7305577260705321746440) (lf 119311039013001) (lf 119311039013001)) (node (lf 2007267) (lf 765702103586127908) (lf 2007267) (lf 2007267))) (node (node (lf 81000833945388945089052676) (lf 1026932874555457612) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879686289) (lf 1080973869248479284) (lf 11879686289) (lf 11879686289)) (node (lf 132505178546321) (lf 7674737322161552801800) (lf 132505178546321) (lf 132505178546321)) (node (lf 3244301) (lf 909828286778523704) (lf 3244301) (lf 3244301))) (node (node (lf 46732801187861) (lf 11543429164) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816351084699) (lf 1026922976333447226) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832836817) (lf 936825695286984716) (lf 14832836817) (lf 14832836817)) (lf 3244351)) (node (node (lf 1319057) (lf 131956697071716) (lf 1319057) (lf 1319057)) (node (lf 125907571876035) (lf 8855491114249139077204) (lf 125907571876035) (lf 125907571876035)) (node (lf 66528037642341) (lf 7305658333195195957270) (lf 66528037642341) (lf 66528037642341)) (lf 3539307))) (node (node (node (lf 1409359877) (lf 5771788299) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131685) (lf 837764094731173932) (lf 26941055131685) (lf 26941055131685)) (node (lf 128656552321162) (lf 6493947543058389352456) (lf 128656552321162) (lf 128656552321162)) (node (lf 8121147447) (lf 972867686445547556) (lf 8121147447) (lf 8121147447))) (node (node (lf 647199) (lf 9060434006) (lf 647199) (lf 647199)) (node (lf 1387139475112869924) (lf 125351037190196) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1531272257522516036) (lf 6493920523659648335884) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3211543) (lf 7969930296323065118788) (lf 3211543) (lf 3211543))) (node (node (lf 84023517546408279781031942) (lf 16643981364) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11732412989545260630046) (lf 954873077937373256) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772442819) (lf 693635713455046676) (lf 15772442819) (lf 15772442819)) (lf 3408201)) (node (node (lf 55528894275619) (lf 8633850931400998748188) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412670170696942895236) (lf 8855491123045232099428) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13355938164155175485482) (lf 6789140494130157486106) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3506553))) (node (node (node (lf 13221798021) (lf 1080963973643681803) (lf 13221798021) (lf 13221798021)) (node (lf 846773498580123812) (lf 8634031084182186917932) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 112713566560397) (lf 7453223270889304653832) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905775325369) (lf 882796793409601574) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5435957257) (lf 1053967664244621323) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 8855337975369133785142) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104419557713788950) (lf 7231817308207136849932) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3244321)) (node (node (lf 18143888187405) (lf 136351925076026) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685090993) (lf 1117002666804461640) (lf 12685090993) (lf 12685090993)) (node (lf 61029942616135) (lf 6789149498030877360148) (lf 61029942616135) (lf 61029942616135)) (lf 3473749)) (node (node (lf 3691372583) (lf 8855256896282189807644) (lf 3691372583) (lf 3691372583)) (node (lf 126457193447558) (lf 1103496267847827476) (lf 126457193447558) (lf 126457193447558)) (node (lf 132507192090799) (lf 7231952423892539605018) (lf 132507192090799) (lf 132507192090799)) (lf 12214951990))) (node (node (node (lf 109960357789828) (lf 1116994970222805003) (lf 109960357789828) (lf 109960357789828)) (node (lf 11879702699) (lf 1035927976698888244) (lf 11879702699) (lf 11879702699)) (node (lf 7449731143) (lf 6789194527430081380360) (lf 7449731143) (lf 7449731143)) (node (lf 3162371) (lf 882802290967740464) (lf 3162371) (lf 3162371))) (node (node (lf 1543675923) (lf 100066027552796) (lf 1543675923) (lf 1543675923)) (node (lf 8120639543) (lf 8855473083357955145782) (lf 8120639543) (lf 8120639543)) (node (lf 190221619183642) (lf 6789149493632830849036) (lf 190221619183642) (lf 190221619183642)) (lf 3309873)) (node (node (lf 8117414157133615890572) (lf 14227816532) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15235326147) (lf 8486529206778466173004) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846534) (lf 7969885233938512265236) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3318163)) (node (node (lf 3825524745) (lf 954848888949997596) (lf 3825524745) (lf 3825524745)) (node (lf 48933166948361) (lf 134704133898320) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129454063665) (lf 738678306798600224) (lf 62129454063665) (lf 62129454063665)) (lf 15436144742))))) (node (node (node (node (node (lf 286725) (lf 16107233392) (lf 286725) (lf 286725)) (node (lf 3825508361) (lf 1026906483659030556) (lf 3825508361) (lf 3825508361)) (node (lf 57730333745161) (lf 6051162634893771505672) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507124760752) (lf 828750299346173984) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 221195) (lf 109960491614280) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 102260353220660) (lf 12819226795) (lf 12819226795)) (node (lf 101553901283135817486237712) (lf 7305739390291907379208) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3318163) (lf 972874283515314224) (lf 3318163) (lf 3318163))) (node (node (lf 10134659219) (lf 10469687324) (lf 10134659219) (lf 10134659219)) (node (lf 34638576115739) (lf 900822186095870010) (lf 34638576115739) (lf 34638576115739)) (node (lf 1810637) (lf 7969759128750899150860) (lf 1810637) (lf 1810637)) (lf 3473717)) (node (node (lf 4228112411) (lf 136353669906516) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 8855491109851092566092) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 972858890352525332) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457381))) (node (node (node (lf 1204359) (lf 1116978477548142603) (lf 1204359) (lf 1204359)) (node (lf 129204361732267) (lf 1080958476085526572) (lf 129204361732267) (lf 129204361732267)) (node (lf 972891882211819656) (lf 6051207670890045292552) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2023603) (lf 792723701350400036) (lf 2023603) (lf 2023603))) (node (node (lf 112710479126669) (lf 116557292945492) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466419) (lf 1035940071326974004) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 909801898499457032) (lf 6107603027) (lf 6107603027)) (node (lf 3211535) (lf 1071957873766760504) (lf 3211535) (lf 3211535))) (node (node (lf 117108525670547) (lf 12214255668) (lf 117108525670547) (lf 117108525670547)) (node (lf 855786745484361882) (lf 8855464078357723643962) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1859683) (lf 6051225691885624573972) (lf 1859683) (lf 1859683)) (lf 3178821)) (node (node (lf 11476967587) (lf 131957099724906) (lf 11476967587) (lf 11476967587)) (node (lf 125907840344261) (lf 1035953265466703958) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258185) (lf 891795196571336726) (lf 7047258185) (lf 7047258185)) (lf 3359091))) (node (node (node (lf 4630618117) (lf 126453166161972) (lf 4630618117) (lf 4630618117)) (node (lf 11068262641749675245580) (lf 900814489246040108) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388921869) (lf 693629116385280008) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130791) (lf 7969786164642314584102) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433745) (lf 131950724382806) (lf 1433745) (lf 1433745)) (node (lf 1499191) (lf 1080990361923141684) (lf 1499191) (lf 1499191)) (node (lf 121510599237829) (lf 7453151215494289850380) (lf 121510599237829) (lf 121510599237829)) (node (lf 3195163) (lf 936857581124190278) (lf 3195163) (lf 3195163))) (node (node (lf 50031738724379) (lf 128655075131446) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564855) (lf 8855392028460266979400) (lf 1564855) (lf 1564855)) (node (lf 1603338648727339076) (lf 7231844334202947633172) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3391821)) (node (node (lf 55528357404677) (lf 918820090991247388) (lf 55528357404677) (lf 55528357404677)) (node (lf 56630687899719) (lf 9150666053121420951658) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857656139946) (lf 7010510430214329516058) (lf 130857656139946) (lf 130857656139946)) (lf 3383707))) (node (node (node (lf 581639) (lf 918836587893719098) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 1080958476085805100) (lf 1433647) (lf 1433647)) (node (lf 990906280989769924) (lf 6494001586253917896712) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 136905573990584) (lf 7969786166841337839658) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10805715085) (lf 1053968765970890854) (lf 10805715085) (lf 10805715085)) (node (lf 135802505322647) (lf 954863182601158710) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882121) (lf 693631315408535564) (lf 66526426882121) (lf 66526426882121)) (lf 3260711)) (node (node (lf 88521223397517) (lf 125357748158536) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466222612640) (lf 8634112164368642523208) (lf 104466222612640) (lf 104466222612640)) (node (lf 61029808136231) (lf 7969786154746709934100) (lf 61029808136231) (lf 61029808136231)) (lf 3490135)) (node (node (lf 1035923583015338118) (lf 7822320292945868685340) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 1103489671851704356) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943791) (lf 828747000811290650) (lf 16040943791) (lf 16040943791)) (lf 13691347020)))) (node (node (node (node (lf 286731) (lf 16644137080) (lf 286731) (lf 286731)) (node (lf 7046897713) (lf 8486529180390187106332) (lf 7046897713) (lf 7046897713)) (node (lf 110514274869385) (lf 7305541231908302716936) (lf 110514274869385) (lf 110514274869385)) (node (lf 974931) (lf 6789149506826970382372) (lf 974931) (lf 974931))) (node (node (lf 1269899) (lf 1053952273296474184) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 1116994970222805044) (lf 16040583343) (lf 16040583343)) (node (lf 132505178579145) (lf 7305766411889671651336) (lf 132505178579145) (lf 132505178579145)) (node (lf 3178761) (lf 7305793459875714990136) (lf 3178761) (lf 3178761))) (node (node (lf 10403111059) (lf 128653330300956) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371814629402) (lf 8855337977568157040698) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832738461) (lf 7969822179145682452492) (lf 14832738461) (lf 14832738461)) (lf 3359035)) (node (node (lf 1297054836638056464) (lf 15704342614) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 55531042054213) (lf 1053958868151484500) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047274597) (lf 6789095455934860443670) (lf 7047274597) (lf 7047274597)) (lf 3408231))) (node (node (node (lf 1335435) (lf 1080958476085461003) (lf 1335435) (lf 1335435)) (node (lf 129205167022243) (lf 7822239236948668891180) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829174317131) (lf 7674521149379438624776) (lf 58829174317131) (lf 58829174317131)) (node (lf 1108019663920054450) (lf 8781478931584518651940) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7526974222789667537028) (lf 1035944471588290644) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3959873587) (lf 1026937269984591924) (lf 3959873587) (lf 3959873587)) (node (lf 5839151123) (lf 1071931485487693832) (lf 5839151123) (lf 5839151123)) (node (lf 3326223) (lf 972881980096708670) (lf 3326223) (lf 3326223))) (node (node (lf 116558702747794) (lf 14227767348) (lf 116558702747794) (lf 116558702747794)) (node (lf 1548461) (lf 918844280918343752) (lf 1548461) (lf 1548461)) (node (lf 15504023779) (lf 6789095454835348815892) (lf 15504023779) (lf 15504023779)) (lf 3342661)) (node (node (lf 12013854883) (lf 6715389547731715719196) (lf 12013854883) (lf 12013854883)) (node (lf 125907571875973) (lf 1080990361923141718) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121032777) (lf 6272613645666841002010) (lf 8121032777) (lf 8121032777)) (lf 3506547))) (node (node (node (lf 11074084997) (lf 131950724382772) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292621) (lf 8633977040986658373676) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495239061920104460) (lf 7969714090555602108424) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16577781943) (lf 7305739406784581795878) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 128649974726667) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 8855274924974350483510) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834406036) (lf 8781316788803793485836) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3375389)) (node (node (lf 102265051635850) (lf 116560715481146) (lf 102265051635850) (lf 102265051635850)) (node (lf 12819325103) (lf 1035937872303800392) (lf 12819325103) (lf 12819325103)) (node (lf 125909316706469) (lf 7969714097152671875092) (lf 125909316706469) (lf 125909316706469)) (lf 3211601)) (node (node (lf 125355869642914) (lf 1080949679992504348) (lf 125355869642914) (lf 125355869642914)) (node (lf 98531217821735768226848774) (lf 134699302060040) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1957999) (lf 747682207518474266) (lf 1957999) (lf 1957999)) (lf 10470088732))) (node (node (node (lf 1630343) (lf 102260621656075) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 8855473077860397006892) (lf 7449485359) (lf 7449485359)) (node (lf 990904631520952460) (lf 7453232278088559411208) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16376365244) (lf 972870984980430890) (lf 16376365244) (lf 16376365244))) (node (node (lf 11879456905) (lf 1080992562758418538) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925142) (lf 100061598629942) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549304248486494280) (lf 7231844329804901122060) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3195179)) (node (node (lf 88521223348365) (lf 136352864600136) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 9150639012831959007304) (lf 1597507) (lf 1597507)) (node (lf 131407143526599) (lf 828743702276407316) (lf 131407143526599) (lf 131407143526599)) (lf 3342681)) (node (node (lf 3288653861) (lf 8486403079600620503068) (lf 3288653861) (lf 3288653861)) (node (lf 57730333745223) (lf 1103490771497566246) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584211049) (lf 855768598575562778) (lf 7584211049) (lf 7584211049)) (lf 1106006)))) (node (node (node (node (lf 548899) (lf 918820095219302428) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 819749693805723692) (lf 1400875) (lf 1400875)) (node (lf 119311039013061) (lf 5682263782215928414216) (lf 119311039013061) (lf 119311039013061)) (node (lf 679987) (lf 6789167521225479897124) (lf 679987) (lf 679987))) (node (node (lf 24740957888517) (lf 954875280248963148) (lf 24740957888517) (lf 24740957888517)) (node (lf 11879702701) (lf 109957203165236) (lf 11879702701) (lf 11879702701)) (node (lf 132505178579089) (lf 7969876220142187741192) (lf 132505178579089) (lf 132505178579089)) (node (lf 3326217) (lf 891813888269008952) (lf 3326217) (lf 3326217))) (node (node (lf 14161240211) (lf 102266124582956) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276715) (lf 8855355991966666555450) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777873) (lf 882782499758440460) (lf 1777873) (lf 1777873)) (lf 3506491)) (node (node (lf 10805813393) (lf 16107044954) (lf 10805813393) (lf 10805813393)) (node (lf 97926681115941660810297348) (lf 1080980466318393428) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500755017) (lf 7969687076654419230742) (lf 66527500755017) (lf 66527500755017)) (lf 3441003))) (node (node (node (lf 1597603) (lf 100064886702132) (lf 1597603) (lf 1597603)) (node (lf 8633913990596238000266) (lf 8855256905078282829868) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99740291179273090748661770) (lf 6051225685288554807304) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023543) (lf 7674737337554715590692) (lf 2023543) (lf 2023543))) (node (node (lf 253969) (lf 1080980466318344203) (lf 253969) (lf 253969)) (node (lf 12550824099) (lf 125351037157428) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 6051198665889813790732) (lf 1744981) (lf 1744981)) (node (lf 3277077) (lf 7674755369545411149892) (lf 3277077) (lf 3277077))) (node (node (lf 10256632915856606773254) (lf 15435874356) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11732412989545260630046) (lf 8633995070778330677320) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772475619) (lf 7453178241490100633620) (lf 15772475619) (lf 15772475619)) (lf 3260743)) (node (node (lf 8338730055520019054755) (lf 774704903586414620) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172896167502018) (lf 1117024657037197402) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1630363545429098538) (lf 7305631313796454940698) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3408249))) (node (node (node (lf 13221601413) (lf 100064886997046) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 954857684774584364) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301387) (lf 6493992579054663139336) (lf 121510062301387) (lf 121510062301387)) (node (lf 8120901689) (lf 828753597881057318) (lf 8120901689) (lf 8120901689))) (node (node (lf 5435957261) (lf 136347495645195) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091763) (lf 900819987072614454) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106488855) (lf 6272586616372495335436) (lf 48934106488855) (lf 48934106488855)) (lf 3522845)) (node (node (lf 18143888236565) (lf 126456320278586) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819308721) (lf 1035937872303833160) (lf 12819308721) (lf 12819308721)) (node (lf 134155788124324) (lf 7674584206371291693076) (lf 134155788124324) (lf 134155788124324)) (lf 3375445)) (node (node (lf 125355869642884) (lf 7822239228152575868956) (lf 125355869642884) (lf 125355869642884)) (node (lf 1035937878814244998) (lf 1103466581033435156) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13503516619794991923246) (lf 7305703371390492999706) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 11543863340))) (node (node (node (lf 79174032212100) (lf 1053944576715079738) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243495) (lf 954863182198259764) (lf 4228243495) (lf 4228243495)) (node (lf 7449747535) (lf 8781397851398063046664) (lf 7449747535) (lf 7449747535)) (node (lf 1958079) (lf 7453367408067613327408) (lf 1958079) (lf 1958079))) (node (node (lf 14027202705) (lf 1117024658312331376) (lf 14027202705) (lf 14027202705)) (node (lf 1515577) (lf 1080963973643976758) (lf 1515577) (lf 1515577)) (node (lf 16711885001) (lf 7453223273088327909388) (lf 16711885001) (lf 16711885001)) (lf 3457325)) (node (node (lf 6936696433977169445004) (lf 126457528238156) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13356277955) (lf 1035940071327055948) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941351) (lf 882786897804951572) (lf 135805726941351) (lf 135805726941351)) (lf 3473755)) (node (node (lf 3825606695) (lf 7822338307344378200092) (lf 3825606695) (lf 3825606695)) (node (lf 57729796874309) (lf 134703328591940) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856716849) (lf 909811794104107034) (lf 62129856716849) (lf 62129856716849)) (lf 15301640199)))) (node (node (node (node (lf 1204357) (lf 1035913685531148316) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 954857684640104492) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 972891882211819716) (lf 7674512142180183867400) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2007251) (lf 6789194542823244169252) (lf 2007251) (lf 2007251))) (node (node (lf 81000834017446539126980612) (lf 1053954472319729740) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174686381) (lf 1117002666804314164) (lf 16174686381) (lf 16174686381)) (node (lf 16174948497) (lf 7969885227341442498568) (lf 16174948497) (lf 16174948497)) (node (lf 3260685) (lf 7969930289725995352120) (lf 3260685) (lf 3260685))) (node (node (lf 10182836931262867980292) (lf 125355869110316) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 855787295844221098) (lf 1080966172667199546) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832836769) (lf 972854492306014220) (lf 14832836769) (lf 14832836769)) (lf 3277119)) (node (node (lf 1335331) (lf 136354743648356) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 125351037190230) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454227529) (lf 747680008495218710) (lf 62129454227529) (lf 62129454227529)) (lf 3244399))) (node (node (node (lf 2483101701) (lf 6040223755) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 8633913990591875072044) (lf 26941055131661) (lf 26941055131661)) (node (lf 1053954476615417994) (lf 6789095448238279049224) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798679) (lf 1071946878650482724) (lf 7986798679) (lf 7986798679))) (node (node (lf 647215) (lf 125351037157387) (lf 647215) (lf 647215)) (node (lf 1387139475112869908) (lf 131948912263220) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1531272257522515988) (lf 6789068428839538032652) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227927) (lf 936856481612562500) (lf 3227927) (lf 3227927))) (node (node (lf 100065692762246) (lf 102266795671606) (lf 100065692762246) (lf 100065692762246)) (node (lf 12819325111) (lf 954873078205808712) (lf 12819325111) (lf 12819325111)) (node (lf 8634112179769926238370) (lf 6125039689778361270292) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162443)) (node (node (lf 3557138469) (lf 8855211860285916020764) (lf 3557138469) (lf 3557138469)) (node (lf 8412670172895966150788) (lf 9150639028225121796196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407411962027) (lf 7305649328194964455450) (lf 131407411962027) (lf 131407411962027)) (lf 3539321))) (node (node (node (lf 1105927) (lf 1080963975456096310) (lf 1105927) (lf 1105927)) (node (lf 792728653582860428) (lf 8855392013067104190508) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121509793849485) (lf 7969732104954111623176) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905708437720) (lf 7674737338654227218470) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3288604689) (lf 1080989262411497483) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841255) (lf 9150485880549023481910) (lf 105015642841255) (lf 105015642841255)) (node (lf 12618104419007622332438) (lf 7305604284502109274124) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3277089)) (node (node (lf 1279039888305635348) (lf 112163608428616) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685090977) (lf 8486529204579442917448) (lf 12685090977) (lf 12685090977)) (node (lf 61029942616103) (lf 7969741118750436147220) (lf 61029942616103) (lf 61029942616103)) (lf 3490133)) (node (node (lf 6912663591) (lf 7379535384781250838556) (lf 6912663591) (lf 6912663591)) (node (lf 1646665) (lf 1103490770423824406) (lf 1646665) (lf 1646665)) (node (lf 16175194343) (lf 7305739400187512029210) (lf 16175194343) (lf 16175194343)) (lf 12483387450))) (node (node (node (lf 109960827576454) (lf 1116994971498381370) (lf 109960827576454) (lf 109960827576454)) (node (lf 11879702695) (lf 1080963973643681844) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 7305703361494888349704) (lf 1712209) (lf 1712209)) (node (lf 3187075) (lf 7674737344151785357360) (lf 3187075) (lf 3187075))) (node (node (lf 1812111379) (lf 102265050841116) (lf 1812111379) (lf 1812111379)) (node (lf 8120639541) (lf 9150666024534118629430) (lf 8120639541) (lf 8120639541)) (node (lf 190221619118106) (lf 7305658327697637818380) (lf 190221619118106) (lf 190221619118106)) (lf 3326257)) (node (node (lf 2214846491) (lf 125358553464916) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 8855464088253328293964) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846502) (lf 891794097059708948) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3514795)) (node (node (lf 7046897703) (lf 8486457122796149047324) (lf 7046897703) (lf 7046897703)) (node (lf 57729259970569) (lf 134704670769240) (lf 57729259970569) (lf 57729259970569)) (node (lf 7583965233) (lf 6789149504627947126816) (lf 7583965233) (lf 7583965233)) (lf 15435874315))))))
set_option maxRecDepth 524288 in
private def p27883 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18d426844cd8c6a1332269c63509a501ee034807a8cc718c43314ed1811e3b420a6c08f02990546047815087b301bc1ec43db80de0f6a808c6471e89403e1bf83d49de7013c7794efb80a23bea806c25b0cdd402e14780cca013021c07f81570291401e12490058e0e1bde3d286f69a970cbc12e414380d6050a0bbc33102ed04fe035813e99e733cc0ac8157198d33ce679815b1a951afe03586bea0071c7419e43dd80de0f72390c32b06451c763be87208dcb1b943d9871ca003123c2334fff81fa04da7fec08f1edd3b7e01b83be947b024476f46ab80d2013c03d40c18d56030251dca3d086628ea373c04b00d21b9a7f0c04f1dfd3c760278f1c9edf03dc06646bf8d7e04fa0a0c06b02821afe00f8f6e8103014404046b78f421ada354c0610182018435487b30d7e3f8409b4ffb8932182a7fcc0891f613f9e398868e8d13018404586891fcd1d063e187409fef024413e80cc887b024c21e4f998542033239ac0c11f3204e2352c0c10d4a1aa43e087b30d1e1cd403a800907913fd60748ff09fe717dc2444ff180da09fc0664fef87f212127f6c4930c153fae01d809e9fcf11cc03083751fcd3fa60308fe787da0f2a3a6c74d090d3f9624b80cc9fc703ac13246af8d5e03027f0c2c703c93f7e34987509fbb1a9406047a98f8a1ea430c46bb8d761f047edc6d903253f6602c812a9faf1e8436f818e9fab018402083ff00e91c7e3d0871e8de31df43784f8d81223e327e9c06b02811cae3d9872a8e771c8c39d4fd19ece3ee27e7c1a703991a9e35380c09f130c240608f8902913bc606084891de21a927e6cfb303193e560d28f949f9719441814fc980c2034404d80751f8f1a4c34e421d861208727b9c06d1ee53f16044821c8e231f143884fc380c203640c0818d026e3e6c36e4fc180d201347b74fbf8eaa1c8c35146a18de21df43504fab811a03a412b8faa9f7b09fc0f246eb8e0e1e94375468b8d161d7a7b9c27f1ee51dce3e287728d5b1ab406047598f8a1d627ddc2ab057d3ee615582bc9eef039c7bb46b38d661f0c3484fa381ca3e8a7dbc1471f5f0aac7d746ed8f821bb27dac7b30dc93ece36e86938f661a4a7d8c06301823e6409e4faf857a3cbc187470f8f8e1c3a34dc7c30d353eb62a48f7f8c323dfc3c04fab80aa02b2377c7c30ddd3ea60cd836c9f4f05fc0ac8fa58182027435287c10d313e8e046804b01591a2639d80c10d121aba7d0c6a901813e7e3d9873480ef013403b4079809a01e27cec09301991bf637e80c09f371ecc35f4f998d7e1ecc35446fd8d563c2c09b46878d0e1bf27bbc08d02de3dda7cbc7c10d753de60608f790d1d3e561458f9380da0b6c0f246cb8f421b2a7c8c40b07753e3e0c281368d8f1f0c3634f8d834e08e2398c7c10e613e2e3a684849f131b1c3e186a69f0f03047bc86d8829f023c0a7467f81821a9433f86d9031d1b9e07280768d831b043d086e69f0b1aec3e0868e9f071b6c7c0c7c30d653dfe3e387a683af02440eb444181261102374c6870dd11e563e287949efb1ba406086870d59075e1438234839f073c01081d69ef7106c03e4153811e043c0a94f798f821a927bbc05301593dd6036828b1ee706940f2407d80d201f27b8c023006e073220cc05108313dbe07680769edb023c0a94f5f8bbe19e2797cf5f0e1d06be0d781b10c5d1ef61988f2e8cbf18c427a865e8d171a2c3de4f6b814e11c27b4c14702bd3d9e3db87038f8a1c0a7b2c6490c620c043314f639e1200e27b0c05503a11c363e3870c9ebf1f1c3804f5d894e12fa3d5c7ab0c311dc624b86068eb71ee43ad46cf8ee21f1c3674f5b8c8a19e27acc6450cc318c43304f578c8a3d12346c68d0ee213ea7aac6310c8e19841ab86089ea7124c3014f5189fa0c3c7a7c7790efe1c5a7a6c4bd09f63d2e3ab8f498f8e1dc27a3c14706213d16318865e9e87066c2924f4189fa3cfe30c87750f721eaa79ec4db0eae1d8e3e387629e770c8419182b704653ce636987058f721c1279bc2a30536033279ac4ab09f93cce01980350a7d3cbe2878f2e9e6306d414482329e5f065c053817a9e5b0cc43374f2b850e08c2794c28504653c9e28583b108cd154631985509e4b138c791c4a509793c8600f8035077109460d3825104613c7e1a183209e3b01a407780769e370dfc21d4f1981260dfc2204b85820e04aa5becb7d17032e042c4859d17092e065c4858b17052df65c08b7f0b222df278bcf1719520fac64f4f179e1e32ac1f78c9c9e2b04ac01981d29e270cac1924f11865e19ba787c40107d2328203cc06901da01e2786c009000a000423a83e909ae0f2409c87371e171e843604f09835206ac31743d580de0f52783c06f0cbe191c1ee4f058c06182c781c28301993c06283846c8ccb191c3324eff81da3bf603480769df703b4034841b00f13be6083812c9def141c238466789ee199a77ac6310c8a198a779c06901de01ea778c7c10e9910ee049843a8a4314843374eef8a2619ba776c5150cdd3ba604983791dd10f5e037840b06ee0f5a775c06908260f5a20cc06901e2106403c4ee988aa10ea773c50f1dcb0ccc3374ee386623b86287866e9dbf0a2411a4edd835a08c276dc4330b711e0e3e287829db3187c76bc5070cdd3b5621985009da7126c0664ed1822e0532767c4b1096600e2766c4ab09f5) (q (ReplayFast.packedGroup 6 0x5646605123850a06b40f34f859f0a04da890c27f2235447e02b80b0836706cc0da862ea23b022413486aca23706940f350d9a1b20ccc0575119820a1cd288bc21103ee395a602c0d501be301288ac0e9049e02c2889c0f3019944460d3823083ef07dc64181fd1c9107de10781f7041a31d2887c5a30b3a2da2886c5910b2e162c5b1510b8a56152a884c447088a330a7f3cfe70791441e07a80e71991441601d844701391a8611f86a09f8b016409846a181361a847e25103830a04140a4501f8092407a880c091050e0332359c3fd097601d43598120a1ff04547b6473580c61cd287ec05d007143ee327862e8dcb09cc0d182cf03c21b9419d50f9853a0cbc0548260a1ef09a40d0823d043d43d623e855d079543ce087813ea1e303a405850ef867e0ac418f50ed8a1e02ac0be4ac9959216ac2d08ac495932b242d28ac2a1d70db48238524a1d314a42a450e78ede1e027d6c5291f594396282866ea1c71414266413582120542097c135003e04ba870c6290aa1437e1bf83d8a1bb151c86dc77f0f2d0f0629a81c90aa50ede1db80230781436607580b0a1af1c2c15e50d58eee1d2422850d38eb21e0c2a38613097943461d584d4a19f1264292437b8c52154c2a8805d06f60ee2866c3b10aa9432e29885c4a193066c1b350c787561542862c53500713e6629a8533007116e604580890b710a6614c8f98a1870cac337419983320332860c11d02c505860c58160a17f0a7c1b450bd8456171a128c28704a142ee115831ea1731d243bb50b7853e181a85ac2ab062142ce0d38232a163022c04490a8a15f3d3c28150ad869242ac79b8606a157127c06650a98a5616ea853c4a70a014296045847b0e7d428e04680e701991ef628787bd06620334046817aa14319b4233509f86ee10341ea509d80ae02ba84dc43d08820de477b509983323b4284bc0f5019942560ae809aa12718cc0e950918a6e1712801c26d20061ab2847c50902f93f9e7f380749cf739ec74083fd1ce939ee1f383f11cf54236283814d003e02ba845c04b015d422604780cd004e0532843c5f10aba174a842c2cb026d420e0c482cf026d420620e807ea0ff00d4085810d07ba15be2b785750c5d0ce638f83388a7f14fc317507d8a1a19ba83dc383070218ba7c4c08904e63e2283cc50708cd41de029812aa0eb0df41dc507386c219ba838c1310a1a05ea837c7850eea13ea836c4a709f541ae1418678a0d3105403d5067a00a0912832c03507b9418e016813ea0c300cc095505f86ba19ba82ec03b07f2112c03a905b9f8e027282cc7550911415e1668de0a0ab007c77e5053803a3bf2828c5310aa1413e2ed85c8a09b3f3403a504b84ea3e82824c4770e7d411e1408f6ea08b14dc2e5504386e20f22820c05d077140fe2ac83d8a07b063c04e869b0db540ee00f8fd2a07314c42e550378d6a1a7281ac159031d40ce0aa8b849f4f1a4c35a8f9b1f4e01d2818c2ab061940be225809c803304e47858018a05b1784066502b86ee0f52814c3770771409e78481d0a04b18c433750239f5e047a3a6c73f0e99408638c8618a03f12ec090501d86ee0f7280dc033003e073280cc50b0cdd405e1bb83d89fff1a143804fef86e20f2a7f5c48f0c153fa60e681ab0b9505c60b880ac8ecf1d9c3d64fdd81363f5e7eb869e9f9303ac23180b09f4f048427181389e2b05c40b9866e86fb0df41bd862e9e1f1c343804f07809a3bf23e3c50d0f8b0cc40bd471b8dde1c6a179c1071fa50bae175862705e51aa603686a88f87034c7d3468988f21a2210ec08904391f0606e8fee8f7302147e447b38c623c1a3d8c0591e291ebe0c08ffe8f5701bc7b747a588ea3fa23d1c0851fd51e8602c81cc8f33100c78746678c62199a03ac06100e905260438148813f021404f421f8112087a1e6c06707990f2e03383ca8137021404d4437811610da1e4c06707910f4603383d0879f019c1e741e180ca078209ec063027904e603181388277018c09d413780c604da21ac08b08690276042809c8143021405042238112088a110c089044101de03580768f0b1ee43d547658f721d923bfc7b90f091d1e3e287468da31f1436846838f661a0a3b5c7b30ed51ad63d986b48e7f1f047ee467d8f8219f2392c7c10e7d1c6639287188e171c9438546fb8e4a1bea36bc7250dad1de63bf87788ecf1dfc3b3475f8efe1d7a3a5c77f0e951b563bf86d48f271e943cc47918f4a1e423a4c7a50e911e1e3d287868d0b1f1c342478d8f8e1e4a3b7c7c70f191c8e391876e8eab1c8c3aa472f8e461cba3bec77d0f451db63d0876c8dbf1e8436f46818f861a02394c7c30e5118663d886188f5b1ebc30c47a78f5a1862342c7a70c31006634280188d071a0c00c46818d02006233ec67d00310cde184818704e60cda80ac2870bb60d0c11c4f8f820a018c7c7500982fe40227dec06d1f79404e323865e9e6302447984f2981223ca2795c0911e551996318866484a3024412840b5811a02d2058c08d0161154e319855283cb01b40f2443f812610fa0f6c06d03d907a603681e883cf01b40f341eb80da07aa11cc091047108c60488230846702441194235812208d276ec0911db908de0488236899f18d4267407f80d201fa057c08d015d02b604680ac8167023405945578c66155a2aac6330aa9135631a84d489a3) (ReplayFast.packedGroup 6 0x1342366c45d0d970de421d46a18c9a19e20a4c1af03c9001e184823f000e052400280130d41001e36686cb0de21a7c10e80070135455e1968ee08d4309a43505155830a041409e5153870e18ba8a8c27103c1453e072807aa29b05ac09a514b866605ec847914982123db28a3c7930eed340e84d8f00918b3f4c17a460f8c7218ec31e86370c1e183433d91470f361de457988c5118e2ebc1a38679174617a42f184fd09f603345d88145085610cc5bc8d031412051c58f82b106520c828a3caf3118a231c5d783470cf22e8c2e785e90bc603345d885b50b6e10cc10b8b7921f2299c10d8b1f228b0ca48775143885616d22a1c7010e161a143df85430cb544de49a890b023a25fa894c06d03ce00bc06650dd855e051c7a050d7865219ba212c3dd08493fa6026807c858318541604f5f8a56151a6eec60f0c2244a26e8c17b02f2014c0584dc38a5e15426dec44d1b5b1d2c3c442278a62089c2e34d8d8a5643742da4d898a561e043c685b49a63174429685b49a07141c24a80a708d933461ce83af0071226602b80b49123024c048904490af1ecc42b86610c8a215a42fce411ca216cc72c485790ae032401781e5025a44f43d9889910be23a444888f6913319ec407489185fa077c72b485790ae04b489e87b3113223a42cc859b11ee199c44848998b56215c3d985ad0b2a23ac333888c90af192c017812d227a1ecc018802d0cc2226447b85af0b4a224442b88e0913319ec3d98661005e00c401685a10b5a239444a88578c6614bc15d85510c5e0eac25a48138a5615243eed0d70f1504b63ef87dd102644bc3e987b310ae44bc83187f5028e3bd4016801d09e604b428c8898906b024c0468f00902744bc3ee88130f66418c41a882919a2236441a912f10520324048802f011e051c68188f3043637446c682cd03ca370a681c8350126023400e8091005e023c81c88e51e02172c2468537112a23ac2c6885303aa07146e04cd1a0c60324049808d012200bc04788a50132340c10d88f311b2051c668904503d9340e0468091011e44c466b4cd5866a23463258f5e913f07042a64899811e02346688dad1a620b346c48d2090b7191c33048578192215601781e4902f13cc77a48138fae44bc40b881310ae051c0468091011e19ec42f8ced10b6086c66b809910aa206e2839136902f1ecc3eb881b225e226428288169133141489788d10cf60234047889919aa44dc44f8099228a20dc66c489f99da227a66ac093011a0074048808f11aa213c477814705f63fa466c82411b79226633d8091011e226446a884f028e0bec6e84899a26e226417d8ced109122660468091011e374468180991131234633d8091011e086c6ee88d105f637440a38899226e2352468c84f226e20e240dc7d7225e335440d87b320c6234433d8091011e44dc41088d511de051c10d914691a319ec0648093011a0244017808f11a2228446a8099028e335c668821b03da411447748d199da45248a188d1043637728a4c091011e226417e889f043637428a1c0c9011a00bc047809903ca3342735c48d0a492086049809120720234018801d2285206e3d988178cf6209489b8817103639ac67688209cd7024c048821b1cd533563d987d7225e024c048850719aa086c8a4881b102e39ae21982fd1cd5452610d8091011e377444c914785fa37426eec08d0122026417e8d0299ab1f5c89785071bb9334666c8cd1059a33526eec093011a00c400e8091011e19ec6ee882511de22e446a88a12072051c04c83bf11c20e4466e4ddd9bba451667688d09bbb1ecc676889f05fa37723d6c7ad1bc71d7c25e4de18a1e11b26a1cd431a5e056465f4ddd81260234018801d011e33646f08449088e37746f184990771450e237846d091a0ef28a0c4f1099944fe3c38706a27b0cbc0468091053e098289dc2a9057d44e62ea877d0d59334e0e28cd2a0a7030c8294d8982ba362244cc817028e226289bc093011a124c2364d41838234ae295854899d3086c67447b38f660c0a674c0911a5633a40ac815b1a8133a6695808d012232ec0ab8ce8a26719ec47048d191a220823d9d12f0f65373621985b49b1716842a44c358a56086c2db4c03886613ea3d9c0c9005e0794831913722661f4c3ee87d90fbe1fd40a387f1180613cc3d94c038186007477e808f1b1630941008d988f67030c00e8efd05ee00c40478c03186a373426b87b31b9130d616781f31f5d300e046808f1872300c167815d18820d6461a5137a26a44ce89987dca26b1f4c3ec811d0fd944ce3e987df005a007409591329a47348465881591a4544ce83182f7019200bc0f282af011e1f643fa82bf028e1c046908d290e1e0b3c1875131828e2362897c50906620234047819b02f544b6295821b225710cc2dd5129897e449e15f91258e161d82838c08d005a0074047907102ed36b6046808f1b5a34a40ae8cd49f8f0cbc046801d012200bc788909304c53c3e3c385469b9f07048744db38436051c6ea4daf83be373a695c08d0122023c66b8daf02ba34aa6a2c0c901860a92468c14711a133b60498091209d336e6768cda906f0bf417f883699db44946a2815b19d9336e66d8db29a6302340478db119b2057469747a3807601d47e387a285a718f415782fb057e3c3c1694ce382ba055c6714cdb9a62057466d512582ae))) (q (q (ReplayFast.packedGroup 6 0x19b467f9095047636dc82f8ead1c432f24708ce1103e63882756c01b0052073267fc06f00da33fc1008d1a989b1f3406c818f185b0554013806f062a1f345f1814d19bd2f8e0ab8155018a009c00d80af0a0e30b40a6806f17c619ba616c0c502aa006c056815700de01b4013825b065605446df81f31b911f363e687ee981f0574069809c8f9b01a40378ead193a1f343cc8c9e8fcb010c0ad812087a300ac00d850507a11f3628c806900de3ab464e8c87062a313407087cd0fca141418a806900de321c6268ead193a03843e68bcb0cdd1f96034806f17963b5c3f247cd80d201bc0358c2d030203f40368c6d0f9a063c36e8f9b21060d4c64747cd80de01a40ae8c0f018a01bc0348027003605540ab87cd01593e1e0ae903c9d5b0c5408d8ead00d201bc6508c871f0e203432e84f30fca124c40385930b3e45b23f2c7e907be01bc034802b00361f941dc838b19253e1e03780691942165c2d487fd22de201a756c06900de327c27384e3101a1fa42898f450c4a133a678c04301a633c26bec62909a535ee6538c9907c232aa653c3eb231d027e121809e9907467c7584c7b8cf6201a628c3eb184531268cc8d7a984f009c7b6832d0299304e3b0870b05893016307865a8fab465c610469f87e60fc46c344db80de01a460687d4862b35f426d8315180a304c1ef83ed07ce0fc434f876300de19bc1ae8e908d3f1a7c2898ebc9827136c18a8c0507e20fcc0368e6503f23a1a5fad13f0a991d8e3b18bf4981b0fc41f983ed1d95301626d831500de462426d831500de01b46028e6104023b22602c4db062a01bc7488315080e144c6024c0b859e3ab2602c06f17f201b473181f920be3a0a5e4c29103f2384218ac4db00de01a418a8f17194201bc03487d59e2e32b403780691e2e0fa4655469f8056006c26583d18a0e0ee218ac4db00de01ac0348315190e30ac8c98c8a862b35f426d83df018a01bc03680690d3e1284602831507de31b41e886010b02328c2af87fc8f9b310c3d0c32b02a10f46034806f00da31b40fd87cc862b30141ef851300de01a418a83d11792301c60783e318190f460348763180e304a18ac06d00d231d4602806f00d2302c65083df0ec603142508eef010a146c035806900be30cc62884d70302034c18a8601195e09e423e856707a10c56034851b18a2034c3028c83184e0c5463d823f0fa90c560658029046208cc18a85c10f41309e034851b18a2034c195914d1dd21e82605c06f00d232841f18c9887a31cd48c8801507a130160348cad00d22f34602806d00d207ec6394c07818a006c86c866e8d3f136c34f8c06979301bc0348bcd17960f8c5e44c0780de01a4603919b193d301e0378069180e324c1fd8ca0980f01a41f183ef19311f3603780690f991a7e2318d7d07be1d8c26d844308aa1a7a3d0c06d00d601a41f78c3318ea31446538c4709ae09ac0c0808b08f2446234fc51b0a26435c602869f0a2600a478887a0980b01bc0348eef06ba1f366418c7f07de320234fc2910d3e0cbc132469f981601a460280cb00de01ac02f802904621f3460391750d3e316c6138c4918ba06048ce84791f0d1a7e036806b00d2011404f869f0dbe07bc6258c29233b06040c9517580da01a4135826918c9301e034806d180e07bc6044c0b819601a4014823b04623154603823d1815315611f824318a91fce2f186788ec700ac00d86350c660ef226dc5171afa136c3b187f322ea0f84034919d193145d66be84db0ec61fcc0348caa8fe701a41f583e5233a32523b1c4db1afa01bc0348c9d0ec60fdc8ce8c928ec7136c034806f1941136e2708d7d23420ffc1f3917509e620343f7863b0cb61ed43b184db09561fca8d0cd7d0a2e45d4264806f23423ac41f98ebea34301bc1f6919f880a3ad28cec4c922e9466e64b83e519593aae1678eaaa313462420184051d91462676284071d8d35f68c4806f1afa35ec0378069233330742028d7e9afb4624034806f183a35fc20385171af946268c483ed07e60fc46c385171b0946260349189232f0fbc611518980d2308428b9189183d465632d86850f69464e26b87ee8d171a2c32d51918e6e3e7c7858fa1001a04e28c7c3e5192945c62978552a06f45c463a47c3810e1f0a2c2c703058916062c286230b013a46748840707e23a5a748ce9507e63a8a747ce8f07fe0f9c74b4e8f9d1e0fcc7484db780de01b472782011d2d33c60ae903699bf337c6db815b19e1337e0ae815719bd46360558470a2df192c8b75037813a40dc090518b80de01a464383eb19194626037806918460fac60e51878cee0bd28c2c06f00d601a461983eb1859460e0208075072a1ca434851818a52151a8bfc32f053e0db2722c64906021982708c06f00da01a46368e11040639127ffcfff057945f60f781f3190145ee3ee90e8a2f30aa40e1852921d219047bf51778c92198a8bac027003604c28b9c1e10d8204f28b8c1ef190543b619990eca2df01bc03685df0b0936a61f98da8a2c7458c1de516d8ffa458c3fc4c5783f6315a8b5c34322d30ca41b451678ffa1f841e387eea2cb190486e4e1f83f207cc70f516380de01b48b0c52f0b05457e036806b068e0baa8aec6290c5a06da8adc23904660ac48acc32b0641453e1b883e307913dee025914e8de301447bd44d1804600ac01880371d9e) (ReplayFast.packedGroup 6 0x46ce19491b185620cfc19051af80aa02ba8d6c7890f161c2c3af82c32357185c2605095823a42528d4c3911e4545b68b68238a17f0cbc85f46cf8d9e429a8d3c3850881469632385869cbf024c01c812b1cbd468e2ce859f16dd46861979024a33f1e5c3bf8f5ea3373d3c1885199828e42d28cbc035004604c28c9c02303a5124624880cca31f0e1c220518d8532181a8c5c75f0f11459e1449166a313192c2c35185870e45d61bc8550a2db06d40d38552a2cf08e401b8440a2c7141c7885151874e370a8a6c10f0299452e3db87030eb20afc30b84be97e314bc5f84d8b8a56362a5f8c6470af91e665f88798a283129c8538f4b0979446638287748d9f1b3c86051178c3619ba887d0b51e5e3ee2886c38f1e4943661d38554875312441d48470a12b1c2c89d5093876642360e58554a117123c1d38422a10f1e143cb50858e320c42609cc13098541760d68285047110462088580a07b0c0c1b3502f821204ca7f3c58922f53f76284914a800f09b40034fc380e2445a7c4c1871f1135ee0248d7a83bb034c0ee4fa781da01fa7c3c0d9031d1b960c486e49e6311f4843468981ba1a22608c47f18211f3604687cc8fcb03fc3f2409f808a027a70fc1fd1c3d329e1f98ca69e53162c8874f1f81ae40ba78bc28122253be6284908c9de306248424edd81ae417210ec27304391ee601d87b89d5b14148a040cb81d2032a607c043181d3aae287918c9043141c4104e9d821e3f4a748c58921d13a3e07590d89cf70ca478f45bf8b7e3cc2730c2851db9397e1bc84d29c4321cc708c087011242d2705c289019938260e282489c0319847a2857f0afa0a2c16d909f0aaa37ce0d281e49b9f13dc7ab4db785620bb26c5c1c31b1536ae3cd87790a0536a61a186789b4f0d1c3504da58b1e373a6cec27f03d535ee25d812299ff00cc00f81d28d4b1a9400180111fcd05c6073817099cb06940f44c91887640e2641c5310aa50f361b883cc990303ac0594c4f851217042f54c4d83464542617c059026530b61c8910a985714142674c278b3e164c2d48bba98230fb412d4c0d8c9e14bc2be4c0b8b5616545b54bf197e23c5a3cccbf119561e646564c0795322d0408e89ec97e330348c44bef8b5a16ac5b24be98b12167c2ce8b6a97c72d948868b5e979b045c7b647cd80d2039480547c981ca422a3d7c04d1df11e8619483248ec706b479446818a7a10e42e2465d8a123b9226dc5810afa0ba409f43d184fe079a1adc26d01c617f477840cb849e01ae02b80ac80bf01f401183d4803701ac065801b00be0d6c1f883f31b550d6e035806918620fbc61940738a1e05f202fc51700d601a400d805f230a30ba02fc0cb003601ac1f68da88037032c03983e707da0fcc00d8ebf0a2e017a18ac167015d01ce00d805f019601a428b8d7a8057129c25e401b80be01cc06583df0056006c18a865d09e6458c8b34315901a032c1ef916722de31ea135d05f0c1507760218f8683b7034c7ee41d987ce3afa02fc0cb09b6017c06583f307ce0fc476080cb062a017c28d83df07e20f9c3b183f303b23bbc7058c27023605dc3e7815d02ae339202fc05f2326032a02fc0cb00be0f143f7405f80d20c5408d81db189e2f340368c7300e6032c1ef805f059e32440ee8cad07ca325c0ec8c1102ba1f3c1a9908e83bb01a406583df19520f8464b83d10a49017e3e4818100d22f3407e83df00be09ac37e80e101a632a40ee8c1084d701b40348c7304d609dc64083571921076e0ed80ca83bb07648cd41db8a36136a039c06900e6076c8c58c8883b701a403580731856032c8c9851719150766062801b08c643641e8866e80e701cc06583f307da3a840378e8f07be032c1f980c500de01b472b81f91ce6076474e8455094218042c0916683b3032c1f9831500da395c0fc8e7300d6368407e806f1d2200f402f808b08f20dd40ec86bd0a46381c3d7818117c607747d041d980d636840368e5700be1a040ed81d90dfa06040c48e0706b63a32065c7a101961f34037851b23111e8628c80ca84b7320c1fc83ff1d8d095612a8eac81971f34065806f00da38041008e088197032c12d87cd00de01b43d087cd00de01b42028be903f2398a5f4c06f1d052f2625b812084b7096c0378db717922fc45efc5090cdd2f261ab87cd179210145f7831517d203f46168bde97df01bc0368e6297d301bc0358da697bf01bc6058fc2979330b406587cd062a01bc036806b1d26397c6d280fd06ae3aac7e147a19cbe07e473f425b81961f3418a806f018a006c335866d17be2fbc0aa81570f4210145f48cdf015a096c6ef905f17911e860378d190f4237ca5f7c3310f9d2fa603787a11a352f7e18a811b004e02540ae87cf065a3db40bb47a1818a009c00d816d0f4202b2065c06f00d6032c0c0817f1b26309c065818100d601bc5ef8eee97c73e6c07e87af03b61a0a5e4cbc900de3842065c7cd062a046c062801b189a1b7467f8be317d2436424987cf01960314037801b005243b415281cd1c412fa65f180d9007a01bc036806b17d236745f780fd1f4e14747304be997c6046c0fc81f317d214743e78e7b0a12301a73dc0cb018a01bc876849308c60a9473d451d8a3a19ba5f4c06f003600a48498be899ff0c5408d8cff211e36de61687ce99ff1f3418a80d9007a1b6c34d806f0cd6)) (q (ReplayFast.packedGroup 6 0x4a56181917ea5270a7c12e8369050e08e210fc5b3043d4a461c2843aa51f0a2c0f34e1f8c9e3a2c3174c7d98fa316470f8e0e842b06fc10a528d837e3ee27e4c2f11d4b044c3174c8787d610146434e9f8b9617741184e9b82da19ba745c2b31d153a5602b8fc898fb4a3463e4e8b856a00e2645c28d03cd1a2674f8e9b1caa3a2c74a8c8b1d4a379413c8567030e1a22946c20303de31a2939cc8d1ce607e472b51f98a1a3b3c01c8127099d31f67218e1f18f947be15d862e8d4b019c352518b80b604c20fbc1f70426083c0ff8c66a2eb042c086862e9e830ad41764a37946e390c1008c7c8333066406680a51fb928de0fd821118d126268fc85310456172c8ba843a86830d04066497d8666029414e8260829725f42728988805300a4270850903363d042928493029600a42708f57146d2a7655d84e71539260e4c184e5131d40f681e8986a283426c236497b89d225ea48ec91b09ca24725c7cb8f09d213945a84b8f968a139c5c7506789c624c281ec96f09c6264a717cbf5057900a62848e2f00513d062848e2f8c6a4a32715c755090d385e31284cc9727385c71785b31c552bde29585b488d316345e2402988d200a251bc32d03360d0c81e402980522e4c33d89a6805311a401445438f6e196a234c509065a4a3c310866e82970ac40a54029972619ec295832d241a183c8f7814500520a9c23492191e822bda234ca5f15da2acc5cb8b91038a49ca014c32d03360d0c1b4920d23de2e4c33d912f063e09f41198029006e419c90c8af7228224ec2a18ae3088228dc23481c50712462a57bcabf0a862bda833ca5f15da2acc15481c520cd486625384a51745052e0a5819b065a451419f836904fa08cc90c80210262423a947d12f03360cb41a1831f06d20a6c11980291e6d150e295854297272e4c3108509251b0cb4337528b865a4a0e2849024a33f085c8cf518ba31600aa8f6c647238539ae27b8e6a9727052c19691ed0a12066c906834306d20c7c13e8233004200a401b84b525062e4c88a813102f92e4e0a2844108d20e244cc8b9309fa1dd43ad802b130d4a267bf8e90a47312f491c8756913f0e3c2d3889ea50b0e4494252838c621914941528783321492942c38f16612e4e25384ab17254a0e2df8678a4170d3c905831e88d314249408469014e0332940c495019949fe28684cea28f451c76a527d85fe24d27b0c1a71ec149ee30b91fea4b7496c15e52799e6e0db293bc5b524eb451c27f527389563ffa938c30306c91f763ee8548a0030e9480045438c7a150a937c39f09a549b621584faa0cf085c18d836706d20bdc1489067057949ae2c58f7f21d149a67df8484a15b177c856519fa33e4952933c59d1309150e15482fb0d0a1eb42a187b5057a151432d4fff85520bec7ff5265a24a1302931d2390e0149862f08f372407480c066525f87220e3c59c525d9eae1e24270875f0055496e89f910aa317462c88552598d1a1e022a5c5270a95052e196803302951d0e1c787ac886b1a0c23d87430869495e2879024a4ab14ac2db5253838a204a928c52d0c8217442b5c1df0ad5493e8a385b4a49b01bc066524b806e12d28e9cf07084145062198391005645043ae81450f26474c1925249a0f60f72923c391005649168c5854ca3cb0e448f2444d89021132921c17902f6014c0985207806e481a920c55100ba0732700c52f1c0148fe3258678a47b10ac1c48466a4773d240a2922aa4733d2427e51dd855206fc8ee4cd199a2154291bc763246b0b6c18f520d86864832919c38b1e4948c60d3920ea45f14bc2aa522d8e921d72915c4a71da948a60108037077143ee319852f21f5489e2cc85af16852ba631e863915d148962cc8a9a8037006c3f05207806612d49035223856e0c7a910c3d50b0147b6047802f23d9487e7e982eaa43b14b42e885b6a43718f431d8a78a4330c7c1b4827d01d20a92563c5ab0b322b1a90bc3210646024415b5215811e0244191414b829647b28f7c32d2362052c1968fd323dd0ade15b82b90071483619183210122189c906521386860d9a908c44108dd483e13e8232a41b0d0c79d832324170a2433c51ef85620d3432691ef05e916fe18f85bf0c5d3e0e0908f83031d4826319866ea40f18cc15b85350c5d481615382bca407065c1b4520189c213528ffc1bf057947f60f191fb87aa160a8fcc63322ad36de8a2833f1b6d47de1bc843e96c347dc2ce85a916c147de5de85a316d91f7630887dca3eb014c0565185a30a10fa8f9c27f0c0947c601a8023025547be3b1831ea3db0c941908287046547ae31a850b21ad3ac620083fb07de3ac28f4c62b063d479e02e805909a547967af8de39bc61e228f1c39123592e9625384a517493cfe3208f3e9ed7143c7b551e18efa1ce28efc1e50b0d477617c82bca3b701741de50d38722434a8ecc4930879475e0198232a3ab039c05651d3842e42a2893d127098546b608e91ad2215304e0dc8389182547462708f56a39f0aa43208684a18b155c2a983b32189473615482bca39744fc1624db78ec636da8e4c6550a91123e24786029b5b11446d6854aa38f173c30151c585ee3d628e1c4f71e89470617b8660a37f015405a51bd85520bec15e5153870a454a606d1710b0218246068f72a3770ca481251b9813211428dbc4990c0546d60e280990491) (ReplayFast.packedGroup 6 0x2e14106425183663caa106c155026a016c0ac8095031604ac07d82510cb20834687465987be0fc480d902b0cb109460698c25187a30fc35d825105f22452370c505031613240aa81350c6a025c1ef932302b20f14620836d205631143708c42988b1b846eb865903f23e546e44c4186aa19ba1e2c0972646062c1e28367065231040aa84c900b60f7c815812b02aa04d40ac80d301f6041c32b81810326311436e8ddf1bd23e6c7784c45830205640aa80d3012a062c0c986dd1f3604e426b8d0f1de237b2620c09707be05740ac932320561a1c0aa85050fc230ee76884ce8fc3145c38f4687982e34d41f98d3c878b025c1ef871f02ba05640aa93230a0a145c1e284cf20563b4469a8c1707e234ea1e2c18b0c6a14140aa905f06d20ca409a8155031618d4282871f012e4c8c0ac905f06d2016c19785170d0e1f84095901b0aa60f1429783d6878b03ec08383c48fc3016c1ef83bb006a04aa343c05b031618d4282871f012e4c8c0aa815920be0da4197839f07621a1c09546e18dc20fc41f78c468dc331141f98dfa8d0f145c1ef803301f6041c98783d5078b034c042865700c606040c986dd0dbe3e6c09c865909ae0f146f68dd904da030232ccc431b7e080c6eb4657984a365c1f88d9285a7135c27540978e3e141466d84c900b605640aa80d3264618d425b90d7026a19bc04b840b20663ecc169919d0dba1a4c3b592ef09d6135c62142d382b205540698fb3184a366497786950dbe1db40c984ef030619643438d8e812f025c28280d32646056466d84c902aa18d486b81351e2219bc38f805b02ba195c97786950dbe064c0c181810d0e1b841698ddb0cb237ba370c15902aa02540c5932f1a1d0b4e3f18d230fc22534495928105a60d144a0468786a62e146c84657812e1414069932302b2336c26481550c6a435c09a8f110cde016c6228c410306064c37086872662195c61e823f048630ec7e78c368caf18d482f8656a6670dd423c83caa663286c998905f05fe30fa998cc3d04da19ec14a4c41988a31041a986578cae30fa04bc5052646336c0aa863521ae04d4788809684a308fc1218c3b04a230da997c0d3188a00ec03a86950dbe064c0c18ded06aa08361068dd8a5df00ec03a40978992016c0ac815501a604ac01981071f6612dc6918919125613bc1d880970eda4c3c4b38695038a01d461b4fb381a631146cb803b03023ecc0c94cdb8e3e336c28b8c2a9a5f18f431d8ad49a47257c04c891899b7062c069932302ba05640aa809509663b4460b803b00ea1a5436f919d1fa6348a38fd3230316141431a852509e213cc264871f19b5314660e8c51183d336e86b8cda9a5b02644924cdb82ba062c292909f02b2336c997896e8e3f4c8c0ae818b0a0a149426484f309e2427c0ac863521ae19bc66d932f0e3e0bfc4954cdb82aa053a38fc15d02b2034c04a8085031634d469c8d2f00ce11d41ae83531a5a336c136818301821c7c977833aa65f34d469c83ed182d0c3e157830ea65b3fdc8a28302a65700d40a6532383161414028932301e21494278807ca653153c987532781fa4c9a992c037006a4c92993c18102ba010c7c1532585760df235dc1810d7604da991c18b0a0a4c8282bd0571b954c86028841900f6106c292531f8e5e1a8a840c0f121014c76027855103a54c6e070818ea63306b414281e4a62f0dfc1ee4e0587d212126f2d1e10ba535b614681ea9a1f343c702815d02b235b409a8de4a62b047489d47dd8c1a1f72989c05d1dbe0752988c473090d4c3e02e81d4a61b078c0e6530b85a20b540c48138923b247449253099d9e1332683c05d1a0d3d3e7a784fca60f11d426b914e82471af47c08122a60b03b4292530388f20dd41e44235881640aa0dac235046206d42e246b3807a1aca980c37107c612ec1c952ff81d6116405792fd804610ea97dc5310b8d4be62ed8604a5ef176c2e3473d8eb21cf297ac1c324b54bce0e18fe6a5e314dc85e44dd81fa12bc26e504d81b241327d9cfb300e94bbe1638302a5db0a7c30250bb865642ea975cd7d0aa947a685e822b23d147661d58dc2a137476484d52e98af2322a735c5071cd540062859000a2cf17048b3409f81aa027a37ec0630df9400e0c19002a323018c8c84e018c8e3802973c3f9008201d2972c04f1ec54b8e14e829701994b86026807aa5bf191428b8f44a5bb192c2f48678a5b742b446852d9823a3eea96bc05b07713da67b48f391f754b5633c828924160c8c969c11502994b460ce92c8a59f4b24966c67906ce0d94965c28322254b261a480cca58f06741b452138652484a962c5c71cc2161a961c08d012611ba960c6250c4e046295fc0e501614af629983a30aa14aee10d9030800f035400352b98aee18ba95bc3310336423a95ac4a709814ace0be817b02123f12958c2b51ed94a7629a85529ccb38f465681f31cc9091610d82449ccf1c2c3df865a9c470e8c25884d29c3717642e34e19811e02441924d0b99ee388c11f8e189a0f024c94e4cf999f2399c68582411c4933e667c823d0486341a67cccf9047e386a957c27d04694ab613e82830b8d4aae13e8230a553086c18652a780a201f278fc0471e3d4a960d38236a48318ac0d49240a5470dec31752a18436443a94fc05d0aa14a761bc8038a53718ac2a9529981fa04e294bc29f04c9)))) (q (q (q (ReplayFast.packedGroup 6 0x19dc647830921ae21fa6bec08f1886024463c8025006200746479217061221fa6bcc09118f2024c64d8ca30afa16cc29b88f28f43024c04688d9086622942468f008cc3191c3308e450c8e0324048802f011e07942c1862b0f421eca636c031003a126440d84270776108a62dc0c9003a00bc0f38c6d03ea074c62d42bb806e00d415d4d618a160ec46be90cc9a4b0ccc6924d4f8122024c81c4d49876a42326a3c26301d202ba69ec535039243325fcc6331a792f3e5e78bf917f934fe89e812c97f30fb45fc4d3d84ae073a69dc615057934d6319804f03a6069c0e7866b1ef63bcc1304d338e621da2694c19b02f134969719202894303ac2504d238a5234867bf85469a1f19ec49d4d0b8d36303a677cb470cf62d22675c463213933760c4929899b703749734cd98a524592652c11d13e9327e24e860a98ff01249804c5d8c9e0bd262acc5108663b6c3098daa98a310cc93b4c4785560c4610d8310988b14dc2e34c41a596369a2b5c6410ad52b163018ac50c0930fe6b68d9d0c091bae72b8da1059e3a3210ac6eb042930f629b85e30b8d30ee31a833320f930de0e182f90552204a16fc587186e0b7c3174c3785160522178c2f11f923f4a619c34306c930860d78c20986339842bf4c258bc615f2610c28b05be079260ec0530169305e14582db029130562f18da697eb38047ad4bc58a160ec42664b938c96178c2bf4b85970a40dc6304b85970a07e40f98e26970b38541018e4887770efc27883ba941f16745074ac5a08e3d6a51ac0fd03023e0a487c5090299242e28693089213012c95f4903894e14ac1c885470866496242ac05b0999201e79184a51e7920162558c028ff308ac19187f7a5a60c7a3e7c5371c3512ce3e784b302b636c23f0c49320f11f562ec90908f9f0574259476b8112021c6ea471f8306038435746e1851208e2363c50b09a91aee2798f448d3f1a7c0ad815719dd1a7e66e815d1b6917262e48cc48a97152c65c4687804601ea32ccccb1a7605646a746019a6605646a345c99a92056469a454b9a52056469f44b399d6055c66c4195843206521f7c1bf03822b121e2c3c514f606fc51a43c58386070450b42198b3216942d58bb8832b06545e08595177506562c785a1178904d62d38bc0824b215406640a1807e01d204bc109029900062a585050c6a3c440c580d32646025c09281950db61a6c1e282190966196434184c90db2435c09a86870142180413385c907de026c01d800102fe30da2e4c05b0b9118062a585050c6a3c440c580d3012e04940ca86db0d360f1410c84b30d06132429286870142025402d890902561f4c3e788f9006a406c9408d0b12060eec2199039121d172680d812a8a97141431a8f110316034c04b8125032a1b6c34d83c5043212cc34190d70d0e028402d83890b920bdc2a54001810a000401d873f18b611e462e454b825623fc47d80331f7208c411b87070512432c2e287870a96242a2e4c36b025600cc79540a18c6a141486b805b014209f478890610461028628284c90a4a03dc02d86350c02028422184a1053e1722300c5050992149407b863521ae016c08d83890476172425083b111fe244447d890b05560b0c2cf8bf48b93149430085c920be3bd4095890f122623ec80d82ff17251a1e022809b037e23ea1f7c09519f20fbc63083f11c711a0e28286351e590fbe1f7840718aa31fa32cc219205504e608281388967025c10c84b28caf0cc494144b38a0a18d4796890084330f1404b80d3032a1b7434982190316141409284c90a4a4c8c04283df0756102c97784b7032a1b743b583df0966062c28290cf1f3e1b642928657225e19644038805133a3b4c13386830b4a13ba32cd12f096e0f7c259818b0a0a149432c87f90fee3b4c13386830b5613ba341cc31193e32940c084790e7d19662ce858909de327c9998ca48caf242c2d08910896730cc65682d319410f16282818b024a1324774852484330bcc0924191836608c2092c0d32646025c04a92b70322010c25b93270432195c0c58907032a244c36e86db0d6a1a6c09087e5024a026c08083c509e2083448043c58a0a14941e284b31849195e25b84f31eca0f140a18c2502fe03fc7c14219896e034c0c8932700864c8c04a92b7012e241c0ca86dd0db61a4c35a869b25de04843f2812501360f7c080820d122613cc7b283c52056050c32b420d89ce18ec2d782ff0cb63d9c8ff41918316025c28281910a4a13c4279820d0432025495b818b0a4a427c48985af086336141f68d7e8433141499180970316064429284f1041a427c628420d812a4adc4804191a646025495b80970322083401d82190a2e12cc1e28d2102fe413210cc1812099083628b84b30d3e307420589008323025495b865907be40ac0699323012a4adc04b8085041a05fc0c886dd0db61b64363869b0d0e307401d809d013608ec221806102fe141428b84b3099e34949489103020a35e44848305086210b4341873f033e086413382311ac11a1e99186868d3f308460a84d7120d1a1e28b869f0fa912ce2828517099e12cc7e9420d87be40ac343409782aa05640ae809707be083481586bb0fc20f1469d83f11a691aee38f820d264605540ac815d182e196628b83c58a0a30ea106c3c5068618d42828097264605541e284c91882016c370832f06a6) (ReplayFast.packedGroup 6 0xa5487a801106b50a5637f8205196e0844600820f197e3f8465a81fb19723e5466081830bee038c1378295047611d403387391f3e1df47d08f31011216c43b18cba8dff0fac2fb80e308ea416437f48f98cee333a47bcccd03eb07d478e8cb6896712cc6a1445b88b6417a475c91b11f2047448a48e98956137a473d1091ae923964728d8108923322472c44b088a331a46dc37121e9230631981a503a522c69748579006e0f72450c47507d2122244ec02307b105be0b78890877f01741df47a381a21e8a448c0530265223622288490b661d3c3a084369117016c0994849888a4c42423c6330c6a008476f4845811a1d94131484181ba100c2448fdf00e920e67df8486906f1cd48c88015079120c64188e2d1cae07cc6464831906208040fa8c589063383c1058c68903f207c70a821318a5207e103820918e907de0fb8a3724e5204692081ce8f3f04540a8459f970a20443cf859e903b03c497048198a8a2d02408cb85040a082c0fa8c669003051c7a847f5866204ba3f3c3ed07c232623ebc3f71d891f4e077807e8f67116c36546e580b6041c09846598a5a37322d5c52b0a9718f47ff43bb894a139425f4025804a0eec2a585aa8c1b20c462d86591141152e306854b066241c22a5c6e510360eec3068025005a0074048812b108a152c2c587cf108d1b9640d83bb0c1a00b400e8d4f0256152a32cc093011a024404780991a0a335c219814710ed152e42088111072212421987d287771ecc3068025012600b400e83bb0a96055409587d30cb2218c80086e48cb3009404887f50fce10cc4018d4f0cb11f4e049808d011e33cc40f8db902ba33823e3c08d011e1f1a2a5c3bb0c1a0094046808f0a961f4c0bb88290b5e20523e9c3bb0c1a0234016801d011e1f1c095454b87761834046808f0f8e152a3d0c4f1219d152e3d0802487771834012808d005a0074047813102ee152c1dd87a18b4a20721ddc0250ca60eea32cc7fb0f9e162c40043bb811e1834046801d005a04c40bb91350cb2152c3d9860d003a00b4098808d011e05dc89a881f004a1944018881b077613e424c87d322121e823e9c08d011e353469c81591991152e306808d011e0074016813102ee44d43d980250ca2353c3e987d70a960f7c2cb881909f219623ebc65300491f4e046808f02ee0bdc41b917f23661f4c40187d719d21f7a2a5c0250b32152a40fc093011a023c6798d368a971834046808f003a00b40988177226a1ecc01280c305fe3bf440c808d011e19642a588b1110a370c20b840d0bbe30322a5c02505fe023400e802f011e207c2a5913d03ea08040e68c18903f0324017888b03cd206640f88191117370c609917090ff0eac8708eac90c7142c1d892c28c1b18343d9c7b3101116ae2d5884e9053141427890d08f6719ec01247a1804a169444e4765803a00bc0e946e58b5e00942d2888a8c1b16b401285a50ff516b631985150a3641cc30544df8866493c27d4125880a0ffc6ba4105848208fc6a94025820a00c401283d523da0f72012c025111a041401885df0c0612641ea4025911a156408283c30126024404788f7004a4514897887f105222444798da7068e04942d685cf0af2236446588a50f42051c40284ab1ba637ac6e58c510eea1b94306876509bd04960828093011a141c2378f01081616b2012c88d112204140648025018600c401688f307aa232c09f912f105223644318335188604943d087b290c744bc41484ab10c623041a1887f028e0c3c3d090ae8f67218c049808f10fe1ecc0a390571b29230606480250186023c621812510fe1ecc0a38ddb03fe371a2d6c5ad11292236082803107b9214e313862b0af9114e04c84528e430cbc194812c84b70fcc12d4105820a391439087b310b6215a3cfc2010422082c7064105a25e041443f87218686310a082c829020a084c10588531f721c047a4913111963cd446c471ba51a4014122466185623862192c33320e10876048808f05623c4a082c1051c8a203a082c1050cc20874082871b0192030c00e8091005e023c1528c6d10ae0d5419281cd25351c6e42b83430e41172666f85c8843b087438d834310ad1c6e0828661819200bc0f2864b22c108760468091188604b41978260820b414c08288e50cc21e7c2ae8561058e0324046801d012200bc04781e703a6314c6328c39181231dc0d082410cee31ac19b871b04391e7e32688db11d6169c8e1888c8b3f315c629410591ca1984064802f03da024c0488105118231946378c8f18ee11e41ba855d04ea175c46d88e70f3e413c7cf88e90b3e0f2a082c1051183158440041059002032401781ed020a418c6144105819200bc0f6809318de11e40468c09011e30e40488c6500ce041433b8c6b1182135c63985170a3231c462580d702b23e22460c09118ca023c61c8c6b061209cc0c2809318de23041ef930306721cda460c8870b1a2302647cc650b6631da63ccf9f079531b669f8c438122023c61248e59886234463688e48e430244047872098db02440478f5906021ecc612c3290645239661288e49887310c7ac88e5184a169c636889498b720c4477821b10f5310e064802f1f2619dc2c04c258b4223da5e5c64b0a6e3092330c0930122326c63c8c5b0cc22f2c33688911afa23cc2d9867719452f2e0478c43012231e45e5864b1af2)) (q (ReplayFast.packedGroup 6 0xfc16380c1196200cc1048cb5030231c466082cf1972312c0f2841303c23322638c027005a31c466680cd05020a2c65e8d0583f632e2625c01f00f91eae7f88cb88f4b0b3c6cb45ed818232c4013802d208e03dc6608ff1059e32e209bcd8f197100fe01a83d5026e30042f68cb906b600cc01f827f0f4917b60898137826e1b143aa83df0412104c2078415196a33246618ccb1b8e17b465e803f1b72312a09bc0c119621eac6608137017a060401f8cb5197a082460086ab0516341209bc0c1196203ec09b47ab818232c407d8189026d1ba61088cbc807f030465880fb007e0a0c13f828104fa333c65c8cc1197633342af8c4d0dd21b0c841403f818232c405c80fb004e00b406687ab18de033c0798cc9180232d40c081370dfa3c2c0018695007d34160168027019a0304658803317a206040c28cb51966426408a826903cd1e963d28ccf0af2079a651c0331a6d31d67d888b1858e07a2171c1f91a09030617180c1199e0a3465c828306731ce465e40c185c6030465e827f197223dc089cd8f180103060898111006a2f4439c8cb90182331413483dc8183043c65982e30e7232e41458cc1050a32ec18488b101b6021c05c8c751802018423e8339018131d617180c720a922c6171810f1966009c016817f030e32d466082091e2e0a2c6008cbd0d5707e465c457b8af632e2171c2e30b8732e4016857b999a0ba60fd8201197a31bc60042e583f23002171c10f1966021c089811101722f4465182c705d20b8c3178cc1030e0b9466280670176372c29b8ccf18ea417423e8cbb0ae61ab438e83368ae7009c01680cf01990b96651811102262f44174862f006615cc0f342698ae615ec31740bf999203dc0788d53197902e605c8ccf04d2178c4588267017700cc0f340b984d222c413380330b9e373445882670066079413482751976170c13d8cc10b9e02e4458826700660b942be81e6817322c46c98ccf04f6330413388b100660794016826704de32f43d58cc91ba6331c45880bf017602e407d8035058e0b8c65883d5026e0f7c78d86c50d56110c7154dd384d222c413380330856364c6e6d09103cd364e01a857907b9328e01981e484d322c4133803303ca22c41348ccf04ea32ec82e827b069a330263ac2b5021e0b8c63a42699162099c013802d006603346c98239197609a41398cbd198231bc6008ca3199a32dc1098f729b2700b41338027116200d400f803317a20adc6c981e71b9715c495c4d93806a00b4013801f056e22c408b867718eb45643b18326916332e413b8cc104f223e23d2c47708fa11ec6648cc5198e024c3d5435b98ea32f2002c18900c635e40028d930d1e1a4c3988f97026e003400a8c79199e22c466284750f4a316c2ac835a9b2735e401fcd9300e900160c480631af2000c0048005007e04dc65b86c51f36448439d85590f4a33142bc8ccf18f311dc13d8fa0989f330c662837108ea019c04983df1af2313c6678dcb196a373403480ef18de3fc47fb8281197232ec6608567030631e462d4dcd88fe108a6e5c47f041214642104c4f88fe0a0c63784228bdb1cec66183df1af2372c662806708ea22841b885ed0bee0f2c6678559189e19dc65d8cc10112060c6328fda9b970f7c6bc8ccd0bfa122c6e4c4431e35371e6bc847f198e23946dfc473090936e61418b8518dd36d606c8074843f09d410f4db1a3220f226d5c0f100fd3666133826f18de32f26cbc677198136563748c4c9b2710146664d918eaa12126bcc0dd01c235e26c7c201199936061f090429afb06cc11c40db81be036c6bcccb50412300264dcc9b196d35d628284d29aa708446004d43849a0a9269bc2c703c9341677e8c0084270b6c1098cbe99e709b465e8cdf81ee3fc2609c0ef04fe3334012806d01991afe2398373086d1aae2f88ccc841308246628ce1199a00940348fe1196e08146098cbd199209fc84b4209999a08247f08cb7040a0d8c65e42098d7e338466f8ccd004a03b40348cbf0412083c65b8cbd009e44847b986ab0af60bbc1e98e8a8d7f338466686bf1fc20b7465b8209197d33a67f88cbc8d0f104c3438eea99c332e466681f58e7207d465e4cdf9dfe0a2c03480ed003a0332360c0911c1517562ac8285197609fc65e828d199e018c133911d0efa17542f98ccc83c30a1465d808904fe32f41468ccf00c6099c07184770bee44e2007c18900c60b3c0078fa11f623ed400981e0801f003400791728347099c13f8281197233040d182cf03c21b048aa4cd78302060c65882e31981328e66680c70186326c6008c6f1851326e1058ccc991f04447524c77980231d61088ccc98e303bc65e8ccd03f6083c1028cb9197e3e5465b4c6f80d203bc0664c6ba29a423c196815298cf145c6654151860a05540a84c65830609b439f4c5b811209cc7d0491b88ea11cc23b8cc5198e333c04993172596246c65e4c598426333262bc37d21f9314e07183e10ea221242fe8ccc989711dc6674c39996e30a61028cbc983303bc65e82051999304e1058205180232f46098069004a4b2a609cccf052a32f478e8cb704120d8c65f4c0d81c617f42444c09881e020222ac45523ed2e160128ccc923715e465c873983f6333237fc40f00f50d6e8918cba852b11d403383eb0422083c0fd8205180232fc65c8cb71fc23e5465a8cc10306) (ReplayFast.packedGroup 6 0x32f40f98ccc83f709f46a141f5850649320f9c02501b6300410087aa83db06bc0f340db81b607cc65e40db83ea036c0f68cce83eb07d42ac81fb198a036c6678ccd004a01a40078bd1018e03bc0788cbd199211d41f58207197215dc102820f196e32fc0278df3034a0b6401c8dcb18ae0dbc1c28cc30796331c7cf8c52840f3334063802505d107d6666820703ea32e2104c0511df9081e06d8ccf051a322c88d8021196e306477e41ed999a009403480cd051a341206dcccd004a01a400780db0ab2157c2ae8cb9198a448c65d81ed199235e423b85f1041232dc02781a5223600e4063836f06ee0dfc1038cc3198e0f7c44642099832333406d855f197200947f88c28840f227403d41ed81e21a1a06dcce1040e1ffc0fd8cc508fa33340f68cc90832330c1f2837107961cec0788067004a082465a9123197609d41098cd70d5e036c6744213999a36746728c38840f07ec662847d199a07b4664841919860f941b883cb1f3e019c2e78025041232d4034800f0b02081c02781a5007214e42be84db0c9e32c47b993191eea060465e8cbb1982036c62d42078b9e07ec2c08ccd03da332407880251fe230e20f6c1fb198a333414a8cbd0fa607b466581fb198a333414a8cbd07d617c46bc841b198604f47cf8751189e081a0f6c2130ffe07ec6628ccd07d617c46bc847d00ce009410488a10ea21d547cf83cf09ae32c40f68d990d5d084e0fd8cc5199a0a5465e80ef0b9e00947f88580840f212466341fb999a0094034800f03e632f40fd8205197232dc02781a500720ddc1c1931c83e7333401280ef1fe223dc65c41ed996a05fc6358cb28347013c03e413d88ea0f847f7413b87ba00c466686e91fe236748908cb701ee332407dc0c1040e32fa060c2c705ba0b6c6588005198102fe29885548177003c7e940b998b232fa05bc213199901b61f990f4804f300405b8027197a01b465c8bd103e632dc12a8eee816f2e14651803f85063dba013c06d0d55003e0168027006a00fc662800f08fa11e423a8ccf198e332421d9281091a0a341418cb9197a36ac172400f827602fc05d8cb9007e33140608cb1017202dc0d18ccf0ace003c6608281067102de05f80bb197200fc66280c1196203ec05b8d7901b6332465e85ed050609f409e8ccf19761b0c2b38d94834702fc05d8cb9018232c405c80fb051e0a246608cbb03120b3c7fc40bf807e33140608cb109ae332c625803f198a030465884d719960cdc0608cb1017632e405f82cd197e068c660873918e1068e0608cb1017632e416780bf817e04ee05d85c2817f02fc65e80c7017632e400f82e2817f02ec65c803f198a0304658806301720a0c13e8ccf1976159c0448f7d189902ee05d80bf04fe32f406d80c119620a2c66081890ba902fe05d82851976022405c827f197a036c0608cb100c60a2c66081890e7e1b6405f8cb50312064a05fc0c1196200fc66280bf09ae214a05fc0bb04fe32f406d80c119620a2c6608189050a32ec04480b901f600cc63a40bb817e32cc08b8115018232c405c80fb00662f442b9833d0176333c6e581a303da0b1c7d881891b2d02ee19e833b007e33140608cb101f600cc1e88c0107da02ec2ac83cf0e6e3c2c0f282c702750cf619d8573017e32cc08b8115018232c405c80fb00662f4419e8c01041232d40c083d1199e372c0d181ed058e1bf21e8c03f198a3334609829519790cf601f8cc5018232c426b8ccb067615cc05c80fb00660cf4354833783020cda19ec03f198a0fb401a808b0006331c03a843b0d2e110c6c8433b8ae600fc66280c11962009c0168cc9212e32d4066818101e2300419d84d718cd0cee01f8cc5018232c405c80fb0e6a1a9404583e7198e3ba466141a3806a02240458cbb198e170422040bf8676068c66780bf197203046588185010e00fc66280b901f6009c01682830ae6033407b8cc908ea1e9437e433b818232c405f8cb906760b3c19e433b997a0cec19eccc1034623e219dc33d01b602fc65c80c119620614043806301720f44356871d06750f4601f8cc5004e00b423a80cd199203c4172433d81b6068c66780bf19720304658803f198a00d41478289198232ec167833d08f2331c2f38440834702fc65c8339116200fc66280bf1972159c0608cb104fa0a0465d8cc103460b3c26b83d11996312e6bc8517199122c62b980bf19720ce40608cb1017e32e41e882cd197e0b3c1ab8cc087a300fc662847d189502fe01980bf1162036c1e88cbc916302fc69b80331aa60a14145827f1976330465e88b10679354e05f80ba9a6f00fc6628027005a11f423a8ccf19920a347b780cd01e2328e1ad8c00817f00fc6628033017e0a2c2b981e5058e312c23e88f8989703046588185010e02e407d86fc90a7146466540bf817e333219ec03f198a03046588087030a03ec05c8fb109ae332c031830920060cde28c8cb4817f33040a2803f198a0304013802d10a60a3419b8475017e033219bc0c1007e0514429828d0ae615646588185010e331403180b9004e00b435686af0e3a1cec65180cd017e0fac1e58375198e0cdc19e8cbb060a170482e4853a582214c2be86290231078608a811704d100fe6258cb9018232c401f82cf19820b3465f81e118e30d5c65e41e183c20b92625c1e1180200fc16380331f7a0d6a0f0d0650ab2))) (q (q (ReplayFast.packedGroup 6 0x154a5e3cbc702b605646a64bc78006055c67a4bbfa0f21f225b0cb61177e468c5e34d79811e03326a9c0c300f52fbe37d8244826b04d42d28bef0b5e2d8a09acd53026a2dc26a9c5a117dd352e04c80028faf0f943eb48379d823b241f08eca802320dc0088db09a8734ac3c387bb180934ee278850509a9134e76784d29a6f0a340f24397897601241cb4d33865e0da2686c4771fe5174629685d109bd1196232909c9a13139c4c84d07893e181a682c32b04560982679c4e5130933ae7e8865a99d318d480c4ce586860ca418f406580c601946cf42cd859a368a4a2c911023a24ea4a1c943129613944a24105820a000a670c15302ed2e2652a8aa917122dfc5c181c509b5335e1a1802699a3141c249860b08da03a46664ccf8c4e18ac2bf4ccd88da01ac233473d8956051c2da440989c63c9439e840899970d4496e4bc5978a18a48664cc98b1e1cd2663d1251eb9331633691409987399c7dd456b8a5a15aa660c3a7017d32fe016812a997b085c6224cbb806a008c099473b828e4b6479c873a99730f046684cb5996a1b7265bcf4f061d29ce53989d3023a2b32003c15b000d32d67cd813893c7278c4944cb3930e244c08e893c99630aac4094ca38cda3dec9538c9fa10211c24f1c8ff023a253a13bcb1b13c60474546427384ee09cc7204c9ba24a0b0a63bc6270c4218b46be4c75822204fa638d2151e7530660bf8c1881eb03d480542dd856a0b72450c0e111411f9e1f587e68ff30cac3fc4c4b98962342003c187000d30e60fc8c388d7f111435f48f98a0a23e219ec5070679319e23a8d8084a7094c7b04c5d8a1649ba62cc08d1fe92e4e29b8b92835706ac9944c5781a24bba40ec29f1a95107620e881c98a703ac6754c4f869e4b52626c06925c9312e8b790ac98730a447e14c33865e4a5a617c6c320790ea6194920c8147028c1d44c2981ce427218ac0e70629309e02c8f629833034c81a4139830a04e2609c257016d3006283852497d30a242e090b291b70f9446d4be38a0e12341d3846683d70a2c0f548318a52162c272883097a30ddc7c84bc1832e0db25d0c1e722424a725c2c2a3193d2bbe2ef8da69533191c5f8916122e20a346f9483190623c8a4bdc6f70495246e214901d084d06de0f181b691f313cc26748f78a120cc4875813a916314247a1489da01e119a429c5290ad5212631a90e490633c3c3ae481f8b36077c73147ab9e6e19dc816819d06d504de19781368f4b0474261473b823a057a39cc1c521d11cd62a4913f0d511c760df81c115851bf62f190908dd30e9c2a846c38d86139c4bd46c392c213944b146b38a161332357d01b185d1ab62ca92508d570d0c2f18f5a8263016c2648f2102611aa615582c28d4b39041848e4a8b6b10cc8a385b4835f06bc645468786864b32340c329186517b623a84868bbb011c1c9931f013917560e287830e0634ec2a441fd9e6e009a0f8c1fd03e1170e92f8b47071a2dd22bdc3910ae5063e0c0818e8aef14a431f86188ae70aac7174539874e155a26dc58b22f511f683d83d488d32a64548839115250f9e4868981023a24da1e8c0e701650e16220846a8707176c6d3435b9a6613aa19dc0ff0d6507fe02980ae83fb20c40ff881e800b001461381fd0b46165c5dc41fd984e0cec5e041f19062207c0fe81f118c10cf630d8f10867715046138468867300dc118823705121a0219bc31b17990b063c1870305821522174c20f0cb50b961c892f485c7176c33c42dda366451419f810f22460bd216dc29f0c150b3e2ee80cc858f0e442a3420f841e18ec31e86370cf20d1c5774295866605e2107c20f0bbe183a142c25f04ca19b4195916708d909561bc844084271d8c62e420f8c7618e45d0400d801a343467d823d1a1108062468ef683e70ac495841518c4a18b4177413b8662432209bc29f06c9044e15581c5188e086c704815b058503ee1d286c681b7188c86340c589ca46a2060c0eb015902ee31a907c817318ac31182ec816f03a402a80b11dc63eaa013c33106d1003e0269068801b003473482411c4d0036121823f1c3900165f18f2917d22dc2001c1f3018e030c2bd800303e6030c06d8c01000a33041368cf3197a332400680c10171001606d80051801000e0f980c50006003c48d9106801f000c06d80b703e603e40078cc7004e331424d900e801f036c23d800e816f000c0f980c7018603dc664857b004e331406d8c0108ee333c2bc813a804f036c23a847d1992003e0138cce8007036c6008003022632e4002c0b701b630047ba8c9a8007036c6008137000a32f4001800d81b630047b98c9a800b000c06d8c01040607e40028cb7034a32e2002c1f3018e036c60081f903ca32e2001ccc103e6031406d8c01001e044c65c80050112022c65d8cc7035a000c6618d07196e003466480f7017500360078089197606b40458cc703e603146838cb701b6300400680bb840632f2006c0db01f63002001c005001a000c16380bb196206240f980cf01b630041008cbd01ee33241fc8f8500e9001616380bb196206240f980cf01b63004030873f1f421b647cd8151000a0d6a0a8c0bb196206240f980cf01b63004030800f1992441c07b8cb5197a3e3c8018cb302a23e1a002c0db180202ec65882c70009044e06d8112840f0f7c80741f383e6080606d8c7683e7) (ReplayFast.packedGroup 6 0x51c2b2856789562cf22b2c5b51daa173c3bd8f5b1b4e1c6419a830f15a5151e21985cc89470c1c4b544a1961a2c245818b07161e16844814309994a33bc1838b6506122d6c5b6813512050c2663d801b060e0edc5b28391061200945b08433087a17e42fd85ef1d6e39dc01f8eba86130e4418484331ebe36342fa8dbc861319ec5b74307860e0c24251854716622cb45998b35094e12822a3c565060e0c2425185d7060e0c2425189670722159c5ad8b570a8e1e243af8f5709c246a45a5456792ce0e441838309028a129c7ab84e1247115961838309094619a458044a38c8a18c429b8bcd21fe18ba184c3070612178c29b8f6d006a10b621d85c4861332946778307000a05145b2842d07222d6c5b48309230110b62b38391028a151c63d83098f023d2425384fc860f0c2494886fd06120c1c251842d16662cd4250ce4515a23604548442d860e27cc183866906124a4430f8565085a2cfc5a091a1149629142f39111046219bc0108331152602d43a589e6885b0c1c18484a309420e4456e91a1085a3d5c5ab84e11bc6151a56ec4a1060e2d6c8d0842c89430c2418392910aca187c8d084a114973d6c79589ed8066492a250c5e70462008401984a08cd32c243348b02860f0c2c18348c397fa2c3a2e1cb0309ca2c12185cbcb1e361bf2183cca519de0c24002862909460edc2e18b65072237c4948830b0b8a0c1c33b8ea88b870c2400285c309460edc5b283911be2230c5b88b69060e18e42948ea91a420d1c1578adc9187159c6f885470cf61e245ae875f028e13046c789f5023634a22e1cb0911862c0a184c5c3061214dc37e8f1b13d90c264af85c306122c0c2ebcb4716822d0c7ac82f71c8a2b4c54982af25e50c262e1896707220c242eb8b5a861325944b385a10612170c4b3866907220edc7ab8df109c2051c015875d0f0e151c28489ee93e714447ab466987222c1c5878b0b24ba151a2e1c3090cd2170c32585370bc61bf433c8f1b05bd170e652830919de00141db8b65072237c41858b5b161e051c28489f2861731ec1c88df11186051c33d850913e90c261848f1b061618c421d838713da170c5808b39165a2ccc59a85890a5246845258a4294a33cfc27d4a4b8cde0cc454889e5038a047439a49ed8c62191431785e3234a30847ad45c38876008c01b86310b862cfc58191a1148a2d04337833113ce02d454981d50e9702640a38cd28b8710ac2e18b5516b62d5c94285470f121d2c22880952342292404c89eb03361f122e1c42b0b9a170a2ebcb691eae1384015875d0f0e163c8c045cd8722129c7ab84e11e99170e21d8023006a18c48d084a1949619bc19889ed180e04cc05a8d4a861732941848f1b17960c2478d8c8f19de128400283b7094e17345878b7116d22d8c2e186390a5237c4736830b1a41173600283b716ca0e446f888c3028e2f522b3c67b16d512862e08cef09422dc45b48b630b8620c45a944a1800a0edc5b2839117ee37c475a8ec30942398472e85671616051c6c7866e89430e445fb8f1086131284184895f0acb46844b2904512ce10b45818b47168629142948b3d095618fc54982ab038a4a22216c391085a29445b48f5709c200ac3ae87871b4910b67ab84e100561d743c3854712d10c262508ca5208a0edc647800516ca33bc2d884a7072239b46f88eb9085a230c184830b1d5219dc2e68ec30a4e14f413a8d2107b23ad42b285d72665230e1c88b11161620c458244a19186128431886451eb606cc2f391a10461128665288c30942323c3f98005076e348c5b281551b262c0c5228147013237c46fb8ce7088a32046fc4d93894e0e447548df1028e2ff418347f38c961fca691c3b7000a2d9467784a707223aa46f8830717ab363c5ea45d7a3c2175a183cb0f16e22da418386391a45363e33d833113e92ff633d8b1097f719ec4f94bd597ee19ba250cca5065e0edc337861d0b8a178c0028bfb17ee11242228bd509422ff2652cb3b0cf62ce2647cb5b18f719ec5ae4b6596ca19ec5b148c3850e230c33b81b491873c4430e86770b8922f605a889900aa02fa459c92b038a259a457c9c5038a27b2455c2b9025522a66528b48914f178c97848978bce19e2406c53d08751ff600d834318861a1c34092130c4e444c1168ce48d6704744f2439f8036023444880391d9e0e7c35947ef991e3f4a3f4c37107251f6e15584da8d170cc47d4401b80360bdc7ac880d00360bdc8af82fd0fb5196627b8f6480d30264125401b803601a46c78c7b101901be80a90be80d3363c406806922de16643fe40699b1e203424c806900de108c1c4916f1b261a2c31d831d0fd2196c3db87830eb21e5479188af11524604455908b112e180c2e785db0cb222ca345c31d0fd212640378069114e230c45e863908460e2401585990d151fa63f784e50fd1364e24c806f00d214642134d8f9b9e006a6c0c58f22f132861a382f498ef46ac15f4c738a36109a165c39110610b2616582c91b3d0b361668e5a9777046c26a480189ca3c8a3d0c20318e5151e29485890a8d0c7628287a082271e043c5870f0df61c2c08941918c5e0c740c8468786520d0c90a86868fcf12ac400459b8b362eec2d38b6a8b37166c2c78b6483b31f9c65581d91d8d30461438c768fcf30443f38ca09afb178c5fa4d4d8a1a135267ac535034a)) (q (ReplayFast.packedGroup 6 0x292e00d8f02948b006c6924a438036387a4f9c01b1f3127ae00d932c93cf006c62049e580362b12485c01b1215277e00d92229207006c97148c380364b22460c01b25a122ce00d902c9153006c965434180360d0244ac01b23f1221600d92809063006c745419980360662406c01b24c1124600d84908f9f006c93c42b780360ada3dec01b21891eb600d8e5e8f4f006c7fb47978036444a3c2c01b22010a6600d82988eef006c851476180361ef23aec01b21551d5e00d900a8e97006c82346e180363ff2334c01b1edd18de00d8f368c3f006c78240cd8036033230ec01b1da500e600d80388bf7006c76745878f2a1e3a2b3c11d1255151e00d92868a871d7c1dd4457990202cc07486068543403c2c34251a1a6150a0fec01b04a20a840fe85471c8a34fc96d84570bf62cfc5a089e715a62d0c2b38cd88bf7115c12882a103fa39142fd896688af115c58145fb8036151c69f92db0bf627ac54b8b57038604742948cc88bf7006c253881b25b625044958d8112d1115e00d82a103fa21945848b0725b6129c5858a811b02391456541fd84a20a842fd8457167e2c0c5a08b49148a07f44f38a93028e071417f82ab09b63ebc66a8b4288af30bc22b455b8a4e085c97b445784a20a842fd84570c3a156c5aa8b5d149227ac54b81c5023a1aa4384875f07762d2a2adc251054217ec22b855b0c3b094415081fd903607f222bcb09160e2c4451c845713be2a042b2c1c5023a3d743ae87610f0e1c2c16182c50c2a472222bc86503fb006c249819b1e6e07f433b8606850f006c89e829f0bb60a1c3038f11092e115c96485650b8917ee12882a10beb124c16d4287803633b42ed861b0c3a0a7c17192f70c0e0a1c7f2423984721b84143867882e3141c24985251a06039c0b88ccd004611022ebc5372589173624984a18bb6180a150c96d054212847ac455b923224ac48088b3023a331c35444a184a20a84250894d12ce151c0e783010c62141c2ad902520be0d4c7ad85e31eae35b4651859e8ab72464495890112d6044c6c545478662495a27ec0a71eda042495b44a1854218c48b18250861f403c96242e58cd234aa150ccef026a09445b288c3060e2d745b884a7153e0aac1508a53038a13f418782e5094113f631b864b16d614a494444a18036225433c92cd05ee1282187c4a709fa2b7c0e283350a8e27d445481470d523cbc187454780360d2419a819b196e05143de44fd8036071415588950c9a0d1c6d384a105ee4b34172c33113ea22a40a382e4894307149298fe716de178c5b542a1865e3b5c54f8b5d054227d44548147029e04bc5eb43078cf625b2172c4fd22321aa2150c0ab03363f72128c307054209441728b3716622c045968b330942391456844a18036129c44084a1166a177c4688f55069242aa250c5cd0a56163c2fd86410ab6173c7ad83350bad0b96150830704a20b9459f8b03168a39145698567003610cc44285fb0c3d0b96150830704a2259c72284a10a8e2d6456b82af1eb20bdc1728a968a8f0e442a385f51c8a2b6a2fac01b111e129c2fa92db16cd17ee29685fa84a3191431885db19da0b8c1a4825105bd19a65f7878a84a306d400d90ab231906d614381b52522094230fd2db168517ee1578a508beb14a4157864123a21eb2250cb070a8e2c3216fd04f101a4bda150c30709422cc459d8b01165a2ccc25385cd05be177c46882a11b4e0cd459b8ad10a5618f43c2871325da4aa452145d78a561e1438985f50ab50b7e2e684a716662cec59a85290b1618e416f8b370d0a156c3da85cf1b4e175c56845f58b660c322ebcb2f09ca196c17d8a908b9b0aac548455b8f0a1a143cb878124aa34ac10b821b0372207452142df96762cd431c8b330a52129c2ed838315a20abc86e906f13ca10ac19885c50c3a2f7a150c01b11a2177c32585370faa1f3c78d9291087644048c492c505be008c15088c10cd63f8c30344fba5f2128c30144a1860e12844b3855b0c96177c4688da70692166c27d8b59167e2d749428ad70a560abc31e85a51a4212945a544fb8bbe369c27d8b4516922b4c219852b055e18f42b3906e89f7177c25385d716de10cc27d877725da1e4c2e645d78b4a006c46883490bbe240c44790ab171e42dc92381c1149d166e29b87d51e36175c21d455b92ce156c59f8b5d250a2d5c4188b4a8ab7259c2cd855b168a2d245a1858b0c7217d46d38ad3055e159c29584330f0a1e9c3cb87870b7644b48748217148a06e440e45f5968a14ac2e7856709bd156e25385f516de2dac29589030bf6173c2ad8da725da2b7c52982af210e44b22fdc52b09bd17d62d2890307222d9c4188b508b37166c2b3838315a60abc5a48b430b1614a457485db0f4e1e1c87492ed038229122f7c58b05fa196a2cdc3830722129c2f78b6b15be14a415786410b3634822f7c3830bb6169425383910bde2b64157863d1a42149c2e2842b169e03143ab8f491d9917be1c885290c7220c469082af15a9175e01b91de8b9b44b452945c3886636322dac01b0bb6180c97c8ced0b8a411c2b2c62305c5128e00d90470d4112861838b0916062c1c5888391094e128458684330b863d32250cb03094e170c01587571e922c144188b0b24da1f52183c30712bd0c2600d92cf25c62f02183c96512ce0c1c18484a1094614ac2a3865713ce) (ReplayFast.packedGroup 6 0x16645cd404f868e0ebc32687ab0c660094290804f096a0cbc7888903161b14541b444b5a0363dc40e684b51e1102de32688c4809f02dc5a0802300ba013c21283dd0a2e108a290c3af0f5618cc012852f199603342908b0d165f240c0ce8d32961b406c7b884b5148514861d787ab0a5e4a7a1d7c3470f5602dc2908b410aae0ebc641864d1b4e2c3c14680c7050614d677e859e8a4345c43d544fb8a5e45841bb91fa8947406c25a4461a2360bd205bc02516aa1eac05b853486f7009430184a30c0902de1a884fb004a312c3268633068e02dc1bd8f091662148459784611ee11486319862b118a406c230c32f0a4102de01280b700ba0e842308831161a406c46240b78c66154429980b68a6b009429a8b5586a22e14066498d8b5e489229ac7ab004a155c2a9835109f6033424f860b01d2426c7808f211fa60d44012864d019a127c3d58603189614d4598862b230d0e163268b0f0cf20a3417a42998c9a328205bc025131a0a6430580b707090d461a885e10d412cfe1d18b3e96a30ec42a84b4f8a123cb25a6cfc10a4a126c7834b4b8c460bd25a2c2ff12752d062d78651181616645b44a978a5e193c012922f076a0e8c8fe8a96967f14bc1da8a969677166459a4b398b3227ba59bc3f307d6307a598c1e7191647ca597c5512082154a596d1af04c12b5e3158ad6961b33d464592ed03992b5e920855281eb4bb416d80f5026d263624b80cc88c30b6c197846124110c9e32690ef0ec60c9a47bcf5315ae334244cc8f7131510a644c8909085126064c084e513192b5e2e7914289f700942ed84fa912b0e6c44a4299804a0a623d5c3470f5527a600f80b08f5727a456b8b07093200946d387ab08d20d74305415182a207b2583c5a50b5e2cfa582c2b1067e084a56bcaef13d1084e8d99145229a084a54bc6350bf6290a1e9c49d019909a61e984b504d12a061a880cc86970d2c06641fd84ba07f41304a47969a13945a04a2d9fda03a4681485590aa133a4f8c92f09ca24c24f4c5a5115d16fe30e85bf019927565988fba864f0ac41a682f51d3a3f4c193803322b523de272897e915f19ec4ce488f9d3a0bd2444c5e90199221e05188309103129408e8c9b097d219619591e88ee30a443b8482b95b20bec54d48158682277a3b8c335004d17962558f508aef062c2bb415f82be00040b145ab828e12ac65b457789263002013c19b004d156e0cd912f11ed152e2f280cc85430a84848430f84362cf20fec05503a506d62ed81b4817707f459980ba85bf0a8c3b840bb92de07f405d8329109102ee4b38b2f10ca02ec16f888916890b7e0fe8b2f05be2b5c1878a97055e071417d82bd09b61c043878b5711a20cd495d8b58861f18d42828f11061e2a5c15781c505f6136c5ab430f8bb6192c29b830f0fa90b7e31a85051e22292205dc865017607f431a8b2f0a0a3c444b382df07062d1440a881b1056221c4408a39111d0b7e4b380bb10ca07f431a8b2f0a0a3c44697857713aa152c2ad814705be12ac54a8b51038a0bec95042df828e0abc59d82df12722d9c0e282fb09b5156e4e289e9115e27c425585aa8a972194597896703fa02ec28286351e2215dc4ea82af145a051c2a584ab152a071417d84db16723eba2a5c147165e152c17d892a8a9724ac0e2854b0ab6443a516cb2f0bb627144f488af05f612ac2a584db0a4e2cb44f749d59a5e29d44ea8ad5055607142558b3b15b214a493545779a5e286c4d88a47145a0aac25582fb16762934294858b0aee473c2708a8085bf14ac10d82de95031ed432d4a39828e12ac59b4865960e2a040fe8b0510ca18d459785051e22259c2558a39161a2d166d38b438bc218dc565c75d0c1528e651c81c50bb60e0c56582a905f6152c26d8527165a2c2a586cb0514722c1c5408b0d159612ac0e285aa967f16645af4b3d886612ac0a3919b0a012cee0a388d1066a3d422bbc63b055614a42c58576967333545a7417182e23b5a59bd14722590b7e8428618836b0b8c0da82de965f07f45978b3389e63d5a597cb2f12d92cc60a39262965f19ec4b74b2d8dfa192c1874b118712046c9004b0f8bd619e2584c7810f1a4952581c64b0d0d2c061a18c4312052b7e96e80cc95bb0aac9294adb868e04b44614ad185060da205dc331017607f2549cf6d0f8927d61b486b3869206622f7c3030d1515de2bb8d210e160e245dd8fba8acf178c51e44698c6e4b1c45941fd83fa11a41948f570a224092234c469169207f41a186b311a22d0c31c8b410a52159c16e8b3d185e2cfc5498ad30bde12ac8e787b48d6733bc234c1fd08d21acc1a188d10ace0b7418146b38686310c31b86808cd30a6c06642dd8c9a46cc16e814c8a4342fc29082da8acf0d0c621832903360da414d866888d330bc0fe84690d6604d427c812f13ea159c6c345bf833a149215cced1029a0ae42df46b3a2ae04d427c8bfe88d32d940fe813515a20edc27c812f1d82361c1c886b308d12b461a18c43033604ec66b8509033613e41818525007e369a334c4f90a8f19a42a349f597f627d22a3c5090a8d134e07480b285330a64305401b8036134a360c01b0d812b1600d8d78953f006c967468780361a1a548c01b184d294e00d8cb881eb006c07a48f7803623da3d5c01b0f55294600d92cc859f006c1674a4f80363e7201fc01b007d))))) (q (q (q (ReplayFast.packedGroup 6 0xce629e8339087120de29e890c8faf1f5c7588b6b1d7e0fa475a47d7906e1f5c75e83eb1d652dae1fa83e31d8d2da66a3825c96cf16244d5490d9d3e17123ccc54d21d20e445c144398872172a13cd0170f3109c613c82711ce10ffe5b383ff080e0fec2008c94800f3a1c6fd8e6f1d5e361c0038d1e91cf077c486412381fa048c94c48e591ca239c6b94b6787fe2d9c1fe83f519552d9e64c84031d7d1e8623390df03b10ef601a83bc87ff1e841ff83f707f232b21ffcca907fe3b2a5b1c5d90bad2d5e8d9833f16ab3a741754b43968631a25a3c3db03b1158680781d881eb03d48bf455f968e157c2b08e98968f393c2ae8e588c070b3c3014b439c9e0fb472947a19d823af42028c9683f31e848be8c5f03f238923d0ce470f42384a59dc05b077915e62bc83da9617067445940f5a27a03d257bce0f19fa09047204ae38cf62b8a126c24d2461096e6c48d2a83b3096c0ec4af39686323475083ed1d2d1d0e29587428bd3104429283590bd1230614185ea8fe3192c2088a51118214922c9c38f248a4432204c59309020e2c20440eb8fe2139c3f1401b9ac2218c1d8850b1c46484402a801b1a7a02b407584411e4d262e273898a95cb1e0c3ca8f5f247a2bda507c3a5141d2b7e508814717652b6e0dc824895a72b942738ad2958f089430e425189ca0942537c091011a098a422c0911089293684a878a948f19b497549f39722139c5a3437b86f6291a210d3170841187e516861e920f0e945078ce8920b24142728906930b070c8e6465d8c661972094c129024e27ca4a2c945130928e60708a34941f123475691a72141277e0168a4c93bb0d0c56d499181c634323d5c0e10f551ef63de83a18a660e8218bc31718210b861708c74931f12c462e488d88e62232406c33110192606197929284ff09fc5d0481581be3192400c98113491eae23a8e048cab48544ef4653929e13944a8459989ce263a2c8c67b084915fe1a18b0e8623066c28492b702121f120a4c67b02910a2e196817c83c70abc18841498ca2013c0f1828b029213c4181855a8afb23b485888de8293052440a859084d30bf44a441e184ae43c20a4c28b0b3214bc31981e3009e194418180250a12192c198819b02761a2c54f83490cee03a40a4857d0afe1f140f082688b3320542cc45918b4a2672145c8150516343a20fc80114f10ebe51c8591141d0a2e1d781e309e20a2c40a86510ca6065441483ab23e20f7420f4653875e078c278828b0a0a00942c085248bd3067456f4581833a230456f43af8cf6160440a8653075e0bfc2f48945262a1c243af83bb0ca916662cc89a28cab16645d74653902a24422c0c67b102a244440a8985009e2054328830305fe16044a293150e121d7c1dd86531eba2e8a2c0caed13ba192c3438af308c22b3a212ccf313210a2e32a881503c60a2c563867b03c61954145849b0b020eac4148557084a016477e4581902a16040f186550516141424686350ca22cec5be82a921ae28e43d58bbd0b162f0a51cca130b1628423d5c7ab0b162eac5358bb3061e2c9a3d5ca6f175e2ed45dc8a39165119560f1848d0cf620540f180250f5619542088ac68f5720540f1802508220eba32ac1e3102a1604012865519022d543d5841116151eae98a811d0e121d7c1dd8a6716f202643d54b55902a078c01284110bd12cee0278afb0b162bf259cc11d07752cb62728a088b030cbc2c086331ddd2c2e2cc8a128bd3013c585458183c620543288025032a104624d88c325ba1872145c505004a18742f492dd051610442c08629046a3ab2585c59915f91096278842509623ab2583c2a9159d2be61d28470829318b43138149199d10462c084110afe08d470b43ad875a016426a4ad98c7a18e457c4a97865e2cb440e4a4d865600d400f89df044a03324c6c29f1ff520ae2c5898a902b078c24c802516a911a633b84688d5f129c60145af865220520b0c14502c10f4e1a483d30c1110a66408428878348b422841e383c62d040f1898d152e0f0431a8b5f0b3216bc0f189ef149a1abc59a8099009e0f045b38ad9055220ac31a850521ae2c2c0df91ff0436401a357c3c10b5e02ec24983b11fda3bdc7d5855687831abc1e081e316722c1c9134b3983c62632583c5990b5e078c0278ad9105627bc98a87090ebe194c08e8f5d16ad292608e912687830ccc284920907811abe32981e3160e21fc0f1898d0b5e2d8c15482fb160e2d0491380251672047498a91270e120e243af85570aa23d7480d86af13e601540018b65167602645244b6589263bda5b1c04f0b322b625b0c63516bf141478841e38b5e078c1834b5d855e086c7a34b5b860604ea5acc0eb04c1096e12d8ca719260fdc64e4b43990e32241f98e92967f18cc76b4a97878221fe3198b4e8f5725142a7c12f0005150e155888088c34b6408e85430e110f062d780ba86f7139c2748b8a83c70094625404f8f56013c43f81e285330eac2ab41e3809e19343d58633004a0dec23083c103964af40f18831007217ec5a0862f1662153c14c81071ae911863d5864d009e11845a081e38a5e009495e855123f6078c59f446186f61eac326901b24820d440128c4b1fa60d1c230437b8f56013c54b8b4106f600945a14b558c6e182a0f9ce9d03e60bd255cc3332411148631d863915710e861d08550875f) (q (ReplayFast.packedGroup 6 0xca417b9171180a2c3c3db80c70e221d643b9867b01662514001841f175e24440828483013227da0f7c27f190601bc319834703de0cbc5868f1083df3fec8b88347025e369c32682dd161e075c063828d016633e44758d671ab207bc6af427f80de09fc5d18da706a215ae2708651185e03ac2828b0b0eba1492132c32f04ca0cfc1b28ba706d1149e32689eb0d0d14761988326898f3db44f484e88547066c28483311ba109fe8b8851d190601bc13f856a85370ac4194833f228a1d8c4c5427f853614740378b7d0c660a8c03f83470aae154c13f80b920be131c7324361a29a0baa120c12f1cde38f468f8d87048223aa14dc557053614741b086331dd90a6e14d8c830a3a15ac037429b8a4e48a428e806f0536079c30c83550172154a30cc06f068e0d9a293cf2124521474641806f06ae149c2b5c8c11b4d149e037829b03ce4a6c05b451da2e214720dbc2b3036d1476641806f0a3a0d1c3268da7161e031c146807f0b3d147603783510c16127c03f91290b3d14367a0921e89d3066c28483111525130e4b884e512e512f61a38da7165e2ca222bc45721ad12a61a3864d14a1115e48791b2825314342aa812925d5107e5388a5514be1abc534438b860638b2168c67b155101be43f806e83f319ec559406f83f22ee403741f985fa01be5238b7d0a4e45c494e81e900de2ba41688a7715c2320c22b841f065e0a7c619920907161f2428f81f888af1474569441f945e06fc575865b19d61edc56687030ee60ea48ff814515ce185c76a42d185a2147429342d185a2291c36142d18a4e0b4461987c922e24a7414f81e90ca22f52168c2d1190645c4523806f15d22df432d82a90f6a1c343dd87911796296c52e81df0a5a0b548e7856d09b2295a168cc8316fa149c8b88a4700de2ba432d87bb0f224a740f48ab11272077c2b585cf083e30cc3e482d0883f2a844e48a1f08ae0264680406f883e1394274806f0a4e147456a441f8a4e45c494e81e90ca2107c14f8c330f922f52229c11d0905107e20f806f22e22df422983890aad120e6ee914b0cb5114e22987b70cb6184431c8a4913b5114e38187590f4a12f493d89ae883f01bc293841f09d2147453a441f80de2df48b88a7d0c72196c3db87590aae0e2420f438b93020d0c85f42d1853e45c40f4859e80df01bc29382d1138e18f45be86190cb61edc3ac851d138a0e2c79289ca85a3320c5be852700de291c30c863d0cb61edc3ac87bb0f2214743da870d0e8e24e48b8863308a615ac2e782d1216e144c78842d185a2287450d92331441114e5538a9b07160f9c26142d183be14b42b5856d0b9e019c16883890aaa188c33c89dd0546341a168cf23097a2a8c54a883d0c2e12a422982d505a24c2c24181891f3631e230cc4e909ca2a5428ec4991ff62e1416d89dd18da18da037cc830a4e45c4523929d03d218644dc8b7d0c7a196c3db8703262a1d6494e8633179626c4197829f1e2230cc40e8f7b03f2147428f806f0c0d26e65be863d0cb61edc38193150eb212642ab82db071200ac4dc46198d8612647fd855305b6483c3158ce5025a18da293c67b1292291c33d8c830a4e2acc5cb8b550c3245c45cd461985522e7431e852d172212ac83745278cf624ec641867b141a18f498a870b05522c4c2aa852724321862589c38924322c4a506ca15139e2df450684a722e2284c29691cf0f6a2cb460242698cf609a2589c11d24ca4c524fbcb73162646644fb49b9a3ba26e25ebc30306d92f561818c7c92f725ec3834bcb8c7a399c8ee4a478532291a5e0c32f2411291e5238bbb85fa2ee617f8926948f291c3e99171148e19446ce830303e12ed655a81471395291e5be86510606291c5da4acf85562b3a167c6070a4a06741674bb59c5a39cc1018c8c948f4a9c03f8fe901da291c1b64baf95663d7455f4ba78c66435c1978c29033a0d642aa8ef90c560c82001c12f128a000a5d1c67b174334244b64b8fa24648d25c6d20f06ae0c7a5becc830291231e2ec91b691731934587442383b2108c05d45358186032489485348777231c1dd88b8936f086c5be48978de226da11bc897046d108621090a09717178c97d49b78cda1b9c64f43d187a2320429249b5933210cc4bc42a18a6e0a824d8c9b5136626dc91989b084332e4c10c4b09961234aa29fcf090a7d2ca62f380cc89fb066c3b084fd0199078602a81e085972c9c58f8b1716360b2c5944af395e602ea5bec14718a9281687490e710a527f60d9823893f70d2496e47f1842e10ac81c46ad940a27ec25589fc8bd317a43f845879a62161c3564b778cf61edc2128c048c3b18742924a05894e12945024b758cf62c9a5b8c5db236d2dae0a38dc096ab2e742198b7496a71b2c828469f910a3c0221cc3c70871172e2e585c50bce4442300c64d1fa60bba2dac69f0c02000a0dac5b5036a2dac31192f683af28f40eb8678912f08c47958896885b188c21640c1a422014c060918f08cd10b6338842c841f18ec31c820f171a2ddc9238ba68a0312ac280498b96aa0c824b3c98b12cd27ce4f984e509d22d4a5b7cb83175e03145cd4b6d8c7618e45d34501828e14025b5d2f9255600dc21d490d8c962432218c4311845243629b8c310b8d20de21289aa8ad3141c3d0453d933e0e3c4c343d9a1be0f6401b8836887314a42b490e70a91) (ReplayFast.packedGroup 6 0x26412f8263064a0a746d382830ca2149c8978198864b369c2f18283054a147407484e884c70c3c6d3841f0506097c00181b501320cc44608483064a279c3bb809104c50c9619284bc89070c3c20f825f1b4e000c1418347036a02643268331054a35140748a5109d20d1c326833103e70ac48d98b8f03e5107e1878347000606d401380988643007429a430f800606d404c830f06420d5c5f98b4e8643000c0da80990ca217ba0bed14902f90c3e00181b5013219445ad42cb866219e430d8bde84bf000c0da8099225e097c1a3880d1b4d097e00181b501321944897819b0662086618187ce836b19440278149065a065410c85e30a6e4c642e3409986420b2c6d38347036a0264187867b083e070c241825f10f632c4477425f9b4e0d1c59789030d82033412f828d0f92167a241c32f097a024400e8b68883f0d1c6d3830f0b9e213c55489cf151a2afc25e8147127214ac6284321836a000c457430f843a451459786c0859706d404c832f00060c3c165841f038619ec19084c30a0a120c3db8c0509c2134c4a388ef17620aa427384db017617a45e144d3838630dc56788128907070c3c187031a56120a261c1c3129230dc5ce8b870af62caa190c099036a0c3c165841f0cf6070c5b082c10f6e301417185e306420aac7dc84db0e121d7c5b742e396c21944171833506420aac7dc84db0e021c24387875f206232f45b742c183861c0c1608fb9130a29ca241c985128d10a655982511575107e18781b50132486c33d8abb155209445b08ab285c748fc42b82e285970b2c04c43d192062f5a1e2cb2f01990c3e0018099036a107c16586510cf62dd44708bab05560b8c19a8adf0bca2eca171c32f120649c2165c6511602134a0dac09918660b2c1a3835103690b2e04c825b8ca2083e89e92ed16164a520dac777217d026610781b5068e369c12d82130c9a053c17181c30cf6183c18782cb03ae0f1404c88250c1a23521e2cb0f1182003406380b28597096c10781b5068e369c109814f05c6070c33d860f061e17543db8c0509c21fcc2f382cb0a0a2e8440485be861f299c53489bf14820c3c25589d50ae633ac2828b1085c70f140e082e2878b370433d8abf139e051c54642139b4e0b742f1821284b706d46d385cf041e19441c184df0716070c1a88aef0706369c2e7825b0baa1edc1e288130c220aac32d84e10ca615ac3ef8482878b256415584db1341096e1e2881304b60aac51d43c5947e1f6c536438b927214ac1c581c11612096c10d8a8308662a221c5ca1d135a2884511873d143102664fd8003041e070c33d838b0a0a248c2ea87b7180a13841e885bf0176139c67d8b79013228221c5c20f0ca219ec0e1830f0baa1edc41b8c0486432c7c2728b1a861f2954520857b14bd06d60da8651041e070c1c542cb89c2000c32889f308520b2c67d82ab1712136c04c8a12836b19440da820f05c607041c542e38cf6289a0dac30f041e000c17186110c7a0f140da89471026486a171c20f05c6070c328838a836b06d497c83571c590b8e1718939061e083c48a8d410f0e1eec190865a890714142df432189c204b44f8850507a20d8c51e863700190b8e187812d064106d6171861b03690c3e32884830c31083e00184c3041e107c30e821316ea0aac33d8a6b177a2dfc5088bab061e2eca109c3470562084c16e461d8006083c20f84c30ca218645ba867b14d62ef45bf8a1115f61c748ee821b0132401a30cc32906860ea4269814d0066007c01a920f0ca9083e00184c30ca2137c30c8da715de173c330820f0c3a2db428283511b4e247c0df8ceb09c215ac3fd85be8c3b2c9458a8b23163a2c841a2c52d11d1083e00186510986137c30c8da70b9e198457783450c3a06fc00191371132083c661461d8c3a26ea330ca25154a273449c8a8b136e2af230cc6510006130c26f861912aa247c94687011e921c3c330899b12ea20144ca4661940e2ea45788b5d173d1876530846114b1186632880030986137c5128aa5139a24e453d8a8b04360abc55b8b3d1579147e27284a52329137e1a188d118860b7431b84d386061a02261c4c300060cb420f814f16ea19ec5358adf037e3702261c3430fe60b74328848386061ff220fc67b15850d8e31b860486c333b4625434593c22c6458e84e508a50cb667683218c6e4be217ac095256d0aee0e18a2685330e3405d428f872215320d8c1b10b8d09fe147836884cb0aec8a9425d8cf62512120c32d21dd07be158888f064102e608e8c76800745c4001406f89e21872001c27f0532000c32e806f068e000c13f8c8300de07bc3268da70506230428e8553170a155c94e80b9166218ac88f836305ea1b9467041ef804e000a082d1452366448c1b040b98aa64a7459880b8800709fc14c91710006320c03786511b4e0b742e789830296200426186530a5a137c62881470d59000e13f829900de0d1c082917100060a5c14f8c83117201ba082c06f068e000c641806f020a369c14191710bd50416082800300de18cc8b88553253a18ac3118b3105da144482f41058006134c13f8c8300de2df408292af048104161948661228a46cc907827d0066243c2df4003990601bc31981ef00060cbc132825d020a0d148b64105865e0da428f8f10800709fc0f7812f1ff6320c0378b7d068e193428c836906d6))) (q (q (ReplayFast.packedGroup 6 0xe3c1d74113838a044a214c77704c10ebe1e3863f100d0e2e807902b08dd0d068ae84cc85970ac41a690ba83a30e2c2a082cb003a00bc0e880c901860234048804f068244bc09b881b054a0032172c29105c90e2e17b8da7068e19ec5a2863716160daa1a0c2ff12290b8e1e38e3885bf1f548078b6285a3152c2e342cb85ee03d41c542c181e211c214cc895121505ee05583330a1e43b414c817a836b12346004073836a01ca05ccbbb017106d60cb850f0662445c54f4073866201cc1b340b9836a1a0c05c42138a1e3f1c19891171e22188415180ab042643b2151c3310686482c52242998212462a039c34300e6029c4ee40738a1e0cc41098072852f240c6824263a32e462c9084213a2921f120dac0b90426098c05581f90a2e340c0da84e884c702e43288263005213a405389dd16b5098e8978263014e12547b592b70622462a131c9dd16520b2a109c0b90d0602e42a080c50132194410941f983f20a5c1314287806e464a128c97d0681084e0cd850906620c0c95982570d1507e60cd912f004e335c35941bb898e0a8a062c1cf013102e65dd80c50b46167405c86510a8206ec0fc832f0a0e2d84337812f128a0c0c5ed41f9853e3fac05d41bb817206ec06241c78bb6123a0ddc5410b4602ec0a4858b0b3a00945b880cb1346178c4864171891a141c1d284f11d5a34ec29291a71eee11aa062c0c50c6a2d7c10985b10ca206ec0e3861902e1071e31d863d05a228c20b8c67b018a084c05c81bb0a1618d40b884d28377084c2d886510c3202e410980c50a8216c448380bb0cf607e490d850b0c6a14ac2218171109a289c55d8a9d10962a346028d4304360abc3db81c703761ea43ca84ad095e12ac2db8435215105c62d8849302e2138432d87b7238e2b920fcd21b142e29e427382c0818b031419480b9068648540fc80c50172078c16f80b9018a078c14c41f9867a313c1e241e386520d0c90a8ed70c3611a433c40c5818a084c0f18c37017217d433d894883c7031405c82130a56078c2fa81f90c7a19ec54682511575078e05c85f50cf629fa062c1e305be078c1098287186e02e40629253038a0aac6958a73239503165198a2b018a28bc39d84e10aed0a1e61b89af15ba274a0f1c2130a560a1c90d83af05c6287c5428aab155a0abc0a384ab03c50b8e2958429055e28641718a868853147c5438a21156a2ed425381e3a042078a1d7d21b142e29dc53c82e389ca0b0632d87b70f063502143d21b138627044e489cb04a30abc28f42138172084c12882698c6a142c78842518426094419780b90a0e0cf486b86210686482c73d841f21110946109825104d202e433d85f5173a28545958461176109a613480b9050e164460282c10f6d06d628388211e2218840da42518426094449c426986861fe2128c299050e02e2109c251017209a42a083af0426241c05d82e30cf629c2171c5d50cf61edc5d884e71809084e05c850b0c6a33a486b8721042619ec49142138baa071433d87b704b6301415e84e10e0e0b8c3c38212875f094468742e38bc6192c4fd86fd0bae16fc807425184a202e413491eb025a1504424820f141e251c05d863d0b32196c3db85d512410b460e287dc84a309a449c80b923d60942065c3290a0e19bc30d8621068639ec672920b0cf242242e08885033a1a7c23380cb06d109a613482d105bf0b7c2c8867b14be114c4df42df8baa2dda168c2690533164433d8c0515662afc3db84a70eb2251425f426984d20a644a382d1137a297422984e514c90b4631e85d50f6e260c32d42998b9a02e2134c0b91036083c49c4251825a083e24985db0c160b7c33441b5845642ec87c8340818b26bc2298a2e817315040628149017204dc32881b506162e020dac5a30b1605240e792ed131a176459a40c5836a02e4062820f04a204dc0dc8ae3055219ec4098b86841f03140da80b9041e094409b81b90cf627e43f9833506862dec7db8b16841f03140da80b9041e094617d8ae2841f04dc0dc8ae30552136c33d8b828227044c69541b581720b44062c1370ca2083c0e740b9836a02e409b8651039e083c13440b9818a094409b853b0171096e1558b06817304dc0dc867b039e096c30780b90532252415491cd10261c1c38587870f7e153432d8391173a178c45382e285332e6c57e8a4d0f3102e633d84db21d20aa43c4878b15da1d7c385839101710a3e89e8c4a84a304dc0e78b610cf6096c3078428818b03140a484c306160eba062c2510a8e031417d88fc818b04dc0dc8299018a0aa48e688130e0e28043c3828e853304dc0dc80c50552136c8e6867b0e0e1e1c2a68391053227fc4638a02818b275c1c8854d0f121d7c06289d884a309442ce84c3139d09464e082fd138218f409b853b04a1151e09b853b96c2073a128c9c904a2272a29acb2915021a82293c391098114760e0824889bf14dc52144c3865a052209bc099026e0e2e17f8d0e8427268c39c8922826f026417b84c3009e000c09b82131b4e0e0c2e7927d05fe0e2a09bd13d22fe04dc0ce8a8089872eec04c42998a820a6224bc58f10a506de29d81b681b7036c32f44838bb2166a184c32f0611107e0618b2e873f125c516405380a60e7a192c37311190c3e14f8a96816f0d1c05b4263a25e151a12fc15513c506665fc8c1281330c3c20f8003036a) (ReplayFast.packedGroup 6 0x241e48487890e33f223ec6771cb10f2606180c7079237fc3cb8e43001217921e4c00918d200ec20080f11ca636d4348869b07923934340860887930024634803b080236d4348869b01e2394c2258f1f181e17a2004c0e501da33f46ff800904db05540ae815901ee3572004c0e519fa03c472980091c9a011e22580ef1c8610040678f1f0d461d5430e848a801300247278377081e0f52004c0e519fa09b472a80f11ca6011c726868101e2394c23a80ed1bfe039467e826d1caa10043d587510e9e3e7c34d8c0f1aba11f400483c90983135c2f6447d81ca33f407686091bfd011e0768dff01ca33f420080f11ca6033c22580470f561d443a78f9f0e561a6c98387e918fe02746cd84b71aba05543d7426d81e2394c067847d1c9e019c23a857519fa18040778e430c923934225826d1c96395c2fe84c10ea23e7c09e86a18cee157a136c0ed1bfe03bc7218085080203c472980cf04da060c30e874c8c931bc4300c47d1c9e15d467e8c6901e2394c23a8401019e19243a886011c9a1214340c443088e19a63658e508c13033c60785e90139180623a844b090915d607280e90c0115be19a836a88fb11f467e80e5090f03a40fb447d97da395c84f8e4d080203c472980cf089611f472180ef18d218242438e590ade19c4924448788ee121a2b7ce4d01e2394c22580950802033c5f6856f0aea19866df8e508c1319243a845759dee4a4223ec0f11ca602545f68e5708020a442fe847d082a146407c447d87b611f44b685750c111926200869318ad18762fe8e568c3310040788e53019e12142238cfd01d2390c6068e56880303c472986191caa100472b461981e2394c30c8e5707ee427c726461987be03c47298b431c9e0f84306d2a71c9918062f28e4287e70fcc72b4407880e395a2fdc14d1b8917be3d1809f047608fc7078be91c8117b61798d9a8bd335740aa815901ef025c6e240f181ee390c07885e5987231a22eccdc51d3a366a26fccf51a6d05ee0cd80ab0a0e137c0bd82008baf000405c927c8b9b20547c545c98a1e2ae22e3d2d90e023d2438790a70fe242d22dac9df019a05341128c2484730a4c8ee81bf12f5069e1a8823903ae069c85f8777186505a60b490c28b47036433f459da26e02e465943d386ae0f4a2cdc04b1dde3a3c2468f7a8af713248c5457789ee123448d42cd8112412a164c6eb05920b322b9c01d00620ee2243c5f1090d0b8e57f80b915f508be19f8c150652451411782b105c62d5c326856a85db0cc4176457192560be400089408adb14bc32391fb1be60a341ea8bf083a30c040e8456b865207ca2a5c9890ff108562ca829303be08548ee42a1988a4c641504547837e1c6a2a1c01d1aa5147e5a9918481cf039c8d7450d80ce022c23c8fa089d3225c1b4446d811a024c23644e789e203ea26fc48d15f1134e492821b12b9133e2c785290ad9131e23984450f8113061f085ec86330c6487f44af808201d466d80d91c0512b64f68f0887ff2ca47ad427984f20ffa24ac8e711f90ef600f83bc88af01fc078930488130a047ad43ef83d635b47ad43d98c9a0d1c286431f9ac2000a17fc25d19650bc61f789248453189417840018002391440782ff0fb106de11481b685df18cc8b1400180020bdc15a42ed8c663b82175c5b50b920f845e38dbb178e338c69c42e5a51e322c7ad42e3a2464a3c18f42df8c5235242fd429b82f63aaa0f6c67b03d9000614d800105ee369c1a382df24f90a6e14d82f71b4e0d1c16fc64d0c6611bc2868c8b0ae21fbc2a9881105dd0b3e056801f00aa1ef2037c50500dd05463f7815085370004722899e85330f1c20440b3924a25e40978cb30166352c48941ed85fe2b0a0f3c64f1b8645c427d805d2619074619884a88227079c4f681ec80030bac0e8880f0001041619591b0800300040e882eb127903d62828635059d000600082eb03a203d42c78aef134903d600082f701ea0bac00081d10a820bdc0e781c302260a6408286370d1504160978cb317b20a6c4ae91b3067e115c768801f006a137c082429b930e150435487350e12184c294875f0982269429e88c712dd044e492829b1352044c4ae82e50d150a6628286350002070c86b8299059f1264278831d20e60b3a14cc1d105d6264c2a081cf12de0a6432782de853326941ec82e28227249414d811312b9000617b82b505d60744000849505ee156c4e885411592073c51481c10c9a1a1c560814f16d62a3a000c2f7056a0bac0e8849505ee156c4d585a1038615040e78001025e32cc6ad400185d607444d585a1038612542a082f70a0a000414c864d1b4e0d1c2df828d05d900064d582f7000225ba24ac2f7056a12b424a82eb03a2150417b81cf1452070432684a90d0e2b0419887f5151e2744659814f028e349a256c49503a20bac27082f70386261c32684a90d0e264c198895d0a86244a24ac1d105d624f40e882eb09e225bc4d585a10a820bdc0e182b50003073c49282931c4e1f4c63081f118b23fc466f8cfb033a38ec6fe83f9000238d215dc0a901f10ad619784a88567070415d42998c5a0acc15a8855099e0a6409542eb8c9247020a8c6490c62054417544718382070c48a446f80660acc30041139352044c48944618fde3ccc7e94439a3e2263a21ac4f31ec90bc6314862d05e10ebe2c68438871f)) (q (ReplayFast.packedGroup 6 0x2400781ff19fa016c72981751caa01dc6cd84d70a3637fc07b8cb5183101de02d8e5302ea39540168e4d001e1ebc634851b229a37fc136860880b705d472a802d1c9a0f8c007800908ea160c06b816b090a31a43a880771f3e4c1c6cd402d80b600b4727811100f21ecc7284111805a393c0ba8e5507d20fc40988e52805b016c265800f005a222a03cc009095e11e4007800900b6119467e8c570d2e1d540d485131ca5016e0888e5300f2393c0ba8e55083231a41f881750222394c20c8c69001e314c67e80791c9e016c72a8c570d1e1a547cb876d031e12dc09981070212366c6e284d70271063e0ba8e5505a617b2088c0791c9e05d472a800f00120fa408887510d26063c72882f319fa315c25742f388ba07fa088c0791c9e044417981751caa0fa423a847f009a31a406e84850886109c96b42f3801e32ea0d4c0dd05e617a4242418f82ea39541f48f9f09824c0a088c4b71c9e05d472a83e908ea13044b184eb0cce0eac3b48e570e6211f41e7407980b600240d48079046a394a03cc07919fa00b40508443088e1802050c1751caa100c62b86970eaa1a5436f86910d360344007848508ee11cc72c8e51029a024c2f78dc51c8630640888dfe80f305d472a800f18a6394c03c8c6901ba100c17987510d2602847078fab03ed01e60078c5302ea103c03c8524805b0ddc0168cfd031e0f52179c00f18a6394c00481ff02ea395406e84030075063e2078e570b1628da016c1071b3604246e28185010e018c016837700122fb41ea83df081e102c6348e5301a2315c347907f019a3964133904882eb063c179817507463934264837725ae141c1c543a3874605d40c780091e0e31a40b58473090d0bce17983a38a2e394a179c009001e07fc283818f08fe0bcc27884c911390bce007812e831f00247838c691c9e05d428b8e53168611d406e816b1c9a13240c78443090a17743a8418f82d6393406e800f0012427496b8cfd06f2315c7288697088e36420bac00f09e204ba0b5c00f0b06336c7ef87c082631064634400f801e33f40ba8bed17bd00ee221845d0cc1003e0aa800f1c9a063c63482f31bfe00ec72983a30bc900ee01d8dc502d604c220ec50924122f42098cbed1ddd00ee1798dff031e31a401d80d1001e39340aa8c190dba1b6c349869b18ae02741ef84430262101c72a43a38a12149484f8b4285e7063c0078e4d02aa146c0edcc691ca6395c01d84050d0217f20c7c3a3031e003c72681db0a12062c292418f801e011620c8e4c801f003c06880d3074631a2007c1550012156c72a82f31b36063c20e800f25c2394c72783df08ea01120c7c15518d23b7472985231bfe063c2ba86dc8c1337141fe8edd18ae394c34a86df183210022adc4e10ab5180678d8e508bfb315c068905a83e331a462b81f703e23eac67e45e9888e33f22f2c0e10076315c348869b013a4414221866881e331a4026c04d01e11776634869318ae33f40fb858b833207c22c1c0090886112c0ff8cfc8aeb1a4c7ea8e568adf25d44bc858b12ed12be7838c688917162c5b34487a01e394223ec82b1325100628d8dfe87473f046ff436b825e04ac08684cc85c32fb478842b797da41cc0fb426f8a3239520d4c6ff18d1064e2028e568323035c41c809c82b345346e2411188ee22a472c40f180123bf2072c44b0bb9027e00490551fa501c6004807e808f49a404e4045889649a478f4009808a393420080f1013e011c63484af0d2a1b7c0048dff0216033c0c9404780e2027c6ff800901ca33f4023815902ba37146ae879f009a22aa023c0451c9a03c472980e5008e33f2038c0451c9a002404f8dff021603c472980cf02aa01c40aa80451c9a002404f8dff0216100407880cf18d23f34257407181ca33f47eb8f1e808b002404f8dff021603c472980cf00e231a407780e500a2390c67e8085008a395484f8e4f00ce11d408881a903b635740bb80430322026c34c856f0e7e392c137847c83b7106c7f441a9813e37fc0388c6900a2039467e80451caa044420d909f01de0024315862708020dac72b85830d4227ba088c15502b205746e28d5d099240ba022c07118d2039467e809f1bfe09b40388c6901ca33f4004809f1bfe042c0788e5326361b8c3aa8111008a0ddc1bc8e4f1ca2111c3d5411181e2394c04f8dff0012042c98d86db0d3601c463480e519fa03bc72180cf03b602740d4844706f23942085c1830302392c1708d9a808b039467e80090c4e18b40618bed008a010c7078d5d02163132038c09f1bfe01c40888d9b0302121c34a86970dbe1d547c382b71ca209b43668cfc856f03c472984730c31044600481111fa5027e2458e4d0186031c3cb8e430eee33f40768c6901e2394c340809e8353002406380c30476090c11f8e0f1c8206a402e82b70461027e2008c570d221a6c01d80090c4e18b406780c701862fb43d1809f013a08ec11f81911c1e05547208dc503520174813823102b60adc1d18cbb1ab9122e06180c70f2e390c3bb8cfd01da31a400486270c5a10040788e53019e2fb4225848b1b8a3b743d1815b0476090c6ae8e0f02160164548902706de15048c1448b818e1ddc67e80f11ca6112c06187971c8603b463484010f460646004862b0c4e18b40638bed047608fc0c88e40890f31a42008c57090d0f2628c8dfe8013) (ReplayFast.packedGroup 6 0x5e0078517213e0f541c08d75005900460088cfd00f637fc0078d5d02ba005c0234011802201b47274011801e357403d8dff013a37140ab817f010e004422c8e530126002402d847500ce038433f409d8022117c5f68e9b0012024c066814d029e007c056834f13bd00460088f1b1c9d00460088bed013a31a43e4890906661444337409d802e394c23a806700f637fc049800f1aba00240668267013a371421d843d006a008c1c38b291eda42f4058409d810e05fc0ab85a280f71464008403387ca395a00bc517002300cc0088cfd002e117c1704017801e35740088cfd0066117472684591ca6110c00b8dc501fe00245f6809d015a055403d8f151bfd02760078d5d1caa12ec02483f5009601546348e0f19b61a443948f810732070c6bd4033802233f4004803325fa02c2019d2fd006639340088cfd001202bc0aa807b1bfe05cc04e407b801e357472a80171b8a03fc80f86b500f502761998bed0cdd00ce0088cfd00122fb488f87b31dca427200bc01119fa024c00480cd002e05540a6814f0066007c01a8115015a110485d822506561d5c140822703f9005e04e8e531caa004467e86cd1c9a0fd40078d5d097601240048093019a02846cd80fd203e1ac435c86ed0e621cbc9838e4f1e363c642218393002e03440a78167147237fa068c5b104ce0c1411682231c8102860498009021e054c09f834b243d02760088cfd17da4bfc0b68eee802339540078d5d012a010c0088dff01a60574023809d1b8a3ba472684bb18d628d46cd409d802237fc0078d5d02ba011c03d86b5020d01ee36e80f6802339540078d5d00f631a406880111b8a056c19d80a1008d004628d807b18d2395404e8e4f07e20344729804702aa004204ec07b0012293c634809306fe02746e28f190a36011c0aa814d029e007c11685ae813b003c6ae815b040e04ca038c41300e101ee03d8081012a403c1008f1a81030024604407b9caa393c03d8e4d1dd2394c1f4808080f7393c72a80d700f6366c1f1809d1cad01ee004903b00f5035e1ef851b010102767278371001e357425d80670086021400480fd09ae02748a783cd017a157c94c812300321b0435e86c5055a3904394872303420e5c26d84ec813b12ec1ad40819c9e39540078d5d1ca6011c06b815502b63714008d14d1b36135c23a800917da293c28a814f04ce00440c4866f0626392a036c37f0882024c00483dd0a6e0334168878525b900560238131004a011c0078d5d008617f462b87b908861a3c348823b0e623e040408e43002a37143f284b703564c4c01f8009021a093413e8a4f0b890056721805d001e357404e80e51cb204345e88e4f00da0dbc00a8bc9077d043672c92fb08aa39440868e4f08160ddc91083d6821b0dd403640e580120a0c562409d9c8609f437040818476017411f8fcf1c81011e02381db01c9011e072800918120394040804708861b2a023ce531c9e11d40868e550102027406b800f1aba010c023409d87d2081c7274081821a39540728e53001e357402180091ca2111c0888c69013a0f7c040409d801e35740218e531ca2111c06b809d0d461d546df4111880617f2086ce53001e3574021811118d204347288447032617f2086c11118d203940868b430792394c2f280e482231bc4072ce53001e35740218e4d1e3e1a7435a80e507c2393c0b58121096e00b2072ce531c9a3c7c34e86b5001e357402180e5096e12e40b5811f022200b472741119e3e1a743958f9f0d32112c042806702220dc4633813d072a19f431f81bd0b120ab47d6416b801e357407e80ff0bb1039678f869d0d6a035c02180e5002a0482099c00f1aba010c6e485fc822311d422583e103210436206900e821300240404107801e35740ab80ff1caa407c05040f78012293c0078d5d0d92402407b8e430f4e0a0435240f782fe027a078c283013e390a050cee91c99027e06f818c805b00240168c09005a0ddc1ea8e5318d203740078d5d007a00241ef80751cae1a5c0128755009a11dc0668e59050607da026c0250012122460685f11c8607d472c402d805a14640264079882a01fa026c02d1c9a394c6ff807918d2014c0268e5080f310548078079013e366a03cce4d1ca639442228473011603840078d5d0012018c0c081dd19fa02345df81550cfe016e13380cc80a7336c7ef84c6809b4c5c5c98f18805b393472a800f1aba12ec00487ed1cae3bd44c3814920a2180c933897e801f016c727800f0012014c01a81091b8a01e4026802d1ca607c434a86df07aa123428d81ff1bfe306467e402d809a31a4029805b1c9e00b47268bed02d611dc83f8e5880f300b472681751caa01de1fd8e5680a700b472681751caa002402983df07fa4b84634405380ee371402980f11bfe00b4726800f00821a5436f8c1920ee33f2029c02d1c9a05d4007800917da146c28a8e530b063f0463480a102d633f423b91f503fe396480686c102de0d040294077805a05d40078ed121c604ba020c0411b69016e0168e4d02ea395400783e300b612dc28284cd021a01dc6cd84d705a61da47cb81390bf501de02d8505005a05d4266810d1fa5016e007805b19fa01dc6cd8107112101de03c800902ea39540168e4d07c60f0c26b8963091a474a02dc07902ea39540168e4d07c6016c729848d00ee366c26b896280f3)))) (q (q (q (ReplayFast.packedGroup 6 0x245f687330e6e1d047858437027233742d88dc51c96023c3ab885f066e0c6c33a89fc8033002c1e4401789ae09ba009cd9b00260056729800b0801004e221800f1aba03f40088e511c9e0dd4033800b1bfe022c0048447088a33f472680571852447c18a81731b8a061400980dd01c631a47218efb049e095c72a8e411c1e135c78681a10031004e0c28e4f001637fc0088e5100263e6c28682670eed004e0c2800f1aba393c0058dff2532135c72a8efb056d002e0088e51001611e42398e4f1ca6004c11a8e4c8027005c0088e51001611cc729847b1cb2004c72a800f1aba0054634803d1b6a1a5436f86910e521a3c37680bd001212ec1b98393088611242178cfd011a1b04066803f1c8203c4721815521ee46bc7074015802e0044728800b08f2393c2398e53002639540078d5d0826106472684bb002a0f6c1ea8665006a134472b8b49009e04fa00ac00f1aba395425d80111ca2366c07e8f7b006633f2009ce55080e31a420c80771c99002e00b8e550016101c6348013008e00b467e4013802e3954005840718d2011400b8e5500ee002e0098e59002a392c0c180111ca2022c0078d5d0012002c634803d01b20094025400b8026396400a8e4b0012010c005803b004b1b04139400b802e39540088e51001e3574031800b00ce366c72780531ca6011c67e80251c9a12ec222804080a7019c7278e55001e357411a841307aa393426884bb1105010e5f680e101a6394c2cd8cfc80770054725818300223944045873f1fb5004e00a8e4b03060044728808b001e357413d80131c9a00ec67e804301a6011c02981310097018402540538026393400b8e5507be014c63483f12056393a029c3df0026183201dc0131c9a005c72a803b00a600b4634405380ae100c1f88e531c9e3a5462984630666107201dc0151c9609ec0c180111ca2022c0078d5d007631a4030803d01b2012e7bc8db48077004c72680151c9609ec5f680251c9e019c01d8e531d2a314c1998eee8077060c0088e5101160024070871f0cfe1d540aa803b213900962078f7a80270054725827b0306005c72a80111ca2022c0078d5d071212ec0128c690026018c00580671b36393c0198cfd005a010422184450f92394c6a68413110501060088e5106e6003c6ae804907261cb435b812102aa055c0ac4033889233c2009c0111ca2022c00b8e55002a392c0c1827b004a31a40078d5d002600b467e80d30892342c35340138022394404580171caa0054725818304f60094634800f1aba12ec1c4801301c2034c06f8e5319fa390c72b80330e4e1cc446d8e4f08263bcc2898e0f0aae135440c4033802239441b9800f1aba12ec02483970726151422181e11c1d004e0088e510116060c13d802518d20dcc0078d5d097601247d086a7214a1ad439586ef0db20e4c221844919fa012c3e4890902aa08ec04f901f1c86004c88a821f1c81009603083fd01b23de40204015802e39540088e51001e357400487851c820054726804909760dcc0128c6900c20ff406c80410d221a4c3948393089233f404687571cb20b340bf81811b8a366c0a9810f069604fa012c00f1aba005c72a80151c9a12ec0088e510012009472c87cd0eae33f4047844919e203fc6e24025801e357400a8e4d0092002401287851c82005c0c580111ca209d4019874b011e02346e28177096633f43e584490f8500ce7218e4104ea004472885b30b9e39547268e5707f617cc0198e4f082618144b6403391b615746f24015804a04c400b8e55080e03640078d5d007a002401287851b6a1a4434d803319fa057404d8af7002a395a019c6911f021a3c376869301b2003c6ae803d00c200243c28e41066a0044728808d1d2a314c3ab80cd0e9608ec0aa8e5910be099c721821f059a088487b801302fe408a012c0171caa0044728800f1aba0024729804701c233f404687571cb20094634803d00a6100c6da88411c9a1a3c34b85f700ae1bb43aa8e43007602c488a81e10476390470781a1043d009600b8e551ca600240238cfd011a1d5c72c802d01c2009472780111ca20dd472b85f121ea3e7c3a888a0804b002404687571cb200447288025019a1e1413382811c82390c4c885f70ea60c943be8e4d0ba60ddc207903e805b0f7c7bd4025802200243e6878510bd005e01280171c9e00b40198e4c805b009400b8e4f0de20fcc63440258a2e003c6ae806d18d200f406c80750d1e005c727804719fa00946cd818100b50096016804719fa015c046802512c6005c72780111ca211e41ba800f1aba01b4634803d01b201d43478731079618fc03384e1011600245f6805b02fe042c0c18dc51c96043c879875705ce39641be85630072067c33e810102061d9c26e405b811a0044728847900ce022c004805b0e7d01b601680250211011e0078d5d02ba011a016ce4d004a004472880171c9e11e40078d5d0a2e394c070844500a61214634874f0d36303c7bd8cfc804b003c6ae80251c9a01241ef80111ca2005c727837508f2145c27b8e5301c2111424287511f3e1cac72b813d072a15642a0848b0fc215ba012c3df0022394400b8e4f06ea11e4033800f1aba002420b841b1ca631a472b80e1007a01d401285dd0d1e1cc41e5855f0eae392c0c18c5b0d82390200bc0111ca2427c72685171ca6005c20a805318d1) (ReplayFast.packedGroup 6 0x38606d830681bf15b41d092bd0049036e03a80ba81b30c0415a40d78c8e13ec2aa402d8bc6192c6d4802c81ab0e746e140d38866051c7dd87011e9213fa068c53100460ed46a480bf0876172a024c1c50a560aac10d8fb9221e496c383870100921bdc3c9870f1c1209142db85bb206203540ad844904f611ec0c38fa4818736141fc8d7680ff3dec03f92a7058102f600b81ce815f1f1c458803f004d027e2d485971345012e2c084110a49011e197913d095219341a381f3002d011616282c300020aa44a54041a19a000a019c03b006624d417680410a160ec402184e1178a027c26a4043807600cc49a86330082142c78889150096010c49e82930762370c49b893101b624ac1e383db09e6205c82f8e808087011401d40418076011c8a880410085011e01d82ed11f618cc021850721ae24cc0a78929028e3d6449b80470602249c1f78dae808f00ec2ca804a8087011c01dc03b006624d201dc03b00ea24ea01dc67b127a24b401d8043126d00ee33d893d23da00ea021cf570c8a13cc8e1892f12560a64498403b8c8e1aec01e4033807600cc49e403b808602e41c18d0e806715043188033126e163c01d892d015e173c7ac8301124e125c3c787831b4a458c48a40b187b211bc64540af8a8202bc4958033126e163c01d892d0cce3d6c1ac8e6a806700cc057c5410fb20f7c05789370082169c01d892d0a1627ec2798581110a1492057c5410b1a02bc2838931078e24cc2ac83df07b6163431891bb169e24a40a788fb028e37d2021c1490a8219ec49d8043015f00ec49640ad845e02e201dc935088600ec19480ad127a017405c809921de369c11781b9042e173c5848938815b00ec1a189351c8a3d6c49385cf015a005405780b1071a24ac8098a05126d02be1a18f5b0b9e3914493892f072202bc49b91ed008102b605e80ad125d00ee49a80c3007600540568b33125d02b632280d7015900ee0618929126a034406980d9125e24541c8803b0a9a173c3c0878d186a24e42f18937015e196449340d1818624d4221892b071a034449783b7015a073c71a40ad8c8a12dc0568041126d03660618645126a034c49780d7815a47b449b40d3818619144948935086a13d480989270cc624dc15782f70c82077c8748fad0f021c343b782d5099e136449840d19666030e49a8443127a017405c8099039e005c68740bd865e110c3ec80bd0c9a0b2c87782b11b4e391449c82170546173c49e85a5161206e409b40bd924e02e449e8645017a02c41c6865f125502f62d38f5709ea24aa058c3431eb6173c05789370d5624e42e18932815f125c8739180815b14a41978391058e1e043b780ad12520d0c33c85cf015e125c49340af859643bc8cf8938815b1f6418280af002e0ad449d8301015902be29489270c820abc34284a5126102b633d893c81430eac282882909e2027e02c836a813b14bc8b8808d0969026e32284f8812325944b5843312bd023e4da89a8811b4a7c2a9407580ea020631b860b0c0a17843ae407581860244047808d00ea0204897830f1b4e0ea469f4081813600bc061801d0b5a020433b90bf0399026e3198f571eb2144428b826a811b124c40d80750c3d02068b880750b9e22cc40d8003134a23cc45288d9068a232a03ac0751fda020403a85070c6641ca040c0810a6201d431985070cde023412c819901d23cb42aa83b30159023603a849318022d941d885310dd2353c2ed89e509f102067f6807480f73dc47e78c9080f325e4696891280eb147c03a4077828e171a03ac5db21950056238801480e3000417b806300e23d644a5407180c60be48e2893c80db32cc2a7406380022eea030c3f7183501760008bbb127a0be44a5405b868604ea016c9fb0059015e1a1854a80a73304001404d800202e2025c0431275011e49e80459a1e010e7f68047124e1f646258937008630fc0ef8009008a0c0a023c3510fb2124c06680e91e02128484d40459fda18c4283905f1eb1010e00091c5177624f2020c92f007a24d4498892b0b4e191425284e3008224b48f289390bc6305415040418b4e18c42838f1108e2164a01ec64517ea14bc72280250742137c8fd403b807a3d6c1a1803a807b24bc3228937126200f48e1892a807b419c1c7403b925e369c49389310c86129411d847112520abc3ec803b127640441b0885b09c224e41e98743125500ee2d08593006747b4495402d8a5e2e2c8888552804b370c8b88a9900ba40a200cc34d03dd005e14f832f068e19341a88383217e069c2144015923e06fc49a40138a0e142409b401188ee19fa007c2a5118641aa005c59f035e002c0078caf040638fa007c211040a318a005ce89190a082c7144009802a395c0078d5d001231a401e800b0022394423980dd080a01d434b8755009900260058081001239540098e53002239440078d5d1c9a01241b983f5088a12ec1c987270e5a1c943b686bf0b62395c0a484ee8013002c0048078802701c4005c0190016004c5f681430452003c6158e551aba050c74e91b31eca371465989050296051c329400b801637fc28c8e550026003c5f68017028608a48bb927f185d005e00b800b18e637fa00bc00b1bfe0504009ce4f001637fc6cd80171c9e00447288d9b00260094981800b1bfe146c28c8e5307d23952012c00f1aba0044728837508f2)) (q (ReplayFast.packedGroup 6 0x1d6c019811d097e185c03882be817f021c04290c100650066043808b11ae00643bc84fe803302fc471807511ea006447880890e2e1e6c07685b9243a21f42e787ff068648fa05fc01911e242c43cd80bf106603945b088ba817f42c43ce86fb010a022428e401990a2006441380f91066021c042808901fe0ca443e8e110e2a1c5c37b87490daa382486088e3117603ac56d80be81ff03e441980ff0032209c043808b010a19bc28288d70d9e22ea07fc085011218d431988511176238c07286f91c1103e600c8b611176209c043808b010a235c853877b0dae430442840ed9c222142072c087011603fa00cc083010e022c00c80e510a203b44788b61117603e443e8e110e2e03fe3bc90a711ad03e6115825081db214400c80f911c642c43ce87191c2203b207cc65d01cb006441980e511e221440428089037e03e4379824881f3021c3878c4701db0d0c43e40e5906621fc47180190a120cc40e080e50d160bdc04380890cde21440e78be5221e2f8418d887c81cb21fc471883303820cc404280890522091c37a877f1b4a1ffc07288c71126212444f88ba81cb0224042883303820a4412386f31e921bd43bf8087011623d42d085490c26140c46b401990a2021c04588d7119212ac00c887d215e384200cc13b004e0cc404180ed10c2193412082b1003208bc0d682a301c903b601380830c6e23d428483310106021411c8833222e2f7c31082a281d70e2404580850112382447191b90762228a070c4e11eae017206ec4e11eae264c2528033185e0c147dd87090ebe03740cd88b10a1206d424d89790a4e267c55c81ba81bb13847ab8305185e03844bc80dd0369038648980331f761c243af8993094a149c4cf899901a601dc4d440dd89c23d5c4ae819b0316017448989991ed200ca067c01d197d024600e8090818319549958322812300bc6a78090815f0af449d409183a629ba03fd137038223aa033c50701fe01fa032c279254e0f6c3eb404d83be0be4004404783d636741b2403b8076011c33d8064808f011c28286351e2201340238907039e04dc023803b0cf626740cd831c809b011c270810b0d06028201dc03b0b32009402380b90a0a1384401867b134e0d442df403b8cf6011c28280b909c200ec0758ba106a21d746d38b0b0a4900ee05c80470a0a1504270890700ce04dc01d804d0eca012a033c4e1068e369c0cd80ae809b02e43268541008e18d402684e1029204dc0dc83ad1026024415382ab073614fc76881cf020a035a023c4e1029219444c18c2f00ce030444c80b913e219ec41b8499008e2bbc458891d05ba494c1558652818301d42c840678ca2000417e894280cb2e8403a8966802b10e4060401189ce004430d864d0c8a0c0c02e8671091e06540878ee70029004624680e101ba141c24680670c420a9c27384e109ee146402e819500ca0c0c0768f110ad6004419c8821110e14d2008c06709ee141c24684e7054e188431587ef01ba138402e819500ca03b400880cf01922c3a032c0651add033e310830305b203b478881cf001e13a42cf4065802a0a6c021894507ce4bcc89b401180ba188406380cf02262c3c2f5806506320c5c3b580ed1b4235bc75080091bce381c753818502ae09c400840ed85ae0c0a033c06701bb1234283846d01da071c1cf4067a386141c246810d0cd6492423684e707be01740ca8115021e047c17f8d851afe35bc033847520be0d4c1af8da71ad235c46a8811101ba1494594889701f1037622186e708ba308c6c180dd0116173208fc48d04021b9c211410f80ba043a08ac66b169d04460ca805d091a043433584e7198a1184373891b0a3204441818d6f002a0a6c2ce410d821a3b5a088c347070900560e780151c59043e181859d1add0436283848d08da470c086810f0222071c283848d238611b4086810f073e044602e819517e60c0c1a3841f039e00545f5410f80ba03b4066819517e60c0c1a38da70a322b42086c48d01c33004070891a81db22cc06686790502181a070c6e701da082477b40df8506102206dc939029234aa06cc505074a33a4363848d169a108206bc7df01b2255406d895d0cf6256c05c89530066035c6d38347008e253c329880d122e159447f40db81b2255432291c3004a169c01980d70386253c2c9895081b303644ae87df1b9e00944a880d7007a255c1ed83c701b600040e8830111fe04bc12f8d6a81b7373c012895112ae0f1c1ed893f07de207a06bc0d712aa0364599895c81b319ec03a895a81af18d43ef85411666257433d895b0a0a02e478889511b4e2bbc00a863b0b9e2c2c4ab83af063a0092048c36b09a9009605d80e112de18c4012896b0fc614c403a896d0c8a35f44b480330122246408089410a6a0c041a380c702a10246012896b10fe240401989650ae2015c5b0894d00ee2582012c0911282036c4b6802512320a4c2b8810d017619140198547020225344b48b33240e27ec06f81e501ad0246722810c804b04343f180d9128202ec197810d01b625b431885b11dae212404880250b0e25a206bc52f01ad0436070896e82172f1400141099162066c74a87c4808f2bbc02340ff9cd614e47f080fe820f00547dc410398763f148c5855482030be410a40ffa3da15da07ec22f1b6d03de15c814e81e30f7c2b440e586ba2e32071c22f1609) (ReplayFast.packedGroup 6 0xcc489804d135226640a38c470e2e1b540b1815f012a4842043c913009a26a401989871332051c62387130e0a1d6c7dd80e11eb9020e024850704d204bc02c803317823c444cf805b83862f62024c04d135200cc405811b1966006c4cf805b01ae0124134892480b747ac65940598112016c08d8059010602ac95b408381120cbc02d88491965016602d8089010e01643c08f4912f2016c08d8089009a26a4284819b052a05144cc8c3b2456261a02dc1b90066016c02c878b0e16011202dc08b01ae0224197804d1352016c4cf81b90066141c67490c3130e02944d58083122604bc8d680450a7a1c1c4b78787091a34ac2fc8bdc8107141c197819b010643b2052c5f50111022e04481b900661aa4383878700b217d4044832f006606e402689a900b6267c29587350d521c1c3c380591db2442c1c48071055604d4756817b130e244c06e88811325016602d899f009a26a40dc910b071202244bc8c2d071a261c4b7850500ee13c402c81f906d5022602d81ce80ef0e241c68d3b12dd012600c804880d3035c024c0710091016e0dc80751356016c08d808b0e0e1c0438286f70e921c3c04480d7065201cc59f892500d20bd403b406992f22494026891300f201a42ff808f089d0226319808900660aac182804d135224942698245188e4aa41248291066a056c0138912811706e4019808b01ae01747dc408b80b618cc86b8b4f0a0a32ca044cb4f010f2d84659405b837200cc02d87050089016e02d8073865e26643ba804d167e2d84047906d130d016e31981b900b6035c1948b3f169e01ca03bc19b0dea092c148916a80e725e449286f50da6244c03c806902ca0a440c5916a80b7249437a804d135201d44d581b905260912026c087037200cc02d80d705560134382805d05790136026899f010e01cc489805b01ae14c43ba80770b9626644c9842b0a01021e0268c83133d01de039891300b6035c026899f006601745b0898700ee2662039c04d10fe267a02dc04d133e21fc026899f00ae18cc86b805b00f222f4282806c80b70ca40268b3f133d013619689ab0066203c2a0804d00b6252c03980d706861fe417880890da61bd4065854105e224941a18329122600cc4bc8079236a01a410b8291064605848b5407380b6252c026891300e6178c3258679066a26642d5899280e700cc02d894b05520cb44d589a500ba4bca02dc32d135600cc0008c15045e269406b82ab25e5013619689ab0066016c06b82ab009a000460a92f313490136019832d1356252c026892500e604044d240738c9627ec181880f009a01cc4bc854105e2016c3418c3d0dfa261c118911125220e440d9884717cd0136181880f009a192c184404d9876261c4a5805b01ae1504196880f134a0654320808712f2084c0cb8b290099021e294803305560e445d28d2080b7150419689ab0066203c1a1822f12960aa404382f100b60bdc7f387f313490226382877f239a3a4417b8b031349021e1a1829710ca0294594404d80660c0c0269123036207a2042c67b1276183c73382c4810733a409780ab2565006600c8085017e03ac0a4808301ca2164056863d01f1020e00c80eb0292022c06d8083010e022405c80ed0002369c49c910f10ea0ca423440eb81b600640888019017e039442c863d015a036c0458085010e0224421910f10e60ca442488ad117e130c272865a811703ac05f8019011602e442c863d015a02140a480f98076196a075c0bf0032022c05c80ad0372036c041820f0131022e06d80870116022407281c3107e369c1c185cf127249d492a40e581b602fc043808b011223346d3838315de173c46e87ff0a5a49d42de40db817e03e446f884d038603e400c80bf11be02e4426804f0002021c04480ed221e23b41178878817f01d40428071003202fc5be809901f2234c42682ed180a208c27080eb021622da05fc0710c6603e40438089037201d446980bf109a0ca48878878817f21344248bdf116e03ac41140ad80320bf442c40858f6e1c443ca80f901ca043c3db87730032021c04580ad01b6041404280b9017e2332042c08b010a08bc8a291b3067e094c12681cf19fe0a1c8b4844117a605a40a640db8f6e1c443b987950032045407f80db017103fe0438089119a043446e91eb11363b54309912a81b7000400c8149015a06e43ca87110f0642c406d80ff0baa46cc4168cff1876053208ac7b7015a06e43818383003202e442c91bd108502b63ca87730e220064056810d216203fc088c383017104367108842820b1dcc3888087011604140888e11021904463b9871110d2384408240ad8032021c0458329022202e485880ad0002233c04c90a719d222d2088c3290032021c04588cd214e22b46748683026d043e00c88df0afa02b443c8e111275039607287b70f2a1c0c368810f00ea213442e811123ba20ba088c01905f6021c04291bd227606e408d80030b92358441190c1116d043e000822f00ea2134476810f0372022c04482bd0c2a16ea087c32900322cfc00140e5821e1edc3888e1101c9043e03a8878821b429c4374105810e022c41d90a7107d03fe49c8e1110e903e633d801881db34ac86d90b081cb150407240eb810e022c04286ce81cb213403a8842817f429c456401980323d5c27987eb1eae138405f86570fa102fe05f86d30e0a))) (q (q (ReplayFast.packedGroup 6 0x2ec0058a4b007e0a0c07480ef018a03c434f8af3179e116a005c0431b4e000405d80c5039e141c005806508ae2214146859e801700040628507039e0d1c021864d1b4e173c05d86510a2e146427c83690c6a225c3d084c50015010e05280170f6e1c0c60a803b0122038c0008042814b02444fd80a50bc602ac19483430043008463840ab817202942f181490122177c0a785670cf628445d98b27177a36cc53540a5817202443258679066a0d0c09683630cf624ec12d8a1117662c9c3f38baa812327ec0488099865e0d1c20f8845019902564fd834318860f12048c0b9051e44cc19786510b020f42023cc050f6e19ec3818046811723441a18d3f0bae177c4fd864b026e120c0628f8d065e0a7c85b8b591185022606780c71595011e023893a80c7194403183031d45021e00b87b70eb219ec4a283bb0b01010e021810701ad01de03b86330a5e193c158862f0116022410e808705bd022e02480898c9e01dc04480fc809301dc1958b3f0091021e0e481b68093193c29780770c660ac402492a280ef022c17680870002005c3db8703000606e415e80770092193c153852f0c66370c04690748117022c0dc9170811701dc0438001002e1edc3818fb9058a19ec03a827680ef01240f380870002005c3db87030a5e01040dc8fb900ee18cc32781c905be48143174077802e1edc3b98d4f10c621b443b8871100a219a024c0870a5e005c3db8703000201dc02481b9058a046c414407780ee14bc024808701160ac487d808f9ee2128a044c2b1045e0cfc19480888117000400b87b70e0606e47dc80d680ef021c00080170f6e1c0c297804903723ee43ac91d90aa20e24045803b00ee08744368f2310d501de29780d5009201dc0438001002e1edc38181b91f7218cc5218a53022e46cc06b408ba2a20c2a044d23703dd021e03a8d0e80ef072c8498002802f01dc00b867b009e0004307865b09c200ec2128ba1182a369c28280d90bce03146a785be80ef005c33d8809002e013c000860f0cb612f401d40178056013c000838315de005c01d865b0c2218ec31c852114c62eb403a925316d900860a691d70041003600680070076249202cc05900ee021c5db8dcf12d9021e02c807700ea02ec6e78ffb11b218da03bc9970ca201d405d80770662066c89784691b4e086203bc07500ee04dc40d8c4b041e020e0088907025d01de03a81b9010601dc05e80b8810706e403b807516422af45058b9f055601e45ca84e5110101e603a853a80ef01d41a18c43098600ac05c8af5157a282c5cf82fb237a1c24385875f0f7e2ce41748b9501ea00ea029c0530092000c299844117c501ce67f814c80db0a1409b405980b2373c4b24069868e369c18080b080b7099421d404b86aa0a7404888c2808f096c05740338c9619340238365006619140a186370096065416482e300b319ec00c404b8c8a006459f83650c96193401983670c6e066c079804700e202640fd8fe10042012c026c5151781012e079864b0c4601c41528f7105064ab421e83dd0076146c28c868880934364001404598c238ec1f68e388067310c42b402b9b4e0d1c3268329228a08bc158920b0d82107c1934029a42a16d2010c7f7029d00660268059003200a4047802b124a01e40198cb3025e02cc03680c7016a03a421e80211aca3554119823d1ac500ce0248075135600a400c802b00f20134047899912f2264c255803310520094240844f0d1a1d12019c505003201340148045005601e4492808f00b200cc60e81bf19ed0126026801900521414022802b00f2023c4bc80591352267c178852b1b5a33dc60e807680572d840154045887e00dc01a802309621eb2015c999003225e4014891300b201344d48033130e32cc015899f00ba034c06b80730e0a1d6c98a82bf256a252c1538389067e46cc8a28555245e448c8a68b4a8057261c014801912f2244c02689a90066070c8f14029805201d44d5801912f2016402689a9133201144c3802b009248bc4d24049894e1742015c999008a261c253804d0032023c01480751356066c284833112f226a4407838900921abc2e88775134a1d6c01584e1009501261c480251e421134921923b0e8901160268019011e00a403a89ab033614241988979135201241c483ab004a11343a28f490f1a01146988145134a05e429781270af6040c084404980520164407812880531a0c0144045809a006404784ff133100a6014811b133e066c284801912f201344d489870722011404a87c5028a266495a8f4b245501160148019133e25e44c38391023625e40268999011e0f0495a4029809a26a44cf819b0a120cc400c8979256e05e404a8145008a261c4cc808f005101161988509033605e40a292b7012a00644bc8077132601344d489791332023c255845121723b52014c39121aa48aa00cc019009a26a4019880b0092016c4928083133e0114014806881070bb4024404580660134024805b124a26a44cf82f10052011406b84d30e0e1c0415586f70e1e09143b8830c80b7066c28380ab21da0c4461d82628093141c02c80330092020c06b8329167e267c04390c319d204bc02d4087809a26a404180d706522cfc4cf852b009200cc02c892505e2011438387870f26350447b89ab026a12340b8812f0bf2355a041c5070092020c49280870872) (ReplayFast.packedGroup 6 0x732015cc830b3e0d5c58740299eae4b7c27b802500123bdc6e18fa3168d009e71882431a2500864878f6d0516053200ece7d07d639d2004cf570a22002200dc01b024a018460f401b8186308a00cc1771eda2f3447c83bc800b001404e4017800a12b200ac0050225004e0028ed680230014992400f800a305a006c00522e9002e002862e801300147884007969e00163188000800710c459b8c488003006400080051782004c0e5865d065e01d4003800300120d0c8b4829d03f60302001c003000e00140008bc10a0a0cbc03a864d068e369c0248065161d0026001803b029200140008bc1002606e403a8010800f00040268004800700040028bc100261974177832f0ca2353c25e8007033a039c0018303118600ca003c001000a353c25e865106060004197836700960db2001c0051a9e000425e805705de0cbc319890300b6098486582890cee0f12000c005000e154c00a800500060bb40008007001e002400581d7029e0524328852f002e0d1c6d38075161e230402980c9018e0b3c27c800c802f00143158629002a000c17680070016053c09687bd0286046200ac00500060bb40008007025e003e020850b063e0ec400a40078002001400182ed2036001c7ec801a800f3dc400080050006002431984ad039a0ecc02a850724210006002802d00ea001c00080171b4e1edc2f38c830e0606e480d911b004202da003c00500060bb40048633000e0ca41a1867901ee2b5c73d4007800a320c00180050a622d440028531001d000e00480050c66000c0058007003a14c42e5929104ca3c2411b8c90803b00ec0028075001605240038003037200460388046801f0024319800e800f001403a80030372000402783471b4e01dc00e8007007623040138010800f002c00480050c66000c00e84ad046e001a00ec00500ee0d1c03a800b0006002400e8b0f01a201ea00ec5051b4e0d1c064828d1ee2406c462862d23ce20c2007d01b095a023c8f7400b80121a1c0158fca8013002443f80048013001400580031ee2001400580030c9a192c3138625003a14148f38039005232440a781430076052428286250006479c05091bf037201d4311865100e2021408d92c1005e0694181800f001100a6002800b0052000a00ec0050016000c311808d00e23f3c00e40399f9e3392017c12d029e4b0401c4029885a4a9200ec003037201d464881490076004612e8084801f1944181805d168202346f38d11025635bc0ad84948017001403a864d0c96188c328855107620e9c617809b004a027c03140079ee23242002c005066244bc0cd8007120645ac4fa4007800a44bc2eb80c5000e0d241a184fc800f19440028b5b000a0cc4000864d068e369c897819b004e00ac2348065120603142878331001e1d84053817c800b0014003800b003a3054008401d8016001c6d385e7026e02640e7400b8bae002c05c88ae8023004409784f101b1002e00380050932176c67690b7041e0312003c01d029200141ef8059000e00ec00580b915b2020c09b81b900f202e432885d70b3a196c3db87030eb20b147ae8aae8017002c00280bd06a204dc40d8011019a18dc0444007803a05240058005029e00a4000864d068e369c58788c10076020c14480c7026e03148d787b1065e001c28c80648053002c05c802f0172052400289070bae00ec048401d8292002c002801d068e02e4014803b005e241c2eb8090805f05240364029800a177c247808a80430a9c33d80ae803b192c33c801d065e211420f8888803b007433680050bae0314010848d08d900862eb80c5003a19b4468864b0cf227ec00288890922028c66291d50bae05240108004803b234400589fb029200142eb80c5003a1604010c03b00de30143db867b127602044a282b30b090076468812d1a8a0da4067851901f6021a005c3290686002c00e864b13f619e42f18020803b002c002801d075200a417b80c5012e0042014c343065200a200ec34306520074014c0330d0d007617b800b0686310c06580c48017025419483430ff200140058137003a00a4017862700e639ea014c343188642dc58590be803b0d0c194801d093a00a200ec34306521fe4621802f0c4e2b1c672400b800a123419483430ff20b6c19e802e800b010c005832f003a00141a187f9005e0cf4002804300160cbc00e83430ff200bc3138e7b00e604da017cc4f0afd001601f8da70172002c197802f19d20dec2eb800b005e0cbc674803f1b4e02e40218651003a0014048c67b0103284449d8453173100be01f8da70172002c0218651003a001404085d7005d02065b0837a80db00ec0f6802e807f00fc28d803f008602ec7d3851904f100fe021801d00160cbc03285eb001600fc09b806d0eca240a036c00b065e19dc1b4403f801600fc197806519d2020448180cd06d20aec87c80a9068e19cc2e0806d08d6476c69a932481030cbc422403f80160cbc01f8065850609fa01fc00b0086026442b800b013202e45b080430ca2007400288850bae0dec017c1370372011a00ec00b065e0b6c422801d217e127c461401d80164bb419788451615002e2eb801d0016078c062400b803a002c0968080803b002c05c80bb0ca219ec1718a6b12760aa41068baa8017010c005802f003a024c0ea813719a23514190400b80860f6c6d3804f0002)) (q (ReplayFast.packedGroup 4 0x4b7c7ab84f7004a0764003803107a9001e06f80cd01d2000c0028f570a324b7c27b802509e600240ec83db07aa00dc01a8023232e00840bb8017039a48ba001cf5709ee150c00180df18dd000e7ab84f71ef60014001851925be009427980090346002c003807d1fd2007c0118021087605dc17588eb11ca26ca005cf5709ee017a003c00700160fdc1f08d1b1c72090c741400b803a009c1f58d17048638d2003c00700160f9473c8e3304863452005ce851c76090c68e40079a3239fc1218e36800b3d5c27b84f300060edc0048005018e002c3788f71000d002e06383b707724104028800780ea191401e801500563d62002cf5709ee13cc0018573019a3d5c28c800309ee13cc28893210c8a48a406f89fb23760b9403480112082167a001d2df0012000c0638007000a01ac78080050006031c96f883504aa0d241ff4005800e3d5c96f84f70a2200940048ef708ce3e8c2b040039eae13cc96f84f7106a146432280cd0006029c7b5928b1bc2340c1bc800502ee006487f8bcd0a62002a002cb3b0af614c40064003800a3d5c279812f25be13dc0128009039e004c00b909f000644dc03f85a70089005e0e7812f003644dc03f85a71c7631841fc8e348027225c009400580523d641d98f5700ea13cc004864500ce001400a802b002e) (ReplayFast.packedGroup 1 0x8f5709ee009496f80050006076400380031eae13dc00483d5006e008c1c08f590c8a07342cf8579001e3d6a003c003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27883 : (runProg 6 (evenMask 217) (s27883,get4 s27883 0) p27883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h84 h90 h96 h111 h112 h116 h118 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u127 (R u112 (R u111 Z2430 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2433 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2435 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2437 111) 112) 127)
  have u48 := (R u112 Z2454 112)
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
  have good : Claims4 f s27883 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4032 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z980 20),Z5017,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1835,Z6713,Z1835,Z1835⟩,⟨Z2914,Z7416,Z2914,Z2914⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4472,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),(R Z5328 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2042,Z6835,Z2042,Z2042⟩,⟨Z3319,Z7714,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4739 u12 12) u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u96 Z1427 96),Z5521,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6969 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3563⟩,⟨⟨(R u7 Z710 7),(R (R Z4863 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),Z5741,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2662 u116 116),Z7158,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4108,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1047,(R (R Z5199 u90 90) u107 107),Z1047,Z1047⟩,⟨Z1866,Z6744,Z1866,Z1866⟩,⟨(R u121 Z2953 121),Z7515,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z271,Z4544,Z271,Z271⟩,⟨Z1224,(R Z5363 u90 90),Z1224,Z1224⟩,⟨(R Z2079 u103 103),(R Z6867 u116 116),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z3378,(R Z7761 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4780 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1496 u125 125),(R Z5560 u109 109),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u112 Z2495 112),Z7037,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3611⟩,⟨⟨(R u1 Z817 1),(R (R Z4894 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,(R (R Z5791 u107 107) u109 109),Z1744,Z1744⟩,⟨(R u20 Z2679 20),(R Z7255 u116 116),(R u20 Z2679 20),(R u20 Z2679 20)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4284 u90 90) u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,Z5232,Z1082,Z1082⟩,⟨(R (R Z1923 u103 103) u109 109),Z6770,(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,⟨(R u57 Z3033 57),Z7568,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4600 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1312 u58 58),(R (R Z5395 u90 90) u109 109),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6892,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3427,(R Z7813 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R Z4801 u12 12) u76 76),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R u96 Z1581 96),Z5666,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2560,Z7070,Z2560,Z2560⟩,Z3663⟩,⟨⟨(R u20 Z877 20),(R Z4937 u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1764,Z5860,Z1764,Z1764⟩,⟨Z2761,(R Z7318 u116 116),Z2761,Z2761⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4363,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1126 u118 118),(R Z5279 u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1961,(R Z6804 u116 116),Z1961,Z1961⟩,⟨(R (R Z3119 u116 116) u128 128),Z7614,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4684,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1379,Z5454,Z1379,Z1379⟩,⟨Z2242,Z6926,Z2242,Z2242⟩,Z3473⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4839 u12 12) u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u96 Z1646 96),Z5694,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2623,Z7111,Z2623,Z2623⟩,Z3715⟩,⟨⟨Z943,Z4973,Z943,Z943⟩,⟨Z1819,Z6238,Z1819,Z1819⟩,⟨(R u127 Z2860 127),Z7356,(R u127 Z2860 127),(R u127 Z2860 127)⟩,(R (R Z4002 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4040 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z985 20),(R Z5026 u107 107),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1839,Z6718,Z1839,Z1839⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7472 u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4484 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5332 u90 90) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2055 u48 48),Z6843,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3328,(R Z7732 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4743 u12 12) u76 76) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,Z5526,Z1461,Z1461⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z6980 u116 116),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3569⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z4868 u12 12) u76 76) u107 107) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z5750,Z1712,Z1712⟩,⟨Z2667,Z7173,Z2667,Z2667⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4116,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1054,(R Z5206 u90 90),Z1054,Z1054⟩,⟨(R Z1870 u116 116),Z6751,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u121 Z2961 121),Z7521,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z289,(R Z4558 u109 109),Z289,Z289⟩,⟨(R u57 Z1239 57),(R Z5370 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2093 57),Z6874,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3385,(R Z7774 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z484,(R (R (R Z4785 u12 12) u76 76) u90 90),Z484,Z484⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5578,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u57 Z2509 57),Z7055,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3633⟩,⟨⟨(R u65 Z845 65),(R (R Z4899 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1751,(R Z5803 u107 107),Z1751,Z1751⟩,⟨Z2683,(R Z7285 u116 116),Z2683,Z2683⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4300 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5250 u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1931,Z6779,Z1931,Z1931⟩,⟨(R u121 Z3048 121),(R Z7586 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4615 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1346,(R Z5415 u90 90),Z1346,Z1346⟩,⟨Z2177,Z6896,Z2177,Z2177⟩,⟨Z3445,(R Z7828 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z620,(R (R Z4810 u12 12) u76 76),Z620,Z620⟩,⟨(R u127 (R u96 Z1588 96) 127),Z5670,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7075,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3675⟩,⟨⟨Z897,(R Z4942 u90 90),Z897,Z897⟩,⟨Z1787,Z5998,Z1787,Z1787⟩,⟨(R (R Z2769 u118 118) u125 125),Z7325,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4383,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5289 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1972,Z6808,Z1972,Z1972⟩,⟨(R u126 Z3205 126),(R Z7641 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4700,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1387,Z5468,Z1387,Z1387⟩,⟨Z2256,Z6934,Z2256,Z2256⟩,Z3505⟩,⟨⟨Z682,(R (R Z4844 u12 12) u76 76),Z682,Z682⟩,⟨(R (R u96 Z1656 96) u128 128),Z5699,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2634,(R Z7126 u116 116),Z2634,Z2634⟩,Z3725⟩,⟨⟨(R Z967 u84 84),(R Z4993 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1823,Z6374,Z1823,Z1823⟩,⟨(R u127 Z2869 127),Z7363,(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R (R Z4010 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4060 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z989 20),Z5044,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1849,Z6727,Z1849,Z1849⟩,⟨(R u57 Z2941 57),Z7494,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4504,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R Z5352 u90 90),Z1182,Z1182⟩,⟨Z2069,Z6852,Z2069,Z2069⟩,⟨Z3352,(R Z7746 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4748 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5530,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u112 (R u111 Z2481 111) 112),(R Z6999 u116 116),(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,Z3591⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R (R (R Z4873 u12 12) u76 76) u107 107),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1729,(R Z5758 u107 107),Z1729,Z1729⟩,⟨Z2671,Z7179,Z2671,Z2671⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4244,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1070,(R Z5213 u107 107),Z1070,Z1070⟩,⟨Z1876,Z6760,Z1876,Z1876⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7539,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z296,Z4572,Z296,Z296⟩,⟨(R u121 Z1274 121),(R Z5377 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2117 121),Z6884,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3412,Z7798,Z3412,Z3412⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5655 u109 109),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u121 Z2538 121),Z7059,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3642⟩,⟨⟨(R u65 Z853 65),Z4925,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1755,(R Z5811 u107 107),Z1755,Z1755⟩,⟨Z2719,Z7297,Z2719,Z2719⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4307 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1107,Z5255,Z1107,Z1107⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6791 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3071,Z7591,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z335 7),(R Z4636 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1363,Z5443,Z1363,Z1363⟩,⟨Z2186,Z6901,Z2186,Z2186⟩,Z3452⟩,⟨⟨(R Z650 u109 109),(R (R (R Z4817 u12 12) u76 76) u107 107),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u127 Z1597 127),(R Z5676 u107 107),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7080 u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3691⟩,⟨⟨(R Z913 u84 84),(R Z4950 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1791,Z6030,Z1791,Z1791⟩,⟨Z2826,Z7333,Z2826,Z2826⟩,(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4392 u109 109),Z141,Z141⟩,⟨(R u7 Z1141 7),Z5307,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1976 u118 118),Z6813,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u127 (R u111 Z3254 111) 127),(R Z7687 u116 116),(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4715,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1391,(R Z5475 u107 107),Z1391,Z1391⟩,⟨(R u112 Z2279 112),Z6939,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3524⟩,⟨⟨Z692,(R (R Z4849 u12 12) u76 76),Z692,Z692⟩,⟨(R u1 Z1663 1),Z5705,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2652,(R Z7143 u116 116),Z2652,Z2652⟩,Z3733⟩,⟨⟨(R u20 Z972 20),Z4998,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1827,Z6542,Z1827,Z1827⟩,⟨Z2884,(R Z7375 u116 116),Z2884,Z2884⟩,(R (R (R Z4016 u12 12) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4084,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1024,(R Z5194 u90 90),Z1024,Z1024⟩,⟨Z1857,Z6734,Z1857,Z1857⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7506,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z267,(R Z4524 u109 109),Z267,Z267⟩,⟨Z1212,(R Z5357 u90 90),Z1212,Z1212⟩,⟨(R u112 Z2073 112),(R Z6861 u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3372,Z7753,Z3372,Z3372⟩⟩,⟨⟨Z436,(R (R Z4772 u12 12) u76 76),Z436,Z436⟩,⟨Z1485,Z5545,Z1485,Z1485⟩,⟨(R u112 (R u111 Z2487 111) 112),Z7017,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,Z3596⟩,⟨⟨(R u112 Z799 112),(R (R (R Z4881 u12 12) u76 76) u109 109),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1738,Z5776,Z1738,Z1738⟩,⟨(R u20 Z2675 20),(R Z7186 u116 116),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4272 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1075,Z5223,Z1075,Z1075⟩,⟨Z1903,Z6766,Z1903,Z1903⟩,⟨(R u57 Z3020 57),(R Z7550 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4580,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1280 121),(R (R Z5385 u90 90) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2145,Z6888,Z2145,Z2145⟩,⟨Z3420,(R Z7806 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4795 u12 12) u76 76) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1577 u32 32) u63 63),Z5660,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u121 Z2547 121),Z7063,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3649⟩,⟨⟨Z864,(R Z4929 u109 109),Z864,Z864⟩,⟨Z1760,Z5854,Z1760,Z1760⟩,⟨(R (R Z2743 u54 54) u61 61),Z7301,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4347,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1116,Z5271,Z1116,Z1116⟩,⟨Z1954,Z6796,Z1954,Z1954⟩,⟨Z3091,Z7596,Z3091,Z3091⟩⟩,⟨⟨(R u7 Z339 7),(R Z4644 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1369,Z5449,Z1369,Z1369⟩,⟨Z2204,Z6922,Z2204,Z2204⟩,Z3469⟩,⟨⟨Z654,(R (R Z4822 u12 12) u76 76),Z654,Z654⟩,⟨(R u96 Z1638 96),(R Z5683 u109 109),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2613,Z7091,Z2613,Z2613⟩,Z3708⟩,⟨⟨(R u20 Z918 20),(R Z4957 u107 107),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R Z1815 u107 107),Z6114,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2852,Z7349,Z2852,Z2852⟩,(R (R (R Z3988 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4411,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1148 7),(R (R Z5318 u90 90) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1990 7),Z6822,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7707,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z386,(R (R Z4734 u12 12) u76 76),Z386,Z386⟩,⟨(R u20 Z1396 20),Z5494,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6955,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3533⟩,⟨⟨Z701,(R (R Z4857 u12 12) u76 76),Z701,Z701⟩,⟨(R u65 Z1692 65),(R Z5722 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,Z7152,Z2658,Z2658⟩,Z3739⟩,⟨⟨(R u20 Z976 20),Z5009,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1831,(R Z6646 u116 116),Z1831,Z1831⟩,⟨(R u64 Z2895 64),(R Z7390 u116 116),(R u64 Z2895 64),(R u64 Z2895 64)⟩,(R (R Z4026 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4036 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z982 20),Z5018,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1836,Z6715,Z1836,Z1836⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7418,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z194,Z4473,Z194,Z194⟩,⟨(R u71 Z1165 71),(R Z5329 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2043,(R Z6837 u116 116),Z2043,Z2043⟩,⟨Z3321,(R Z7716 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4740 u12 12) u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5522,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2321 u47 47) u61 61),Z6972,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,Z3564⟩,⟨⟨(R u7 Z713 7),(R (R Z4864 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),Z5744,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2663 u116 116),(R Z7161 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4111,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1049,(R (R Z5200 u90 90) u109 109),Z1049,Z1049⟩,⟨(R Z1867 u116 116),(R Z6746 u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2955 121),Z7516,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z286,Z4547,Z286,Z286⟩,⟨(R u96 Z1228 96),(R (R Z5364 u90 90) u107 107),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2083,Z6868,Z2083,Z2083⟩,⟨Z3380,(R Z7764 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4781 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1497 u125 125),Z5572,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u112 Z2498 112),Z7038,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3613⟩,⟨⟨(R u1 Z823 1),(R (R Z4895 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,(R (R Z5793 u107 107) u109 109),Z1746,Z1746⟩,⟨Z2680,(R Z7263 u116 116),Z2680,Z2680⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4291 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,Z5247,Z1088,Z1088⟩,⟨Z1924,Z6772,Z1924,Z1924⟩,⟨(R u57 Z3034 57),Z7578,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4602 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5405 u90 90),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6893,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3428,(R Z7817 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R (R Z4803 u12 12) u76 76),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R u127 (R u96 Z1583 96) 127),Z5667,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨Z2563,Z7072,Z2563,Z2563⟩,Z3665⟩,⟨⟨(R u20 Z879 20),(R Z4938 u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1765,Z5863,Z1765,Z1765⟩,⟨Z2764,Z7320,Z2764,Z2764⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4364,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1127 u118 118),(R Z5280 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1963,Z6805,Z1963,Z1963⟩,⟨(R Z3120 u128 128),(R Z7616 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4687,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1384,Z5461,Z1384,Z1384⟩,⟨Z2244,Z6927,Z2244,Z2244⟩,Z3475⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4840 u12 12) u76 76) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u96 Z1649 96),Z5695,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2625,Z7112,Z2625,Z2625⟩,Z3716⟩,⟨⟨Z958,Z4976,Z958,Z958⟩,⟨Z1820,Z6266,Z1820,Z1820⟩,⟨(R u127 Z2862 127),Z7357,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R (R Z4004 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4041 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z986 20),(R Z5030 u109 109),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1845,Z6719,Z1845,Z1845⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z7484 u116 116),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4492,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5334 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2056 u48 48),Z6844,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3337,Z7737,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4745 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1464,Z5527,Z1464,Z1464⟩,⟨(R u126 Z2391 126),Z6988,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3570⟩,⟨⟨Z758,(R (R (R Z4870 u12 12) u76 76) u107 107),Z758,Z758⟩,⟨Z1723,(R Z5755 u107 107),Z1723,Z1723⟩,⟨Z2668,Z7175,Z2668,Z2668⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4208,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1058,Z5208,Z1058,Z1058⟩,⟨Z1871,Z6754,Z1871,Z1871⟩,⟨(R u121 Z2962 121),Z7525,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z293,Z4566,Z293,Z293⟩,⟨(R u57 Z1242 57),(R (R Z5373 u90 90) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),(R Z6876 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3386,Z7777,Z3386,Z3386⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4787 u12 12) u76 76) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1535 126),Z5581,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2512 57),Z7056,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3635⟩,⟨⟨(R u65 Z847 65),(R (R Z4901 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1752,(R Z5804 u107 107),Z1752,Z1752⟩,⟨(R u20 Z2684 20),(R Z7288 u116 116),(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4301 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5252,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1937,Z6780,Z1937,Z1937⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7588,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4616 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1347,Z5419,Z1347,Z1347⟩,⟨Z2180,Z6897,Z2180,Z2180⟩,⟨Z3446,(R Z7844 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z631,(R (R Z4811 u12 12) u76 76),Z631,Z631⟩,⟨Z1590,(R (R Z5672 u107 107) u109 109),Z1590,Z1590⟩,⟨(R (R Z2585 u54 54) u58 58),Z7076,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3677⟩,⟨⟨Z909,(R (R Z4943 u90 90) u107 107),Z909,Z909⟩,⟨Z1788,Z6002,Z1788,Z1788⟩,⟨(R (R Z2770 u118 118) u125 125),Z7326,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4384,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),Z5300,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1973 u118 118),Z6809,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 Z3206 126),Z7646,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4704,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1388,Z5469,Z1388,Z1388⟩,⟨(R (R Z2264 u12 12) u48 48),Z6936,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3512⟩,⟨⟨Z684,(R (R Z4845 u12 12) u76 76),Z684,Z684⟩,⟨(R (R u96 Z1657 96) u128 128),Z5700,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2635,Z7130,Z2635,Z2635⟩,Z3727⟩,⟨⟨(R Z968 u84 84),(R Z4994 u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1824,(R Z6394 u116 116),Z1824,Z1824⟩,⟨(R Z2874 u103 103),Z7364,(R Z2874 u103 103),(R Z2874 u103 103)⟩,(R (R Z4011 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4064,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z990 20),Z5048,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1851,(R Z6729 u116 116),Z1851,Z1851⟩,⟨(R u57 Z2945 57),Z7497,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4507,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z1195 20),(R Z5353 u90 90),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u112 Z2070 112),Z6856,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3353,Z7749,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4749 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1476,Z5532,Z1476,Z1476⟩,⟨(R u112 (R u111 Z2482 111) 112),Z7009,(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,Z3593⟩,⟨⟨(R (R (R Z783 u12 12) u32 32) u48 48),(R (R (R Z4874 u12 12) u76 76) u107 107),(R (R (R Z783 u12 12) u32 32) u48 48),(R (R (R Z783 u12 12) u32 32) u48 48)⟩,⟨Z1734,(R Z5759 u107 107),Z1734,Z1734⟩,⟨Z2672,Z7181,Z2672,Z2672⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4247,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1072,(R Z5214 u109 109),Z1072,Z1072⟩,⟨Z1879,(R Z6762 u116 116),Z1879,Z1879⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7541,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z297,Z4574,Z297,Z297⟩,⟨(R u121 Z1276 121),(R Z5379 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2119 121),Z6885,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3413,Z7799,Z3413,Z3413⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R (R Z4791 u12 12) u76 76) u90 90) u109 109),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1546 126),Z5657,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2541 121),Z7060,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3644⟩,⟨⟨(R u65 Z854 65),Z4926,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1757,(R Z5825 u109 109),Z1757,Z1757⟩,⟨Z2735,Z7298,Z2735,Z2735⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4308 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,Z5256,Z1108,Z1108⟩,⟨(R (R Z1950 u46 46) u54 54),Z6793,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u64 Z3088 64),Z7592,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4639 u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1364,Z5444,Z1364,Z1364⟩,⟨Z2187,Z6918,Z2187,Z2187⟩,Z3454⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R (R Z4818 u12 12) u76 76) u109 109),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u96 Z1633 96),(R Z5677 u107 107),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2608 u116 116) u118 118),Z7084,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3694⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4952,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1794,Z6078,Z1794,Z1794⟩,⟨Z2848,Z7337,Z2848,Z2848⟩,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4399,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u7 Z1143 7),(R Z5313 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),Z6814,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z3255 127),(R Z7695 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4716,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1392,(R Z5478 u107 107),Z1392,Z1392⟩,⟨(R u112 Z2280 112),Z6940,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3527⟩,⟨⟨Z693,(R (R (R Z4850 u12 12) u76 76) u107 107),Z693,Z693⟩,⟨(R u1 Z1666 1),(R Z5709 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2655,Z7146,Z2655,Z2655⟩,Z3735⟩,⟨⟨(R u20 Z973 20),Z4999,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1828,(R Z6562 u116 116),Z1828,Z1828⟩,⟨Z2885,Z7378,Z2885,Z2885⟩,(R (R (R Z4018 u12 12) u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4092 u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,(R Z5196 u90 90),Z1032,Z1032⟩,⟨Z1859,Z6740,Z1859,Z1859⟩,⟨(R u121 Z2949 121),Z7508,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z268,Z4531,Z268,Z268⟩,⟨(R u96 Z1217 96),(R Z5358 u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u112 Z2074 112),Z6863,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3373,Z7755,Z3373,Z3373⟩⟩,⟨⟨Z440,(R (R Z4774 u12 12) u76 76),Z440,Z440⟩,⟨Z1487,Z5548,Z1487,Z1487⟩,⟨(R u112 (R u111 Z2489 111) 112),(R Z7020 u116 116),(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,Z3608⟩,⟨⟨(R u112 (R u96 Z800 96) 112),(R (R Z4890 u12 12) u76 76),(R u112 (R u96 Z800 96) 112),(R u112 (R u96 Z800 96) 112)⟩,⟨Z1740,Z5780,Z1740,Z1740⟩,⟨(R u20 Z2676 20),Z7217,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4275 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,Z5224,Z1076,Z1076⟩,⟨(R (R Z1919 u103 103) u109 109),Z6767,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u57 Z3021 57),(R Z7559 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4583,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1282 u90 90),(R (R Z5387 u90 90) u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2151,Z6889,Z2151,Z2151⟩,⟨Z3422,Z7807,Z3422,Z3422⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4796 u12 12) u76 76) u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1578 u32 32) u63 63),Z5661,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u121 Z2548 121),Z7064,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3651⟩,⟨⟨Z871,Z4931,Z871,Z871⟩,⟨Z1761,Z5855,Z1761,Z1761⟩,⟨(R (R Z2744 u54 54) u61 61),Z7302,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4356,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1119,Z5272,Z1119,Z1119⟩,⟨Z1955,Z6799,Z1955,Z1955⟩,⟨(R Z3095 u58 58),(R Z7603 u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u7 Z340 7),Z4676,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1372,Z5450,Z1372,Z1372⟩,⟨(R Z2210 u47 47),Z6923,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3470⟩,⟨⟨Z657,(R (R Z4823 u12 12) u76 76),Z657,Z657⟩,⟨(R u96 Z1640 96),(R Z5684 u109 109),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2618,(R Z7093 u116 116),Z2618,Z2618⟩,Z3710⟩,⟨⟨(R u20 Z919 20),Z4961,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R (R Z1816 u103 103) u107 107),Z6130,(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R u127 Z2853 127),Z7353,(R u127 Z2853 127),(R u127 Z2853 127)⟩,(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4412,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1149 7),(R Z5321 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),(R Z6827 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7708,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z387,(R (R (R Z4735 u12 12) u76 76) u90 90),Z387,Z387⟩,⟨Z1398,Z5496,Z1398,Z1398⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z6957 u116 116),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3534⟩,⟨⟨Z702,(R (R (R Z4859 u12 12) u76 76) u107 107),Z702,Z702⟩,⟨(R u65 Z1694 65),(R Z5729 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,Z7153,Z2659,Z2659⟩,Z3741⟩,⟨⟨(R u20 Z977 20),(R Z5012 u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1832,(R Z6666 u116 116),Z1832,Z1832⟩,⟨(R u64 Z2896 64),(R Z7393 u116 116),(R u64 Z2896 64),(R u64 Z2896 64)⟩,(R (R Z4028 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4037 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z983 20),(R (R Z5021 u107 107) u109 109),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1837,Z6716,Z1837,Z1837⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7449,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4476,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5330 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2052 u48 48),Z6838,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3323,(R Z7725 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4741 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R Z5523 u107 107),Z1447,Z1447⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6976,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3566⟩,⟨⟨(R u7 Z716 7),(R (R Z4865 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),Z5745,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u116 116),(R Z7165 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4112,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1051,(R Z5202 u90 90),Z1051,Z1051⟩,⟨(R Z1868 u116 116),Z6748,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2956 121),Z7518,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z287,Z4548,Z287,Z287⟩,⟨(R Z1231 u84 84),(R Z5367 u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u57 Z2086 57),Z6870,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3382,Z7765,Z3382,Z3382⟩⟩,⟨⟨(R Z466 u12 12),(R (R Z4782 u12 12) u76 76),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R Z1498 u125 125),Z5573,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R u112 Z2506 112) u128 128),Z7046,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,Z3620⟩,⟨⟨(R u65 Z840 65),(R (R Z4896 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1749,(R (R Z5794 u107 107) u109 109),Z1749,Z1749⟩,⟨(R u20 Z2681 20),Z7273,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4292 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5248,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1925,Z6775,Z1925,Z1925⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7581,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4610 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5406 u90 90),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2164,Z6894,Z2164,Z2164⟩,⟨Z3430,Z7823,Z3430,Z3430⟩⟩,⟨⟨Z599,(R (R (R Z4804 u12 12) u76 76) u107 107),Z599,Z599⟩,⟨(R u96 Z1584 96),Z5668,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2576,Z7073,Z2576,Z2576⟩,Z3671⟩,⟨⟨Z882,(R Z4940 u90 90),Z882,Z882⟩,⟨Z1770,Z5866,Z1770,Z1770⟩,⟨(R (R Z2766 u118 118) u125 125),Z7322,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4376,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1128 u118 118),(R Z5281 u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1968,Z6806,Z1968,Z1968⟩,⟨(R Z3121 u116 116),(R Z7628 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4688,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1385,(R Z5464 u107 107),Z1385,Z1385⟩,⟨Z2245,Z6928,Z2245,Z2245⟩,Z3501⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4841 u12 12) u76 76) u109 109),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5696,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2630,Z7122,Z2630,Z2630⟩,Z3719⟩,⟨⟨(R Z964 u84 84),Z4991,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1821,Z6354,Z1821,Z1821⟩,⟨Z2864,Z7358,Z2864,Z2864⟩,(R (R Z4006 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4042 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z987 20),(R Z5033 u109 109),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1846,Z6723,Z1846,Z1846⟩,⟨(R u57 Z2939 57),Z7490,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4496,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5337 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u112 Z2067 112),(R Z6846 u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3341,(R Z7739 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4746 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5528,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),(R Z6990 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3572⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R (R Z4871 u12 12) u76 76) u107 107),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1724,(R Z5756 u107 107),Z1724,Z1724⟩,⟨Z2669,Z7176,Z2669,Z2669⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4239,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1064,Z5210,Z1064,Z1064⟩,⟨Z1873,Z6757,Z1873,Z1873⟩,⟨(R u121 Z2963 121),(R Z7529 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z294,Z4567,Z294,Z294⟩,⟨(R u57 Z1244 57),(R (R Z5374 u90 90) u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2097 57),(R Z6879 u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3388,(R Z7780 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4788 u12 12) u76 76) u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u126 Z1536 126),Z5653,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2518 57),Z7057,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3637⟩,⟨⟨(R u65 Z849 65),(R Z4921 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1753,(R Z5807 u107 107),Z1753,Z1753⟩,⟨(R u20 Z2685 20),Z7294,(R u20 Z2685 20),(R u20 Z2685 20)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4303 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1103,Z5253,Z1103,Z1103⟩,⟨(R (R Z1945 u46 46) u54 54),Z6786,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7589,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R Z4627 u109 109),(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨Z1349,Z5421,Z1349,Z1349⟩,⟨Z2183,(R Z6899 u116 116),Z2183,Z2183⟩,Z3447⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R Z4814 u12 12) u76 76),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u127 Z1592 127),(R Z5674 u107 107),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7077,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3689⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4946 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1789,Z6014,Z1789,Z1789⟩,⟨(R Z2771 u125 125),Z7328,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3907⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4388 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),Z5303,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1974 u118 118),Z6811,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 Z3209 126),(R Z7665 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4711,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1389,Z5470,Z1389,Z1389⟩,⟨(R Z2266 u12 12),Z6937,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3517⟩,⟨⟨Z686,(R (R Z4846 u12 12) u76 76),Z686,Z686⟩,⟨(R (R u96 Z1658 96) u128 128),Z5702,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2637,Z7133,Z2637,Z2637⟩,Z3729⟩,⟨⟨Z969,Z4996,Z969,Z969⟩,⟨Z1825,Z6410,Z1825,Z1825⟩,⟨Z2878,Z7366,Z2878,Z2878⟩,(R (R Z4012 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4076,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z992 20),Z5051,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1853,Z6731,Z1853,Z1853⟩,⟨(R u57 Z2946 57),(R Z7499 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z247,Z4508,Z247,Z247⟩,⟨(R Z1206 u32 32),(R (R Z5354 u90 90) u107 107),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u112 Z2071 112),Z6858,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3355,Z7750,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4768 u12 12) u76 76) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1481,Z5536,Z1481,Z1481⟩,⟨(R u112 (R u111 Z2484 111) 112),Z7011,(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,Z3594⟩,⟨⟨(R (R (R Z784 u12 12) u32 32) u48 48),(R (R (R Z4877 u12 12) u76 76) u109 109),(R (R (R Z784 u12 12) u32 32) u48 48),(R (R (R Z784 u12 12) u32 32) u48 48)⟩,⟨Z1735,(R Z5762 u109 109),Z1735,Z1735⟩,⟨(R u20 Z2673 20),Z7182,(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4248,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1073,Z5216,Z1073,Z1073⟩,⟨Z1893,Z6764,Z1893,Z1893⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7544 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z298,Z4575,Z298,Z298⟩,⟨(R u121 Z1277 121),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6886,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3415,(R Z7801 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4793 u12 12) u76 76) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1553,Z5658,Z1553,Z1553⟩,⟨(R u121 Z2542 121),Z7061,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3645⟩,⟨⟨(R u65 Z856 65),Z4927,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1758,(R Z5829 u109 109),Z1758,Z1758⟩,⟨(R (R Z2740 u54 54) u61 61),Z7299,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4328,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1113,Z5265,Z1113,Z1113⟩,⟨Z1951,Z6794,Z1951,Z1951⟩,⟨(R u64 Z3089 64),Z7593,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4640 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1365,(R Z5445 u107 107),Z1365,Z1365⟩,⟨Z2188,Z6919,Z2188,Z2188⟩,Z3456⟩,⟨⟨Z652,(R (R Z4820 u12 12) u76 76),Z652,Z652⟩,⟨(R u96 Z1634 96),(R Z5681 u109 109),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2611 u118 118),Z7089,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3696⟩,⟨⟨(R Z915 u90 90),Z4954,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z6094 u116 116),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R Z2850 u63 63),(R Z7341 u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R (R Z3982 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4407,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1145 7),(R Z5315 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),(R Z6816 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 (R u111 Z3256 111) 127),Z7705,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4723,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1393,(R Z5482 u109 109),Z1393,Z1393⟩,⟨Z2282,Z6941,Z2282,Z2282⟩,Z3530⟩,⟨⟨Z695,(R (R Z4853 u12 12) u76 76),Z695,Z695⟩,⟨(R u1 Z1672 1),Z5714,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2656,Z7147,Z2656,Z2656⟩,Z3737⟩,⟨⟨(R u20 Z974 20),Z5000,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1829,Z6614,Z1829,Z1829⟩,⟨(R u64 Z2886 64),(R Z7381 u116 116),(R u64 Z2886 64),(R u64 Z2886 64)⟩,(R (R (R Z4020 u12 12) u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4100,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1044,(R Z5197 u90 90),Z1044,Z1044⟩,⟨Z1862,Z6741,Z1862,Z1862⟩,⟨(R u121 Z2951 121),(R Z7510 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z269,Z4532,Z269,Z269⟩,⟨(R u96 Z1222 96),(R Z5360 u90 90),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2075,Z6864,Z2075,Z2075⟩,⟨Z3375,(R Z7757 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z459,(R (R (R Z4775 u12 12) u76 76) u107 107),Z459,Z459⟩,⟨Z1490,(R Z5553 u107 107),Z1490,Z1490⟩,⟨(R u112 Z2491 112),(R Z7029 u116 116),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3609⟩,⟨⟨(R u112 (R u96 Z804 96) 112),(R (R Z4891 u12 12) u76 76),(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨Z1741,Z5783,Z1741,Z1741⟩,⟨Z2677,Z7220,Z2677,Z2677⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4279 u90 90) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1077,(R Z5227 u109 109),Z1077,Z1077⟩,⟨(R (R Z1921 u103 103) u109 109),Z6768,(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,⟨(R u57 Z3022 57),(R Z7562 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4590 u107 107) u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5391 u90 90) u109 109),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6890,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3424,Z7808,Z3424,Z3424⟩⟩,⟨⟨Z519,(R (R (R Z4797 u12 12) u76 76) u90 90),Z519,Z519⟩,⟨(R Z1579 u63 63),(R Z5663 u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2550 121),(R Z7066 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3653⟩,⟨⟨Z873,Z4933,Z873,Z873⟩,⟨Z1762,Z5857,Z1762,Z1762⟩,⟨(R Z2745 u61 61),Z7310,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4359,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1124 u118 118),Z5273,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1957,Z6800,Z1957,Z1957⟩,⟨Z3107,(R Z7610 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z341 7),Z4679,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1375,Z5451,Z1375,Z1375⟩,⟨(R Z2212 u47 47),Z6924,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3471⟩,⟨⟨Z663,(R (R Z4824 u12 12) u76 76),Z663,Z663⟩,⟨(R u96 Z1643 96),(R Z5685 u109 109),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2619,Z7097,Z2619,Z2619⟩,Z3712⟩,⟨⟨(R u20 Z922 20),Z4963,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6150,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2855,Z7354,Z2855,Z2855⟩,(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4415,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1158 71),(R Z5322 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1996 7),Z6829,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3317,(R Z7710 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4736 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u20 Z1403 20),Z5500,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6961,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3550⟩,⟨⟨Z704,(R (R (R Z4860 u12 12) u76 76) u109 109),Z704,Z704⟩,⟨(R u65 Z1695 65),Z5738,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2660 u116 116),Z7154,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3756⟩,⟨⟨(R u20 Z978 20),(R Z5013 u109 109),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1833,(R Z6682 u116 116),Z1833,Z1833⟩,⟨Z2897,(R Z7409 u116 116),Z2897,Z2897⟩,(R (R Z4030 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4038 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z984 20),(R Z5023 u107 107),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1838,Z6717,Z1838,Z1838⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7451 u116 116),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4480 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5331 u90 90) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2053,Z6841,Z2053,Z2053⟩,⟨Z3326,(R Z7728 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1459,(R Z5524 u109 109),Z1459,Z1459⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6978,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3568⟩,⟨⟨(R u7 Z719 7),(R (R Z4866 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),Z5747,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,(R Z7168 u116 116),Z2665,Z2665⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4115,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1053,(R Z5205 u90 90),Z1053,Z1053⟩,⟨(R Z1869 u116 116),Z6750,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z2957 121),(R Z7520 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z288,(R Z4554 u107 107),Z288,Z288⟩,⟨Z1235,(R Z5368 u90 90),Z1235,Z1235⟩,⟨(R u57 Z2089 57),(R Z6872 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3384,(R Z7768 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z473,(R (R (R Z4784 u12 12) u76 76) u90 90),Z473,Z473⟩,⟨(R Z1499 u125 125),Z5574,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2507,Z7054,Z2507,Z2507⟩,Z3632⟩,⟨⟨(R u65 Z843 65),(R (R Z4898 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1750,(R Z5802 u107 107),Z1750,Z1750⟩,⟨(R u20 Z2682 20),(R Z7276 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4296 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1099 u54 54),(R Z5249 u107 107),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1928,(R Z6777 u116 116),Z1928,Z1928⟩,⟨(R u121 Z3046 121),Z7584,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4612 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1341,(R Z5409 u90 90),Z1341,Z1341⟩,⟨Z2173,Z6895,Z2173,Z2173⟩,⟨Z3443,(R Z7825 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z609,(R (R Z4809 u12 12) u76 76),Z609,Z609⟩,⟨(R u127 (R u96 Z1586 96) 127),Z5669,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7074,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3672⟩,⟨⟨Z883,(R Z4941 u90 90),Z883,Z883⟩,⟨Z1773,Z5869,Z1773,Z1773⟩,⟨(R (R Z2767 u118 118) u125 125),Z7323,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4380,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,(R Z5282 u107 107),Z1129,Z1129⟩,⟨(R Z1971 u118 118),Z6807,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7639,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4696,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1386,(R Z5465 u109 109),Z1386,Z1386⟩,⟨Z2250,(R Z6930 u116 116),Z2250,Z2250⟩,Z3503⟩,⟨⟨Z680,(R (R Z4843 u12 12) u76 76),Z680,Z680⟩,⟨(R (R u96 Z1655 96) u128 128),Z5698,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2632,Z7124,Z2632,Z2632⟩,Z3722⟩,⟨⟨(R Z966 u84 84),Z4992,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1822,Z6370,Z1822,Z1822⟩,⟨(R u127 Z2866 127),(R Z7360 u116 116),(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R (R Z4008 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4044 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z988 20),Z5042,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1848,Z6724,Z1848,Z1848⟩,⟨(R u57 Z2940 57),Z7491,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4500,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5338 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2068,Z6849,Z2068,Z2068⟩,⟨Z3351,Z7741,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4747 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5529,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),Z6997,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3589⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R (R Z4872 u12 12) u76 76) u107 107),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1726,(R Z5757 u107 107),Z1726,Z1726⟩,⟨(R u20 Z2670 20),Z7178,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4243,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1067,Z5212,Z1067,Z1067⟩,⟨Z1874,Z6759,Z1874,Z1874⟩,⟨(R (R u121 Z2964 121) u125 125),Z7530,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z295,Z4570,Z295,Z295⟩,⟨(R u57 Z1248 57),(R Z5376 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2099 57),(R Z6883 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3390,(R Z7792 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4789 u12 12) u76 76) u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5654 u107 107),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u121 Z2535 121),Z7058,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3641⟩,⟨⟨(R u65 Z851 65),Z4922,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1754,(R Z5808 u107 107),Z1754,Z1754⟩,⟨(R u20 Z2686 20),Z7295,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4304 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,Z5254,Z1105,Z1105⟩,⟨(R (R Z1948 u46 46) u54 54),Z6789,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z3059 121),Z7590,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z334,(R Z4635 u109 109),Z334,Z334⟩,⟨Z1358,Z5428,Z1358,Z1358⟩,⟨Z2185,Z6900,Z2185,Z2185⟩,Z3451⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R (R Z4816 u12 12) u76 76),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u127 Z1594 127),(R Z5675 u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2596,Z7078,Z2596,Z2596⟩,Z3690⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4949 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1790,(R Z6022 u116 116),Z1790,Z1790⟩,⟨Z2825,(R Z7330 u116 116),Z2825,Z2825⟩,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4391 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),Z5304,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1975 u118 118),Z6812,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7683 u116 116),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z4712,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1390,(R (R Z5473 u107 107) u109 109),Z1390,Z1390⟩,⟨(R (R Z2268 u12 12) u48 48),Z6938,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,Z3519⟩,⟨⟨Z689,(R (R Z4847 u12 12) u76 76),Z689,Z689⟩,⟨Z1659,Z5703,Z1659,Z1659⟩,⟨Z2651,(R Z7135 u116 116),Z2651,Z2651⟩,Z3732⟩,⟨⟨(R u20 Z971 20),Z4997,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1826,Z6422,Z1826,Z1826⟩,⟨(R u64 Z2883 64),(R Z7368 u116 116),(R u64 Z2883 64),(R u64 Z2883 64)⟩,(R (R (R Z4014 u12 12) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4080,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,(R Z5193 u90 90),Z1023,Z1023⟩,⟨Z1855,Z6732,Z1855,Z1855⟩,⟨(R u57 Z2947 57),Z7502,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z264,Z4514,Z264,Z264⟩,⟨(R u96 Z1210 96),(R (R Z5355 u90 90) u109 109),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2072,Z6859,Z2072,Z2072⟩,⟨Z3359,(R Z7752 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4770 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1484,Z5539,Z1484,Z1484⟩,⟨(R u112 (R u111 Z2485 111) 112),(R Z7014 u116 116),(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,Z3595⟩,⟨⟨(R u96 Z798 96),(R (R (R Z4880 u12 12) u76 76) u109 109),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1736,(R Z5765 u109 109),Z1736,Z1736⟩,⟨Z2674,Z7184,Z2674,Z2674⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4256 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1074,Z5219,Z1074,Z1074⟩,⟨Z1894,Z6765,Z1894,Z1894⟩,⟨Z3018,Z7547,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z304 7),Z4579,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1279 121),(R (R Z5384 u90 90) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,Z6887,Z2136,Z2136⟩,⟨Z3417,Z7803,Z3417,Z3417⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4794 u12 12) u76 76) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1574 u32 32),Z5659,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2544 121),Z7062,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3647⟩,⟨⟨Z859,(R Z4928 u107 107),Z859,Z859⟩,⟨Z1759,(R Z5835 u109 109),Z1759,Z1759⟩,⟨(R (R Z2741 u54 54) u61 61),Z7300,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4340 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R Z5268 u107 107),Z1114,Z1114⟩,⟨Z1952,Z6795,Z1952,Z1952⟩,⟨(R u64 Z3090 64),(R Z7595 u116 116),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4643 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1368,(R Z5446 u109 109),Z1368,Z1368⟩,⟨Z2198,Z6920,Z2198,Z2198⟩,Z3458⟩,⟨⟨Z653,(R (R Z4821 u12 12) u76 76),Z653,Z653⟩,⟨(R u96 Z1637 96),(R Z5682 u109 109),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2612 u116 116) u118 118),Z7090,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3707⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4956,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1814 u103 103),Z6106,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2851 u63 63),Z7346,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4408,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R Z5317 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1987 7),Z6817,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7706,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4724,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1394,(R Z5485 u109 109),Z1394,Z1394⟩,⟨(R u112 Z2285 112),Z6953,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3531⟩,⟨⟨Z699,(R (R Z4854 u12 12) u76 76),Z699,Z699⟩,⟨(R u65 Z1689 65),(R Z5720 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2657,(R Z7150 u116 116),Z2657,Z2657⟩,Z3738⟩,⟨⟨(R u20 Z975 20),Z5002,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1830,(R Z6622 u116 116),Z1830,Z1830⟩,⟨Z2888,(R Z7386 u116 116),Z2888,Z2888⟩,(R (R Z4025 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4104,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,(R Z5198 u90 90),Z1046,Z1046⟩,⟨(R Z1865 u116 116),Z6743,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u121 Z2952 121),Z7512,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z270,Z4540,Z270,Z270⟩,⟨(R u96 Z1223 96),(R Z5361 u90 90),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u112 Z2076 112),Z6865,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3376,Z7759,Z3376,Z3376⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4778 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1495 u125 125),(R Z5556 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u112 Z2493 112),(R Z7032 u116 116),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3610⟩,⟨⟨Z811,(R (R Z4892 u12 12) u76 76),Z811,Z811⟩,⟨Z1743,(R (R Z5790 u107 107) u109 109),Z1743,Z1743⟩,⟨Z2678,(R Z7225 u116 116),Z2678,Z2678⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4283 u90 90) u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1079,Z5231,Z1079,Z1079⟩,⟨(R Z1922 u109 109),Z6769,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u57 Z3032 57),(R Z7566 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4599 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5394 u90 90) u109 109),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6891,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3425,(R Z7810 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z4799 u12 12) u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u96 Z1580 96),(R Z5664 u109 109),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2556,Z7069,Z2556,Z2556⟩,Z3661⟩,⟨⟨(R u20 Z875 20),Z4934,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1763,Z5858,Z1763,Z1763⟩,⟨Z2758,Z7313,Z2758,Z2758⟩,Z3864⟩⟩,⟨⟨⟨Z88,Z4360,Z88,Z88⟩,⟨(R Z1125 u118 118),Z5274,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1959,Z6802,Z1959,Z1959⟩,⟨(R (R Z3118 u116 116) u128 128),Z7613,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4683,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1378,Z5452,Z1378,Z1378⟩,⟨(R Z2215 u47 47),Z6925,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3472⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4838 u12 12) u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u96 Z1644 96),Z5693,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2620,Z7103,Z2620,Z2620⟩,Z3713⟩,⟨⟨(R u20 Z926 20),Z4967,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1818,Z6206,Z1818,Z1818⟩,⟨(R u127 Z2856 127),Z7355,(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4416,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1161 71),(R Z5324 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,Z6832,Z2030,Z2030⟩,⟨Z3318,Z7713,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4737 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u20 Z1409 20),Z5506,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6964,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3551⟩,⟨⟨(R u7 Z707 7),(R (R Z4862 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),Z5740,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u116 116),(R Z7156 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3763⟩,⟨⟨(R u20 Z979 20),Z5016,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1834,(R Z6694 u116 116),Z1834,Z1834⟩,⟨(R u64 Z2898 64),Z7413,(R u64 Z2898 64),(R u64 Z2898 64)⟩,(R (R Z4031 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27883 ok27883)
