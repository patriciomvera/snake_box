import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s15005 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6051207673089068548108) (lf 155653) (lf 155653)) (lf 12685058221) (lf 811059) (lf 98962489475124)) (node (lf 1812127763) (lf 14564335817) (lf 3227913) (lf 1026938369496236096)) (node (lf 990895282651824268) (lf 12618104422856315822162) (lf 3457381) (lf 1080992560946430048)) (node (lf 1071961176731369638) (lf 139652943790294) (lf 1053928081825988636) (lf 1130534358689366042))) (node (node (node (lf 1409359877) (lf 7453313350578433622038) (lf 1409359877) (lf 1409359877)) (lf 4362592305) (lf 8121147479) (lf 918834384642506806)) (node (lf 954862087049461892) (lf 1679437) (lf 3490077) (lf 139646433230912)) (node (lf 1335331) (lf 66526426882121) (lf 3187075) (lf 1130514566271811592)) (node (lf 12550824083) (lf 1099008066820260004) (lf 14362001472) (lf 1130514568285077542))) (node (node (lf 1122313) (lf 1613893) (lf 2056413) (lf 1053944574500143162)) (node (lf 48929945346057) (lf 62127843418185) (lf 3424565) (lf 9371927884122838220872)) (node (lf 1026919682631049348) (lf 119311374647496) (lf 100062001020952) (lf 1130488178797658132)) (node (lf 34638307581975) (lf 16175177901) (lf 131955086458956) (lf 1130522265537675312))) (node (node (lf 112160656171140) (lf 7822338331541218279556) (lf 1040497) (lf 1144024264971190336)) (node (lf 120409073868947) (lf 14430134467) (lf 3375445) (lf 1117010363385905238)) (node (lf 26941055082509) (lf 14832738461) (lf 1144034160575987736) (lf 1130514567211335702)) (node (lf 136351858475188) (lf 17114734831) (lf 837764092986343468) (lf 138002266128458)))) (node (node (node (node (lf 548883) (lf 675621314945531924) (lf 548883) (lf 548883)) (lf 35738356244535) (lf 2007219) (lf 1116991671687970868)) (node (lf 10403111059) (lf 1663051) (lf 3211535) (lf 1144031961552699456)) (node (lf 2080595991) (lf 122610110881943) (lf 3441003) (lf 1144050653250650208)) (node (lf 1369155862660481040) (lf 6510288977) (lf 11543248940) (lf 138001460477984))) (node (node (node (lf 10000343173) (lf 936856480001851424) (lf 10000343173) (lf 10000343173)) (lf 1597507) (lf 7986798647) (lf 1053942375476887606)) (node (lf 84023517546404981246148614) (lf 1495237412451287052) (lf 3277089) (lf 1144039658134208576)) (node (lf 12013838499) (lf 53332287332377) (lf 837769590141796359) (lf 1130484879725854732)) (node (lf 1387137825643986964) (lf 1892455) (lf 15435874368) (lf 1130534359494672422))) (node (node (lf 1122436) (lf 55531042086981) (lf 1941693) (lf 8634058113476532584506)) (node (lf 31338296188937) (lf 131955422757064) (lf 3359031) (lf 1053954470105055308)) (node (lf 10847144912192639614982) (lf 1558297154224275482) (lf 112155286831128) (lf 1130500273425743892)) (node (lf 828762948696850582) (lf 1957999) (lf 14630518874) (lf 1130511271360757822))) (node (node (lf 647199) (lf 14362935490) (lf 991329) (lf 1026932871938015296)) (node (lf 1286173) (lf 1531272257522516036) (lf 3539285) (lf 1117012562409160794)) (node (lf 8707709976289488486564) (lf 69825498701915) (lf 10469769244) (lf 1130534358420930582)) (node (lf 34638576050203) (lf 62129856913457) (lf 94564442964012) (lf 1130534362850115672)))) (node (node (node (node (lf 1335429) (lf 792716001010778134) (lf 1335429) (lf 1335429)) (lf 11732696719620923932702) (lf 1859795) (lf 1080962874132398132)) (node (lf 99516339626131) (lf 99739700883462732043010058) (lf 3162391) (lf 1080983764853276736)) (node (lf 6375858207) (lf 1777753) (lf 3309935) (lf 1130480481410842632)) (node (lf 1466419) (lf 15504023779) (lf 12214599734) (lf 138004682096672))) (node (node (node (lf 11074117765) (lf 8191264186018032074788) (lf 11074117765) (lf 11074117765)) (lf 13624713411) (lf 16712106200) (lf 963870382258569270)) (node (lf 14362534034) (lf 8707854109071898083468) (lf 3309863) (lf 1117021358502264896)) (node (lf 55528894341157) (lf 66526963769417) (lf 1144000075715018776) (lf 1130493675819008012)) (node (lf 101716973740181) (lf 66527500738633) (lf 17046683712) (lf 1130514568553513002))) (node (node (lf 221195) (lf 125908377182403) (lf 8523604031) (lf 9371999934020294885434)) (node (lf 50031738724379) (lf 5839167571) (lf 3277119) (lf 9371999943915899535436)) (node (lf 10994520700901422022666) (lf 9224371956933029675162) (lf 125351036977176) (lf 1130534358286712852)) (node (lf 31339772813337) (lf 69826572574823) (lf 15301640288) (lf 138001460822078))) (node (node (lf 2214731785) (lf 1646665) (lf 794689) (lf 1144026463994478656)) (node (lf 18143888187405) (lf 1531272257522401300) (lf 3359067) (lf 8855491117547673960538)) (node (lf 1564849) (lf 105785658228184424664121374) (lf 8633913981795782049820) (lf 1130496975293464602)) (node (lf 105015911276699) (lf 132507192107185) (lf 900814489917128748) (lf 666607518621007880)))) (node (node (node (node (lf 1597603) (lf 6493992586751244533782) (lf 1597603) (lf 1597603)) (lf 17114325179) (lf 2040053) (lf 8043618185729653817398)) (node (lf 117108525670533) (lf 128656552321218) (lf 3424537) (lf 126450683084864)) (node (lf 35736342700049) (lf 48934106603545) (lf 3506547) (lf 137997836353544)) (node (lf 12148170915) (lf 15504007331) (lf 139650460008506) (lf 1130534359360454692))) (node (node (lf 13221798021) (lf 1728707) (lf 2056427) (lf 1144014369366736950)) (node (lf 18143619768341) (lf 7449731147) (lf 3178801) (lf 1144050653250650176)) (node (lf 810742502000967812) (lf 119311441764553) (lf 786456) (lf 1130507969470382092)) (node (lf 9002857885867424759956) (lf 131407411962059) (lf 125357748158536) (lf 138000118644778))) (node (node (lf 24740152582149) (lf 125907571875973) (lf 140204511707326) (lf 109957605818432)) (node (lf 85232590957989897477251082) (lf 14698586323) (lf 3440973) (lf 1117009263874277460)) (node (lf 1417261) (lf 14832853197) (lf 963880277192015896) (lf 1130494776001740822)) (node (lf 66524816023605) (lf 13503584177088541540430) (lf 17046683744) (lf 1130534361507938372))) (node (node (lf 5436219409) (lf 48933703852041) (lf 3252619) (lf 1117009263874179136)) (node (lf 121506572230805) (lf 9003002018649834406036) (lf 3318163) (lf 1053967664244621408)) (node (lf 1958059) (lf 14967062742) (lf 1144000075715313692) (lf 1130514567479771162)) (node (lf 9224218816401005428890) (lf 132507124760752) (lf 9372062976718496792620) (lf 882780298318970888))))) (node (node (node (node (node (lf 286725) (lf 6272568601973985820684) (lf 286725) (lf 286725)) (lf 12685058205) (lf 679987) (lf 1026919677798383668)) (node (lf 5570256915) (lf 14027399305) (lf 3293449) (lf 1053959967663112256)) (node (lf 2214846491) (lf 103367511432038939215151126) (lf 3506533) (lf 1117021358502264928)) (node (lf 1450033) (lf 53332690018385) (lf 1116978477548699676) (lf 137999849668640))) (node (node (node (lf 2483101701) (lf 7674755344256643710998) (lf 2483101701) (lf 2483101701)) (lf 35737953509409) (lf 8121147447) (lf 981884780365217846)) (node (lf 47832447000599) (lf 44535388921925) (lf 3522845) (lf 1053967664244621376)) (node (lf 2617548835) (lf 66526426882073) (lf 3219847) (lf 1130522262853320712)) (node (lf 1482805) (lf 1099004218327990436) (lf 14630469696) (lf 1130517866820010022))) (node (node (lf 9739988966106397196292) (lf 46734412161093) (lf 2056381) (lf 1080966172667019322)) (node (lf 18143619751945) (lf 62128917192781) (lf 3473717) (lf 1080973869248675912)) (node (lf 1324087979878400006) (lf 136354006221000) (lf 1116992771199516696) (lf 137998641659924)) (node (lf 93696104730989123407855638) (lf 15906676941) (lf 14227865684) (lf 1130525564072607792))) (node (node (lf 112161729912964) (lf 8412634141899923931268) (lf 1040481) (lf 963882476215304256)) (node (lf 119859250954395) (lf 14698569875) (lf 3424597) (lf 1144031961552781398)) (node (lf 97318390292645) (lf 995415378645057692) (lf 131948912312344) (lf 1130517865746268182)) (node (lf 136351858475188) (lf 17114718439) (lf 8043618180232095678508) (lf 1130534361910591562)))) (node (node (node (node (lf 548899) (lf 792714901499150356) (lf 548899) (lf 548899)) (lf 69823350956091) (lf 2056419) (lf 1144013269854847028)) (node (lf 1220629) (lf 58829979623499) (lf 3244303) (lf 119853210615872)) (node (lf 4228112411) (lf 14564384919) (lf 3457387) (lf 9371999957110039068772)) (node (lf 1369155863667154960) (lf 1859683) (lf 11543511084) (lf 138002265882656))) (node (node (node (lf 11074084997) (lf 114356189265952) (lf 11074084997) (lf 11074084997)) (lf 5033730115) (lf 7986667575) (lf 1080963973643763766)) (node (lf 84023517546408279848181766) (lf 121510062301325) (lf 3162407) (lf 1080990361923141696)) (node (lf 15235063971) (lf 66526426865737) (lf 139646432968711) (lf 1130485979237498892)) (node (lf 1387139475112755220) (lf 61029942616103) (lf 15704342592) (lf 1130500274902138922))) (node (node (lf 13422895236) (lf 117111478853827) (lf 1126034063100707004) (lf 8855419042361449857082)) (node (lf 48930482233353) (lf 14027423944) (lf 3408183) (lf 1080976068271931468)) (node (lf 1400875) (lf 1558297154224209946) (lf 117653516058648) (lf 1130507970007253012)) (node (lf 855784546461073558) (lf 62129856929895) (lf 128657491050586) (lf 1130514569895690302))) (node (node (lf 9961593097067841011718) (lf 15436677314) (lf 991297) (lf 1053954470104891456)) (node (lf 18143888236565) (lf 1531272257522515988) (lf 3359063) (lf 1144034160576036954)) (node (lf 8707709976289488486540) (lf 69825364451415) (lf 8633850931400998748188) (lf 137999044313114)) (node (lf 1414164371814629418) (lf 7584210993) (lf 1053936877918748716) (lf 138003608305758)))) (node (node (node (node (lf 1597573) (lf 882787994900365334) (lf 1597573) (lf 1597573)) (lf 11732696719070832541726) (lf 1859763) (lf 1116991671688233012)) (node (lf 117108525670547) (lf 99740291233317385855918090) (lf 3227927) (lf 1117012562409111616)) (node (lf 35736342732825) (lf 53332287348821) (lf 3482023) (lf 1130484879457419272)) (node (lf 3691421747) (lf 15369789635) (lf 119859250413626) (lf 1130494776941264932))) (node (node (node (lf 13221601413) (lf 7969903268128231079992) (lf 13221601413) (lf 13221601413)) (lf 14161584323) (lf 16712106168) (lf 9371927874227233570870)) (node (lf 117659959222418) (lf 5436465227) (lf 3195179) (lf 1144042956669141056)) (node (lf 99517413499043) (lf 53332287234073) (lf 12214255640) (lf 1130494775330652172)) (node (lf 103916265447573) (lf 61030076604459) (lf 112163608428616) (lf 1130517867088445482))) (node (node (lf 352267) (lf 117111747322053) (lf 69826438225983) (lf 9372026955618059157562)) (node (lf 50031738740763) (lf 6107603027) (lf 3506497) (lf 963886874932985940)) (node (lf 10994736873683535806474) (lf 9224371956933029609626) (lf 128649974513688) (lf 1130488178931875862)) (node (lf 66524279136309) (lf 69826438324327) (lf 15704342624) (lf 1130534361105285182))) (node (node (lf 3288473609) (lf 44535120437257) (lf 3187075) (lf 116554675683392)) (node (lf 1279039888305635348) (lf 119311307530437) (lf 3440987) (lf 9371999951612480929882)) (node (lf 1958065) (lf 105785658228184424395685918) (lf 981870486714056732) (lf 1130500273828397082)) (node (lf 9224227824150620029098) (lf 132507124990160) (lf 1116987273641721900) (lf 6493929528659879837704)))) (node (node (node (node (lf 106663500726404) (lf 6789140491931134230550) (lf 106663500726404) (lf 106663500726404)) (lf 17114325175) (lf 2007269) (lf 8633913996089433210934)) (node (lf 117110136348821) (lf 128657491853515) (lf 3195163) (lf 128649974775872)) (node (lf 53330676293657) (lf 53332287348809) (lf 3539315) (lf 1130496974085505032)) (node (lf 12148170899) (lf 1603338648727339076) (lf 13422362688) (lf 1130496976098770982))) (node (node (lf 73735) (lf 1859779) (lf 2056411) (lf 9372026953419035902006)) (node (lf 13745439023113) (lf 7449862223) (lf 3211569) (lf 954873078608461896)) (node (lf 1026919682631049378) (lf 136903762043093) (lf 15704342552) (lf 1130514566540247052)) (node (lf 9002857884217955877012) (lf 16175177963) (lf 116561923440716) (lf 1130534359763107882))) (node (node (lf 42334217805837) (lf 117111747289221) (lf 140204511576254) (lf 1026930672914726976)) (node (lf 85232590957989897410068490) (lf 14295916739) (lf 3457357) (lf 1144030862041153620)) (node (lf 26941055131685) (lf 14832853149) (lf 109957605818392) (lf 1130496975025029142)) (node (lf 66524279119897) (lf 140203907735787) (lf 136355146301546) (lf 1130517869235929162))) (node (node (lf 1204243) (lf 57729796874249) (lf 3260675) (lf 1144030862041055296)) (node (lf 990895282651873428) (lf 9003002017000365523092) (lf 3514795) (lf 1117018059967332448)) (node (lf 1564839) (lf 139652943790294) (lf 8633995046589074866204) (lf 1130522264061280282)) (node (lf 12685107381) (lf 132506990543024) (lf 900818886352961588) (lf 936823494652723208))))) (node (node (node (node (node (lf 548869) (lf 6493929530858903093260) (lf 548869) (lf 548869)) (lf 12684992669) (lf 1666396739890462770) (lf 1053941275965259828)) (node (lf 10134659219) (lf 14564270217) (lf 3178765) (lf 1080981565829988416)) (node (lf 2214846487) (lf 14564384979) (lf 3539301) (lf 1117024657037197408)) (node (lf 62126769446957) (lf 53332690018337) (lf 1144000075715575836) (lf 138000118136864))) (node (node (node (lf 4630585349) (lf 8191291199919214952470) (lf 4630585349) (lf 4630585349)) (lf 4362477601) (lf 8523800631) (lf 100062001102902)) (node (lf 84022336846697872777953286) (lf 44535388921869) (lf 3178785) (lf 1080989262411497536)) (node (lf 2886000675) (lf 53332287332425) (lf 3416479) (lf 1130525561388253192)) (node (lf 1387139475112869924) (lf 9003074083391570215076) (lf 786496) (lf 1130522264866586662))) (node (node (lf 79791760533807327459983364) (lf 55530505183301) (lf 2007277) (lf 1144016568389730362)) (node (lf 31338296188949) (lf 62128917192777) (lf 3506485) (lf 1117002666804510792)) (node (lf 1324114368157466630) (lf 52232909840411) (lf 1144016568389681176) (lf 1130494775867523092)) (node (lf 105015777091735) (lf 15906480301) (lf 125358553464916) (lf 1130534360165761072))) (node (node (lf 112161730035853) (lf 8412670172896167501956) (lf 1040449) (lf 981896874993221696)) (node (lf 981886983818403986) (lf 8043744303020015894674) (lf 3473749) (lf 1053962166686449754)) (node (lf 95119232770189) (lf 1826911) (lf 136347495694360) (lf 1130522263792844822)) (node (lf 16644513974) (lf 1144046262788374758) (lf 918828887084367916) (lf 1130525566220091472)))) (node (node (node (node (lf 77978150488493595035746308) (lf 882786895388737556) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 69823350956087) (lf 2056403) (lf 900818887963639860)) (node (lf 46732801155093) (lf 58829979639883) (lf 3260687) (lf 1026940568519524416)) (node (lf 6375596059) (lf 14967038103) (lf 3506539) (lf 9372063010803357253738)) (node (lf 16174686381) (lf 7181475939) (lf 139649520484396) (lf 138003205521440))) (node (node (node (lf 13221568645) (lf 7453313358275015016484) (lf 13221568645) (lf 13221568645)) (lf 5570601027) (lf 8121032793) (lf 1116992771199598646)) (node (lf 84023517546408279781031942) (lf 8707854109071898132620) (lf 3227943) (lf 1117019159478976576)) (node (lf 15235113123) (lf 48933972287513) (lf 10469212184) (lf 1130488178260787212)) (node (lf 103916265447603) (lf 130857387704486) (lf 16107044928) (lf 1130507971483648042))) (node (node (lf 13422895236) (lf 125907571876035) (lf 8523735135) (lf 9371927876426256826426)) (node (lf 84628054252200188107210772) (lf 131955422757064) (lf 3391803) (lf 1117004865827766348)) (node (lf 58826892337187) (lf 1558295504352788506) (lf 119852807749656) (lf 1130514567077117972)) (node (lf 1515577) (lf 69826572574827) (lf 131956025983066) (lf 1130517868430622782))) (node (node (lf 2214731789) (lf 15436792008) (lf 925793) (lf 1080976068271767616)) (node (lf 18143888236557) (lf 12544182333624451366932) (lf 3424599) (lf 8855473103149164445786)) (node (lf 1450155) (lf 69825364451407) (lf 7527109337371195686940) (lf 1130493676758532122)) (node (lf 103916399648923) (lf 62129856716849) (lf 1116987273641459756) (lf 1130534363252768862)))) (node (node (node (node (lf 1335443) (lf 82470351667222) (lf 1335443) (lf 1335443)) (lf 12819325111) (lf 1728691) (lf 1144013269855109172)) (node (lf 117110136283283) (lf 99740291233317385788735498) (lf 3277079) (lf 1144034160575987776)) (node (lf 53328528777241) (lf 48934106603593) (lf 3359091) (lf 1130485978969063432)) (node (lf 3959873587) (lf 15369789603) (lf 12483035194) (lf 1130496975964553252))) (node (node (node (lf 11074183301) (lf 909828286778523704) (lf 11074183301) (lf 11074183301)) (lf 15235326147) (lf 136905573990584) (lf 1080963973644025910)) (node (lf 14362787991) (lf 6376005711) (lf 3244331) (lf 1117024657037197376)) (node (lf 125906229436579) (lf 66526963769369) (lf 12482723864) (lf 1130496974353940492)) (node (lf 101716973625493) (lf 1630363545429098570) (lf 116561655005256) (lf 1130522265135022122))) (node (node (lf 614411) (lf 125907840344261) (lf 140203773386943) (lf 918844280247222336)) (node (lf 85231410240267290920763402) (lf 6107619411) (lf 3547567) (lf 9150548947436481200212)) (node (lf 10994736881380117200906) (lf 9224362949183415074970) (lf 131948912050200) (lf 137998775877654)) (node (lf 35737953558553) (lf 61030076833871) (lf 16107044960) (lf 1130514570298343492))) (node (node (lf 5435957257) (lf 48933166948361) (lf 3219847) (lf 1026937269984591936)) (node (lf 1279038238836817932) (lf 119311307530389) (lf 3473755) (lf 9372026973210245202010)) (node (lf 1400999) (lf 105785658223678075989245982) (lf 85768349941788) (lf 1130507970409906202)) (node (lf 9224227824150620029082) (lf 132507124990128) (lf 1144008871808598060) (lf 675614717875765256)))) (node (node (node (node (lf 1089541) (lf 6494019608349008805910) (lf 1089541) (lf 1089541)) (lf 139650796044470) (lf 2007253) (lf 9371783759039157452854)) (node (lf 117110136283269) (lf 1053962173263995074) (lf 3244315) (lf 131948912312384)) (node (lf 87045020344130017658339344) (lf 66526963769431) (lf 3252619) (lf 1130500272620437512)) (node (lf 12550856883) (lf 1603336999258325028) (lf 13690830912) (lf 1130500274633703462))) (node (node (lf 188423) (lf 14161633475) (lf 2056379) (lf 981886979388473402)) (node (lf 18143619768329) (lf 1712209) (lf 3244337) (lf 963880277863219272)) (node (lf 1026915284114751620) (lf 136903762043081) (lf 94564442800152) (lf 1130525561656688652)) (node (lf 9002857885867424645268) (lf 16175177957) (lf 13690994764) (lf 1130507971886301232))) (node (node (lf 81000834017446539126980612) (lf 125908377182341) (lf 1148555359906676926) (lf 1080973869248479296)) (node (lf 102814874558611) (lf 14295916691) (lf 3490125) (lf 9372062998708729348180)) (node (lf 26941055131661) (lf 14832804045) (lf 1117002666804314136) (lf 1130500273559961622)) (node (lf 136901614297269) (lf 140203907735783) (lf 139653681234026) (lf 1130522267282505802))) (node (node (lf 1543675923) (lf 14027399365) (lf 3318163) (lf 981902372551442496)) (node (lf 990895282651873420) (lf 9003002018649834291348) (lf 3375461) (lf 1144039658134208608)) (node (lf 1958055) (lf 17047478490) (lf 8634058096983858167836) (lf 1130525562596212762)) (node (lf 12685107373) (lf 974947) (lf 918833285130879028) (lf 74773770272776))))) (node (node (node (node (node (lf 286739) (lf 6493929535256949604372) (lf 286739) (lf 286739)) (lf 1564735) (lf 2007251) (lf 1080962874132135988)) (node (lf 10403094675) (lf 119311039013001) (lf 3162383) (lf 1117010363385823296)) (node (lf 4228128799) (lf 14967054551) (lf 3359083) (lf 1144046255204073568)) (node (lf 1369129474381414416) (lf 53332689952801) (lf 9371999917527620468764) (lf 138000520839200))) (node (node (node (lf 9463472261) (lf 6789140494130157486106) (lf 9463472261) (lf 9463472261)) (lf 11806208975238511067168) (lf 7986798679) (lf 1026920777310011446)) (node (lf 84023517438318590189256710) (lf 1495239061920104516) (lf 3244321) (lf 1117018059967332416)) (node (lf 11476967587) (lf 66526963769429) (lf 3383707) (lf 1130534357481406472)) (node (lf 1387139475112869908) (lf 1099008066820014244) (lf 15301640256) (lf 1130525563401519142))) (node (node (lf 9740205138888510980100) (lf 55531042054213) (lf 1941725) (lf 981886979791339578)) (node (lf 48929945329673) (lf 132505178579145) (lf 3522869) (lf 1144024264971386952)) (node (lf 1324114369164140550) (lf 1558297154224275530) (lf 109955995140120) (lf 1130496974890811412)) (node (lf 105015642742935) (lf 8855504637150434525356) (lf 14362083414) (lf 1130534360702631992))) (node (node (lf 918828892453707908) (lf 15503909065) (lf 991345) (lf 112156629106752)) (node (lf 119859250946194) (lf 1744981) (lf 3490133) (lf 1080983764853325914)) (node (lf 97318390243469) (lf 53332690034775) (lf 10469507100) (lf 1130525562327777302)) (node (lf 1531963) (lf 1974385) (lf 981879282807078956) (lf 1130534362313244752)))) (node (node (node (node (lf 1204357) (lf 81370840039444) (lf 1204357) (lf 1204357)) (lf 69823216705591) (lf 2056371) (lf 1053941275965521972)) (node (lf 46732801187861) (lf 58829979607107) (lf 3293455) (lf 1053962166686400576)) (node (lf 4228112407) (lf 999917878962176150) (lf 3285391) (lf 9372063014101892137072)) (node (lf 16107577516) (lf 7181492323) (lf 12214337590) (lf 138003608223776))) (node (node (node (lf 10000375941) (lf 7453367401470543560740) (lf 10000375941) (lf 10000375941)) (lf 1614019) (lf 8120901689) (lf 1144014369366474806)) (node (lf 12215050386) (lf 8707854107422429315212) (lf 3260711) (lf 1080992560946430016)) (node (lf 1351717) (lf 66526426865689) (lf 85768349646872) (lf 137998104789004)) (node (lf 101716973740197) (lf 66527500755045) (lf 16643981376) (lf 1130511270018580522))) (node (node (lf 1638537) (lf 117111747289283) (lf 8523735103) (lf 1144016568389992506)) (node (lf 1269787) (lf 1728595) (lf 3244351) (lf 1144026463994642508)) (node (lf 58827831877675) (lf 121510733439179) (lf 6442975256) (lf 1130525562193559572)) (node (lf 35737953558581) (lf 62129856929871) (lf 139652607492186) (lf 1130525565012131902))) (node (node (lf 3288473613) (lf 15436792002) (lf 925761) (lf 1117004865827602496)) (node (lf 15944730714125) (lf 1531270608053633044) (lf 3490135) (lf 9371981937213971415130)) (node (lf 1450151) (lf 69825364451359) (lf 8043618171436002656284) (lf 1130494776270176282)) (node (lf 105015911276715) (lf 7584161841) (lf 1144008871808335916) (lf 6493920521460625080328)))) (node (node (node (node (lf 1597587) (lf 6272631657866327261206) (lf 1597587) (lf 1597587)) (lf 140200551866551) (lf 1126034062429536434) (lf 9371999930721760002100)) (node (lf 99516339626117) (lf 120410282221763) (lf 3293463) (lf 125351037239360)) (node (lf 53330676293661) (lf 66526426882133) (lf 3424627) (lf 1130488177992351752)) (node (lf 12550840499) (lf 15504007363) (lf 128655343566906) (lf 1130507971080994852))) (node (node (lf 13221666949) (lf 1663171) (lf 2089211) (lf 1116992771199860790)) (node (lf 117659959222418) (lf 6375989323) (lf 3260715) (lf 1144046255204073536)) (node (lf 125906229436549) (lf 66526426767385) (lf 524312) (lf 1130500272888872972)) (node (lf 9002857885867424759972) (lf 1630361895557480490) (lf 13422559304) (lf 1130525563669954602))) (node (node (lf 1155085) (lf 117111478853765) (lf 140204511707358) (lf 981894675969933376)) (node (lf 85232590831888008332066826) (lf 14430150867) (lf 3195211) (lf 1080980466318442580)) (node (lf 1053944578930204834) (lf 14832853205) (lf 139646432968728) (lf 1130493676490096662)) (node (lf 35737953542169) (lf 69826438324303) (lf 16643981408) (lf 1130525565414785092))) (node (node (lf 3288604689) (lf 57729259970569) (lf 3227907) (lf 1080980466318344256)) (node (lf 86322065875085) (lf 9003002018649834406084) (lf 3277151) (lf 9372063002007264231514)) (node (lf 1564843) (lf 140202699612375) (lf 1116978477548437532) (lf 1130511268944838682)) (node (lf 9224227824150619963546) (lf 1085498367919390896) (lf 9371999926323713490988) (lf 792708304429383688)))) (node (node (node (node (lf 872488965) (lf 8781442895090918227990) (lf 872488965) (lf 872488965)) (lf 35738356162593) (lf 2007221) (lf 900819985864589366)) (node (lf 954848892909928580) (lf 128657491845314) (lf 3440925) (lf 136347495694400)) (node (lf 87046201075363972919820304) (lf 53332287348761) (lf 3449251) (lf 1130507969201946632)) (node (lf 12550824099) (lf 1099008066820260036) (lf 14227767360) (lf 1130507971215212582))) (node (node (lf 319495) (lf 15235375299) (lf 2056429) (lf 102261024358458)) (node (lf 48930482233367) (lf 53331750395977) (lf 3375413) (lf 9150548940839411433544)) (node (lf 8412526040113556504708) (lf 136903762026697) (lf 98962489376792) (lf 1130534357749841932)) (node (lf 1499191) (lf 16175177933) (lf 125358016593996) (lf 1130514568956166192))) (node (node (lf 94568470126724) (lf 8412670172896167502018) (lf 1040505) (lf 1117002666804314176)) (node (lf 120409073885339) (lf 14698602707) (lf 3539277) (lf 1080981565830070358)) (node (lf 24741897609229) (lf 14832803997) (lf 1117009263874179096) (lf 1130507970141470742)) (node (lf 12416630964) (lf 16175194343) (lf 9371765739143089799212) (lf 1130525565817438282))) (node (node (lf 1812111379) (lf 14564270277) (lf 3178761) (lf 117654187327552)) (node (lf 8117414155484147122316) (lf 1761367) (lf 3424613) (lf 1117019159478976608)) (node (lf 1958079) (lf 17047478486) (lf 9371927859933582409756) (lf 137999044902938)) (node (lf 12685107357) (lf 811091) (lf 981883680853590068) (lf 6789140484234552836104))))))
set_option maxRecDepth 524288 in
private def p15005 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x233e3b488cf0fa523462388694919f02040f480da919b1d7c3b088cb91720a52464c48d0a1e13dc244852309ae1eb444987850f6e1eec148845305420dc41c383850f661ed414082ca9147114c45148c7887610dc3d687850f6e1eec2298371022a1582328c1e9086e10e421e8650918b1d9c1a2876091871fb41a288689183224c15c87ba90d310ec21c8868917f10ec21c87cf10a20d143e548bd91260d143db48bb807602f40534717913e1c5c3c0429587660a522bfc43b086e114c1a2857e8ca30ecc2278650917307a4004800b01b60a3c0aa48a5887610e445245e1843e07a42f048b780d621c42438521097221ac3d6815b0f2d22d642882b30fbd22ce2558771024a0502436c43b08720adc43648b183d2191a457c2b9114922b61d6826c91570ecc324414182820512226c3b30899071e21d84390572071a454c51d095a050a450c43b086e10f44508209041a1932107c43b086e10f43118695041e18f2011c03b0045229e11782688047008c02148a590a21f7a451c3b30fbd03de00f80210e6603dc3a240f1887610e4078486b843e062a433c8510f9514ee01d848309f212c40a18007000614ea241c03b0906125c43342bb857621aa2c6c58d028d228621d8437087a18cc105861890cb0adc432478d8f7a07043ae47658f0207a43dd472382da1e6a30bc7ab03d21ef2307c24d108102fe05f87228bef0b541b383488bd717dc23285ea8a4b183c30b44cd8a4a1332072c10101c9032e287848c817f02fc3aa80cb0e2902fe06080bf0e311c8e3b2878d017a1c8a307c4630c1d227e21c84371137226c2ee489d8eea02243af489b88c6174a25dc155096a12cc28e8523095a12ec43a887f041a0ea444cc18b07ce0f92432c0c90f95210e3e582b90fa51d0e21c843d02ae0054432472d8242055a394c277004a011a386c46b0e1903de21d843d010e03dc07247178ee20ecc3bc436f90861c5a069c0d306de1df2078c2b7111503be043886481d703bc078872901d61cb2078c0f101da1d02077c7430ed603bc39748978f1604143b048958f0a040c082877101121d6a3cac3cd10a2213a398c7950e621cd2449c43b087221443d841c5824a0712448c3b30b95223e05d80a48f2b05840ae8794910b00fc442488d87661e82445c8510f411f1e01e806b0f8e02b2444c07700e61c62443c6b108be1aca398c15b0e612216010804290e321c40c4488390fa1f92226c44d0de511e61e883cb0de501e6018805e80df0154037803f10fa1edc21e8437021a01ac2458479043a12b40df814680df01e4039806f0f661c6c441873488eb056402a803f0912122c23a84790936135c2568145000e002c06b829101d20a8402d80650e69220e01385348b1b1634256484f8f421c8443f8073109d012e025888188861104013802901fd21fe092814490fb10ec21b887b861a0e0243bc43b08720ae4437c8510f7d21b6428877890cf010c00080a48d5710e421b86b70d5e0f4c35547c78926163628e848a8a6b0a0c02644ab80a2014c3b844738ee204243ad4223808601ac437847e838f21443c54167804e0132062c58d02ce0314221843f030605dc0b441c5807e10f421b806b091611e410e84ad037e050a0b3c79102ce14d4393416782f61ea421e8437043a071c06281670f8a05943dd8125007e01dc0ac81bf028621ec255876908e6071425c87c70446061a29ac1c7006201220e3c0c502e2110c21f817702d5032621d843910a103163c880c5038e03a4071886d0f01031629a87910f8e031406487510e4e07260148048838f05dc3dd853510ce07240e387a9024a06fc3c888770f8e21f42c6803f0446050c08e84ab0a42129243ec79100ee16360b887c4839314d4433840f02f60722071c43d0876038a29ac43d086e08740bb87bb0b1a05c43e2815b0f32057439f817b0f52049429a81bf038a21f43b4487b807e050c255847308fe01cc43b887b017a0004021487d806204e400a88650f020424040879110f60124393487b807e02f40528143092a143c257453b814a010c248852108fd14d643381c50ed216340bb87bb087a10e40b887c502b605743cc873f036a00c43a880490e4e02ec29a814f0a7521e615082908b1b10dc2c684650b1111f60138048828312c4035847d091d022621e843b011104ee21d843706f9004609d8011028121de21e843b020604143c080890ed121d60928142811302240734873830e21c603584b910df1484243486d81d203ac07687510e7e00bc02f486b887610e415b886990a21f8a433c43d086e0872432c43d0876039a431c40b075911661ee845884a71074129835d05ed10d620e833b0869218620c833f0861217e20c82d70676026c17c44c98a4e13220e1c0a30385145e28b840489c7147c271485d886e1162219c4190865216e27084f18a4e13c242cc4190861215e20284f30a3e145a275c52709d5130628f84c090ab10ac18f80a3060504a6094812703f1214e0fa817703f1214611b829e909f06242558521097107e621e81f8909b04a40958416850f0a1c025484b87e605cc1fd48498bde07f43224847883210d2422c437087210f432848438e420d14392427d84fa08bc1354841826e04d400d483f86c20814225483d86c2112a41dc28b069907ae0ca820903d520e61b382d5068d20de16082c50d99) (ReplayFast.packedGroup 6 0x8a2055c43b086e0e0418682ff060e02aa114c10b00a200ec035848f09f21444246850f09ee122429184d704f601d41ba845305fe0dc41ec82c304520a422eec6f307961bd213dc17f02fa10ec21b827b021b042c084810c84f70af42ee807500a200ec21d8437087209ec3cf885102f21f2c3d6806b024a12240e2852307ca126c26b83e710e205640ae815b0e721e5c018806300be0a840748293029e036213dc2bd01a610fc1fd8051007601ac244852309ae126c243852108fe01d421d8437087210f41f2827b03d2134406d864b0012001c16081c50522222a13dc2bd0bba05e42c6827b0f7117760698051086e10fc21c87bd021605e40be87ab0f3a04940e283fb07c9165e1f684bc8b1b014401d806b0916147425684890a46126c2438521097211fc03a843708721e6c3d6864f008e0ea4000800307ca036c0a183e70412062a2a2c7cb07661bc2268c07500a200ec06d8001008d133e21d8437087210f430b87c50c9219341e6864a897b10ec21b84390dea1bc41e986ec81a705bc06944b5887610dc21e81e908a61932086c10d10f61d7a226c2ff00760c34183875b0f6a020406080a687d710ec21c843d0f6e1fb442881e911561f7a086c10b021a1f3a069c17101a50a8e2c6806a81a710ec21c80d3054605cc42888428547034c028803b087610dc15187cf0f12040c1c082ff00d6122c43e851d0ebe124c1f542a381a601d421d8437087205cc10888510f9605b422640d3887610dc069837d087610e40b982bb115e1fb2069c13b00ea10ec21b843d02e6034c3d387a908a619340f4872281a7042c028803b054605cc035848d0a1e13dc03a843b086e10e421e885101a612d40f486491146193225ac4d1021605cc03a840b08a60dd41b882ff02da1ecc25a8271115912d603a843b086e1b0414087b510b20c7437b445181da15fa114c40b04520eb413740d38216014401d806b0912148c26b84b3093601d4069886903d2049445c829101b20544150805b01d20564032873e8707114432642a3827601d4028803b087610e415a82a30f9e1e7c08688510f9605cc108806b090e1224290852308fe135c2ee8229001612f413884b4856b10ec21c82b511690a8e085807500a200ec0b9806b091a143c27b82a30f4e1ea42298371070e1e0a151c43908762144028810b007601ac244852309ae01d421b843d054609e4267854503d219341c1810b00a201d42448523093607a406d807b119e1fa418580b08a8b123428784f70912148c26b810b00ea01442a280d2899f09c4028810b007608a400584b591a609aa151c43908762144244852309ae01d40288437087a133c15181e90c9a12d41c1c2950b2d0a8e21d848d0a1e13dc244852309ae042c03a8051086e034c268845306e21b041c1816d11261ed4148827f05461eba327c03b00d6121c290847f008e000c0a0444d889a1eb22eec2950901165e22987de8a8b13442298371057e0a440b6889289a305b43db437588a60dd2267c4870a4211fc25ec03b000a011a25ac075087610f43f6879101a60e1c458448182da1eb21f5c08111750db60b687848443087c320421391061d8a0e2c03b11a5031e0858051018d055601d843b086e21f43ac838101020bfc18380a701821e92055c03b0f1a1f043ae80c1015501d609d807481a705b43dd40c7810207043e34075887610e442880c700ea01c43c7407580ea031c3f687df057205543e781770f6e0ecc069817b0f4d034e06381770f6e01440678437087210f42ee81c501a6165a0aac075018e1fb40aa81750ca21eda0aac075018e1fb415c8051021600ec03584890a4612cc3d382130f6e0ecc0f4812502a9084e06380750fda0ae4028810b007605b43e183eb00d6121c290836c842303143e940c7887210ec428834500ea0aec0868051096a1ec406387cb02f6120415940c7868a12d43d880750fc60aec0868051007607a422980c702de1efc039806b091a143c26882210421031e03a83450fc6114c25a87b103d2043421b843d0f42049410981bf0382231405a8545015e0c2c04287dd018e1d32109c03b042622a426744bb868a1e8422981e9021a123428784d109ee084c10881bf03822314238837305fe02d225ac07505760144086803b068a05b43df807302ea1e843f181770f96114c25a83ab87561f8225ac06b091e13e428883eb07b11206038878a856707143d041458fb610dc21e878b070e193a03ac43b087221440a288d500a200ec21b84390fbe01d40b9817d02fe05e43e187a70f9e1edc039812502160acc14684bb10890ace01d806b0282121c1d4852104fa11fc3eb87290fd501d60a287df00a200ec21b84390fca01d4159817302fa05fc0bc87c30f4e1f3c3db81250216237a1efc8dd090d0db625c88da828b05fc45f88d9068a043446a8051087610e4428817902fa05cc01d87b10f7e1e84039814507ce0f7c3f0827d0faa009413b80470902147425e88da828b049421b8439087a0f941d48145028212b41b6851d0ca612d42678151030a084246cc17f117e05f40b98345021a014421d843911b2214401d843708721f6c3df87a100ea0ad409288df80d6050424383a911bb14841f284b907ce236e110818a91b305e41a288928bc305742f048d787ce062a46ac8d502fe22fa46ac1e902f222f2469c3a90281)) (q (ReplayFast.packedGroup 6 0xecc3cd87470eb602ec0e080a5092a143c246806b00e21e12055c001000a10ec21e80e7010e01ec044803b0f761fb403a805305761254287848d015601aa05fc16d00fd02ae038879080ff000438b407580761da43a8800b0f5101a608787690ec2007e1d9875a801707044474005821e04443b380890ef90006000807100e61e1c0b8800100e21e2421e843b00ea01fc000807300e21e1c000807106d9000603a80d30002001400f80c502f6001c0bb800b1181007e0bf80058002034c03a843b086e10e421e8005003e001c03481e90c9219341eb879100f3087c31e40698002007c15d813b0f9d007e0be801f000a0004034803b008210ec21b807910ca1e7c3e783810f120c3418382ff0ebe02fc04088bb09221254290850f08fe12bc021887f004a0ea40aa407f83d2164a03cc00503d210f403a843b0b25007e0028001003e01d421d840f087210f43e6817d03d21e8c42887db056e084c44181c103961862002c00101a601d400282bb000e019415c813b114901be10f820e80cb10ec1088791043e168a003c8770f890016000817911260adc09d87b6800301d40558001000a03140bd8007001700ec020843b086e10e421e85930b9e172c1e9814f07661e52003c001000a05ec06280ab00ea0144067803b087610dc21c81770f36173c2e583d3079a224c037847300d611d4438400582fe0006055807500a200ec21d8439041600040ba806b0912148c24d84b309ae001403c8007042221443e583b3052a0a4c004800b0542035c0a980e902b205740328738800f082c02881e901b60364003807f010203a40a8815902ba056c0648181119a12d443e83ea83031d4439f8799006a017a03cc0050416014401d80ab01a600040ba806b091a143c27b848b0a3a124c03a843b086e10fc3dd87ad00f20e041f5845307ea1ee41f486f480f31eec03a82ff089a0dd41f5400582fa000600f820b015601d4028803b087610e403c806b090e122424585210a46147425c849b09ae12b400080050f9a1e7c10888510f9621fc14a83a90456055613e87c8800b01d421d8439087a07a432480c9000a22343d440058416014403a81e901b601ec21e843b086e193401d887510fe06fc00280af119d000600f820b00a200ec03c806b0912148c26b84870a4211fc03a843b087200043e688510f96218c13e87c9004a08ac023829104e20a8416540018416014401d807900d6122c28e849301a601d421f80010f52055411487a68003007c1058051007601e403584870a4212e405580d300ea10ec21b820d0302061c1d480010b9e001621d8439087a0f4c1e8818b0c9100060558051007601ac243852108fe21a4000827d008e1f64138827504da00143f4418180f2034c0c0420d887610dc21f84390f660fdc3f38187075211e425e418780d6121c29084b9087210f41518141037e0484450815702b2061a086c15702b221c203cc20b00a200ec086806b090e148423f827300f21e7c09281c504fa1f2439487d080f3014401d806b0912148c259849b015601d421d8437087a07a432680db01b2001c074815102b205740ad8079007601ac245851d095a121c29084b9086e10e443a81c5041a2262139c01f0416014401d810d00d6122c28e84ad090e148425c80ab00ea10dc21c87a30f9a049443a81c5037e0f9445088d6821b04340bc87ac821b043410580ab00a200ec03584870a4212e40bc88930f361634138827307ce21ac3c2427380a200ec03584890a46135c03a843708720f940e282cd001621e2105c10b02061e2203cc73300f21e4a086c01f02f21eca055c0d300ea10ec21c80ab04161f14086817711221eaa105c17f0157034c03a805100761ef4085820b0f8a01ac244848b0a46147424d84b309ae124c08680ab02ea232c3d540ab8f7a1f140858075087e1e7405587c30453114c1fa843b086e10e4379840b0dea0f2c1d686ee841705f406987bd021601d4028803b087610dc21e879d00d6122c28e849302f202ac30b83830f85007e00f813b0569043621d843910dd007e15e80d300ea10ec21f827b07ee007c062810d07da1732086c0d304f6007c062810d02ee1eaa086c439087621443df80751121007e15e80d3087e09ec1fb807500a200ec21d8437087a08a400f8175099e042c035848b0a3a124c08683ed0586192c1f581e9089a0e02086c27b003e05d4028803b00ea0af4069843f07ee08a4267810b00d6122429184d70966126c243852108fe033c21d843d07b1007e21d8437021a09ec11482bd01a610fc1fb807500a200ec21c843d003e08443cf84cf07da165c1d4887102820564396401f84f6014401d806b090e148425c8229057a034c21f83f700ea10ec21b843d003e0fb437a864b0317082c0c5401f84f6014401d806b090e148423f822910d21ea4000804704e209e413987e90fb208bc134800585fe0c2c06387688003014401d806b0912148c26b849b00ea007400280010006007c14880d7091e1cfc15080e902b2019a267c43b087208443d683ed10a21512247c051007601ac245851d095a01d44398143037e22821ecc8690f761d9445c84d10c960b0414842c3887610dc1f684530de908a615e80d3087e09ec1fb807500a200ec21d843708721ef43e284cf021621440ba87bf00d61e74245851d092602ac3e184530bba) (q (ReplayFast.packedGroup 6 0xc00e87b103d21efc21d84370f16087c1be843b087a18f421b86450fbe0da431f401d887610dc1be801c803f000423e871c803b000c00e847d0886110421f843d02d603f400f81e90042008c1a2878f0bc21cf2011c43b087a18f42f1821f02ba1cba010c43b087a1e1c39b87c301da0d142b7401f88761eac39a87850f6e03b410f83450ae50076000843b087a1c6c38e871906de07a403c400b8f9a1f2c2218441087e10e439c82ad01fa0a94076857a801305b438d400588a21c42001c16d0006082c0028774800712ac21d8437000605cc38b800900161f2c10883b306fa000438f843b087222fc0108283009a00a4013888101d615f2005c40f039610ec21b8439087a07a400587a10ec21f8c01f81250102070430e861b08a60f4c3ef8149070212c417f84f9092e02b2005c40f0396007400581c10ca21da200ec1e9087610dc21c843d0a52186430d828d068a007c1d9828f01021ea43f6812507020bfc06380ad092a124c287851d08f612dc24e800d02a2035400e805902b203a402f873e801719443d4400982e61c5c207800303961eb43cd875b0f76070409d843b086e1edc45e84530c65000e00181730e2e21f4004843b0872002c3e58789117e08441d980210506012c0b3857d01da1ce2010c7cf0f1210ec21c87cd070e1b92005c87d0e2e12ac0f4800b0ca21e843c588a5007e0aec22984b5028a12ec141806b02ce01b439d400b83d221f421d843d0f22230c00582830096059c2b780ed0e7d002e3f687e7087610f40f484b50c8e0e1c3c84009800210ec21c843d0e3e1c8439381e90766192443e836e80071ec40b987bb05721e6c01f80010e361dc42558785000601ac036847d0e69000e43e848d0a1e13dc244852309361eec15c87b7068a231c06b80091191000621c843b10a200040bb800b0112000401180c50006227c44a83b3112d000e064800102f60004001817100e1000e00081770042000c000889f0076010421b843d0046031406082b907aa0f3c1eb88930b32053c427402382fe0002010c00102ee008402980550f61008644f8001001605dc0bf80c5007601ac243852108fe02a41d982b2801700040bb817f00fd000e0b88001887610e400188670006227c000879f02ea1eb41d9817d042100060008003113a002c0828788801702940018001113a1dd421d843d01ce021c3a580bb00e2221423f85210922121c02a807b007610dc03580a7056e0bfc1c087ce800710e421d8851113e02fc001817500fe022403480bf000605d403f843b087a039c043807b002e02940388089113e030401d8437001621a43b0874d0f62008405d8053004601ac1eb81c7043e155a011c03b090e122c290851d08fe124c011400b817e000c0ba807f087610f4073808700f6005c05280710112227c060803b00aa007c005806b05720a343a880bb0f22087c2a6400b913e05d400f803b090e122c290851d08fe124c00583b30e8e008405d8023808a029c13882ff04d1002e243852108fe00ec3a880210085000e05f80a500460224001810f020e1d52001c0a5017e008c21d843d01ce021c0388089022202fc05280230112103c0e5889f008e000c00382b9051a0192001c74300aa10ec21e80e7010e01ec0388089007601ac243848b0a42147423f849300ea002c00180f70eb21d14021c0bb0085000e02a803b00d6122c28e84ad090e148425c848502b2227c0c48873079622840a081470516000c09181c100ba1d5c0b2872a801700ec3ae874900161e72023c43b087a039c043807b0112034c055402380021e0403f87730ef21dbc02a82b900460016087800510fa1d4a011c0730002227c01d8439087a01ac243848b091a148428e850f08fe12b427b80230ea60704151814307960484086402380e6000443e877d08a6008c0428741110a030c3b54023800200ec023802300861db400e8025024e006c1178776808f000443e877d007602bc05881bf05fe0c2c0a183730ef6000c1998046803f007c3b440c18f7e1eac1d987c4817f05f405f843b086e0df405280c1011201c421d843d01ce021c0bc803b01b21e6c07b87590e8a1e9c02980bb01e2088a06cc0a501820224038843b087a039c0438179002e03640aa815301b5055621b843907ca10fc206826b04de0c3c14083fa82a70494029803b0752071443f82b709621d9c3a784f9038202ec24140d98e8e03643ad40c1800210ec21b87730ef21dbc039815307020c3418387530ef6043c0e080c10a75054e00081790ee2049402a877300e600ec21b8439000a1df4436806b038a0f7a088c7a101b71d843a680d9838202ec29d40bf800210ec21b837d000901c603880730f0d02a621d843d01ce021c04487470eb61e6c05d8884814b227c21d843902e6029410880a90766219a054c481014b05bc21d843910a205cc44f803b0876103c21b843d017e022407381cb00f6021c0b680a507020bfc05580d907661e843b0874d024a070405d80a9092a143c25783ab0291036604487b10eb6043c06940ab80761da43dd87a9021e070403a84950a1e12bc43a40a582da10ec21e80e7010e01ec0448001113e00ec21b80050156034c44988a50f421d843a6812508a6070405d861d014a053c24a85df0a1e0634257863b07960522069c43b087a039c043807b0112227c01d80550572) (ReplayFast.packedGroup 6 0x1afa0fbc2eb039a100c0d34169883a05a2060c3bf0181055e1ab81f682330d6c08c40638442018a077c29b0532006411e80ef02ad08860098298843f112422380df009210540fc4213860e03620fbc0df03ed08460bd83ac83f7065c0fd805c841f0ddc085420d84920422105c249048e16ca0fbc2d9009107d61cc801a83e707cc33983170d3d07ce189831d0cf107ae18c831f06461b620f4c35d0051072616982e8807704e401d41c7877a05620a7c14f03d5071627480a50355070e1c880688373107c0dc41c1877e0eec14c415188560b440a882ec837f0ef402141bd818a06920ddc82904ee20aa0dcc203107906de0ff883c8317105c0c4c3b9030f08fc14c418180ea12fa0b9c0b1039505be1ee805882d30b5c20b4167867e094a0b2c24507620e6a0acc3910085040e26080a70206069a04ac19b012a01920aac3cb071e0ed20a9c24d04b2006a0a8c4e109d60c0a0a4c33d108d051e038808505d105161de844a828701dc26141418326069a09dc33b10b104a621581c2824f0b4c194808d05d604960d380a509d1048e26684ca824317142dd82450b69047e1fe83ff0601047608e846108ca1ad208ec70f08de1ae208cc2df01dd04261c6839c810300d405040518212020402841118072006a087c30704d90436168831305d5042e16f8048820f08dc135410584be004c132410388020e6a07bc41100d2010c01c823304c103d616b804a81e30d6c077c0df009103b604c802881d707f422540e58136019202ac08f01e9014e02a805301c70e341db40db85a60d3206cc22f04fe09a206bc417109a006c1c9813e81ab00441018011027a066401340d386be112a068c23b0472105a00fc203003d032e27983468193106422540c7825204e2062c06f097d030616383fa817f08d41198416815f10f4429405180a20352002c419000902b628f85168157147c27640a98a3e1262053c51f09fd003628e800c814b1354263408989aa128a043c4fb09dd021627d84e680ff13ec26e407d89f6128203dc5130a1501e628984da80ef144c280406f8a4e01ba03ac5270a0d01ce28d840480e31464202406f8a2a1012006c477001901b61af885e80d710dc22c406988360e82032c41f0375017e21b845c80bb10f40fa4059886e115a026c43708b5012e20e82f8809310ec1a8404788760d4a022c43b06a9010e20d839e8083106c1d3403f88360e8a01dc41b074900b620e82fc8057107417b4029883a0bea013c41f0371008620f81bc803f107c0db400b887a07da004c43d03e5001e11b8268800b0cf4218400386fa0dfc16f83548003000c00080090006000400580050006001c04480010e3a222438a8719021e087c077871300fa02e400080890e2a00f402a843b086e038c074811d094e12a428e850f09261234053806b05fe0adc1c087248017001c3904009800e1c7a002c003000a001e2218441087610f4024847d001e00a40724005913e000439081730e4e0ecc0044003800605d4002817d0e2d001600181750002110c21f8439000e001438f87cb0f7a1eb40be82110766002c00f804d005200ac013888102d21cc4075856a803f0004141871e801700143e5800302ea1eb40be821107661e24000871f08fa002a00ec6eb08ca1a2a002c007000605d421b843f087210f400287bf0f161ec410f81e90c8a19040be87e3079a0fd432140058006001c00e80050042007c0ba87ab0f761e1410f828302ce1e142218441086e03f402087348043000c003801d02ea0014010801f83d2007c0244021887e0fdc21b87ab0f761e143d9821f07da113c35b401f888210ec21f8439087a00a40138881005a03ac157856f0ae20a2c2b6401d82ea000438e817d0041001e0b78002800b05f4001c0050ede00fc3bc805500061dd43b9889f087210f43b58107043e01dc00e80070e2e1e0415c806b090e148425c887310d605641e5815702420502003c7750ede227c2078007051a01bc43e81ca800f01dc0838055003e0f9c003401f80ee041c01f806b090e148425c886a803b000c00287750ede1dcc3b580770ef20154083803f0efa21b403584870a4212e443583e7000e1e041f4877e800f00fc21b843907ca05e41d488b2800b001400187cb0f12001c10887bd081610fc1fa83ad0fa20fa411286aa800f1e7c09d8789020601443e782b7000e05e4000871f0f7a01dc01f806b0916147425687ad003a22dc0158534803b00fc21b843907ce0f941d4887e800f1e243de87cf068a10ec3e68387044a1a2a002c003003a10ec21b80050f421efc3c5803f043e01dc003837d0fbd001e00087210f161f8c0858051087610dc21e82bb08a601ac34a8645090e03442908579094a220408f8387070a1f6c14387dc800b000c00e800702760074002847d000210ec21b87270e320dbc392821f08a61a52002c443088210dc07e8005043e00ec00f803f0a56114c3d340058886110407e80050f221e3c2bf81c901d500ee21b821f003e0ae401d873d008303b42278578803f10ec3f6873f068a03b42b9400580021c9c38c80050e49001e3ce8787000e1f1401f803b0f86007c21d84370e6e01b41c082ff018e21f43ae403b8216014421d8437068a114c34a8561023604641b8806b019613da011c4630af100860008439087a1c9c38d8719076607a4110401d82f2)))) (q (q (ReplayFast.packedGroup 6 0x8d40a281a305b60b7416b823704e60a8c0b98861053a02cc164829f055e1a740e782a4855f11bc2a7868b0cce196433f828b0582028c41142a585ba0b5c05986cb0dce1b7c2b1828b0146077c410429f8c6a11bc3124295839e1692147c1df108d0a0e16b837884cb0e3c132400b801609fe0bc885c83971084211863082d7067410b816b039509560ce805f042e05e400441458836051211ec41b087a067c1ca8416846b0d7c0ff841b087a112c1de823a843f0ef406441fd85e621620fbc0cf107507be018804283db0b5c19d802a82eb074c0ec862482e7106c1e1804880bb06740ff800900ba05d406e8172837b067410b805c836f067410b800882cf13cc0558854820f02ac279402390a20864011810705b2059c42c833b000d01fe232807f0d3106a6098858a80b7016c34f418b8b5e11c42eb41898dd2118c37b416d8dd211c4349416b82ea00220a5c19d0c5d050e26080a70352050c1ce4107820e0a4a06bc0d70211050e120808b00510436384807f0dfd00d601a80288217064c0de403b877a00ea081c1310b1103be37d84710d4d03ae234846b0d2d022603c807b041a0a0c15440238046214202ac8d10dd5012621e81b6807700ec14f40238046111422383bf0092015413c4085888e03bc10f405580aa008c2238445077e012621e804d00b20a640c4823d009207c420b40638296038a02ac023077e0f041448063010a05ac1df84470a4a0224081805501d5040e1de870b08c61be2044c3c10bd5021601183c1077e018c1148089021604340988249041a140c2828085014a040c13f84630469049609282f0821b008c1de827a8217008c085846308ca0efc333410b877e062a044c0230112118c23283c10bd1022601183c10bde0f040444063888e018a011c023020f0f8402c40e1871e10a40374023804609e206bc1430355018620a80ae8063104c0574023887a018410c835901c2008c018841b087a112c06b808f0525035e16f810b03da105c1c88106811f0d0442c403184aa0b1c02184130836095415880430082104401880d6804708641ac808f021a05b4011857482db11940fb405b8c6e016c2f9410d887a07fc06f816c811f226c030821904520d6414a827b011e0a2414781ef02620a4c0fe838d098601ec1da83c900ee0424123810d08c609c432c41fd83fa06aa086c6a10986131403b8085021204341238277000a19820f7c43d03ce07bc064884908c617a2147c46508e21762141c15f01c509c616383f28463064c0e781a480b7064c0e7813103490156124805b00a9088603d83c9076907f60e6843283ef11c42c241ef8bf2118c2f9418b8ce211c4367408988e217d202ac08f0552136426f84e301120bbc02a82cf019e012201dc019002600ea03fc38f07a60ed2031c2710442018c03f416d8092101c225416b8b0e118c2c040eb8d92118c368407f83fe037c05080fe807708fc118803a80c307f4075816d00fe01820b1c143035105061da83c900b1040e08181a880c3063414c816b00260182081c40305dd01fe07581fd00fe0a940c5827880ff03ac0b681fd0206062c0b1889b02960a24114827b01c6142428684e300fe05040f7858508ca15d20f7c289029609ec071850909c61304047885908660c440fb4181833a0a0a0a0c47108c615e4338808f04920aba081c253020603ac0f7816d0512052c149828d046e050415b808f0b5e11c437f8637071e064c0e782b5076d0506234846b0d3215d4312838f011e05040c083b68207052c075816d05120a4c0b782370206094e147846904a5040e1468103030e0acc04782b78b0611c42bb42b385661a7c31b86fb0326073c07182b58302069a159c4710d4e038c12485090a1a138c03f82af85e208961c482a6830f19bc23886cc820711ac234828d0d2e15d431286990cce038c124808f03a60ebc081850882c708940b1818700d109c600b829883df0e4402182310531038617180e10091062e21e8419009a032402c81ef069e062a11bc2170099086611b829882db0d6c06f827081d707f421e835901920a4c0b6835901d607f420482190011096e34a88390d1103ae21e80ea81db0d7412d80ec855b16dc238859a84570ab4232822a855b19ec23586dc854b08cc12f411d823a118422f8704823b047438384670e110a8e151846f08d611c438242a3854611a4233869c85471ad4236869e8543221c232870c85270a4c14ac46908d6117c350429385261194238870885271ae4231869e85230c4442c428f8d6211c4381428d851a11a42358600851b184c238860880bf085c02f42879072216c0864283883210f420b427f811e0234298427d85a6036c42d82e882db05b40bb804d047505b60b6822484f709ec23284710df909ee35484630d2d09e613c846508e21b6a13cc67308c619ea11dc27908de11c411d427984f2118c230869c84f31adc23686a084ef1a24231867e845308a430a84650c0109d613a846f08e2184213ac60108da181a139c27308e211bc38042738d3611b435742718092101c21d80ea8283074c0a04265815a142212fc6d908d619ca12cc6c508d61962129c46b0d3508ee38384650d3908d6046808f0a5d076e0e981db0a6507160e282f0846711c423486788457117c33c422988e2118c305422582f20fd208ec4690239088e19283270626) (ReplayFast.packedGroup 6 0x7ba02ec66708ca1b3a023c43d03fe005411d821f06b60ef40b9807900b900560ff80150076065c21e82a3028a02bc07c81a303ca009a00cc18708d6199a00ac055002a0024339846f0dae05cc0d180f703dd00560e18015008e01540b9800903fe03dc0cb8273003203840a08243051621640578311019e09f200ac1a3086600540ef402f81f603f401780a0802b00240238005002a0202070c6cb08de199a040c1ff032e05d420d843d01a202c200cc68b08de1b9a00ac0190029011e0d1800901be0d6c1078047010203820a0c65908de1b0a070c341051d0206023835b00c20202023c173087a106c0ff835b0896011c0d18055028a09cc06f820f03f602d422a818501c211bc2ea40558012074c13c814102e6074c0d3803b08e2118c114889b00aa19c4145827f0cc2001413b8287011a155a0f7c1df086507862a486210326049a092c6230bfe15340fe8193011a04920edc5fb04fe17f20ebc42705a2051a0e9c1410076070e21981a303bd0506004814104f205040df847108c605cc44d823b00aa19c413f80ff0cc10506238846d08d205cc00481410cf203dc33b4141828206fc238846902e6094c151816d030e09fc07f865e828307fc0048173032e06fc05780cf08e211b40d180f70d5e19b42aa86910c5609fc11f82d30cba13cc00280ab02821a12070c18f0d3a17a4312854f0cfe1a6407080a30796207a0dfc1ff032e037c05741a783fe037c1ad800902b302bc20a81a102b20112042c3290626152a023c35b01be021402340f783fe065c05780dd087a03fc07b418587220842086c3c906ca016207fc1ff032e05d40eb83bd01fe06fc03480dd0c1d02ce1458243047e09f427a832b016601ec08683910836105c1708184830307fc0cb8175001202bc06e81d7030206161308841007d0606170841b087a075c20b4175812e04dc03240f78836087c1de80f901ee019420b83931081056614c8013014203ea0a9c4f309c60722030c0df03fe01820a0c36710a904e6145883b06960ffc0214079872200240ff81810272050406e807882830e440c0800910b20c141a0405d887a07fc10f836100120504002821500b905061de80f703020e4c135408183fe037c0188009083610f420b823d0342054c07d8081007d031e0f780c700d104e60ce80ae81c306142d2407982b201e412682e480f3099c07b403b80760a8c1ad81ff087a051201dc03b0519010e1b28140807700ec0b6846908d61a2a01dc17301c200ec14981a30bae11c400481ff04660a8c0c382530c5a0b4c07f828b0326033c41d84f500f2010c120822504f9010e1de81c7008610a435640ff877a02bc0f7819f0342054a01dc0ff085e10b4234829304a6068c0b9846b0546199c01d828b03c220d207fc29304a6068c0b9813905a611ac23481ff054618940ba8667077a064c211828b0086090407f41a383fe088a09cc46b08d20024339404383de010c067838b10ae20ea070c28d02e60a0c070846902da11a4004813903460b4c23884690bb60a2c12e865e827311a40c340e1850605cc11a8009034e18dc36686c5039e1ba43818193048604e407081a303910386366828b09ca138403c84f1054e0d1c41b83650e0a05bc07086fe82731b341458709084a118438283bd03a6071c0e1803901ee08f409c41d38dfe099408640c78072031a0d3c46b0d1611ac33386250326074c0ed846b04a60a2c07f82430cb103fe0ff81c904fa139427480cf00f2029401882a9034e069402b808b025e03fc223806885070024119800904bd09fe169828b064a097612182bf05d20a9c03c84e4847f0b4c41d423583fe0a4c111c1b7042e09fa0fec657048619920f5c6cf04861b1a0ecc3770231068e0ec81a283b70cac197855a83b30ca419686c483af0e541c980b0839f1ba416986d8834715942ae83250abd04d60ba829a802b0054172823c816704d411180b30abe07ac36a4135839e068c09a41cf8da61b6419086ba83470c5c19586bc82af076c0aac1a30b5d04d636283150dc100260ff815504a2097400481970136019409a80b082ab0d7c0ff815500130d7c21e81ff028a002413a4155832e026c014806505b60b74420405f83fe03ea004c00904ba094402f81fd047a02c2059c335063a0cc42ac40b183fe002c00d80dd015d024e0ff81bd01ba07fc058816a8017067c0d0801a80130d7c00482d901be01140b98218801310f40ff835f028a00240f682a280130de411a8009001610f40ff835f028a055c0158029012605cc02f833b10c202cc0aa41a383b2073c0eb854282af08d4004800b087a07fc1af814505ba0b5c0b980b300be21840aac2c908e211b4348862b0cba1a142aa866d01460d9c15f882480bf07fc21e835f028a0a8a004c35f03fe085c0ce800902d605e402f828306f20c24015400b887a07fc1af8235028a068c16c815701be0ddc0148045037a022c1448173053208fc0578191052a069c26184bf04e601ec264800b053e081c0bf829d042211bc0aa8698852b0a542a081d70c490a6e31b81cf0d3d068e0d1835f053600ac0ff843d028a0a8c19d837885370a0c0d1c43d03fe0d7c11a8145034600ac01482550116024c0b9829f052a09cc151829f009a0cec4308193040e02cc16481a7097e132414e829b055d0a7636f81290ac5068e21e81ff06be)) (q (ReplayFast.packedGroup 6 0x6f4337862d0492064c2158146805b000c119402386f208da00ec011081203e200ac00303fe107c0cb81bf002a094c15180110032097c00e846b0dd21b8403183190ac9007634d867f03e603da00ac1bf032e107c00181ff054608cc234847100221a4c34386b10cde07cc0314011877e0122005c28b0075000e004800b0ba20024005827b034607fc21e846d08e21a940938011003a000c01b8014803b0024005827b034611c431380110c06064c21e81ff08da1a9409386690d461a0400e88610cb60c6c011868d05160d9c41c803b09e602ac08f402388e2002c004846d0d4a007421e81ff024e0d7c06f82d90432011200ec00908e2002c008860304f6068c313867500fe1a340508550802310f40ff800b001211b423886a5024e0044001806d002b0014346808f0ce90046005800908e2154413d81a30c4e1a0418f842b01460044173805f0102033c06340118012002c13d81a308e2189c2a88681014610ac18f81ff032e19d416881bf0d1a02bc1b380cf00a9002e004800b002a00b40238003005e226c00e8229000a06a4008835f00e1004602e823b113609e408282d304920a2c08484fd09e20d1c1b2802304920a2c008882e808f00b400a800b083200240ff843d008e0d7c22583c7005e018444d805d003a0dec114828b0046004403a807988ca176203ac67f0d42040c1b58830808f00b400a800b03fe00bc030889b04f2017400e82d3051601d40ce804680eb0e34114801d00ea119433f862506d602b203ac0c50d4100be0e1802d805a01b40018015001607fc2e98197000a172429c85bd0b8616dc1968062805b002c2e9802f08ca002c2ec81ff032e01d400a8009087a106402f80df019e002c430802d062214e404280790b8d02160ff81970196164203cc42b071a028c2e482d500aa16f41b2883b0516016411084f480eb002c2e981ff0016065c00a81bf0b860a442e480630b7901560598348805f065c00a800b03fe1a6c333802f000601b43458673008f0a44031402f8016153c00a86670d36065c0ff867f005e017c06580cf01be1894345842b01460b5441d814109e61a84055836b05220c0a017c00b002a1a6c0cb81ff037e051200ac00b002a11bc21e81ff06c203c42ea40158b4a002e20c800903fe10f42318471005e0d7c225800b078e005403086950ce2226c2f7828b008e182c098805500e310d40e680d680ab118c23885ef0c1604c434a827706f60d9c01180111061011e34a806d020d00ee21582d5025d00560d181ef08e216ac238800b005e218402f80df0b460b9c00a859c801700bc1af847108da07fc21e80f1047609cc0d1838d0c5600ec09d82750d0a064c215800b0d220d9c16a8071010e21542aa400b86be037c16c80dd008a03b4005403b80be01b42aa80cf01be1a1401d8690805f011c03f8149023a11c423181ff005e1a54305855701fe02840a5402f808e01fc0a48471034600bc31485530c0a0284347402f8346011c03f8149023a11c4017807501c201540ed808d04fe151c050861e80ab188c2a685ff03a20492017c149023a01fc02381a300aa07fc09c84710866073403c808503e200ba03cc1e10bf9015623886650c4619f42f3854d0bfe09241898078808f01fc0a4811d08e2118c00481ff032e03fc0d180470b5611c400280e10b46018c2ce4047815e033c023866b0d061a3c1898054808f0a442d182d300c6011c2a4407f823a06fc03f414988e2167a08ec46d08e210f40ff836101e216b2065c1dd023901860018060806f01d401b40ad815a032a062c6eb0bea0e3431c86e3018a18520a2c6730cfe03dc18c854e818b04c40c982d508560314118414185ce1a2c3338861002904e61bc804c823310ac0c980c481ef1a2c031866680bf0d7c04d805e805f07fc05781970385000e08c81ff01be02bc0d0819703b20d6c21e800300be00bc07b8218815b064c21580ac806f0d7c16b833b03da012c01b822f04c504be42b8838824f0d84078411d8136009a042c08500c5041e0cb81ff0ce21a24359855701fe0a2c16a83670136096c01384f303ba02ac42a862e81ff19c434a86b30aae19ec194806281af0cec0f680f50482022c06b40f786c207fc0f6809901ee02ba07ec241073903c61df80c880c301841bf80f081f3037c06e400b852e002a07bc24f0015038619283290a8d03760ff80ae818f0b541b385f70167041c18140a183260744093408f8cd2196c13f86a2811b19542a485e50c420c941238079811a074403c40818cea1a341ab809b01be017a00ac38d032e07fc2cf835f0136019402f812f019e005427e839d048a166a031c28b0492072413e84e5019e01ec03181f8805b0d7c04d802d00ca00e405f826280ff07fc06f835b02b101e609881c480eb077c0a4403b85aa00ea02ac6a30d0609240a985f6808f1884331803b86ce059c2fb403181a209ba00ac4f100ea04e2004c1ff087a00240b98055002a00c401d82a1032e06fc0ba80af019e037408e80ff008e08ac03c845f0d9a02cc36240798d9e02cc36340478dd6117c0c44031802a01540b9800903fe10f444d823b04f2087c1ad801d05a6017414580470062033c41d84f500f601e4148827c80f308ec12081eb038e01fa018c079002a08ec1de81ff0062031a03cc04702e600240c0808e808f005411d804701fe) (q (ReplayFast.packedGroup 6 0x9c0158029835e0222013c04f010602040168069035a036420a802903d20ab404282c9004d0216223841503d20b2c4254069883e01a202ac06f00c2021402a403f914e00fa044c41f082e08e4134402d836606d40d8826d01020d0404a809d0059021e2cf85a70b3a16ac00485a280970e340eb400f835e107c099804b001d009e029802703761fea042c07508e2164405185c681070d04040c85903c901fe0bd817d10b901d62c780a30b4101ce039856880df14dc238853880c70d7c04c81008023080c2098393072a0042030c58b08e2162202fc4490045016623885d4806b01840c5402d80c600b2017c05f0049007600e880b0fee02ec4084017805e005c3f8402f80de030c01a4027804e0afc16285c0804f175416085bc802f00bc3fa4015802e004c04f400b801601d412880148017002c04d80750072035200fc43700b1005600a801e8017080c005402187c60eb2006c09b040601d401382570496003200fc203003e008404b800c80230044032407b82e20fe2023c21b008d01661df81b8801f003c02c407982f205dc42e40098516092416988590622072427284e100f613c4004810d068d004604b8010805300a403240778136016c20a803a8053105401440758136080c01d8415004d01ce238856680c311a4030407186ee0092037c80f005e2052021c3c10085015e0ea8209032a04a202ac05700aa200a02fc3090169017602e805f0b7d015e02b8055102e058440e406981a209a202fc12100ba090c2dc405d8416048201fc03f0082104c224806480b7080c0724059817e044202ac05502be056c40240559002057440c405380a6015408d81150acd01562d281130ad10146028847108c616c2029c5390a6e045c296405180f21692026c3bf04e1012e1e2883e80930eec1ed803d07e9010e20e820501a500f60b8885c80770d7c0144035817a2022007c00f0075007601a801d0fdd00ee00b8262806f10ec1ad80c8806b030c05e8806805f02ec05c87fc805b107420b82f500c900ae1cb8268804b01640bf804c804700bc035401d818602e43f94015826e005200cc3bd00d100561018841001a024401340118122006a006c1990336006a005c09b004100261c683b48007002c0048037000603ac37d400b8006094c005802d0342067c0c88415002a0d7c012800d0622012c015808b01320904008801d0a7a006c19b824b0be1004600a802d082a0d7c00683110096026401580250016065c0cf853f01620cdc125860c801b000c149802508d600ec0068015071a002c016819d032e10240c88003026a0a8c2f4868b002204c400c81a500460a2c261885100ee078c0b2883306720962006c025002a002c016819d03b2072c01d800d00b9009600182930016000c01286e9005a065c30985f3026200541af819d033e102420a80090536016c15184c3002201dc366885103c60424145882d048200d409f40258006002c01681970c2617cc0ce8637002a0764370842b0019002e005800304a5007609881630211002e2348015001600b40ce840903221054001803b02ae00741af81a5098601dc084824100560ce423882a30cbe00441228186801700541c6802d033a10240c88003007611c415186870bda18b4008842b030e0034005816c801b00b420a835f03220e3409881430a1206740cb81a1033e000c00481e701be011414480b701c605340ab835f071a050c284805301d2069426184bf00ee01bc084822d048200a401580990686078c09f88271036020c01e8051093a003401282850ffd00ee0168197009100b60018253002a03e401d803706be107400181ff071a00b42358293054617a4345801102620064145802305ae015405781350085008e235868b004619fc16a805e805b0e3400a80f9007600dc1af841d000607fc2f981310dd20a4c15180110d9a0a2c01682d700aa02bc14d8043819e010a016c6e9071a1b8401182d50059018e1cb81f4807700ec01b806188d6169201dc0370006184c149800303fe005404d80270076079202ac43d02d20b5c1af841d03fe06dc0b5803b04aa04b41848099005602fc058404380aa13cc284804280ab029c26081ab034a022c20080fd0051008e0118292803b04c400e404980060a32021c043069500ee1af81ff02d6024c07a830904a900560018293002a002407580150012000c0774015807600dc02e803700aa012401d801503b2000c0ff825308d60a341c6868b02620b4c111805f8c4a04d4211810a80bb11ac2f44055809200ec00a81d9006e065c20f800303fe094c151846b071a0044345801901ee0b4c124842d073613f427881f7015d012601b800304bd00ee01d80030546011e1f0885c807700dc0018703071a1b6400a81d9039e17cc10b86370076184c098805b0326130c25f806f00ee10a410682a30dfe1b341df802e807700dc00187030db200540ec86e90be607fc20f82a30022006414582490076033c06d84f309ea029c044403b832e02ba01bc469000611c42d7402f87ba05c41fa401d88e217b200ac003002a0074129825f051a0e340498135005e11ac0e585e90cfe189409882d1021500be37082d1005b18dc08c805a803b0054001802d04a60a8c2348471051a0e3434385ed03e60b44098801d004618b40c9842b00e602940aa81a4803b0b440ff80df003a) (ReplayFast.packedGroup 5 0xa2000400d846d08de1692000c001008e077c00e40018002009c2d2800f000300141ee803510b200740ee8003000200b402f806b02f600840d8802b05020fe40c18015004605bc0e08447060e0de41d68411008a033c0458207062207340378053000e03cc24f807d0152134c066822700e9001e0018072800b007400381ad083e10dc01a8009000a00c2004c01d000e06b40154007800e002401a80290006001400583e10099002e033801304dd0026008803510b200740ee802f08fa00040048003083e10dc005844b001a0aac425400d88fa005a005c03510b200740ee802f0002002400183bf002d001e01a801d03ba21640008003001210dc00580f1001a00bc0088007002f041403780530071004600e81b10055003621b80350016107c2258005007600d40148079003a077405a802d00a9002e0018035003a2164000800b000a00341b180c102e204e2006c029006a0124016801d10b20004005800d03ba0014188800906b200440328191006d004601a800b003a001420f8437036200c2006c035000a107c21b81970061002e01a8859021e0092000c1dd10c20cec0004009806a216401683bd0082084c0124003805a00440048029006a00740ee8437077621640058003002d002e006800a802f00d400b8019000a00aa00cc203005a0194045801f086e00d442c8311077600a400e81dd083e00641b2816f0061006603780610032169c03a859d0b42163c2cf824902a1005e01a801d03ba00b40d880170336064442c83110776111c0148203003e03ec019803680770fc401e403780de018400c85a70b5616742d085a90b3e0924025401988e2171c2ca85910032174a019c07101cd00261018035006e012421b801f083e112c1af8087006611c401a85c30b92174400485d28073017401c402d803a06bc01a841f086e00b442c800500620a041ee807b00d500e640987f901762032019c4710b7900b600e81af005700d400e81dd0002107c21b80d104d62164183816e80530f040c683e107e9009e236801a801701b402180010015003619f81e50019006602b8123029d00460088018803b10cc01a40178042005c29c805f08da11c42aa4017806a2164010805f000e0084100818f006a21640178017004e0072010c065082601fc010402787de006e2ea84710b59003e2378058800f0a140274001801e10f421b821d000e0002007c26d005a003c1c88029007d003e01680270106006c0d7802b0072003c09e812b011100ae01d84110051006e101805b00ee02540cc822f003600cc031402784da)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15005 : (runProg 6 (evenMask 217) (s15005,get4 s15005 0) p15005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h84 h87 h96 h99 h112 h116 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u80 := (R (R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96) u112 112)
  have u23 := (R u87 Z1129 87)
  have u35 := (R u99 Z1765 99)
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
  have good : Claims4 f s15005 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6903,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u126 Z1544 126),(R u57 Z2946 57),(R (R Z5345 u96 96) u112 112)⟩,⟨(R u1 Z398 1),(R u99 Z1849 99),Z3353,(R Z5619 u96 96)⟩,⟨(R Z704 u80 80),(R Z2210 u35 35),Z3780,(R Z5847 u112 112)⟩,⟨(R u87 Z1177 87),(R (R Z2453 u79 79) u103 103),(R Z5038 u112 112),Z6292⟩⟩,⟨⟨⟨(R u1 Z37 1),Z7251,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u64 Z1615 64),(R u57 Z3021 57),(R Z5432 u96 96)⟩,⟨(R Z490 u76 76),Z1924,Z3456,(R (R Z5637 u96 96) u112 112)⟩,⟨Z811,Z2250,Z3866,Z6008⟩,⟨(R u121 Z1280 121),(R Z2608 u116 116),(R (R (R Z5118 u20 20) u84 84) u96 96),Z6428⟩⟩,⟨⟨Z141,Z1712,(R u126 Z3198 126),(R Z5517 u96 96)⟩,⟨Z555,Z2042,Z3566,Z5686⟩,⟨(R Z916 u84 84),(R (R Z2290 u76 76) u112 112),(R (R Z4806 u76 76) u112 112),Z6108⟩,⟨Z1358,(R u126 Z2813 126),(R (R Z5145 u20 20) u84 84),Z6520⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z1760,(R u64 (R u62 Z3266 62) 64),(R Z5597 u96 96)⟩,⟨Z644,(R u121 Z2123 121),Z3707,(R Z5800 u112 112)⟩,⟨Z1088,(R u126 Z2394 126),(R Z4882 u76 76),Z6212⟩,⟨(R (R Z1442 u84 84) u96 96),(R u87 Z2860 87),(R Z5222 u96 96),(R Z6668 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z7051 u116 116),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1554,(R u121 Z2953 121),(R Z5350 u96 96)⟩,⟨(R u65 Z424 65),Z1871,Z3384,(R Z5624 u96 96)⟩,⟨(R u7 Z716 7),Z2222,Z3805,(R Z5852 u112 112)⟩,⟨(R (R Z1205 u20 20) u23 23),(R u64 Z2471 64),(R (R (R Z5060 u20 20) u84 84) u96 96),(R Z6316 u80 80)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7463 u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1659,(R u57 Z3033 57),(R Z5439 u96 96)⟩,⟨Z517,(R (R Z1949 u46 46) u54 54),Z3472,(R Z5642 u96 96)⟩,⟨(R u65 Z845 65),Z2255,Z4313,Z6032⟩,⟨(R (R Z1313 u30 30) u58 58),Z2613,(R (R (R Z5122 u20 20) u84 84) u96 96),Z6448⟩⟩,⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),Z1729,(R u126 Z3208 126),Z5562⟩,⟨Z563,(R (R Z2077 u103 103) u112 112),Z3572,(R Z5734 u112 112)⟩,⟨(R Z943 u23 23),(R (R Z2318 u46 46) u61 61),(R (R Z4827 u76 76) u96 96),Z6128⟩,⟨(R Z1391 u123 123),Z2825,(R (R (R Z5165 u20 20) u84 84) u112 112),Z6572⟩⟩,⟨⟨(R u7 Z315 7),(R (R u99 (R Z1813 u67 67) 99) u103 103),(R u64 (R u62 Z3276 62) 64),(R Z5602 u96 96)⟩,⟨Z652,(R (R Z2157 u46 46) u58 58),Z3715,(R Z5821 u112 112)⟩,⟨Z1124,Z2404,(R (R (R Z4914 u20 20) u84 84) u112 112),Z6232⟩,⟨Z1461,Z2885,(R (R Z5240 u96 96) u112 112),Z6700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7191 u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1577 u23 23),(R u121 Z2961 121),(R Z5400 u112 112)⟩,⟨Z472,Z1893,Z3422,(R Z5629 u96 96)⟩,⟨(R u7 Z725 7),Z2242,Z3824,Z5956⟩,⟨Z1235,(R u121 Z2535 121),(R (R (R Z5095 u20 20) u84 84) u112 112),(R Z6348 u80 80)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7554,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z1692 65),(R (R (R Z3118 u116 116) u123 123) u128 128),(R Z5474 u112 112)⟩,⟨(R (R (R Z541 u67 67) u76 76) u79 79),Z1976,Z3505,(R Z5648 u96 96)⟩,⟨Z882,Z2259,(R Z4750 u76 76),Z6048⟩,⟨Z1317,Z2680,(R (R (R Z5126 u20 20) u84 84) u96 96),Z6472⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1746,(R u64 Z3221 64),Z5583⟩,⟨Z609,(R u57 Z2086 57),Z3610,Z5749⟩,⟨(R Z1044 u23 23),Z2344,(R (R Z4832 u76 76) u96 96),Z6168⟩,⟨Z1397,Z2830,(R (R (R Z5172 u20 20) u84 84) u112 112),(R Z6596 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z1818,(R u64 (R u62 Z3280 62) 64),(R Z5607 u96 96)⟩,⟨Z663,(R (R Z2162 u46 46) u58 58),Z3733,Z5832⟩,⟨(R u87 (R u71 Z1163 71) 87),Z2425,Z4975,Z6248⟩,⟨Z1485,Z2908,(R Z5251 u112 112),(R Z6746 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7204,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u87 Z1594 87),(R u126 (R u121 Z2992 121) 126),Z5423⟩,⟨Z484,(R (R Z1920 u69 69) u103 103),Z3434,(R (R Z5633 u96 96) u112 112)⟩,⟨Z775,Z2246,Z3840,(R Z5972 u80 80)⟩,⟨(R u121 Z1270 121),(R u121 Z2548 121),(R (R Z5114 u20 20) u84 84),Z6400⟩⟩,⟨⟨(R u65 Z71 65),(R u99 (R u65 Z1700 65) 99),(R u126 (R u121 Z3155 121) 126),(R Z5493 u112 112)⟩,⟨Z547,(R u7 Z1993 7),Z3545,(R Z5652 u96 96)⟩,⟨(R Z911 u84 84),Z2270,(R (R (R (R Z4761 u20 20) u76 76) u84 84) u112 112),Z6068⟩,⟨Z1337,Z2757,(R (R Z5132 u20 20) u84 84),(R Z6488 u116 116)⟩⟩,⟨⟨Z259,Z1754,(R (R Z3259 u123 123) u128 128),(R (R Z5591 u96 96) u112 112)⟩,⟨Z623,(R u121 Z2115 121),Z3674,(R Z5772 u112 112)⟩,⟨Z1076,(R u126 Z2382 126),(R Z4840 u76 76),Z6184⟩,⟨Z1407,(R Z2850 u23 23),(R (R (R Z5177 u20 20) u84 84) u112 112),Z6628⟩⟩,⟨⟨(R u7 Z344 7),Z1836,Z3322,(R Z5615 u96 96)⟩,⟨Z685,Z2185,Z3756,(R Z5839 u112 112)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R (R Z2449 u79 79) u103 103) u112 112),(R Z4990 u96 96),Z6272⟩,⟨Z1498,(R (R Z2929 u116 116) u128 128),Z5312,(R Z6785 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6905,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u126 Z1545 126),(R u57 Z2947 57),(R Z5346 u96 96)⟩,⟨(R u1 Z405 1),(R u99 Z1851 99),Z3357,(R Z5621 u96 96)⟩,⟨(R u7 Z707 7),Z2212,Z3782,(R Z5848 u112 112)⟩,⟨Z1182,Z2459,(R Z5040 u112 112),(R Z6300 u80 80)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z7278,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1623,(R u57 Z3022 57),(R Z5435 u96 96)⟩,⟨Z503,Z1925,Z3458,(R Z5639 u96 96)⟩,⟨(R u1 Z814 1),Z2252,Z3868,Z6016⟩,⟨Z1288,(R Z2610 u116 116),(R (R (R Z5119 u20 20) u84 84) u96 96),Z6432⟩⟩,⟨⟨(R Z162 u20 20),Z1723,(R u126 Z3199 126),(R Z5518 u96 96)⟩,⟨Z557,Z2044,Z3568,(R Z5690 u112 112)⟩,⟨(R (R Z938 u20 20) u23 23),(R (R Z2293 u76 76) u112 112),(R Z4811 u76 76),(R Z6112 u80 80)⟩,⟨Z1364,(R u126 Z2815 126),(R (R (R Z5150 u20 20) u84 84) u112 112),Z6524⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z1761,(R u64 (R u62 Z3267 62) 64),(R Z5599 u96 96)⟩,⟨(R (R Z649 u69 69) u79 79),(R u121 Z2128 121),Z3710,(R Z5801 u112 112)⟩,⟨Z1103,(R Z2396 u112 112),(R (R Z4886 u76 76) u112 112),Z6216⟩,⟨(R (R Z1443 u76 76) u96 96),(R u87 Z2869 87),Z5227,Z6672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z7071 u80 80),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1557,(R u121 Z2958 121),(R Z5351 u96 96)⟩,⟨Z440,Z1879,Z3385,(R (R Z5625 u96 96) u112 112)⟩,⟨(R u7 Z719 7),(R u99 Z2224 99),Z3806,Z5859⟩,⟨(R (R Z1207 u20 20) u23 23),Z2507,(R (R (R Z5066 u20 20) u84 84) u112 112),(R Z6328 u80 80)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7481 u80 80) u116 116),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z1666 1),(R u57 Z3034 57),(R Z5440 u96 96)⟩,⟨Z518,Z1965,Z3498,(R Z5644 u96 96)⟩,⟨(R u65 Z847 65),Z2256,(R Z4465 u96 96),Z6036⟩,⟨(R (R Z1314 u30 30) u58 58),Z2620,(R (R (R Z5123 u20 20) u84 84) u96 96),Z6452⟩⟩,⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z1740,(R (R u126 Z3210 126) u128 128),Z5563⟩,⟨Z564,(R (R (R Z2078 u72 72) u103 103) u112 112),Z3574,(R Z5735 u112 112)⟩,⟨Z1023,(R (R Z2319 u46 46) u61 61),(R (R Z4829 u76 76) u96 96),Z6136⟩,⟨(R Z1393 u123 123),Z2826,(R (R Z5168 u20 20) u84 84),Z6580⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R u99 (R Z1814 u67 67) 99) u103 103),(R u64 (R u62 Z3277 62) 64),(R Z5604 u96 96)⟩,⟨Z653,(R (R Z2159 u46 46) u58 58),Z3716,(R Z5822 u112 112)⟩,⟨Z1126,Z2413,Z4933,(R Z6236 u80 80)⟩,⟨(R (R Z1469 u30 30) u61 61),(R u64 Z2887 64),(R Z5243 u96 96),(R Z6704 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7194 u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1579 u23 23),(R u121 Z2962 121),(R Z5401 u112 112)⟩,⟨Z473,Z1895,Z3425,(R Z5630 u96 96)⟩,⟨Z770,Z2243,Z3830,Z5960⟩,⟨(R u57 Z1239 57),(R u121 Z2541 121),(R (R Z5107 u20 20) u84 84),Z6352⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7755,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z1694 65),(R (R (R Z3119 u116 116) u123 123) u128 128),Z5487⟩,⟨(R (R Z543 u67 67) u76 76),(R u7 Z1981 7),Z3519,(R Z5649 u96 96)⟩,⟨Z895,Z2260,(R (R (R Z4753 u20 20) u76 76) u84 84),Z6052⟩,⟨Z1326,Z2735,(R (R Z5127 u20 20) u84 84),Z6476⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1749,Z3231,Z5585⟩,⟨Z615,(R u57 Z2089 57),Z3618,(R Z5754 u112 112)⟩,⟨(R Z1046 u23 23),Z2345,(R (R Z4834 u76 76) u96 96),Z6172⟩,⟨Z1398,Z2836,(R (R (R Z5174 u20 20) u84 84) u112 112),Z6600⟩⟩,⟨⟨(R u7 Z340 7),Z1831,Z3318,(R (R Z5610 u96 96) u112 112)⟩,⟨(R (R Z675 u30 30) u46 46),Z2164,Z3737,Z5834⟩,⟨(R u87 (R u71 Z1165 71) 87),Z2426,(R Z4983 u96 96),Z6252⟩,⟨Z1495,(R (R Z2925 u116 116) u128 128),(R Z5296 u112 112),Z6753⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z7205,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u87 Z1597 87),(R u126 (R u121 Z2996 121) 126),Z5427⟩,⟨Z485,(R (R Z1921 u69 69) u103 103),Z3443,(R (R Z5634 u96 96) u112 112)⟩,⟨Z777,Z2247,Z3841,Z5984⟩,⟨(R u121 Z1271 121),(R (R Z2581 u54 54) u58 58),(R (R (R Z5115 u20 20) u84 84) u96 96),Z6404⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u99 (R u65 Z1701 65) 99),(R u126 (R u121 Z3156 121) 126),Z5507⟩,⟨Z548,(R u7 Z1997 7),Z3546,(R Z5665 u112 112)⟩,⟨(R Z912 u84 84),Z2271,(R (R (R Z4764 u20 20) u76 76) u84 84),Z6080⟩,⟨Z1339,(R u126 Z2800 126),(R (R Z5138 u20 20) u84 84),Z6492⟩⟩,⟨⟨Z267,Z1756,(R (R Z3260 u123 123) u128 128),(R Z5592 u96 96)⟩,⟨Z625,(R u121 Z2117 121),Z3675,(R Z5773 u112 112)⟩,⟨Z1077,(R u126 Z2384 126),(R (R Z4842 u76 76) u112 112),Z6188⟩,⟨Z1410,Z2853,(R (R Z5188 u20 20) u84 84),Z6656⟩⟩,⟨⟨Z387,Z1837,Z3323,(R Z5616 u96 96)⟩,⟨(R Z701 u80 80),Z2187,Z3763,(R Z5841 u112 112)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R Z2450 u79 79) u112 112),Z5008,Z6280⟩,⟨(R u126 Z1533 126),(R (R Z2930 u116 116) u128 128),(R Z5340 u96 96),(R Z6788 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6906,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u126 Z1546 126),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5348 u96 96)⟩,⟨(R u65 Z415 65),(R u99 Z1853 99),Z3372,(R Z5622 u96 96)⟩,⟨(R u7 Z710 7),(R u99 Z2217 99),Z3783,(R Z5850 u112 112)⟩,⟨Z1197,Z2461,(R Z5041 u112 112),(R Z6304 u80 80)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z7284,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u64 Z1626 64),(R u57 Z3031 57),(R (R Z5436 u96 96) u112 112)⟩,⟨Z514,Z1928,Z3469,(R Z5640 u96 96)⟩,⟨(R u1 Z823 1),Z2253,Z3875,Z6020⟩,⟨(R (R Z1310 u30 30) u58 58),Z2611,(R (R (R (R Z5120 u20 20) u84 84) u96 96) u112 112),Z6436⟩⟩,⟨⟨Z163,Z1724,(R u126 Z3204 126),(R Z5520 u96 96)⟩,⟨Z558,Z2047,Z3569,(R Z5691 u112 112)⟩,⟨(R (R Z940 u20 20) u23 23),Z2310,(R Z4825 u76 76),Z6120⟩,⟨Z1373,(R u126 Z2818 126),(R (R Z5151 u20 20) u84 84),Z6532⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z1764,(R u64 (R u62 Z3268 62) 64),(R Z5600 u96 96)⟩,⟨(R Z650 u69 69),Z2131,Z3712,(R Z5819 u112 112)⟩,⟨Z1108,Z2401,(R (R Z4887 u76 76) u112 112),Z6220⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z2872 u103 103),(R Z5236 u96 96),Z6680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z7074 u80 80),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1560,(R u121 Z2959 121),(R Z5356 u112 112)⟩,⟨Z456,Z1885,Z3386,(R Z5626 u96 96)⟩,⟨(R u7 Z720 7),(R u99 Z2233 99),Z3808,Z5871⟩,⟨(R u87 Z1212 87),(R u57 Z2512 57),(R (R Z5072 u20 20) u84 84),(R Z6336 u80 80)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7525,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z1668 1),(R u64 Z3088 64),(R Z5441 u96 96)⟩,⟨Z519,Z1974,Z3501,(R Z5645 u96 96)⟩,⟨(R u65 Z856 65),Z2257,(R (R (R Z4733 u20 20) u76 76) u84 84),Z6040⟩,⟨Z1315,(R (R Z2661 u116 116) u123 123),(R (R (R Z5124 u20 20) u84 84) u96 96),Z6460⟩⟩,⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z1741,(R u64 Z3219 64),Z5565⟩,⟨Z569,(R (R Z2079 u72 72) u103 103),Z3591,(R Z5736 u112 112)⟩,⟨Z1030,(R (R Z2320 u46 46) u61 61),(R (R Z4830 u76 76) u96 96),Z6148⟩,⟨Z1394,Z2827,(R (R Z5169 u20 20) u84 84),Z6584⟩⟩,⟨⟨(R u7 Z336 7),(R (R u99 (R Z1816 u67 67) 99) u103 103),(R u64 (R u62 Z3278 62) 64),(R Z5605 u96 96)⟩,⟨Z654,(R Z2160 u58 58),Z3719,Z5829⟩,⟨(R u87 (R u71 Z1158 71) 87),Z2415,Z4968,Z6240⟩,⟨Z1479,Z2888,(R Z5245 u96 96),Z6708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7200 u80 80) u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u87 Z1590 87),(R u121 Z2963 121),(R Z5402 u112 112)⟩,⟨Z476,Z1897,Z3427,(R Z5631 u96 96)⟩,⟨Z771,Z2244,Z3833,Z5964⟩,⟨(R u57 Z1248 57),(R u121 Z2542 121),(R (R (R Z5108 u20 20) u84 84) u112 112),Z6356⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7757 u116 116),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z1695 65),(R (R Z3120 u123 123) u128 128),(R Z5491 u112 112)⟩,⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R u7 Z1986 7),Z3521,(R Z5650 u96 96)⟩,⟨Z899,Z2261,(R (R (R Z4754 u20 20) u76 76) u84 84),Z6056⟩,⟨Z1328,(R (R Z2740 u54 54) u61 61),(R (R Z5128 u20 20) u84 84),Z6480⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1750,Z3257,(R Z5587 u96 96)⟩,⟨Z620,(R u57 Z2095 57),Z3620,Z5759⟩,⟨(R Z1049 u23 23),Z2346,(R (R Z4835 u76 76) u96 96),(R Z6176 u80 80)⟩,⟨Z1400,Z2837,(R (R (R Z5175 u20 20) u84 84) u112 112),Z6608⟩⟩,⟨⟨(R u7 Z341 7),Z1833,Z3320,(R Z5611 u96 96)⟩,⟨(R (R Z677 u30 30) u46 46),Z2166,Z3738,Z5836⟩,⟨(R u87 (R u71 Z1167 71) 87),Z2427,(R (R Z4984 u96 96) u112 112),Z6260⟩,⟨Z1496,(R (R Z2926 u116 116) u128 128),(R Z5297 u112 112),(R Z6762 u116 116)⟩⟩⟩,⟨⟨⟨⟨Z35,Z7227,Z35,Z35⟩,(R (R Z1602 u79 79) u96 96),(R u126 (R u121 Z2997 121) 126),Z5430⟩,⟨Z486,(R Z1922 u69 69),Z3445,(R (R Z5635 u96 96) u112 112)⟩,⟨Z779,Z2248,Z3854,Z5988⟩,⟨(R u121 Z1274 121),(R (R Z2585 u54 54) u58 58),(R (R (R Z5116 u20 20) u84 84) u96 96),Z6408⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u65 Z1703 65),(R u126 (R u121 Z3157 121) 126),(R Z5513 u96 96)⟩,⟨Z551,Z2030,Z3547,(R Z5673 u112 112)⟩,⟨(R Z913 u84 84),Z2276,(R (R Z4777 u76 76) u112 112),Z6092⟩,⟨Z1340,(R u126 Z2809 126),(R (R (R Z5141 u20 20) u84 84) u112 112),Z6500⟩⟩,⟨⟨Z270,Z1758,(R Z3261 u128 128),(R Z5595 u96 96)⟩,⟨Z631,(R u121 Z2119 121),Z3677,Z5788⟩,⟨Z1079,(R u126 Z2391 126),(R Z4847 u76 76),Z6192⟩,⟨Z1424,Z2856,(R (R Z5189 u20 20) u84 84),Z6660⟩⟩,⟨⟨(R u1 Z389 1),(R u99 Z1845 99),Z3326,(R Z5617 u96 96)⟩,⟨(R Z702 u80 80),Z2188,Z3775,(R Z5842 u112 112)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R (R Z2451 u79 79) u103 103) u112 112),Z5032,Z6284⟩,⟨(R u126 Z1535 126),(R u57 Z2939 57),(R Z5341 u96 96),(R (R Z6791 u80 80) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z7042,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1553,(R u121 Z2952 121),(R Z5349 u96 96)⟩,⟨(R u65 Z418 65),Z1862,Z3382,(R Z5623 u96 96)⟩,⟨(R u7 Z713 7),(R u99 Z2220 99),Z3801,(R Z5851 u112 112)⟩,⟨(R (R Z1203 u20 20) u23 23),Z2463,Z5053,(R Z6308 u80 80)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7310,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1627 u30 30),(R u57 Z3032 57),(R Z5437 u96 96)⟩,⟨Z515,(R (R Z1945 u46 46) u54 54),Z3471,(R Z5641 u96 96)⟩,⟨(R u65 Z843 65),Z2254,Z3881,Z6028⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z2612 u116 116),(R (R (R Z5121 u20 20) u84 84) u96 96),Z6440⟩⟩,⟨⟨(R Z164 u20 20),Z1726,(R u126 Z3207 126),(R Z5559 u112 112)⟩,⟨Z561,Z2068,Z3570,(R Z5692 u112 112)⟩,⟨(R (R Z942 u20 20) u23 23),(R (R Z2316 u46 46) u61 61),(R (R Z4826 u76 76) u96 96),Z6124⟩,⟨Z1384,Z2821,(R (R (R Z5158 u20 20) u84 84) u112 112),Z6568⟩⟩,⟨⟨(R Z298 u69 69),(R u99 Z1799 99),(R u64 (R u62 Z3275 62) 64),(R (R Z5601 u96 96) u112 112)⟩,⟨(R (R Z651 u69 69) u79 79),Z2136,Z3713,(R Z5820 u112 112)⟩,⟨Z1114,Z2402,(R (R (R Z4908 u20 20) u84 84) u96 96),Z6224⟩,⟨Z1447,Z2878,(R Z5239 u96 96),Z6688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7080 u80 80) u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1566,(R u121 Z2960 121),(R Z5399 u112 112)⟩,⟨Z459,Z1888,Z3388,(R Z5628 u96 96)⟩,⟨(R u7 Z722 7),(R Z2238 u123 123),Z3823,Z5872⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R u57 Z2518 57),(R (R (R Z5089 u20 20) u84 84) u96 96),(R Z6340 u80 80)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7540,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u99 (R u65 Z1689 65) 99),(R u64 Z3090 64),(R Z5442 u96 96)⟩,⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z1975,Z3503,(R Z5647 u96 96)⟩,⟨Z864,Z2258,(R (R Z4744 u76 76) u112 112),(R Z6044 u80 80)⟩,⟨Z1316,Z2668,(R (R (R Z5125 u20 20) u84 84) u96 96),Z6464⟩⟩,⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),Z1743,(R u64 Z3220 64),(R Z5571 u112 112)⟩,⟨Z599,Z2083,Z3609,(R Z5737 u112 112)⟩,⟨Z1032,Z2326,(R (R (R Z4831 u76 76) u96 96) u112 112),Z6160⟩,⟨Z1395,Z2828,(R (R Z5171 u20 20) u84 84),Z6592⟩⟩,⟨⟨(R u7 Z337 7),(R (R u99 (R Z1817 u67 67) 99) u103 103),(R u64 (R u62 Z3279 62) 64),(R Z5606 u96 96)⟩,⟨Z657,(R (R Z2161 u46 46) u58 58),Z3722,Z5831⟩,⟨(R u87 (R u71 Z1161 71) 87),Z2417,Z4971,Z6244⟩,⟨Z1484,(R u64 Z2896 64),(R Z5246 u96 96),Z6737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7203,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1592,(R (R u121 Z2964 121) u123 123),Z5414⟩,⟨Z483,Z1902,Z3428,(R (R Z5632 u96 96) u112 112)⟩,⟨Z774,Z2245,Z3837,Z5968⟩,⟨(R u121 Z1268 121),(R u121 Z2547 121),(R (R Z5111 u20 20) u84 84),Z6368⟩⟩,⟨⟨(R u65 Z70 65),(R u99 (R u65 Z1698 65) 99),(R u126 (R u121 Z3151 121) 126),(R Z5492 u112 112)⟩,⟨(R (R Z545 u67 67) u79 79),(R u7 Z1992 7),Z3522,(R Z5651 u96 96)⟩,⟨Z910,Z2262,(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96),Z6060⟩,⟨Z1336,(R (R Z2744 u54 54) u61 61),(R (R (R Z5131 u20 20) u84 84) u112 112),Z6484⟩⟩,⟨⟨Z247,Z1753,(R (R Z3258 u123 123) u128 128),(R Z5590 u96 96)⟩,⟨Z621,(R u121 Z2112 121),Z3663,(R Z5771 u112 112)⟩,⟨(R Z1074 u69 69),(R u126 Z2380 126),(R (R Z4837 u76 76) u96 96),Z6180⟩,⟨Z1406,Z2839,(R (R (R Z5176 u20 20) u84 84) u112 112),Z6620⟩⟩,⟨⟨(R u7 Z342 7),Z1834,Z3321,(R Z5614 u96 96)⟩,⟨Z683,Z2183,Z3754,Z5837⟩,⟨(R u87 (R u71 Z1169 71) 87),Z2439,(R Z4989 u96 96),Z6264⟩,⟨Z1497,(R Z2928 u128 128),Z5309,(R Z6782 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7247,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1614,(R u126 (R u121 Z2998 121) 126),(R Z5431 u96 96)⟩,⟨(R Z488 u76 76),(R (R Z1923 u69 69) u103 103),Z3454,(R (R Z5636 u96 96) u112 112)⟩,⟨Z782,Z2249,Z3861,Z5996⟩,⟨(R u121 Z1279 121),(R Z2607 u116 116),(R (R (R Z5117 u20 20) u84 84) u96 96),Z6416⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u65 Z1704 65),(R u126 Z3197 126),(R (R Z5514 u96 96) u112 112)⟩,⟨Z553,Z2041,Z3563,Z5678⟩,⟨Z915,Z2282,(R (R Z4792 u76 76) u112 112),Z6100⟩,⟨Z1341,(R u126 Z2812 126),(R (R Z5142 u20 20) u84 84),Z6512⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z1759,(R u64 (R u62 Z3265 62) 64),(R Z5596 u96 96)⟩,⟨Z635,(R u121 Z2121 121),Z3679,(R Z5799 u112 112)⟩,⟨Z1082,(R u126 Z2393 126),(R Z4866 u76 76),Z6200⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R u87 Z2858 87),Z5221,Z6664⟩⟩,⟨⟨(R u1 Z392 1),(R u99 Z1846 99),Z3351,(R (R Z5618 u96 96) u112 112)⟩,⟨Z703,Z2189,Z3778,(R Z5845 u112 112)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R (R Z2452 u79 79) u103 103) u112 112),Z5035,(R Z6288 u116 116)⟩,⟨(R u126 Z1536 126),(R u57 Z2945 57),(R Z5344 u96 96),Z6796⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15005 ok15005)
